#[cfg(unix)]
mod audit;
#[cfg(unix)]
mod cache;
mod provenance;
mod verify;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use stark_field_gen::backend::{approve_packing, ApprovedBackend, Backend};
use stark_field_gen::config::{valid_package_name, Architecture, Config};
use stark_field_gen::manifest::{
    bundled_babybear_mul, collate, hex_digest, Collated, CollatedCode, BABYBEAR_MUL,
    GOLDILOCKS_MODULUS, KOALABEAR_MODULUS, MERSENNE31_MODULUS, P0_REQUIRED,
};
use stark_field_gen::print::{
    configure_features, print_crate, print_extensions, print_goldilocks_packing,
    print_mersenne_constants, print_mersenne_packing, print_montgomery_constants, print_package,
    print_packing, print_two_adic_constants, upstream_section, CONSTANT_TESTS,
    CUSTOM_CONSTANT_TESTS,
};

use verify::{Error, FieldConstants};

const USAGE: &str = "usage: stark-field-gen validate-config --config <path>\n\
                     stark-field-gen verify --config <path>\n\
                     stark-field-gen generate --config <path> --out <dir> [--allow-unverified] [--conformance-dir <dir>]\n\
                     stark-field-gen audit --crate <dir> --config <path> --generator-rev <rev> [--conformance-dir <dir>]\n\
                     stark-field-gen print-poc --manifest <dir> --repo <path> --rev <rev> \
                     --out <dir> [--name <crate-name>]\n\
                     Phase 0 trusts the manifest's provenance: it does not check that the \
                     proofs were built and audited.\n\
                     Use scripts/pipeline.sh, which does both before it runs this command.";

struct Args {
    manifest: PathBuf,
    repo: PathBuf,
    rev: String,
    out: PathBuf,
    name: String,
}

fn parse_args(args: &[String]) -> Result<Args, String> {
    let ["print-poc", rest @ ..] = &args.iter().map(String::as_str).collect::<Vec<_>>()[..] else {
        return Err("expected a supported subcommand".into());
    };
    let (mut manifest, mut repo, mut rev, mut out, mut name) = (None, None, None, None, None);
    let mut it = rest.iter();
    while let Some(&flag) = it.next() {
        let slot = match flag {
            "--manifest" => &mut manifest,
            "--repo" => &mut repo,
            "--rev" => &mut rev,
            "--out" => &mut out,
            "--name" => &mut name,
            _ => return Err(format!("unknown argument {flag:?}")),
        };
        let value = it.next().ok_or_else(|| format!("{flag} needs a value"))?;
        if slot.replace(value.to_string()).is_some() {
            return Err(format!("{flag} given twice"));
        }
    }
    let missing = |flag: &str| format!("{flag} is required");
    let name = name.unwrap_or_else(|| "verified-babybear".into());
    if !valid_package_name(&name) {
        return Err(format!("{name:?} is not a valid crate name"));
    }
    Ok(Args {
        manifest: manifest.ok_or_else(|| missing("--manifest"))?.into(),
        repo: repo.ok_or_else(|| missing("--repo"))?.into(),
        rev: rev.ok_or_else(|| missing("--rev"))?,
        out: out.ok_or_else(|| missing("--out"))?.into(),
        name,
    })
}

fn write_crate(out: &Path, files: &[(&str, String)]) -> std::io::Result<()> {
    for (rel, contents) in files {
        let path = out.join(rel);
        if let Some(dir) = path.parent() {
            fs::create_dir_all(dir)?;
        }
        fs::write(path, contents)?;
    }
    Ok(())
}

fn main() -> ExitCode {
    let raw: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<_> = raw.iter().map(String::as_str).collect();
    let configured = match args.as_slice() {
        ["validate-config", rest @ ..] => Some(validate_or_verify(rest, false)),
        ["verify", rest @ ..] => Some(validate_or_verify(rest, true)),
        ["generate", rest @ ..] => Some(generate_configured(rest)),
        #[cfg(unix)]
        ["audit", rest @ ..] => Some(audit::run(rest)),
        #[cfg(not(unix))]
        ["audit", ..] => Some(Err(Error::environment("audit requires a Unix host"))),
        _ => None,
    };
    if let Some(result) = configured {
        return match result {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("error: {}", error.message);
                ExitCode::from(error.code)
            }
        };
    }
    let args = match parse_args(&raw) {
        Ok(args) => args,
        Err(e) => {
            eprintln!("error: {e}\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    let collated = match collate(&args.manifest, &args.repo, &args.rev, P0_REQUIRED) {
        Ok(c) => c,
        Err(refusal) => {
            eprintln!("refusing to print: {refusal}");
            return ExitCode::from(1);
        }
    };
    let files = print_crate(&args.name, &args.rev, &collated);
    if let Err(e) = write_crate(&args.out, &files) {
        eprintln!("error: cannot write {}: {e}", args.out.display());
        return ExitCode::from(4);
    }
    println!("wrote {} ({} file(s))", args.out.display(), files.len());
    ExitCode::SUCCESS
}

fn read_config(path: &str) -> Result<(String, Config), Error> {
    let input =
        fs::read_to_string(path).map_err(|error| Error::config(format!("{path}: {error}")))?;
    let config =
        Config::parse(&input).map_err(|error| Error::config(format!("{path}: {error}")))?;
    Ok((input, config))
}

fn validate_or_verify(args: &[&str], verify: bool) -> Result<(), Error> {
    let ["--config", path] = args else {
        return Err(Error::config("expected --config <path>"));
    };
    let (input, config) = read_config(path)?;
    if verify {
        verify::require_supported_field(&config)?;
        let result = verify::run(input.as_bytes(), true)?;
        println!("{}", result.manifest);
    }
    Ok(())
}

fn approved_packing(
    config: &Config,
    dir: &Path,
    revision: &str,
    collated: &[Collated],
) -> Vec<ApprovedBackend> {
    let goldilocks_neon = config.field.modulus != GOLDILOCKS_MODULUS
        || serde_json::from_str::<serde_json::Value>(include_str!(
            "../../docs/acceptance/goldilocks-neon.json"
        ))
        .expect("the checked-in Goldilocks NEON decision must be valid JSON")["ship"]
            .as_bool()
            .expect("the Goldilocks NEON decision must have a boolean ship field");
    config
        .targets
        .architectures
        .iter()
        .filter_map(|arch| {
            let backend = match arch {
                Architecture::Avx2 => Backend::Avx2,
                Architecture::Neon if !goldilocks_neon => return None,
                Architecture::Neon => Backend::Neon,
                Architecture::Avx512 => Backend::Avx512,
                Architecture::Fallback => return None,
            };
            let instructions: Vec<_> = collated
                .iter()
                .filter_map(|c| match &c.code {
                    CollatedCode::PackedRecipe(recipe) if c.required.backend == backend.name() => {
                        Some(recipe.instructions.iter().map(String::as_str))
                    }
                    _ => None,
                })
                .flatten()
                .collect();
            let path = dir.join(backend.record_name());
            let record = fs::read(&path).map_err(|error| error.to_string());
            match record.and_then(|record| {
                approve_packing(backend, revision, &instructions, &record).map_err(str::to_owned)
            }) {
                Ok(approved) => Some(approved),
                Err(error) => {
                    eprintln!("excluding {arch:?} packing: {}: {error}", path.display());
                    None
                }
            }
        })
        .collect()
}

fn generate_configured(args: &[&str]) -> Result<(), Error> {
    let mut config_path = None;
    let mut out = None;
    let mut allow_unverified = false;
    let mut conformance_dir = None;
    let mut args = args.iter().copied();
    while let Some(arg) = args.next() {
        let slot = match arg {
            "--config" => &mut config_path,
            "--out" => &mut out,
            "--conformance-dir" => &mut conformance_dir,
            "--allow-unverified" if !allow_unverified => {
                allow_unverified = true;
                continue;
            }
            _ => {
                return Err(Error::config(format!(
                    "unknown or duplicate argument {arg:?}"
                )))
            }
        };
        let value = args
            .next()
            .filter(|value| !value.starts_with("--"))
            .ok_or_else(|| Error::config(format!("{arg} needs a value")))?;
        if slot.replace(value).is_some() {
            return Err(Error::config(format!("{arg} given twice")));
        }
    }
    let out = Path::new(out.ok_or_else(|| Error::config("--out is required"))?);
    let (input, config) =
        read_config(config_path.ok_or_else(|| Error::config("--config is required"))?)?;
    verify::require_supported_field(&config)?;

    let verified = verify::run(input.as_bytes(), false);
    write_configured(
        &input,
        &config,
        conformance_dir.map(Path::new),
        out,
        verified,
        allow_unverified,
    )
}

fn write_configured(
    input: &str,
    config: &Config,
    conformance_dir: Option<&Path>,
    out: &Path,
    verified: Result<verify::Verified, Error>,
    allow_unverified: bool,
) -> Result<(), Error> {
    let (revision, manifest, ops, constants, extensions, audit, lean_inputs) = match verified {
        Ok(verified) => (
            Some(verified.revision),
            Some(verified.manifest),
            verified.ops,
            Some(verified.constants),
            verified.extensions,
            Some(verified.audit),
            Some(verified.lean_inputs),
        ),
        Err(error) if allow_unverified && config.field.modulus == BABYBEAR_MUL.modulus => {
            eprintln!(
                "warning: generating unverified output after {}",
                error.message
            );
            (
                None,
                None,
                vec![bundled_babybear_mul().map_err(Error::verification)?],
                None,
                Vec::new(),
                None,
                None,
            )
        }
        Err(error) => return Err(error),
    };
    let approved = match (conformance_dir, revision.as_deref()) {
        (Some(dir), Some(rev)) => approved_packing(config, dir, rev, &ops),
        _ => Vec::new(),
    };
    let mut files = print_package(
        &config.package.name,
        &config.package.version,
        &config.package.edition,
        revision.as_deref().unwrap_or("unverified"),
        &ops,
    );
    let custom = config.field.is_custom();
    let description = if custom {
        "Custom prime field with Montgomery storage. The scalar type is `packing::CustomPrime`."
    } else if config.field.modulus == GOLDILOCKS_MODULUS {
        "Goldilocks scalar arithmetic over all 64-bit words."
    } else if config.field.modulus == MERSENNE31_MODULUS {
        "Mersenne31 scalar arithmetic with 31-bit storage."
    } else {
        "BabyBear scalar Montgomery multiplication."
    };
    let mut readme = format!("# {}\n\n{description}\n", config.package.name);
    let (_, lib) = files
        .iter_mut()
        .find(|(path, _)| *path == "src/lib.rs")
        .expect("printed crate has a library");
    if config.package.edition == "2015" && constants.is_some() {
        let externs = r#"
#[cfg(feature = "plonky3")]
extern crate num_bigint;
#[cfg(feature = "plonky3")]
extern crate p3_field;
#[cfg(test)]
extern crate proptest;
#[cfg(all(test, feature = "plonky3"))]
extern crate bincode;
#[cfg(all(test, feature = "plonky3"))]
extern crate p3_baby_bear;
#[cfg(all(test, feature = "plonky3"))]
extern crate p3_field_testing;
#[cfg(all(test, feature = "plonky3"))]
extern crate serde_json;
"#;
        if config.field.modulus == MERSENNE31_MODULUS {
            lib.push_str(&externs.replace("p3_baby_bear", "p3_mersenne_31"));
        } else if config.field.modulus == GOLDILOCKS_MODULUS {
            lib.push_str(&externs.replace("p3_baby_bear", "p3_goldilocks"));
        } else if custom {
            lib.push_str(&externs.replace(
                "#[cfg(all(test, feature = \"plonky3\"))]\nextern crate bincode;\n\
                 #[cfg(all(test, feature = \"plonky3\"))]\nextern crate p3_baby_bear;\n",
                "",
            ));
        } else {
            lib.push_str(externs);
        }
    }
    if let Some(FieldConstants::Montgomery(constants)) = constants {
        *lib = lib.replace(
            "#![forbid(unsafe_code)]",
            "#![deny(unsafe_op_in_unsafe_fn)]",
        );
        lib.push_str("\npub mod packing;\n\n");
        lib.push_str(&print_montgomery_constants(&constants));
        let tests = if custom {
            CUSTOM_CONSTANT_TESTS
        } else {
            CONSTANT_TESTS
        };
        files.push(("src/constants_tests.rs", tests.into()));
        files.extend(print_packing(&approved, &ops));
        if !custom {
            files.extend(print_extensions(&extensions));
        }
    } else if let Some(FieldConstants::Mersenne31(constants)) = constants {
        *lib = lib.replace(
            "#![forbid(unsafe_code)]",
            "#![deny(unsafe_op_in_unsafe_fn)]",
        );
        lib.push_str("\npub mod packing;\n\n");
        lib.push_str(&print_mersenne_constants(&constants));
        files.extend(print_mersenne_packing(&approved, &ops, &extensions));
    } else if let Some(FieldConstants::Goldilocks(constants)) = constants {
        *lib = lib.replace(
            "#![forbid(unsafe_code)]",
            "#![deny(unsafe_op_in_unsafe_fn)]",
        );
        lib.push_str(&print_two_adic_constants(&constants, "u64"));
        lib.push_str("\npub mod packing;\n");
        files.extend(print_goldilocks_packing(&approved, &ops, &extensions));
    } else {
        lib.insert_str(
            0,
            "//! WARNING: UNVERIFIED. No Lean verification succeeded for this crate.\n//!\n",
        );
        readme.insert_str(
            0,
            "**WARNING: UNVERIFIED.** No Lean verification succeeded for this crate.\n\n",
        );
    }
    if manifest.is_some() {
        readme.push_str("\nThe optional `plonky3` feature exposes the packed value trait and requires `alloc`.\n");
    }
    if manifest.is_some() {
        let (_, cargo) = files
            .iter_mut()
            .find(|(path, _)| *path == "Cargo.toml")
            .expect("printed crate has Cargo.toml");
        configure_features(cargo, &config.integrations);
        if config.integrations.generate_benches {
            let (name, path) = match config.field.modulus {
                _ if custom => ("custom_prime", "benches/custom_prime.rs"),
                KOALABEAR_MODULUS => ("koalabear", "benches/koalabear.rs"),
                MERSENNE31_MODULUS => ("mersenne31", "benches/mersenne31.rs"),
                GOLDILOCKS_MODULUS => ("goldilocks", "benches/goldilocks.rs"),
                _ => ("babybear", "benches/babybear.rs"),
            };
            cargo.push_str(&format!(
                "\n[[bench]]\nname = {name:?}\nharness = false\nrequired-features = [\"plonky3\"]\n"
            ));
            files.push((path, print_benchmark(config)));
        }
    }
    let compatibility = provenance::compatibility(
        manifest.is_some(),
        config.integrations.plonky3_compat,
        custom,
    );
    if custom && !compatibility.is_empty() {
        readme.push_str(
            "\n## Plonky3 compatibility\n\nTrait compatibility only with Plonky3 0.8.0.\n",
        );
    } else if !compatibility.is_empty() {
        let field = match config.field.modulus {
            MERSENNE31_MODULUS => "Mersenne31",
            GOLDILOCKS_MODULUS => "Goldilocks",
            _ => "BabyBear",
        };
        readme.push_str(&format!(
            "\n## Plonky3 compatibility\n\nThis preset supports trait compatibility, type substitution, and wire compatibility \
             with Plonky3 0.8.0 {field}. The included tests check the enabled backends and \
             the serialization and raw byte formats.\n",
        ));
    }
    files.push(("README.md", readme));
    if config.field.modulus == KOALABEAR_MODULUS {
        specialize_koalabear(&mut files);
    }
    let file_hashes = files
        .iter()
        .map(|(name, contents)| (*name, hex_digest(contents.as_bytes())))
        .collect::<std::collections::BTreeMap<_, _>>();
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let (rust_version, p3_field_version) =
        provenance::package_versions(&files).map_err(Error::environment)?;
    let provenance = serde_json::json!({
        "schema_version": 1,
        "generator_version": env!("CARGO_PKG_VERSION"),
        "lean": lean_inputs,
        "proofs": audit,
        "tcb": provenance::compiler(&repo),
        "rust_version": rust_version,
        "p3_field_version": p3_field_version,
        "compatibility": compatibility,
        "verification_status": if manifest.is_some() { "verified" } else { "unverified" },
        "generator_revision": revision,
        "config": input,
        "config_sha256": hex_digest(input.as_bytes()),
        "ir_manifest": manifest,
        "packing_conformance": approved.iter().map(ApprovedBackend::provenance).collect::<Vec<_>>(),
        "files": file_hashes,
    });
    files.push(("PROVENANCE.json", format!("{provenance:#}\n")));
    let parent = out
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(parent).map_err(Error::environment)?;
    if out.exists() {
        return Err(Error::environment(format!(
            "{} already exists",
            out.display()
        )));
    }
    let stage = tempfile::tempdir_in(parent).map_err(Error::environment)?;
    write_crate(stage.path(), &files).map_err(Error::environment)?;
    fs::rename(stage.path(), out).map_err(Error::environment)?;
    println!("wrote {} ({} file(s))", out.display(), files.len());
    Ok(())
}

fn specialize_koalabear(files: &mut [(&str, String)]) {
    for (path, content) in files {
        match *path {
            "src/tests.rs" | "Cargo.toml" | "Cargo.lock" | "build.rs" => continue,
            "src/lib.rs" => {
                *content =
                    content.replace("extern crate p3_baby_bear;", "extern crate p3_koala_bear;");
                continue;
            }
            "README.md" => {
                *content = content
                    .replace("BabyBear scalar", "KoalaBear scalar")
                    .replace("0.8.0 BabyBear.", "0.8.0 KoalaBear.");
                continue;
            }
            "src/plonky3_tests.rs" => {
                *content = content
                    .replace(
                        "(num_bigint::BigUint::from(2u32), 27)",
                        "(num_bigint::BigUint::from(2u32), 24)",
                    )
                    .replace(
                        "(num_bigint::BigUint::from(3u32), 1)",
                        "(num_bigint::BigUint::from(127u32), 1)",
                    )
                    .replace("            (num_bigint::BigUint::from(5u32), 1),\n", "");
            }
            "src/plonky3_extension_tests.rs" => {
                *content =
                    content.replace("compare_extension!(degree_five_matches_upstream, 5);\n", "");
            }
            _ => {}
        }
        *content = content
            .replace("BabyBear", "KoalaBear")
            .replace("p3_baby_bear", "p3_koala_bear");
    }
}

fn print_benchmark(config: &Config) -> String {
    let template = include_str!("../templates/babybear/bench.rs");
    let ntt = config.field.modulus != MERSENNE31_MODULUS;
    let goldilocks = config.field.modulus == GOLDILOCKS_MODULUS;
    let custom = config.field.is_custom();
    let sized_ntt = custom || config.field.modulus == KOALABEAR_MODULUS;
    let mut benchmark = template.to_owned();
    let ntt_field_traits = if custom {
        "use p3_field::TwoAdicField;"
    } else {
        "use p3_field::{PrimeField32, TwoAdicField};"
    };
    let ntt_imports = format!(
        "use criterion::BatchSize;\nuse p3_dft::{{Radix2Dit, TwoAdicSubgroupDft}};\n{ntt_field_traits}"
    );
    let ntt_implementation = include_str!("../templates/babybear/bench_ntt.rs")
        .replace(
            "// __sfg_ntt_size_helper\n",
            if sized_ntt {
                concat!(
                    include_str!("../templates/custom_prime/bench_ntt_size.rs"),
                    "\n"
                )
            } else {
                ""
            },
        )
        .replace(
            "    // __sfg_ntt_limit\n",
            if sized_ntt {
                "    let left = &left[..ntt_elements::<F>()];\n"
            } else {
                ""
            },
        )
        .replace(
            "__sfg_ntt_length",
            if sized_ntt {
                "left.len()"
            } else {
                "KERNEL_ELEMENTS"
            },
        );
    for (tag, code) in [
        ("// __sfg_ntt_extern", "extern crate p3_dft;"),
        ("// __sfg_ntt_imports", &ntt_imports),
        ("// __sfg_ntt_impl", &ntt_implementation),
        (
            "// __sfg_ntt_validate",
            if custom { "" } else { "validate_ntt();" },
        ),
        (
            "// __sfg_generated_ntt",
            "compare_ntt::<Generated>(&mut criterion, \"generated\");",
        ),
        (
            "// __sfg_upstream_ntt",
            "compare_ntt::<Upstream>(&mut criterion, \"upstream\");",
        ),
    ] {
        benchmark = benchmark.replace(tag, if ntt { code } else { "" });
    }
    benchmark = upstream_section(&benchmark, !custom)
        .replace(
            "    // __sfg_custom_metadata\n",
            if custom {
                concat!(
                    r#"    println!("SFG_BENCH_METADATA generated={BACKEND_ID}/{generated_width} comparison=generated-preset arithmetic_elements={ARITHMETIC_ELEMENTS} kernel_elements={KERNEL_ELEMENTS} samples={SAMPLES} ntt_elements={}", ntt_elements::<Generated>());"#,
                    "\n"
                )
            } else {
                ""
            },
        )
        .replace(
            "    // __sfg_ntt_metadata\n",
            if config.field.modulus == KOALABEAR_MODULUS {
                "    println!(\"SFG_BENCH_NTT_ELEMENTS {}\", ntt_elements::<Generated>());\n"
            } else {
                ""
            },
        );
    if custom {
        benchmark = benchmark.replace("BabyBear", "CustomPrime");
    }
    if !ntt {
        benchmark = benchmark
            .replace("BabyBear", "Mersenne31")
            .replace("p3_baby_bear", "p3_mersenne_31");
    }
    if goldilocks {
        benchmark = benchmark
            .replace("BabyBear", "Goldilocks")
            .replace("p3_baby_bear", "p3_goldilocks")
            .replace("PrimeField32", "PrimeField64")
            .replace("as_canonical_u32", "as_canonical_u64")
            .replace("seed: u32", "seed: u64")
            .replace("word >> 17", "word >> 7")
            .replace("word << 5", "word << 17")
            .replace("F::from_u32(word)", "F::from_u64(word)");
    }
    benchmark.replace("__sfg_package", &config.package.name.replace('-', "_"))
}
