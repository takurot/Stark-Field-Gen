use std::fs;
#[cfg(unix)]
use std::io;
use std::path::Path;
use std::process::{Command, Output};

use serde_json::Value;
use stark_field_gen::config::{Architecture, Config};
use stark_field_gen::custom_prime::proof_source;
use stark_field_gen::manifest::{
    collate_configured, configured_inputs_digest, hex_digest, BinomialExtension, Collated,
    Mersenne31Constants, TwoAdicConstants, BABYBEAR_PACKED, BABYBEAR_SCALAR, GOLDILOCKS_MODULUS,
    GOLDILOCKS_PACKED, GOLDILOCKS_SCALAR, KOALABEAR_MODULUS, MERSENNE31_MODULUS, MERSENNE31_PACKED,
    MERSENNE31_SCALAR,
};

pub struct Error {
    pub code: u8,
    pub message: String,
}

impl Error {
    pub fn verification(error: impl ToString) -> Self {
        Self {
            code: 1,
            message: error.to_string(),
        }
    }

    pub fn config(error: impl ToString) -> Self {
        Self {
            code: 2,
            message: error.to_string(),
        }
    }

    pub fn environment(error: impl ToString) -> Self {
        Self {
            code: 4,
            message: error.to_string(),
        }
    }
}

pub enum FieldConstants {
    Montgomery(TwoAdicConstants),
    Mersenne31(Mersenne31Constants),
    Goldilocks(TwoAdicConstants),
}

pub struct Verified {
    pub revision: String,
    pub manifest: Value,
    pub ops: Vec<Collated>,
    pub constants: FieldConstants,
    pub extensions: Vec<BinomialExtension>,
    pub audit: crate::provenance::AuditReport,
    pub lean_inputs: Value,
}

pub fn require_supported_field(config: &Config) -> Result<(), Error> {
    if !config
        .targets
        .architectures
        .contains(&Architecture::Fallback)
    {
        return Err(Error::verification(
            "targets.architectures must include fallback",
        ));
    }
    Ok(())
}

pub fn run(config: &[u8], fresh: bool) -> Result<Verified, Error> {
    let parsed = Config::parse(std::str::from_utf8(config).map_err(Error::config)?)
        .map_err(Error::config)?;
    let custom_source = parsed
        .field
        .is_custom()
        .then(|| proof_source(parsed.field.modulus));
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let lake = |args: &[&str]| {
        let mut command = Command::new("lake");
        command
            .current_dir(&repo)
            .args(args)
            .env_remove("SFG_GENERATOR_REV");
        command
    };
    let revision = checked(
        {
            let mut git = Command::new("git");
            git.current_dir(&repo).args(["rev-parse", "HEAD"]);
            git
        },
        4,
    )?;
    let revision = String::from_utf8_lossy(&revision.stdout).trim().to_owned();

    let mut temp = tempfile::Builder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        temp.permissions(fs::Permissions::from_mode(0o700));
    }
    let temp = temp
        .prefix("stark-field-gen-verify-")
        .tempdir()
        .map_err(Error::environment)?;
    let output = temp.path().join("manifest");
    let before = verification_key(&repo, &revision, config, custom_source.as_deref())?;
    #[cfg(unix)]
    let cache = crate::cache::Cache::open();
    #[cfg(unix)]
    if !fresh {
        if let Some(bundle) = cache.as_ref().and_then(|cache| cache.load(&before)) {
            let cached = temp.path().join("cached");
            if bundle.restore(&cached).is_ok() {
                if let Ok((verified, _)) =
                    read_verified(&cached, &repo, &revision, config, custom_source.as_deref())
                {
                    if verification_key(&repo, &revision, config, custom_source.as_deref())?
                        == before
                    {
                        return Ok(verified);
                    }
                }
            }
        }
    }
    #[cfg(not(unix))]
    let _ = fresh;

    checked(lake(&["--version"]), 4)?;
    let config_file = temp.path().join("field_spec.toml");
    fs::write(&config_file, config).map_err(Error::environment)?;

    checked(lake(&["-H", "build"]), 1)?;
    let axioms = if let Some(source) = custom_source.as_deref() {
        let proof = temp.path().join("CustomField.lean");
        let object = temp.path().join("CustomField.olean");
        let driver = temp.path().join("CustomManifest.lean");
        fs::write(&proof, source).map_err(Error::environment)?;
        fs::write(&driver, CUSTOM_MANIFEST).map_err(Error::environment)?;

        let mut compile = lake(&["env", "lean", "-DautoImplicit=false", "-R"]);
        compile.arg(temp.path()).arg("-o").arg(object).arg(proof);
        checked(compile, 1)?;

        let mut axiomcheck = lake(&[
            "-H",
            "exe",
            "axiomcheck",
            "--json",
            "CustomField",
            "StarkFieldGen.CustomField.certs",
        ]);
        axiomcheck.env("LEAN_PATH", temp.path());
        let axioms = checked(axiomcheck, 1)?.stdout;

        let mut manifest = lake(&["env", "lean", "-DautoImplicit=false", "-R"]);
        manifest
            .arg(temp.path())
            .arg("--run")
            .args([&driver, &output, &config_file])
            .env("LEAN_PATH", temp.path())
            .env("SFG_GENERATOR_REV", &revision);
        checked(manifest, 1)?;
        axioms
    } else {
        let axioms = checked(lake(&["-H", "exe", "axiomcheck", "--json"]), 1)?.stdout;
        let mut manifest = lake(&["-H", "exe", "manifest"]);
        manifest
            .args([&output, &config_file])
            .env("SFG_GENERATOR_REV", &revision);
        checked(manifest, 1)?;
        axioms
    };
    fs::write(output.join("axioms.json"), &axioms).map_err(Error::environment)?;
    if before != verification_key(&repo, &revision, config, custom_source.as_deref())? {
        return Err(Error::verification(
            "verification inputs changed while Lean was running",
        ));
    }

    let (verified, manifest_bytes) =
        read_verified(&output, &repo, &revision, config, custom_source.as_deref())?;
    if before != verification_key(&repo, &revision, config, custom_source.as_deref())? {
        return Err(Error::verification(
            "verification inputs changed during collation",
        ));
    }
    #[cfg(unix)]
    if let Some(cache) = cache {
        let ir = verified
            .ops
            .iter()
            .map(|op| {
                let path = &op.entry.ir;
                let name = path.strip_prefix("ir/").expect("collation checks IR paths");
                fs::read(output.join(path)).map(|bytes| (name.to_owned(), bytes))
            })
            .collect::<io::Result<Vec<_>>>();
        if let Ok(ir) = ir {
            let bundle = crate::cache::Bundle {
                manifest: manifest_bytes,
                axioms,
                ir,
            };
            let _ = cache.store(&before, &bundle);
        }
    }
    #[cfg(not(unix))]
    let _ = manifest_bytes;
    Ok(verified)
}

const CUSTOM_MANIFEST: &str = include_str!("../templates/custom_prime/CustomManifest.lean");

fn verification_key(
    repo: &Path,
    revision: &str,
    config: &[u8],
    custom_source: Option<&str>,
) -> Result<String, Error> {
    let inputs = configured_inputs_digest(repo, config).map_err(Error::verification)?;
    let audit_driver = fs::read(repo.join("AxiomCheck.lean")).map_err(Error::verification)?;
    let ir_version = stark_field_gen::ir::VERSION;
    let mut key = format!(
        "{revision}\0{ir_version}\0{inputs}\0{}",
        hex_digest(&audit_driver)
    );
    if let Some(source) = custom_source {
        key.push('\0');
        key.push_str(&hex_digest(source.as_bytes()));
        key.push('\0');
        key.push_str(&hex_digest(CUSTOM_MANIFEST.as_bytes()));
    }
    Ok(hex_digest(key.as_bytes()))
}

fn read_verified(
    output: &Path,
    repo: &Path,
    revision: &str,
    config: &[u8],
    custom_source: Option<&str>,
) -> Result<(Verified, Vec<u8>), Error> {
    let input = std::str::from_utf8(config).map_err(Error::config)?;
    let parsed = Config::parse(input).map_err(Error::config)?;
    let modulus = parsed.field.modulus;
    let avx512 = parsed.targets.architectures.contains(&Architecture::Avx512);
    let enabled = |req: &&stark_field_gen::manifest::Requirement| req.backend != "avx512" || avx512;
    let required: Vec<_> = if modulus == GOLDILOCKS_MODULUS {
        GOLDILOCKS_SCALAR
            .iter()
            .chain(GOLDILOCKS_PACKED)
            .filter(enabled)
            .copied()
            .collect()
    } else if modulus == MERSENNE31_MODULUS {
        MERSENNE31_SCALAR
            .iter()
            .chain(MERSENNE31_PACKED)
            .filter(enabled)
            .copied()
            .collect()
    } else {
        BABYBEAR_SCALAR
            .iter()
            .chain(BABYBEAR_PACKED)
            .filter(enabled)
            .map(|requirement| requirement.with_modulus(modulus))
            .collect()
    };
    let collated = collate_configured(output, repo, revision, &required, config)
        .map_err(Error::verification)?;
    let (constants, extensions) = if modulus == GOLDILOCKS_MODULUS {
        let constants = collated.manifest.goldilocks_constants.ok_or_else(|| {
            Error::verification("verified manifest is missing Goldilocks constants")
        })?;
        constants.check(modulus).map_err(Error::verification)?;
        let extensions = collated.manifest.goldilocks_extensions.ok_or_else(|| {
            Error::verification("verified manifest is missing Goldilocks extensions")
        })?;
        BinomialExtension::check_all(&extensions, modulus).map_err(Error::verification)?;
        (FieldConstants::Goldilocks(constants), extensions)
    } else if modulus == MERSENNE31_MODULUS {
        let constants = collated.manifest.mersenne31_constants.ok_or_else(|| {
            Error::verification("verified manifest is missing Mersenne31 constants")
        })?;
        constants.check().map_err(Error::verification)?;
        let extensions = collated.manifest.mersenne31_extensions.ok_or_else(|| {
            Error::verification("verified manifest is missing Mersenne31 extensions")
        })?;
        BinomialExtension::check_all(&extensions, modulus).map_err(Error::verification)?;
        (FieldConstants::Mersenne31(constants), extensions)
    } else if parsed.field.is_custom() {
        let constants = collated.manifest.custom_constants.ok_or_else(|| {
            Error::verification("verified manifest is missing custom prime constants")
        })?;
        constants.check(modulus).map_err(Error::verification)?;
        (FieldConstants::Montgomery(constants), Vec::new())
    } else {
        let (constants, extensions) = if modulus == KOALABEAR_MODULUS {
            (
                collated.manifest.koala_bear_constants,
                collated.manifest.koala_bear_extensions,
            )
        } else {
            (
                collated.manifest.baby_bear_constants,
                collated.manifest.baby_bear_extensions,
            )
        };
        let constants = constants
            .ok_or_else(|| Error::verification("verified manifest is missing field constants"))?;
        constants.check(modulus).map_err(Error::verification)?;
        let extensions = extensions
            .ok_or_else(|| Error::verification("verified manifest is missing field extensions"))?;
        BinomialExtension::check_all(&extensions, modulus).map_err(Error::verification)?;
        (FieldConstants::Montgomery(constants), extensions)
    };
    let axioms = fs::read(output.join("axioms.json")).map_err(Error::verification)?;
    let audit = crate::provenance::AuditReport::parse(&axioms, &collated.ops)
        .map_err(Error::verification)?;
    let manifest = serde_json::from_slice(&collated.bytes).map_err(Error::verification)?;

    let mut lean_inputs = crate::provenance::lean_inputs(repo).map_err(Error::verification)?;
    if let Some(source) = custom_source {
        lean_inputs["custom_certificate_source_sha256"] = hex_digest(source.as_bytes()).into();
        lean_inputs["custom_manifest_driver_sha256"] =
            hex_digest(CUSTOM_MANIFEST.as_bytes()).into();
    }

    Ok((
        Verified {
            revision: revision.to_owned(),
            manifest,
            ops: collated.ops,
            constants,
            extensions,
            audit,
            lean_inputs,
        },
        collated.bytes,
    ))
}

fn checked(mut command: Command, failure: u8) -> Result<Output, Error> {
    let command_line = format!("{command:?}");
    let output = command
        .output()
        .map_err(|error| Error::environment(format!("{command_line}: {error}")))?;
    if !output.status.success() {
        return Err(Error {
            code: failure,
            message: format!(
                "{command_line} failed ({})\n{}{}",
                output.status,
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr),
            ),
        });
    }
    Ok(output)
}
