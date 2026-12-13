use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use stark_field_gen::manifest::{collate, P0_REQUIRED};
use stark_field_gen::print::print_crate;

const USAGE: &str = "usage: stark-field-gen generate --manifest <dir> --repo <path> --rev <rev> \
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
    let ["generate", rest @ ..] = &args.iter().map(String::as_str).collect::<Vec<_>>()[..] else {
        return Err("expected the subcommand `generate`".into());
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
    let valid_name = name.starts_with(|c: char| c.is_ascii_alphabetic())
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_');
    if !valid_name {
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
