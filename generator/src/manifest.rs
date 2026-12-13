//! Reading the IR manifest and collating it against the current inputs (SPEC §4.3).
//!
//! The schema and the `inputsDigest` recipe are in `docs/SIMDIR.md` ("JSON format"). The
//! Lean writer is `StarkFieldGen/Cert/Manifest.lean`.

use std::fmt;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use serde::Deserialize;
use sha2::{Digest, Sha256};

use crate::ir::{self, Hex, Program, Ty, TypeError};

pub const FORMAT: &str = "sfg-manifest";
pub const VERSION: u32 = 1;
/// Version of the `inputsDigest` recipe.
pub const INPUTS_FORMAT: u32 = 2;

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Manifest {
    pub format: String,
    pub version: u32,
    pub ir_format: String,
    pub ir_version: u32,
    pub generator_rev: String,
    pub inputs_format: u32,
    pub inputs_digest: String,
    pub entries: Vec<Entry>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Entry {
    pub op: String,
    pub rep: String,
    pub backend: String,
    pub modulus: Hex,
    pub consts: Vec<Const>,
    pub cert: String,
    pub ir: String,
    pub ir_digest: String,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Const {
    pub name: String,
    pub value: Hex,
}

/// Format and version, read before the rest so that a newer schema is reported as such
/// rather than as an unknown field.
#[derive(Deserialize)]
struct Header {
    format: String,
    version: u32,
}

/// An operation the generated crate must contain, with the signature its printed function
/// must have.
#[derive(Clone, Copy, Debug)]
pub struct Requirement {
    pub op: &'static str,
    pub rep: &'static str,
    pub backend: &'static str,
    pub modulus: u64,
    pub inputs: &'static [Ty],
    pub outputs: &'static [Ty],
}

impl Requirement {
    fn matches(&self, e: &Entry) -> bool {
        e.op == self.op
            && e.rep == self.rep
            && e.backend == self.backend
            && e.modulus.0 == self.modulus
    }
}

impl fmt::Display for Requirement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}/{}/{} mod {:#x}",
            self.op, self.rep, self.backend, self.modulus
        )
    }
}

pub const BABYBEAR_MUL: Requirement = Requirement {
    op: "mul",
    rep: "monty",
    backend: "scalar",
    modulus: 0x7800_0001,
    inputs: &[Ty::U32, Ty::U32],
    outputs: &[Ty::U32],
};

/// The operations of the Phase 0 crate.
pub const P0_REQUIRED: &[Requirement] = &[BABYBEAR_MUL];

/// Every reason to refuse to print. Each is a verification failure (exit code 1).
#[derive(Debug)]
pub enum Refusal {
    Read {
        path: PathBuf,
        error: io::Error,
    },
    Parse {
        path: PathBuf,
        error: serde_json::Error,
    },
    UnsupportedManifest {
        format: String,
        version: u32,
    },
    UnsupportedIr {
        path: PathBuf,
        format: String,
        version: u32,
    },
    GeneratorRevMismatch {
        expected: String,
        found: String,
    },
    UnsupportedInputsFormat {
        found: u32,
    },
    SymlinkInput {
        path: PathBuf,
    },
    InputsDigestMismatch {
        expected: String,
        found: String,
    },
    DuplicateEntry {
        key: String,
    },
    MissingEntry {
        key: String,
    },
    IrDigestMismatch {
        path: PathBuf,
        expected: String,
        actual: String,
    },
    IllTyped {
        path: PathBuf,
        error: TypeError,
    },
    SignatureMismatch {
        key: String,
        expected: String,
        found: String,
    },
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refusal::Read { path, error } => write!(f, "cannot read {}: {error}", path.display()),
            Refusal::Parse { path, error } => write!(f, "cannot parse {}: {error}", path.display()),
            Refusal::UnsupportedManifest { format, version } => write!(
                f,
                "manifest is {format:?} version {version}; this printer reads {FORMAT:?} version {VERSION}"
            ),
            Refusal::UnsupportedIr { path, format, version } => write!(
                f,
                "{} is {format:?} version {version}; this printer reads {:?} version {}",
                path.display(),
                ir::FORMAT,
                ir::VERSION
            ),
            Refusal::GeneratorRevMismatch { expected, found } => {
                write!(f, "manifest was made at generator revision {found}, expected {expected}")
            }
            Refusal::UnsupportedInputsFormat { found } => write!(
                f,
                "manifest uses inputsFormat {found}; this printer computes inputsFormat {INPUTS_FORMAT}"
            ),
            Refusal::SymlinkInput { path } => {
                write!(f, "{} is a symlink; verification inputs must be regular files", path.display())
            }
            Refusal::InputsDigestMismatch { expected, found } => write!(
                f,
                "manifest has inputsDigest {found}, but the current inputs hash to {expected}"
            ),
            Refusal::DuplicateEntry { key } => write!(f, "manifest has more than one entry for {key}"),
            Refusal::MissingEntry { key } => write!(f, "manifest has no entry for {key}"),
            Refusal::IrDigestMismatch { path, expected, actual } => write!(
                f,
                "{} has SHA-256 {actual}, but the manifest records {expected}",
                path.display()
            ),
            Refusal::IllTyped { path, error } => write!(f, "{} is ill-typed: {error}", path.display()),
            Refusal::SignatureMismatch { key, expected, found } => {
                write!(f, "the IR for {key} has signature {found}, expected {expected}")
            }
        }
    }
}

impl std::error::Error for Refusal {}

/// A required operation whose entry and IR passed collation.
#[derive(Debug)]
pub struct Collated {
    pub required: Requirement,
    pub entry: Entry,
    pub program: Program,
    /// The type of every register of `program`.
    pub regs: Vec<Ty>,
}

pub fn hex_digest(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

fn read(path: &Path) -> Result<Vec<u8>, Refusal> {
    fs::read(path).map_err(|error| Refusal::Read {
        path: path.to_path_buf(),
        error,
    })
}

fn parse<'a, T: Deserialize<'a>>(path: &Path, bytes: &'a [u8]) -> Result<T, Refusal> {
    serde_json::from_slice(bytes).map_err(|error| Refusal::Parse {
        path: path.to_path_buf(),
        error,
    })
}

/// `inputsDigest` of the repository at `repo`: the SHA-256 of one record per input file in
/// bytewise path order, then one for the configuration. A record is the hex SHA-256 of the
/// content, the path, and a NUL byte. A symlink among the inputs is refused, so the digest
/// covers exactly the bytes in the tree.
pub fn inputs_digest(repo: &Path) -> Result<String, Refusal> {
    let mut paths: Vec<String> = [
        "lean-toolchain",
        "lake-manifest.json",
        "lakefile.toml",
        "StarkFieldGen.lean",
    ]
    .map(String::from)
    .into();
    collect_lean_files(repo, "StarkFieldGen", &mut paths)?;
    paths.sort();
    let mut records = Vec::new();
    for path in &paths {
        let full = repo.join(path);
        let meta = fs::symlink_metadata(&full).map_err(|error| Refusal::Read {
            path: full.clone(),
            error,
        })?;
        if meta.file_type().is_symlink() {
            return Err(Refusal::SymlinkInput { path: full });
        }
        records.extend(hex_digest(&read(&full)?).as_bytes());
        records.extend(path.as_bytes());
        records.push(0);
    }
    // Phase 0 has no configuration file, so the configuration is the empty byte string.
    records.extend(hex_digest(b"").as_bytes());
    records.extend(b"<config>\0");
    Ok(hex_digest(&records))
}

fn collect_lean_files(repo: &Path, dir: &str, out: &mut Vec<String>) -> Result<(), Refusal> {
    let full = repo.join(dir);
    let read_dir = |e| Refusal::Read {
        path: full.clone(),
        error: e,
    };
    for entry in fs::read_dir(&full).map_err(read_dir)? {
        let entry = entry.map_err(read_dir)?;
        let name = entry
            .file_name()
            .into_string()
            .map_err(|name| Refusal::Read {
                path: full.join(name),
                error: io::Error::new(io::ErrorKind::InvalidData, "file name is not UTF-8"),
            })?;
        let rel = format!("{dir}/{name}");
        let file_type = entry.file_type().map_err(read_dir)?;
        if file_type.is_symlink() {
            return Err(Refusal::SymlinkInput {
                path: repo.join(rel),
            });
        } else if file_type.is_dir() {
            collect_lean_files(repo, &rel, out)?;
        } else if Path::new(&name)
            .extension()
            .is_some_and(|ext| ext == "lean")
        {
            out.push(rel);
        }
    }
    Ok(())
}

/// Checks the manifest in `manifest_dir` against `required`, the expected generator
/// revision, and the inputs in `repo`. Returns the collated entries in the order of
/// `required`, or the first reason to refuse.
pub fn collate(
    manifest_dir: &Path,
    repo: &Path,
    rev: &str,
    required: &[Requirement],
) -> Result<Vec<Collated>, Refusal> {
    let path = manifest_dir.join("manifest.json");
    let bytes = read(&path)?;
    let header: Header = parse(&path, &bytes)?;
    if header.format != FORMAT || header.version != VERSION {
        return Err(Refusal::UnsupportedManifest {
            format: header.format,
            version: header.version,
        });
    }
    let manifest: Manifest = parse(&path, &bytes)?;
    if manifest.ir_format != ir::FORMAT || manifest.ir_version != ir::VERSION {
        return Err(Refusal::UnsupportedIr {
            path,
            format: manifest.ir_format,
            version: manifest.ir_version,
        });
    }
    if manifest.generator_rev != rev {
        return Err(Refusal::GeneratorRevMismatch {
            expected: rev.to_string(),
            found: manifest.generator_rev,
        });
    }
    if manifest.inputs_format != INPUTS_FORMAT {
        return Err(Refusal::UnsupportedInputsFormat {
            found: manifest.inputs_format,
        });
    }
    let expected = inputs_digest(repo)?;
    if manifest.inputs_digest != expected {
        return Err(Refusal::InputsDigestMismatch {
            expected,
            found: manifest.inputs_digest,
        });
    }
    required
        .iter()
        .map(|r| collate_entry(manifest_dir, &manifest.entries, *r))
        .collect()
}

fn collate_entry(
    manifest_dir: &Path,
    entries: &[Entry],
    required: Requirement,
) -> Result<Collated, Refusal> {
    let mut matching = entries.iter().filter(|e| required.matches(e));
    let entry = matching.next().ok_or_else(|| Refusal::MissingEntry {
        key: required.to_string(),
    })?;
    if matching.next().is_some() {
        return Err(Refusal::DuplicateEntry {
            key: required.to_string(),
        });
    }
    let path = manifest_dir.join(&entry.ir);
    let bytes = read(&path)?;
    let actual = hex_digest(&bytes);
    if actual != entry.ir_digest {
        return Err(Refusal::IrDigestMismatch {
            path,
            expected: entry.ir_digest.clone(),
            actual,
        });
    }
    let header: Header = parse(&path, &bytes)?;
    if header.format != ir::FORMAT || header.version != ir::VERSION {
        return Err(Refusal::UnsupportedIr {
            path,
            format: header.format,
            version: header.version,
        });
    }
    let program: Program = parse(&path, &bytes)?;
    let regs = program
        .check()
        .map_err(|error| Refusal::IllTyped { path, error })?;
    let outputs: Vec<Ty> = program.outputs.iter().map(|&r| regs[r]).collect();
    if program.inputs != required.inputs || outputs != required.outputs {
        return Err(Refusal::SignatureMismatch {
            key: required.to_string(),
            expected: format!("{:?} -> {:?}", required.inputs, required.outputs),
            found: format!("{:?} -> {:?}", program.inputs, outputs),
        });
    }
    Ok(Collated {
        required,
        entry: entry.clone(),
        program,
        regs,
    })
}
