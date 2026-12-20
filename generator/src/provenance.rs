use std::collections::BTreeSet;
use std::fs::{self, File};
use std::io::{self, Read};
use std::path::Path;
use std::process::Command;

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

use stark_field_gen::manifest::{hex_bytes, hex_digest, lean_source_digest, Collated};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuditReport {
    version: u32,
    declarations: Vec<AuditedDeclaration>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct AuditedDeclaration {
    declaration: String,
    axioms: Vec<String>,
}

impl AuditReport {
    pub fn parse(bytes: &[u8], operations: &[Collated]) -> Result<Self, String> {
        let audit: Self = serde_json::from_slice(bytes).map_err(|error| error.to_string())?;
        let allowed = ["Classical.choice", "Quot.sound", "propext"];
        let mut names = BTreeSet::new();
        if audit.version != 1 {
            return Err(format!(
                "unsupported Lean audit report version {}",
                audit.version
            ));
        }
        for entry in &audit.declarations {
            if entry.declaration.is_empty() {
                return Err("Lean audit report contains an empty declaration".into());
            }
            if !names.insert(entry.declaration.as_str()) {
                return Err(format!(
                    "duplicate Lean audit declaration {:?}",
                    entry.declaration
                ));
            }
            if let Some(axiom) = entry
                .axioms
                .iter()
                .find(|axiom| !allowed.contains(&axiom.as_str()))
            {
                return Err(format!(
                    "Lean audit declaration {:?} reports unsupported axiom {:?}",
                    entry.declaration, axiom
                ));
            }
        }
        if operations
            .iter()
            .any(|op| !names.contains(op.entry.cert.as_str()))
        {
            return Err("Lean audit report is missing an entry for a required certificate".into());
        }
        Ok(audit)
    }
}

pub fn lean_inputs(repo: &Path) -> Result<Value, String> {
    let toolchain = fs::read(repo.join("lean-toolchain")).map_err(|error| error.to_string())?;
    let lake_manifest =
        fs::read(repo.join("lake-manifest.json")).map_err(|error| error.to_string())?;
    let manifest: Value =
        serde_json::from_slice(&lake_manifest).map_err(|error| error.to_string())?;
    let mathlib = manifest["packages"]
        .as_array()
        .and_then(|packages| packages.iter().find(|package| package["name"] == "mathlib"))
        .and_then(|package| package["rev"].as_str())
        .ok_or("lake-manifest.json is missing the Mathlib revision")?;
    Ok(json!({
        "toolchain": String::from_utf8_lossy(&toolchain).trim(),
        "toolchain_sha256": hex_digest(&toolchain),
        "lake_manifest_sha256": hex_digest(&lake_manifest),
        "mathlib_commit": mathlib,
        "source_tree_sha256": lean_source_digest(repo).map_err(|error| error.to_string())?,
    }))
}

pub fn pinned_rust_tool(repo: &Path, name: &str) -> Result<std::path::PathBuf, String> {
    let toolchain: toml::Value = toml::from_str(include_str!("../../rust-toolchain.toml"))
        .map_err(|error| error.to_string())?;
    let channel = toolchain
        .get("toolchain")
        .and_then(|value| value.get("channel"))
        .and_then(toml::Value::as_str)
        .ok_or("rust-toolchain.toml omits toolchain.channel")?;
    let output = Command::new("rustup")
        .current_dir(repo)
        .args(["which", "--toolchain", channel, name])
        .output()
        .map_err(|error| error.to_string())?;
    let path = std::path::PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
    if output.status.success() && path.is_absolute() {
        Ok(path)
    } else {
        Err(format!("cannot locate {name} for Rust {channel}"))
    }
}

fn rustc(repo: &Path, args: &[&str]) -> Option<String> {
    let tool = pinned_rust_tool(repo, "rustc").ok()?;
    let output = Command::new(tool)
        .args(args)
        .current_dir(repo)
        .output()
        .ok()?;
    if output.status.success() {
        String::from_utf8(output.stdout).ok()
    } else {
        None
    }
}

fn hash_file(path: &Path) -> io::Result<String> {
    let mut file = File::open(path)?;
    let mut sha = Sha256::new();
    let mut buffer = [0; 8192];
    loop {
        let size = file.read(&mut buffer)?;
        if size == 0 {
            return Ok(hex_bytes(&sha.finalize()));
        }
        sha.update(&buffer[..size]);
    }
}

pub fn compiler(repo: &Path) -> Value {
    let verbose = rustc(repo, &["-vV"]);
    let field = |prefix: &str| {
        verbose
            .as_deref()?
            .lines()
            .find_map(|line| line.strip_prefix(prefix))
    };
    let host = field("host: ");
    let core = rustc(repo, &["--print", "sysroot"]).and_then(|sysroot| {
        let sysroot = Path::new(sysroot.trim());
        let lib = sysroot.join("lib/rustlib").join(host?).join("lib");
        let mut candidates: Vec<_> = fs::read_dir(lib)
            .ok()?
            .filter_map(Result::ok)
            .filter(|entry| {
                let name = entry.file_name();
                let name = name.to_string_lossy();
                name.starts_with("libcore-") && name.ends_with(".rlib")
            })
            .collect();
        candidates.sort_by_key(std::fs::DirEntry::file_name);
        let library = candidates.first()?;
        Some(json!({
            "target": host,
            "archive": library.file_name().to_string_lossy(),
            "sha256": hash_file(&library.path()).ok()?,
        }))
    });
    json!({
        "rustc": { "release": field("release: "), "commit": field("commit-hash: "), "host": host },
        "llvm": { "version": field("LLVM version: ") },
        "core_arch": core,
        "rust_printer_sha256": hex_digest(include_bytes!("print.rs")),
        "rust_backend_selector_sha256": hex_digest(include_bytes!("backend.rs")),
        "simdir_reader_sha256": hex_digest(include_bytes!("ir.rs")),
        "revisions": { "simd_ir": stark_field_gen::ir::VERSION, "manifest": stark_field_gen::manifest::VERSION },
    })
}

pub fn package_versions(files: &[(&str, String)]) -> Result<(String, String), String> {
    let read = |path: &str| -> Result<toml::Value, String> {
        let (_, contents) = files
            .iter()
            .find(|(name, _)| *name == path)
            .ok_or_else(|| format!("missing generated {path}"))?;
        toml::from_str(contents).map_err(|error| error.to_string())
    };
    let manifest = read("Cargo.toml")?;
    let rust_version = manifest["package"]["rust-version"]
        .as_str()
        .ok_or("generated Cargo.toml is missing rust-version")?;
    let lock = read("Cargo.lock")?;
    let p3_field_version = lock["package"]
        .as_array()
        .and_then(|packages| {
            packages
                .iter()
                .find(|package| package["name"].as_str() == Some("p3-field"))
        })
        .and_then(|package| package["version"].as_str())
        .ok_or("generated Cargo.lock is missing p3-field")?;
    Ok((rust_version.into(), p3_field_version.into()))
}

pub fn compatibility(verified: bool, plonky3: bool, custom: bool) -> Vec<&'static str> {
    if !verified || !plonky3 {
        return Vec::new();
    }
    if custom {
        vec!["trait"]
    } else {
        vec!["trait", "type_substitution", "wire"]
    }
}
