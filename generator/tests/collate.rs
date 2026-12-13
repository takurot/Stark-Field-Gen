//! The printer refuses to print unless the manifest passes collation (SPEC §4.3), and each
//! reason is reported as its own `Refusal`.

mod common;

use std::fs;

use common::{write_files, Fixture, REPO_FILES, REV};
use serde_json::json;
use sha2::{Digest, Sha256};
use stark_field_gen::ir::TypeError;
use stark_field_gen::manifest::{collate, inputs_digest, Refusal, P0_REQUIRED};

#[test]
fn a_matching_manifest_is_collated() {
    let collated = Fixture::new("ok").collate().unwrap();
    assert_eq!(collated.len(), 1);
    assert_eq!(collated[0].entry.cert, "StarkFieldGen.BabyBear.mulCert");
    assert_eq!(collated[0].program.body.len(), 10);
}

#[test]
fn missing_entry_is_refused() {
    let f = Fixture::new("missing-entry");
    let mut m = f.manifest();
    m["entries"][0]["modulus"] = "0x7f000001".into();
    f.write_manifest(&m);
    assert!(matches!(f.collate(), Err(Refusal::MissingEntry { .. })));
}

#[test]
fn duplicate_entry_is_refused() {
    let f = Fixture::new("duplicate-entry");
    let mut m = f.manifest();
    let entry = m["entries"][0].clone();
    m["entries"].as_array_mut().unwrap().push(entry);
    f.write_manifest(&m);
    assert!(matches!(f.collate(), Err(Refusal::DuplicateEntry { .. })));
}

#[test]
fn ir_digest_mismatch_is_refused() {
    let f = Fixture::new("ir-digest");
    let path = f.manifest_dir.join(common::IR);
    let mut bytes = fs::read(&path).unwrap();
    bytes.push(b' ');
    fs::write(&path, bytes).unwrap();
    assert!(matches!(f.collate(), Err(Refusal::IrDigestMismatch { .. })));
}

#[test]
fn generator_rev_mismatch_is_refused() {
    let f = Fixture::new("rev");
    let refusal = collate(&f.manifest_dir, &f.repo, "0000000", P0_REQUIRED).unwrap_err();
    assert!(
        matches!(&refusal, Refusal::GeneratorRevMismatch { expected, found }
            if expected == "0000000" && found == REV)
    );
}

#[test]
fn inputs_digest_mismatch_is_refused() {
    let f = Fixture::new("inputs-digest");
    fs::write(f.repo.join("StarkFieldGen/Cert.lean"), "def cert := 2\n").unwrap();
    assert!(matches!(
        f.collate(),
        Err(Refusal::InputsDigestMismatch { .. })
    ));
}

#[test]
fn a_new_lean_file_changes_the_inputs_digest() {
    let f = Fixture::new("inputs-new-file");
    fs::write(f.repo.join("StarkFieldGen/IR/New.lean"), "").unwrap();
    assert!(matches!(
        f.collate(),
        Err(Refusal::InputsDigestMismatch { .. })
    ));
}

#[test]
fn unsupported_manifest_version_is_refused() {
    let f = Fixture::new("manifest-version");
    let mut m = f.manifest();
    m["version"] = 2.into();
    m["fieldFromTheFuture"] = true.into();
    f.write_manifest(&m);
    assert!(matches!(
        f.collate(),
        Err(Refusal::UnsupportedManifest { version: 2, .. })
    ));
}

#[test]
fn unsupported_ir_version_in_manifest_is_refused() {
    let f = Fixture::new("manifest-ir-version");
    let mut m = f.manifest();
    m["irVersion"] = 2.into();
    f.write_manifest(&m);
    assert!(matches!(
        f.collate(),
        Err(Refusal::UnsupportedIr { version: 2, .. })
    ));
}

#[test]
fn unsupported_ir_file_version_is_refused() {
    let f = Fixture::new("ir-file-version");
    let mut ir = f.ir();
    ir["version"] = 2.into();
    f.write_ir(&ir);
    assert!(matches!(
        f.collate(),
        Err(Refusal::UnsupportedIr { version: 2, .. })
    ));
}

#[test]
fn unsupported_inputs_format_is_refused() {
    let f = Fixture::new("inputs-format");
    let mut m = f.manifest();
    m["inputsFormat"] = 1.into();
    f.write_manifest(&m);
    assert!(matches!(
        f.collate(),
        Err(Refusal::UnsupportedInputsFormat { found: 1 })
    ));
}

#[test]
fn unknown_manifest_field_is_refused() {
    let f = Fixture::new("unknown-field");
    let mut m = f.manifest();
    m["entries"][0]["extra"] = "x".into();
    f.write_manifest(&m);
    assert!(matches!(f.collate(), Err(Refusal::Parse { .. })));
}

#[test]
fn ill_typed_ir_is_refused() {
    let f = Fixture::new("ill-typed");
    let mut ir = f.ir();
    // r8 = shr64 r6 64: Rust masks a shift by the full width, Lean does not.
    ir["body"][6]["op"]["k"] = 64.into();
    f.write_ir(&ir);
    assert!(matches!(
        f.collate(),
        Err(Refusal::IllTyped {
            error: TypeError::InvalidOp { instr: 6, .. },
            ..
        })
    ));
}

#[test]
fn ir_reading_a_register_of_the_wrong_type_is_refused() {
    let f = Fixture::new("ill-typed-reg");
    let mut ir = f.ir();
    // add32 r9 r10 becomes add32 r9 r8, where r8 is a u64.
    ir["body"][9]["args"][1] = json!({"reg": 8});
    f.write_ir(&ir);
    assert!(matches!(
        f.collate(),
        Err(Refusal::IllTyped {
            error: TypeError::RegType {
                instr: 9,
                reg: 8,
                ..
            },
            ..
        })
    ));
}

#[test]
fn signature_mismatch_is_refused() {
    let f = Fixture::new("signature");
    let mut ir = f.ir();
    ir["body"].as_array_mut().unwrap().push(json!({
        "args": [{"reg": 11}],
        "op": {"kind": "zext", "src": 32, "dst": 64}
    }));
    ir["outputs"] = json!([12]);
    f.write_ir(&ir);
    assert!(matches!(
        f.collate(),
        Err(Refusal::SignatureMismatch { .. })
    ));
}

#[test]
fn missing_manifest_is_refused() {
    let f = Fixture::new("no-manifest");
    fs::remove_file(f.manifest_dir.join("manifest.json")).unwrap();
    assert!(matches!(f.collate(), Err(Refusal::Read { .. })));
}

#[cfg(unix)]
#[test]
fn symlinked_input_is_refused() {
    let f = Fixture::new("symlink");
    std::os::unix::fs::symlink("Cert.lean", f.repo.join("StarkFieldGen/Link.lean")).unwrap();
    assert!(matches!(
        inputs_digest(&f.repo),
        Err(Refusal::SymlinkInput { .. })
    ));
    assert!(matches!(f.collate(), Err(Refusal::SymlinkInput { .. })));
}

#[cfg(unix)]
#[test]
fn symlinked_fixed_input_is_refused() {
    let f = Fixture::new("symlink-fixed");
    fs::rename(f.repo.join("lean-toolchain"), f.repo.join("toolchain")).unwrap();
    std::os::unix::fs::symlink("toolchain", f.repo.join("lean-toolchain")).unwrap();
    assert!(matches!(
        inputs_digest(&f.repo),
        Err(Refusal::SymlinkInput { .. })
    ));
}

#[cfg(unix)]
#[test]
fn symlinked_directory_is_refused() {
    let f = Fixture::new("symlink-dir");
    std::os::unix::fs::symlink("IR", f.repo.join("StarkFieldGen/Linked")).unwrap();
    assert!(matches!(
        inputs_digest(&f.repo),
        Err(Refusal::SymlinkInput { .. })
    ));
}

fn hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// The recipe of `docs/SIMDIR.md`, written out for the fake repository: inputs in bytewise
/// path order (`README.md` is not an input), each record `hex(sha256(content)) path NUL`,
/// then the empty configuration's record.
#[test]
fn inputs_digest_follows_the_recipe() {
    let root = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("recipe");
    if root.exists() {
        fs::remove_dir_all(&root).unwrap();
    }
    write_files(&root, REPO_FILES);
    let content = |path: &str| REPO_FILES.iter().find(|(p, _)| *p == path).unwrap().1;
    let order = [
        "StarkFieldGen.lean",
        "StarkFieldGen/Cert.lean",
        "StarkFieldGen/IR/Syntax.lean",
        "StarkFieldGen/a.lean",
        "lake-manifest.json",
        "lakefile.toml",
        "lean-toolchain",
    ];
    let mut records = Vec::new();
    for path in order {
        records.extend(hex(content(path).as_bytes()).into_bytes());
        records.extend(path.as_bytes());
        records.push(0);
    }
    records.extend(hex(b"").into_bytes());
    records.extend(b"<config>\0");
    assert_eq!(inputs_digest(&root).unwrap(), hex(&records));
}
