//! The printer refuses to print unless the manifest passes collation (SPEC §4.3), and each
//! reason is reported as its own `Refusal`.

mod common;

use std::fs;

use common::{write_files, Fixture, REPO_FILES, REV};
use serde_json::json;
use sha2::{Digest, Sha256};
use stark_field_gen::ir::TypeError;
use stark_field_gen::manifest::{
    collate, collate_configured, configured_inputs_digest, inputs_digest, Refusal, BABYBEAR_PACKED,
    BABYBEAR_SCALAR, P0_REQUIRED,
};

#[test]
fn a_matching_manifest_is_collated() {
    let collated = Fixture::new("ok").collate().unwrap();
    assert_eq!(collated.len(), 1);
    assert_eq!(collated[0].entry.cert, "StarkFieldGen.BabyBear.mulCert");
    let stark_field_gen::manifest::CollatedCode::StraightLine { program, .. } = &collated[0].code
    else {
        panic!("phase zero multiplication must be straight-line IR");
    };
    assert_eq!(program.body.len(), 10);
}

#[test]
fn configured_manifest_binds_exact_config_bytes() {
    let f = Fixture::new("configured-inputs");
    let config = b"[field]\nname = \"BabyBear\"\n";
    let mut manifest = f.manifest();
    manifest["version"] = 2.into();
    manifest["inputsDigest"] = configured_inputs_digest(&f.repo, config).unwrap().into();
    f.write_manifest(&manifest);
    let check =
        |config: &[u8]| collate_configured(&f.manifest_dir, &f.repo, REV, P0_REQUIRED, config);

    let collated = check(config).unwrap();
    assert_eq!(collated.ops.len(), 1);
    assert_eq!(
        collated.bytes,
        fs::read(f.manifest_dir.join("manifest.json")).unwrap()
    );
    assert!(matches!(
        check(b"[field]\nname = \"BabyBear\"\n\n"),
        Err(Refusal::InputsDigestMismatch { .. })
    ));
    assert!(matches!(
        f.collate(),
        Err(Refusal::UnsupportedManifest { version: 2, .. })
    ));
}

#[test]
fn configured_babybear_requires_all_operation_entries() {
    let f = Fixture::new("configured-scalar");
    let config = b"[field]\nname = \"BabyBear\"\n";
    let mut manifest = f.manifest();
    manifest["version"] = 2.into();
    manifest["inputsDigest"] = configured_inputs_digest(&f.repo, config).unwrap().into();
    f.write_manifest(&manifest);

    for required in BABYBEAR_SCALAR
        .iter()
        .chain(BABYBEAR_PACKED)
        .filter(|op| op.op != "mul" || op.backend != "scalar")
    {
        let result = collate_configured(&f.manifest_dir, &f.repo, REV, &[*required], config);
        assert!(
            matches!(result, Err(Refusal::MissingEntry { .. })),
            "{}",
            required.op
        );
    }
    assert!(matches!(
        collate_configured(&f.manifest_dir, &f.repo, REV, BABYBEAR_SCALAR, config),
        Err(Refusal::MissingEntry { .. })
    ));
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

#[test]
fn ir_path_other_than_ir_cert_json_is_refused() {
    let cases = [
        (
            "StarkFieldGen.BabyBear.mulCert",
            "../manifest/ir/StarkFieldGen.BabyBear.mulCert.json",
        ),
        ("StarkFieldGen.BabyBear.mulCert", "/etc/passwd"),
        ("StarkFieldGen.BabyBear.mulCert", "ir/other.json"),
        (
            "../StarkFieldGen.BabyBear.mulCert",
            "ir/../StarkFieldGen.BabyBear.mulCert.json",
        ),
        ("", "ir/.json"),
    ];
    for (i, (cert, ir)) in cases.into_iter().enumerate() {
        let f = Fixture::new(&format!("ir-path-{i}"));
        let mut m = f.manifest();
        m["entries"][0]["cert"] = cert.into();
        m["entries"][0]["ir"] = ir.into();
        f.write_manifest(&m);
        assert!(
            matches!(f.collate(), Err(Refusal::IrPath { .. })),
            "cert {cert:?}, ir {ir:?}"
        );
    }
}

#[cfg(unix)]
#[test]
fn symlinked_ir_directory_is_refused() {
    let f = Fixture::new("symlink-ir-dir");
    fs::rename(f.manifest_dir.join("ir"), f.manifest_dir.join("ir-real")).unwrap();
    std::os::unix::fs::symlink("ir-real", f.manifest_dir.join("ir")).unwrap();
    assert!(matches!(f.collate(), Err(Refusal::Symlink { .. })));
}

#[cfg(unix)]
#[test]
fn symlinked_ir_file_is_refused() {
    let f = Fixture::new("symlink-ir-file");
    let path = f.manifest_dir.join(common::IR);
    fs::rename(&path, f.manifest_dir.join("ir/real.json")).unwrap();
    std::os::unix::fs::symlink("real.json", &path).unwrap();
    assert!(matches!(f.collate(), Err(Refusal::Symlink { .. })));
}

#[test]
fn ir_path_that_is_not_a_regular_file_is_refused() {
    let f = Fixture::new("ir-not-file");
    let path = f.manifest_dir.join(common::IR);
    fs::remove_file(&path).unwrap();
    fs::create_dir(&path).unwrap();
    assert!(matches!(f.collate(), Err(Refusal::NotRegularFile { .. })));
}

#[cfg(unix)]
#[test]
fn symlinked_manifest_is_refused() {
    let f = Fixture::new("symlink-manifest");
    let path = f.manifest_dir.join("manifest.json");
    fs::rename(&path, f.manifest_dir.join("real.json")).unwrap();
    std::os::unix::fs::symlink("real.json", &path).unwrap();
    assert!(matches!(f.collate(), Err(Refusal::Symlink { .. })));
}

#[test]
fn manifest_that_is_not_a_regular_file_is_refused() {
    let f = Fixture::new("manifest-not-file");
    let path = f.manifest_dir.join("manifest.json");
    fs::remove_file(&path).unwrap();
    fs::create_dir(&path).unwrap();
    assert!(matches!(f.collate(), Err(Refusal::NotRegularFile { .. })));
}

#[cfg(unix)]
#[test]
fn symlinked_source_root_is_refused() {
    let f = Fixture::new("symlink-root");
    fs::rename(f.repo.join("StarkFieldGen"), f.repo.join("Real")).unwrap();
    std::os::unix::fs::symlink("Real", f.repo.join("StarkFieldGen")).unwrap();
    assert!(matches!(
        inputs_digest(&f.repo),
        Err(Refusal::SymlinkInput { .. })
    ));
}

/// A copy of the BabyBear entry for another modulus, so the required entry is still unique
/// and well formed.
fn other_entry(m: &serde_json::Value) -> serde_json::Value {
    let mut entry = m["entries"][0].clone();
    entry["modulus"] = "0x7f000001".into();
    entry
}

#[test]
fn unknown_value_in_any_entry_is_refused() {
    for (field, value) in [("op", "add"), ("rep", "barrett"), ("backend", "neon")] {
        let f = Fixture::new(&format!("unknown-{field}"));
        let mut m = f.manifest();
        let mut entry = other_entry(&m);
        entry[field] = value.into();
        m["entries"].as_array_mut().unwrap().push(entry);
        f.write_manifest(&m);
        assert!(
            matches!(&f.collate(), Err(Refusal::UnknownValue { field: found, .. }) if *found == field),
            "{field} = {value:?}"
        );
    }
}

#[test]
fn consts_of_the_wrong_shape_are_refused() {
    let cases = [
        json!([]),
        json!([{"name": "nu", "value": "0x88000001"}]),
        json!([{"name": "mu", "value": "0x88000001"}, {"name": "mu", "value": "0x1"}]),
    ];
    for (i, consts) in cases.into_iter().enumerate() {
        let f = Fixture::new(&format!("consts-{i}"));
        let mut m = f.manifest();
        let mut entry = other_entry(&m);
        entry["consts"] = consts.clone();
        m["entries"].as_array_mut().unwrap().push(entry);
        f.write_manifest(&m);
        assert!(
            matches!(f.collate(), Err(Refusal::ConstsMismatch { .. })),
            "consts {consts}"
        );
    }
}

#[test]
fn duplicate_among_unrequested_entries_is_refused() {
    let f = Fixture::new("duplicate-unrequested");
    let mut m = f.manifest();
    let entry = other_entry(&m);
    let entries = m["entries"].as_array_mut().unwrap();
    entries.push(entry.clone());
    entries.push(entry);
    f.write_manifest(&m);
    assert!(matches!(f.collate(), Err(Refusal::DuplicateEntry { .. })));
}

/// Serde's derived `Deserialize` reads a JSON array as a struct, field by field. Each array
/// here holds the object's values in field order, so only the shape is wrong.
#[test]
fn arrays_in_place_of_objects_are_refused() {
    let f = Fixture::new("array-manifest-root");
    let m = f.manifest();
    let root: Vec<_> = m.as_object().unwrap().values().cloned().collect();
    f.write_manifest(&json!(root));
    assert!(matches!(f.collate(), Err(Refusal::Parse { .. })), "root");

    let f = Fixture::new("array-entry");
    let mut m = f.manifest();
    let e = m["entries"][0].clone();
    let fields = [
        "op", "rep", "backend", "modulus", "consts", "cert", "ir", "irDigest",
    ];
    m["entries"][0] = fields.iter().map(|k| e[k].clone()).collect();
    f.write_manifest(&m);
    assert!(matches!(f.collate(), Err(Refusal::Parse { .. })), "entry");

    let f = Fixture::new("array-const");
    let mut m = f.manifest();
    m["entries"][0]["consts"][0] = json!(["mu", "0x88000001"]);
    f.write_manifest(&m);
    assert!(matches!(f.collate(), Err(Refusal::Parse { .. })), "const");

    let f = Fixture::new("array-instruction");
    let mut ir = f.ir();
    let ins = ir["body"][0].clone();
    ir["body"][0] = json!([ins["op"], ins["args"]]);
    f.write_ir(&ir);
    assert!(
        matches!(f.collate(), Err(Refusal::Parse { .. })),
        "instruction"
    );

    let f = Fixture::new("array-ir-root");
    let ir = f.ir();
    f.write_ir(&json!([
        ir["format"],
        ir["version"],
        ir["inputs"],
        ir["body"],
        ir["outputs"]
    ]));
    assert!(matches!(f.collate(), Err(Refusal::Parse { .. })), "ir root");
}
