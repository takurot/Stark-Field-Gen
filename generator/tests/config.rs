mod common;

use std::fs;
use std::process::Command;

const VALID: &str = r#"
[package]
name = "custom-babybear"
version = "1.2.3-rc.1"
edition = "2021"

[field]
name = "BabyBear"
modulus = "0x78000001"
representation = "montgomery"

[targets]
architectures = ["avx2", "neon", "fallback"]

[integrations]
plonky3_compat = true
serde = true
bytemuck = true
rand = true
generate_benches = true
"#;

#[test]
fn validates_config_before_proving_or_generating() {
    let fixture = common::Fixture::new("field-config");
    let path = fixture.repo.join("field_spec.toml");
    let check = |config: &str| {
        fs::write(&path, config).unwrap();
        Command::new(env!("CARGO_BIN_EXE_stark-field-gen"))
            .arg("validate-config")
            .arg("--config")
            .arg(&path)
            .output()
            .unwrap()
    };
    let result = check(VALID);
    assert!(result.status.success(), "{result:?}");

    let alias = VALID
        .replace("BabyBear", "another-name")
        .replace("0x78000001", "0xffffffff00000001")
        .replace("montgomery", "non_canonical");
    assert!(check(&alias).status.success());

    for (from, to, key) in [
        ("custom-babybear", "bad name", "package.name"),
        ("1.2.3-rc.1", "1.2", "package.version"),
        ("2021", "2050", "package.edition"),
        ("0x78000001", "0x7f000001", "field.name"),
        ("0x78000001", "0x78000000", "field.modulus"),
        ("0x78000001", "0x10000000000000001", "modulus"),
        ("montgomery", "non_canonical", "field.representation"),
        ("serde = true", "serde = false", "integrations.serde"),
        ("neon", "typo", "architectures"),
        ("neon", "avx2", "targets.architectures"),
    ] {
        let result = check(&VALID.replace(from, to));
        assert_eq!(result.status.code(), Some(2), "{result:?}");
        let error = String::from_utf8(result.stderr).unwrap();
        assert!(error.contains(key), "{key}: {error}");
    }

    let custom_prime = VALID
        .replace("BabyBear", "CustomPrime")
        .replace("0x78000001", "0x7e000001");
    assert!(check(&custom_prime).status.success());
    for invalid in ["0x7e000003", "0x40000000", "0x80000001"] {
        assert_eq!(
            check(&custom_prime.replace("0x7e000001", invalid))
                .status
                .code(),
            Some(2)
        );
    }

    let wrong_representation = check(&alias.replace("non_canonical", "montgomery"));
    assert_eq!(wrong_representation.status.code(), Some(2));
    assert!(String::from_utf8(wrong_representation.stderr)
        .unwrap()
        .contains("field.representation"));
}

#[test]
fn configured_generation_requires_verification_or_an_explicit_override() {
    let fixture = common::Fixture::new("configured-generation");
    let config = fixture.repo.join("field_spec.toml");
    let scalar = VALID
        .replace(r#""avx2", "neon", "fallback""#, r#""fallback""#)
        .replace(" = true", " = false");
    fs::write(&config, &scalar).unwrap();
    let out = fixture.repo.join("generated");
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_stark-field-gen"))
            .args(args)
            .env("PATH", "")
            .output()
            .unwrap()
    };
    let config_path = config.to_str().unwrap();
    let out_path = out.to_str().unwrap();
    assert_eq!(
        run(&["verify", "--config", config_path]).status.code(),
        Some(4)
    );

    let args = ["generate", "--config", config_path, "--out", out_path];
    assert_eq!(run(&args).status.code(), Some(4));
    assert!(!out.exists());

    assert_eq!(
        run(&[args.as_slice(), &["--manifest", out_path]].concat())
            .status
            .code(),
        Some(2)
    );
    assert_eq!(
        run(&["generate", "--manifest", out_path, "--out", out_path])
            .status
            .code(),
        Some(2)
    );
    let generated = run(&[args.as_slice(), &["--allow-unverified"]].concat());
    assert!(generated.status.success(), "{generated:?}");

    for path in ["README.md", "src/lib.rs"] {
        assert!(fs::read_to_string(out.join(path))
            .unwrap()
            .lines()
            .next()
            .unwrap()
            .contains("UNVERIFIED"));
    }
    let provenance: serde_json::Value =
        serde_json::from_slice(&fs::read(out.join("PROVENANCE.json")).unwrap()).unwrap();
    assert_eq!(provenance["verification_status"], "unverified");
    assert_eq!(provenance["config"], scalar);
    assert!(provenance["ir_manifest"].is_null());
    assert!(provenance["proofs"].is_null());
    assert!(provenance["lean"].is_null());
    assert!(provenance["files"].get("PROVENANCE.json").is_none());
    assert_eq!(provenance["p3_field_version"], "0.8.0");
    assert_eq!(provenance["rust_version"], "1.99");
    for path in ["Cargo.toml", "Cargo.lock"] {
        let cargo = fs::read_to_string(out.join(path)).unwrap();
        assert!(cargo.contains("name = \"custom-babybear\"\nversion = \"1.2.3-rc.1\""));
    }

    fs::write(&config, scalar.replace("0x78000001", "0x7f000001")).unwrap();
    assert_eq!(
        run(&["verify", "--config", config_path]).status.code(),
        Some(2)
    );
    fs::write(&config, VALID).unwrap();
    assert_eq!(
        run(&["verify", "--config", config_path]).status.code(),
        Some(4)
    );
}
