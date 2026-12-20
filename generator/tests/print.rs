//! Snapshot of the printed crate for the BabyBear `mul` IR, and the CLI's exit codes.
//! Set `SFG_BLESS=1` to rewrite the expected file after a deliberate printer change.

mod common;

use std::fs;
use std::process::Command;

use common::{fixtures, Fixture, REV};
use stark_field_gen::print::{print_crate, print_lib};

#[test]
fn babybear_mul_prints_as_the_snapshot() {
    let collated = Fixture::new("snapshot").collate().unwrap();
    let printed = print_lib(REV, &collated);
    let expected_path = fixtures().join("babybear-mul.lib.rs");
    if std::env::var_os("SFG_BLESS").is_some() {
        fs::write(&expected_path, &printed).unwrap();
    }
    assert_eq!(printed, fs::read_to_string(expected_path).unwrap());
}

#[test]
fn the_crate_is_named_by_its_parameter() {
    let collated = Fixture::new("crate-name").collate().unwrap();
    let files = print_crate("verified-foo", REV, &collated);
    let paths: Vec<&str> = files.iter().map(|(p, _)| *p).collect();
    assert_eq!(
        paths,
        ["Cargo.toml", "Cargo.lock", "src/lib.rs", "src/tests.rs"]
    );
    assert!(files[0].1.contains("name = \"verified-foo\""));
    assert!(files[1].1.contains("name = \"verified-foo\""));
}

#[test]
fn the_generated_crate_pins_plonky3_dependencies() {
    let collated = Fixture::new("pinned-plonky3").collate().unwrap();
    let files = print_crate("custom-babybear", REV, &collated);
    let lock = &files[1].1;
    for name in ["p3-field", "p3-baby-bear", "p3-dft", "p3-field-testing"] {
        assert!(lock.contains(&format!(
            "name = \"{name}\"\nversion = \"0.8.0\"\nsource = "
        )));
    }
    assert!(lock.contains("name = \"custom-babybear\"\nversion = \"0.1.0\""));
    assert!(!lock.contains("sfg-generated-package"));
}

#[test]
fn root_package_name_can_match_a_registry_dependency() {
    let collated = Fixture::new("lockfile-name-collision").collate().unwrap();
    let files = stark_field_gen::print::print_package("p3-field", "0.8.0", "2021", REV, &collated);
    let lock = &files[1].1;
    assert!(lock
        .contains(" \"p3-field 0.8.0 (registry+https://github.com/rust-lang/crates.io-index)\","));
    assert!(!lock.contains(" \"p3-field\","));
}

fn generate(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_stark-field-gen"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn cli_exit_codes() {
    let f = Fixture::new("cli");
    let out = f.manifest_dir.parent().unwrap().join("out");
    let (manifest, repo, out_s) = (
        f.manifest_dir.to_str().unwrap(),
        f.repo.to_str().unwrap(),
        out.to_str().unwrap(),
    );
    let base = [
        "print-poc",
        "--manifest",
        manifest,
        "--repo",
        repo,
        "--out",
        out_s,
    ];

    assert_eq!(
        generate(&["print-poc", "--manifest", manifest])
            .status
            .code(),
        Some(2)
    );
    assert_eq!(generate(&["frobnicate"]).status.code(), Some(2));
    assert_eq!(
        generate(&[&base[..], &["--rev", REV, "--name", "bad name"]].concat())
            .status
            .code(),
        Some(2)
    );

    let refused = generate(&[&base[..], &["--rev", "0000000"]].concat());
    assert_eq!(refused.status.code(), Some(1));
    assert!(!out.exists(), "nothing is written when collation fails");

    let ok = generate(&[&base[..], &["--rev", REV]].concat());
    assert_eq!(
        ok.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    let lib = fs::read_to_string(out.join("src/lib.rs")).unwrap();
    assert_eq!(
        lib,
        fs::read_to_string(fixtures().join("babybear-mul.lib.rs")).unwrap()
    );
    assert!(fs::read_to_string(out.join("Cargo.toml"))
        .unwrap()
        .contains("verified-babybear"));
}

#[test]
fn custom_prime_generation_uses_the_pinned_trait_suite_without_an_upstream_field() {
    use stark_field_gen::print::print_packing;

    let mut operations = Fixture::new("custom-prime-print").collate().unwrap();
    operations[0].required.modulus = 0x7e00_0001;
    let package = print_crate("verified-custom-prime", REV, &operations);
    for (path, text) in package {
        if path == "Cargo.toml" || path == "Cargo.lock" {
            assert!(text.contains("p3-field"));
            assert!(!text.contains("p3-baby-bear"));
            assert!(!text.contains("bincode"));
        }
    }
    let packing = print_packing(&[], &operations);
    let text = |path| {
        packing
            .iter()
            .find(|file| file.0 == path)
            .unwrap()
            .1
            .as_str()
    };
    assert!(text("src/packing.rs").contains("pub struct CustomPrime"));
    assert!(!text("src/packing.rs").contains("plonky3_extension"));
    let suite = text("src/plonky3_tests.rs");
    assert!(suite.contains("p3_field_testing::test_field!"));
    assert!(suite.contains("(num_bigint::BigUint::from(2u32), 25)"));
    assert!(suite.contains("(num_bigint::BigUint::from(3u32), 2)"));
    assert!(suite.contains("(num_bigint::BigUint::from(7u32), 1)"));
    assert!(!suite.contains("Upstream"));
}
