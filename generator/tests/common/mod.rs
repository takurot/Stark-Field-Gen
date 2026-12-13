#![allow(dead_code)]

use std::fs;
use std::path::{Path, PathBuf};

use serde_json::Value;
use stark_field_gen::manifest::{
    collate, hex_digest, inputs_digest, Collated, Refusal, P0_REQUIRED,
};

pub const REV: &str = "f80c12a8091886d641e219646532c508aeb5888e";
pub const IR: &str = "ir/StarkFieldGen.BabyBear.mulCert.json";

pub fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures")
}

/// Files of a small fake repository, enough to exercise the `inputsDigest` recipe.
pub const REPO_FILES: &[(&str, &str)] = &[
    ("lean-toolchain", "leanprover/lean4:v4.34.1\n"),
    ("lake-manifest.json", "{}\n"),
    ("lakefile.toml", "name = \"StarkFieldGen\"\n"),
    ("StarkFieldGen.lean", "import StarkFieldGen.Cert\n"),
    ("StarkFieldGen/Cert.lean", "def cert := 1\n"),
    ("StarkFieldGen/IR/Syntax.lean", "inductive Ty\n"),
    (
        "StarkFieldGen/a.lean",
        "-- lowercase sorts after uppercase\n",
    ),
    ("StarkFieldGen/README.md", "not an input\n"),
];

pub fn write_files(root: &Path, files: &[(&str, &str)]) {
    for (rel, contents) in files {
        let path = root.join(rel);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }
}

/// A fake repository and a copy of the BabyBear manifest whose key matches it, in a fresh
/// directory per test.
pub struct Fixture {
    pub repo: PathBuf,
    pub manifest_dir: PathBuf,
}

impl Fixture {
    pub fn new(name: &str) -> Fixture {
        let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
        if root.exists() {
            fs::remove_dir_all(&root).unwrap();
        }
        let fixture = Fixture {
            repo: root.join("repo"),
            manifest_dir: root.join("manifest"),
        };
        write_files(&fixture.repo, REPO_FILES);
        fs::create_dir_all(fixture.manifest_dir.join("ir")).unwrap();
        fs::copy(
            fixtures().join("babybear-mul").join(IR),
            fixture.manifest_dir.join(IR),
        )
        .unwrap();
        let mut manifest = fixture.read_json(&fixtures().join("babybear-mul/manifest.json"));
        manifest["generatorRev"] = REV.into();
        manifest["inputsDigest"] = inputs_digest(&fixture.repo).unwrap().into();
        fixture.write_manifest(&manifest);
        fixture
    }

    fn read_json(&self, path: &Path) -> Value {
        serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
    }

    pub fn manifest(&self) -> Value {
        self.read_json(&self.manifest_dir.join("manifest.json"))
    }

    pub fn write_manifest(&self, manifest: &Value) {
        fs::write(
            self.manifest_dir.join("manifest.json"),
            manifest.to_string(),
        )
        .unwrap();
    }

    pub fn ir(&self) -> Value {
        self.read_json(&self.manifest_dir.join(IR))
    }

    /// Replaces the IR file and records its new digest, so only the content changes.
    pub fn write_ir(&self, ir: &Value) {
        let bytes = ir.to_string();
        fs::write(self.manifest_dir.join(IR), &bytes).unwrap();
        let mut manifest = self.manifest();
        manifest["entries"][0]["irDigest"] = hex_digest(bytes.as_bytes()).into();
        self.write_manifest(&manifest);
    }

    pub fn collate(&self) -> Result<Vec<Collated>, Refusal> {
        collate(&self.manifest_dir, &self.repo, REV, P0_REQUIRED)
    }
}
