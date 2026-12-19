//! Backend admission and compile-time packing selection.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use serde::Deserialize;

use crate::manifest::hex_digest;

const INVENTORY: &str = include_str!("../../test/conformance/instructions.tsv");
const PACKING: &[u8] = include_bytes!("../templates/babybear/packing.rs");
const HARNESS: &[u8] = include_bytes!("../../test/conformance/interleave.rs");
pub const PACKED_OPS: &str = include_str!("../templates/babybear/packed_ops.rs");
const GOLDILOCKS_PACKED_SQUARE: &str = include_str!("../templates/goldilocks/packed_square.rs");

pub fn goldilocks_packed_ops() -> String {
    PACKED_OPS.replace(
        "#[inline]\npub fn square(a: Packed) -> Packed {\n    mul(a, a)\n}",
        GOLDILOCKS_PACKED_SQUARE.trim_end(),
    )
}

type ModelInputs = (
    &'static str,
    &'static str,
    &'static [u8],
    &'static [u8],
    &'static [u8],
);

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Backend {
    Avx512,
    Avx2,
    Neon,
}

impl Backend {
    fn model_inputs(self) -> ModelInputs {
        match self {
            Self::Avx512 => (
                "avx512",
                "x86_64",
                include_bytes!("../../StarkFieldGen/IR/AVX512.lean"),
                include_bytes!("../../test/conformance/AVX512.lean"),
                include_bytes!("../../test/conformance/avx512.rs"),
            ),
            Self::Avx2 => (
                "avx2",
                "x86_64",
                include_bytes!("../../StarkFieldGen/IR/AVX2.lean"),
                include_bytes!("../../test/conformance/AVX2.lean"),
                include_bytes!("../../test/conformance/avx2.rs"),
            ),
            Self::Neon => (
                "neon",
                "aarch64",
                include_bytes!("../../StarkFieldGen/IR/NEON.lean"),
                include_bytes!("../../test/conformance/NEON.lean"),
                include_bytes!("../../test/conformance/neon.rs"),
            ),
        }
    }

    pub fn name(self) -> &'static str {
        self.model_inputs().0
    }

    pub fn template(self) -> &'static str {
        match self {
            Self::Avx512 => include_str!("../templates/babybear/avx512.rs"),
            Self::Avx2 => include_str!("../templates/babybear/avx2.rs"),
            Self::Neon => include_str!("../templates/babybear/neon.rs"),
        }
    }

    pub fn mersenne_template(self) -> &'static str {
        match self {
            Self::Avx512 => include_str!("../templates/mersenne31/avx512.rs"),
            Self::Avx2 => include_str!("../templates/mersenne31/avx2.rs"),
            Self::Neon => include_str!("../templates/mersenne31/neon.rs"),
        }
    }

    fn templates_digest(self) -> String {
        let mut records = format!(
            "{}  generator/templates/babybear/{}.rs\n{}  generator/templates/babybear/packed_ops.rs\n{}  generator/templates/mersenne31/{}.rs\n{}  generator/templates/mersenne31/packing.rs\n",
            hex_digest(self.template().as_bytes()), self.name(), hex_digest(PACKED_OPS.as_bytes()),
            hex_digest(self.mersenne_template().as_bytes()), self.name(),
            hex_digest(include_bytes!("../templates/mersenne31/packing.rs")),
        );
        if self == Self::Avx512 {
            writeln!(
                records,
                "{}  generator/templates/babybear/avx512_common.rs",
                hex_digest(include_bytes!("../templates/babybear/avx512_common.rs"))
            )
            .unwrap();
        }
        let templates: &[(&str, &str)] = match self {
            Self::Avx512 => &[(
                "avx512.rs",
                include_str!("../templates/goldilocks/avx512.rs"),
            )],
            Self::Avx2 => &[
                ("avx2.rs", include_str!("../templates/goldilocks/avx2.rs")),
                (
                    "avx2_intrinsics.rs",
                    include_str!("../templates/goldilocks/avx2_intrinsics.rs"),
                ),
            ],
            Self::Neon => &[("neon.rs", include_str!("../templates/goldilocks/neon.rs"))],
        };
        for (path, source) in templates.iter().copied().chain([
            ("packed_square.rs", GOLDILOCKS_PACKED_SQUARE),
            (
                "packing.rs",
                include_str!("../templates/goldilocks/packing.rs"),
            ),
        ]) {
            writeln!(
                records,
                "{}  generator/templates/goldilocks/{path}",
                hex_digest(source.as_bytes())
            )
            .unwrap();
        }
        hex_digest(records.as_bytes())
    }

    fn packing(self) -> (&'static str, usize) {
        match self {
            Self::Avx512 => ("PackedAvx512", 16),
            Self::Avx2 => ("PackedAvx2", 8),
            Self::Neon => ("PackedNeon", 4),
        }
    }

    fn instructions(self) -> BTreeMap<&'static str, &'static str> {
        let (backend, ..) = self.model_inputs();
        INVENTORY
            .lines()
            .map(|row| {
                let mut fields = row.split('\t');
                (
                    fields.next().expect("instruction backend"),
                    fields.next().expect("instruction name"),
                    fields.next().expect("instruction CPU feature"),
                )
            })
            .filter_map(|(candidate, op, feature)| (candidate == backend).then_some((op, feature)))
            .collect()
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    schema_version: u32,
    backend: String,
    target: String,
    model_sha256: String,
    intrinsics_sha256: String,
    packing_sha256: String,
    templates_sha256: String,
    inventory_sha256: String,
    fixture_sha256: String,
    fixture_source_sha256: String,
    instructions: Vec<String>,
    cases: u64,
    cpu_features: Vec<String>,
    rustc: String,
    rustc_flags: Vec<String>,
    revision: String,
    execution: Option<Execution>,
}

#[derive(Debug, Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
struct Execution {
    mode: String,
    cpu: String,
    sde_version: String,
}

/// A backend whose required operations were exercised on the target by the CI conformance harness.
#[derive(Debug)]
pub struct ApprovedBackend {
    backend: Backend,
    target: String,
    features: BTreeSet<&'static str>,
    record_sha256: String,
    execution: Option<Execution>,
}

impl ApprovedBackend {
    pub fn backend(&self) -> Backend {
        self.backend
    }

    pub fn provenance(&self) -> serde_json::Value {
        let (name, ..) = self.backend.model_inputs();
        let mut record = serde_json::json!({
            "backend": name,
            "target": self.target,
            "cpu_features": self.features,
            "record_sha256": self.record_sha256,
        });
        if let Some(execution) = &self.execution {
            record["execution"] = serde_json::json!(execution);
        }
        record
    }
}

impl Backend {
    pub fn record_name(self) -> String {
        format!("{}.json", self.model_inputs().0)
    }
}

/// Admit the generated packing type using its certified instructions and native conformance.
pub fn approve_packing(
    backend: Backend,
    revision: &str,
    instructions: &[&str],
    evidence: &[u8],
) -> Result<ApprovedBackend, &'static str> {
    let r: Record = serde_json::from_slice(evidence).map_err(|_| "invalid conformance record")?;
    approve(backend, revision, &r.target, instructions, evidence)
}

/// Check that a record from the CI conformance harness applies to this generator, revision and
/// target. The caller supplies the instruction names from the backend program it intends to print.
pub fn approve(
    backend: Backend,
    revision: &str,
    target: &str,
    operations: &[&str],
    evidence: &[u8],
) -> Result<ApprovedBackend, &'static str> {
    if evidence
        .iter()
        .copied()
        .find(|byte| !byte.is_ascii_whitespace())
        != Some(b'{')
    {
        return Err("invalid conformance record");
    }
    let r: Record = serde_json::from_slice(evidence).map_err(|_| "invalid conformance record")?;
    let (name, arch, model, fixtures, runner) = backend.model_inputs();
    if r.schema_version != 3 || r.backend != name || r.revision != revision {
        return Err("conformance record is for a different backend, schema or revision");
    }
    let rustc_target = r.rustc.lines().find_map(|line| line.strip_prefix("host: "));
    if r.target != target
        || rustc_target != Some(target)
        || target.split('-').next() != Some(arch)
        || !r
            .rustc_flags
            .windows(2)
            .any(|pair| pair[0] == "--target" && pair[1] == target)
    {
        return Err("conformance target does not match the generation target");
    }
    let runner_hash = hex_digest(
        format!(
            "{}  test/conformance/{name}.rs\n{}  test/conformance/interleave.rs\n",
            hex_digest(runner),
            hex_digest(HARNESS)
        )
        .as_bytes(),
    );
    if r.model_sha256 != hex_digest(model)
        || r.intrinsics_sha256 != runner_hash
        || r.packing_sha256 != hex_digest(PACKING)
        || r.templates_sha256 != backend.templates_digest()
        || r.inventory_sha256 != hex_digest(INVENTORY.as_bytes())
        || r.fixture_source_sha256 != hex_digest(fixtures)
    {
        return Err("conformance source hash mismatch");
    }
    match (&r.execution, backend) {
        (Some(execution), Backend::Avx512)
            if !execution.cpu.trim().is_empty()
                && ((execution.mode == "native" && execution.sde_version.is_empty())
                    || (execution.mode == "intel-sde-skx"
                        && !execution.sde_version.trim().is_empty())) => {}
        (None, Backend::Avx2 | Backend::Neon) => {}
        _ => return Err("conformance execution mode is missing or invalid"),
    }
    let instructions = backend.instructions();
    let measured: BTreeSet<_> = instructions.values().copied().collect();
    if !r
        .instructions
        .iter()
        .map(String::as_str)
        .eq(instructions.keys().copied())
        || !r.cpu_features.iter().map(String::as_str).eq(measured)
        || r.cases < instructions.len() as u64
        || r.fixture_sha256.len() != 64
        || !r.fixture_sha256.bytes().all(|b| b.is_ascii_hexdigit())
    {
        return Err("conformance instruction coverage or CPU features do not match");
    }
    let features = operations
        .iter()
        .map(|op| {
            instructions
                .get(op)
                .copied()
                .ok_or("program uses an instruction absent from conformance")
        })
        .collect::<Result<BTreeSet<_>, _>>()?;
    if features.is_empty() {
        return Err("backend program has no conformance instructions");
    }
    Ok(ApprovedBackend {
        backend,
        target: target.into(),
        features,
        record_sha256: hex_digest(evidence),
        execution: r.execution,
    })
}

/// Print the compile-time Packing alias and optional target-matching build script.
///
/// Architecture and CPU features stay in Rust cfg predicates. The build script adds the
/// exact conformance target, including vendor, operating system, and ABI.
pub fn print_selection(
    backends: &[ApprovedBackend],
    scalar: &str,
    word_bits: usize,
) -> (String, Option<String>) {
    let mut packing = String::new();
    let mut build = String::from(
        "fn main() {\n    let target = std::env::var(\"TARGET\").expect(\"Cargo TARGET\");\n",
    );
    let mut earlier = Vec::new();

    // The supported backends are considered in selection order.
    for backend in [Backend::Avx512, Backend::Avx2, Backend::Neon] {
        let candidates: Vec<_> = backends.iter().filter(|b| b.backend == backend).collect();
        if candidates.is_empty() {
            continue;
        }
        let (name, arch, ..) = backend.model_inputs();
        let (packed, words32) = backend.packing();
        let width = words32 * 32 / word_bits;
        let conditions = candidates
            .iter()
            .enumerate()
            .map(|(i, candidate)| {
                let cfg = format!("sfg_{name}_{i}");
                writeln!(
                    build,
                    "    println!(\"cargo::rustc-check-cfg=cfg({cfg})\");"
                )
                .unwrap();
                writeln!(
                    build,
                    "    if target == {:?} {{ println!(\"cargo::rustc-cfg={cfg}\"); }}",
                    candidate.target
                )
                .unwrap();
                let features = candidate
                    .features
                    .iter()
                    .map(|f| format!("target_feature = {f:?}"));
                format!(
                    "all({})",
                    std::iter::once(cfg)
                        .chain(features)
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            })
            .collect::<Vec<_>>();
        let selected = format!(
            "all(target_arch = {arch:?}, any({}))",
            conditions.join(", ")
        );
        let cfg = priority_cfg(&selected, &earlier);
        writeln!(packing, "#[cfg({cfg})]\npub type Packing = {packed};").unwrap();
        writeln!(
            packing,
            "#[cfg({cfg})]\npub const PACKING_WIDTH: usize = {width};"
        )
        .unwrap();
        writeln!(
            packing,
            "#[cfg({cfg})]\npub mod {name} {{ include!(\"packing_{name}.rs\"); }}"
        )
        .unwrap();
        writeln!(
            packing,
            "#[cfg({cfg})]\npub const BACKEND_ID: &str = {name:?};"
        )
        .unwrap();
        earlier.push(selected);
    }

    let fallback = if earlier.is_empty() {
        String::new()
    } else {
        format!("#[cfg(not(any({})))]\n", earlier.join(", "))
    };
    writeln!(packing, "{fallback}pub type Packing = {scalar};").unwrap();
    writeln!(packing, "{fallback}pub const PACKING_WIDTH: usize = 1;").unwrap();
    writeln!(
        packing,
        "{fallback}pub const BACKEND_ID: &str = \"fallback\";"
    )
    .unwrap();
    build.push_str("}\n");
    (packing, (!earlier.is_empty()).then_some(build))
}

fn priority_cfg(selected: &str, earlier: &[String]) -> String {
    if earlier.is_empty() {
        selected.into()
    } else {
        format!("all({selected}, not(any({})))", earlier.join(", "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{json, Value};

    const TARGET: &str = "x86_64-unknown-linux-gnu";
    const REVISION: &str = "0123456789abcdef0123456789abcdef01234567";

    fn fixture(backend: Backend) -> Value {
        let (name, _, model, fixtures, runner) = backend.model_inputs();
        let instructions = backend.instructions();
        let features: BTreeSet<_> = instructions.values().copied().collect();
        json!({
            "schema_version": 3,
            "backend": name,
            "target": TARGET,
            "revision": REVISION,
            "model_sha256": hex_digest(model),
            "fixture_source_sha256": hex_digest(fixtures),
            "fixture_sha256": "a".repeat(64),
            "intrinsics_sha256": hex_digest(format!(
                "{}  test/conformance/{name}.rs\n{}  test/conformance/interleave.rs\n",
                hex_digest(runner),
                hex_digest(HARNESS)
            ).as_bytes()),
            "packing_sha256": hex_digest(PACKING),
            "templates_sha256": backend.templates_digest(),
            "inventory_sha256": hex_digest(INVENTORY.as_bytes()),
            "rustc": format!("rustc 1.99.0\nhost: {TARGET}"),
            "rustc_flags": ["--target", TARGET],
            "instructions": instructions.keys().collect::<Vec<_>>(),
            "cpu_features": features,
            "cases": 4777,
        })
    }

    fn check(record: &Value) -> Result<ApprovedBackend, &'static str> {
        approve(
            Backend::Avx2,
            REVISION,
            TARGET,
            &["movehdup_ps", "add_epi32"],
            &serde_json::to_vec(record).unwrap(),
        )
    }

    #[test]
    fn each_changed_key_refuses_backend() {
        let record = fixture(Backend::Avx2);
        assert!(check(&record).is_ok());
        for (key, change) in [
            ("schema_version", json!(1)),
            ("backend", json!("neon")),
            ("target", json!("x86_64-apple-darwin")),
            ("revision", json!("different")),
            ("model_sha256", json!("different")),
            ("intrinsics_sha256", json!("different")),
            ("packing_sha256", json!("different")),
            ("templates_sha256", json!("different")),
            ("inventory_sha256", json!("different")),
            ("fixture_source_sha256", json!("different")),
            ("fixture_sha256", json!("")),
            ("instructions", json!(["add_epi32"])),
            ("cpu_features", json!(["avx2"])),
            ("cases", json!(0)),
        ] {
            let mut altered = record.clone();
            altered[key] = change;
            assert!(check(&altered).is_err(), "accepted a changed {key}");
        }
        assert!(approve(
            Backend::Avx2,
            REVISION,
            TARGET,
            &["unknown"],
            &serde_json::to_vec(&record).unwrap()
        )
        .is_err());
    }

    #[test]
    fn avx512_uses_certified_features_and_records_emulation() {
        let mut record = fixture(Backend::Avx512);
        let approve_avx512 = |record: &Value| {
            approve(
                Backend::Avx512,
                REVISION,
                TARGET,
                &["min_epu32", "permutex2var_epi32"],
                &serde_json::to_vec(record).unwrap(),
            )
        };
        assert!(approve_avx512(&record).is_err());
        record["execution"] = json!({
            "mode": "intel-sde-skx",
            "cpu": "CI CPU",
            "sde_version": "Intel SDE test version",
        });
        let approved = approve_avx512(&record).unwrap();
        assert_eq!(approved.provenance()["execution"], record["execution"]);
        assert_eq!(approved.provenance()["cpu_features"], json!(["avx512f"]));
        let avx2 = check(&fixture(Backend::Avx2)).unwrap();
        let (cfg, _) = print_selection(&[avx2, approved], "BabyBear", 32);
        assert!(cfg.contains("pub const PACKING_WIDTH: usize = 16;"));
        assert!(cfg.contains("target_feature = \"avx512f\""));
        assert!(!cfg.contains("target_feature = \"avx512dq\""));
        let avx2_cfg = cfg
            .lines()
            .take_while(|line| !line.contains("Packing = PackedAvx2"));
        assert!(avx2_cfg.last().unwrap().contains("not(any("));
    }

    #[test]
    fn every_required_feature_is_guarded_by_the_selector() {
        let approved = check(&fixture(Backend::Avx2)).unwrap();
        let (cfg, script) = print_selection(&[approved], "BabyBear", 32);
        assert!(
            cfg.contains("all(sfg_avx2_0, target_feature = \"avx\", target_feature = \"avx2\")")
        );
        assert!(cfg.contains("pub type Packing = PackedAvx2;"));
        assert!(cfg.contains("pub type Packing = BabyBear;"));
        assert!(script
            .unwrap()
            .contains(&format!("if target == {TARGET:?}")));
        let (fallback, script) = print_selection(&[], "BabyBear", 32);
        assert!(script.is_none());
        assert!(!fallback.contains("PackedAvx2"));
    }
}
