//! Reading the IR manifest and collating it against the current inputs (SPEC §4.3).
//!
//! The schema and the `inputsDigest` recipe are in `docs/SIMDIR.md` ("JSON format"). The
//! Lean writer is `StarkFieldGen/Cert/Manifest.lean`.

use std::fmt;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use serde::Deserialize;
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::ir::{self, Hex, Program, Ty, TypeError};

pub const FORMAT: &str = "sfg-manifest";
pub const VERSION: u32 = 1;
const CONFIGURED_VERSION: u32 = 2;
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
    pub custom_constants: Option<TwoAdicConstants>,
    pub baby_bear_constants: Option<TwoAdicConstants>,
    pub baby_bear_extensions: Option<Vec<BinomialExtension>>,
    pub koala_bear_constants: Option<TwoAdicConstants>,
    pub koala_bear_extensions: Option<Vec<BinomialExtension>>,
    pub mersenne31_constants: Option<Mersenne31Constants>,
    pub mersenne31_extensions: Option<Vec<BinomialExtension>>,
    pub goldilocks_constants: Option<TwoAdicConstants>,
    pub goldilocks_extensions: Option<Vec<BinomialExtension>>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Mersenne31Constants {
    pub zero: Hex,
    pub one: Hex,
    pub two: Hex,
    pub neg_one: Hex,
    pub generator: Hex,
}

impl Mersenne31Constants {
    pub fn check(&self) -> Result<(), &'static str> {
        if [
            self.zero.0,
            self.one.0,
            self.two.0,
            self.neg_one.0,
            self.generator.0,
        ] != [0, 1, 2, MERSENNE31_MODULUS - 1, 7]
        {
            return Err("invalid Mersenne31 constants");
        }
        Ok(())
    }
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TwoAdicConstants {
    pub zero: Hex,
    pub one: Hex,
    pub two: Hex,
    pub neg_one: Hex,
    pub generator: Hex,
    pub two_adicity: usize,
    pub two_adic_generators: Vec<Hex>,
}

impl TwoAdicConstants {
    pub fn check(&self, modulus: u64) -> Result<(), &'static str> {
        if self.two_adicity != (modulus - 1).trailing_zeros() as usize
            || self.two_adic_generators.len() != self.two_adicity + 1
        {
            return Err("invalid field two-adic generator table length");
        }
        if [self.zero, self.one, self.two, self.neg_one, self.generator]
            .iter()
            .chain(&self.two_adic_generators)
            .any(|value| value.0 >= modulus)
        {
            return Err("field constant is not a canonical word");
        }
        Ok(())
    }
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct BinomialExtension {
    pub degree: usize,
    pub w: Hex,
    pub dth_root: Hex,
    pub generator: Vec<Hex>,
    pub two_adicity: usize,
    pub high_two_adic: Vec<Vec<Hex>>,
    pub algebra_id: String,
}

impl BinomialExtension {
    pub fn check_all(extensions: &[Self], modulus: u64) -> Result<(), &'static str> {
        let expected: &[(usize, u64, usize)] = match modulus {
            KOALABEAR_MODULUS => &[(4, 3, 26), (8, 3, 27)],
            MERSENNE31_MODULUS => &[(3, 5, 1)],
            GOLDILOCKS_MODULUS => &[(2, 7, 33), (5, 3, 32)],
            _ => &[(4, 11, 29), (5, 2, 27), (8, 11, 30)],
        };
        let base_adicity = (modulus - 1).trailing_zeros() as usize;
        if extensions.len() != expected.len() {
            return Err("verified manifest must contain all requested extensions");
        }
        for (extension, &(degree, w, adicity)) in extensions.iter().zip(expected) {
            let encoded_w = if matches!(modulus, MERSENNE31_MODULUS | GOLDILOCKS_MODULUS) {
                w
            } else {
                (w << 32) % modulus
            };
            if extension.degree != degree
                || extension.w.0 != encoded_w
                || extension.two_adicity != adicity
                || extension.generator.len() != degree
                || extension.high_two_adic.len() != adicity - base_adicity
                || extension
                    .high_two_adic
                    .iter()
                    .any(|row| row.len() != degree)
                || extension.algebra_id != format!("p3-power-basis-v1:X^{degree}-{w}")
            {
                return Err("invalid field extension shape or basis identifier");
            }
            if std::iter::once(&extension.dth_root)
                .chain(&extension.generator)
                .chain(extension.high_two_adic.iter().flatten())
                .any(|word| word.0 >= modulus)
            {
                return Err("extension coefficient is outside the canonical storage range");
            }
        }
        Ok(())
    }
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

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum ScalarRecipeKind {
    ExpU64,
    TryInverse,
    FromInt,
    FromChecked,
    FromUnchecked,
    AsCanonicalU64,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd)]
#[serde(rename_all = "snake_case")]
pub enum PackedRecipeKind {
    Add,
    Sub,
    Neg,
    Mul,
    Square,
    Halve,
    Interleave,
}

impl PackedRecipeKind {
    fn name(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Neg => "neg",
            Self::Mul => "mul",
            Self::Square => "square",
            Self::Halve => "halve",
            Self::Interleave => "interleave",
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum RecipeKind {
    MersenneScalar,
    GoldilocksScalar,
    Scalar(ScalarRecipeKind),
    Packed(PackedRecipeKind),
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PackedRecipe {
    format: String,
    version: u32,
    backend: String,
    pub kind: PackedRecipeKind,
    modulus: Hex,
    mu: Option<Hex>,
    pub instructions: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct NonCanonicalScalarRecipe {
    format: String,
    version: u32,
    kind: String,
    modulus: Hex,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ScalarRecipe {
    format: String,
    version: u32,
    kind: ScalarRecipeKind,
    modulus: Hex,
    mu: Hex,
}

/// The values an entry's `op` and `backend` may take in this schema version.
const OPS: &[&str] = &[
    "add",
    "sub",
    "neg",
    "double",
    "mul",
    "square",
    "halve",
    "as_canonical_u32",
    "as_canonical_u64",
    "exp_u64",
    "try_inverse",
    "from_int",
    "from_checked",
    "from_unchecked",
    "interleave",
];
const BACKENDS: &[&str] = &["scalar", "avx2", "avx512", "neon"];
/// Each representation, with the names of its constants in order.
const REPS: &[(&str, &[&str])] = &[("monty", &["mu"]), ("non_canonical", &[])];

/// Where the schema has an object. `*` stands for every element of an array.
const MANIFEST_OBJECTS: &[&[&str]] = &[
    &[],
    &["entries", "*"],
    &["entries", "*", "consts", "*"],
    &["customConstants"],
    &["babyBearConstants"],
    &["babyBearExtensions", "*"],
    &["koalaBearConstants"],
    &["koalaBearExtensions", "*"],
    &["mersenne31Constants"],
    &["mersenne31Extensions", "*"],
    &["goldilocksConstants"],
    &["goldilocksExtensions", "*"],
];
const IR_OBJECTS: &[&[&str]] = &[
    &[],
    &["body", "*"],
    &["body", "*", "op"],
    &["body", "*", "args", "*"],
];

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
    recipe: Option<RecipeKind>,
}

impl Requirement {
    const fn mersenne_scalar(op: &'static str) -> Self {
        Self {
            op,
            rep: "non_canonical",
            backend: "scalar",
            modulus: MERSENNE31_MODULUS,
            inputs: &[],
            outputs: &[],
            recipe: Some(RecipeKind::MersenneScalar),
        }
    }

    const fn goldilocks_scalar(op: &'static str) -> Self {
        Self {
            modulus: GOLDILOCKS_MODULUS,
            recipe: Some(RecipeKind::GoldilocksScalar),
            ..Self::mersenne_scalar(op)
        }
    }

    pub const fn with_modulus(self, modulus: u64) -> Self {
        Self { modulus, ..self }
    }

    const fn recipe(op: &'static str, recipe: ScalarRecipeKind) -> Self {
        Self {
            op,
            inputs: &[],
            outputs: &[],
            recipe: Some(RecipeKind::Scalar(recipe)),
            ..BABYBEAR_MUL
        }
    }

    const fn packed(backend: &'static str, op: &'static str, recipe: PackedRecipeKind) -> Self {
        Self {
            backend,
            op,
            inputs: &[],
            outputs: &[],
            recipe: Some(RecipeKind::Packed(recipe)),
            ..BABYBEAR_MUL
        }
    }

    const fn non_canonical_packed(
        backend: &'static str,
        op: &'static str,
        recipe: PackedRecipeKind,
    ) -> Self {
        Self {
            backend,
            recipe: Some(RecipeKind::Packed(recipe)),
            ..Self::mersenne_scalar(op)
        }
    }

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

pub const MERSENNE31_MODULUS: u64 = 0x7fff_ffff;

pub const MERSENNE31_SCALAR: &[Requirement] = &[
    Requirement::mersenne_scalar("add"),
    Requirement::mersenne_scalar("sub"),
    Requirement::mersenne_scalar("neg"),
    Requirement::mersenne_scalar("double"),
    Requirement::mersenne_scalar("mul"),
    Requirement::mersenne_scalar("square"),
    Requirement::mersenne_scalar("halve"),
    Requirement::mersenne_scalar("as_canonical_u32"),
    Requirement::mersenne_scalar("as_canonical_u64"),
    Requirement::mersenne_scalar("exp_u64"),
    Requirement::mersenne_scalar("try_inverse"),
    Requirement::mersenne_scalar("from_int"),
    Requirement::mersenne_scalar("from_checked"),
    Requirement::mersenne_scalar("from_unchecked"),
];

pub const GOLDILOCKS_MODULUS: u64 = 0xffff_ffff_0000_0001;

pub const GOLDILOCKS_SCALAR: &[Requirement] = &[
    Requirement::goldilocks_scalar("add"),
    Requirement::goldilocks_scalar("sub"),
    Requirement::goldilocks_scalar("neg"),
    Requirement::goldilocks_scalar("double"),
    Requirement::goldilocks_scalar("mul"),
    Requirement::goldilocks_scalar("square"),
    Requirement::goldilocks_scalar("halve"),
    Requirement::goldilocks_scalar("as_canonical_u64"),
    Requirement::goldilocks_scalar("exp_u64"),
    Requirement::goldilocks_scalar("try_inverse"),
    Requirement::goldilocks_scalar("from_int"),
    Requirement::goldilocks_scalar("from_checked"),
    Requirement::goldilocks_scalar("from_unchecked"),
];

pub const GOLDILOCKS_PACKED: &[Requirement] = &[
    Requirement::non_canonical_packed("avx2", "add", PackedRecipeKind::Add)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("avx2", "sub", PackedRecipeKind::Sub)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("avx2", "neg", PackedRecipeKind::Neg)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("avx2", "mul", PackedRecipeKind::Mul)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("avx2", "square", PackedRecipeKind::Square)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("avx2", "halve", PackedRecipeKind::Halve)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("avx2", "interleave", PackedRecipeKind::Interleave)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("neon", "add", PackedRecipeKind::Add)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("neon", "sub", PackedRecipeKind::Sub)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("neon", "neg", PackedRecipeKind::Neg)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("neon", "mul", PackedRecipeKind::Mul)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("neon", "square", PackedRecipeKind::Square)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("neon", "halve", PackedRecipeKind::Halve)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("neon", "interleave", PackedRecipeKind::Interleave)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("avx512", "add", PackedRecipeKind::Add)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("avx512", "sub", PackedRecipeKind::Sub)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("avx512", "neg", PackedRecipeKind::Neg)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("avx512", "mul", PackedRecipeKind::Mul)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("avx512", "square", PackedRecipeKind::Square)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("avx512", "halve", PackedRecipeKind::Halve)
        .with_modulus(GOLDILOCKS_MODULUS),
    Requirement::non_canonical_packed("avx512", "interleave", PackedRecipeKind::Interleave)
        .with_modulus(GOLDILOCKS_MODULUS),
];

pub const KOALABEAR_MODULUS: u64 = 0x7f00_0001;

pub const MERSENNE31_PACKED: &[Requirement] = &[
    Requirement::non_canonical_packed("avx2", "add", PackedRecipeKind::Add),
    Requirement::non_canonical_packed("avx2", "sub", PackedRecipeKind::Sub),
    Requirement::non_canonical_packed("avx2", "neg", PackedRecipeKind::Neg),
    Requirement::non_canonical_packed("avx2", "mul", PackedRecipeKind::Mul),
    Requirement::non_canonical_packed("avx2", "square", PackedRecipeKind::Square),
    Requirement::non_canonical_packed("avx2", "halve", PackedRecipeKind::Halve),
    Requirement::non_canonical_packed("avx2", "interleave", PackedRecipeKind::Interleave),
    Requirement::non_canonical_packed("neon", "add", PackedRecipeKind::Add),
    Requirement::non_canonical_packed("neon", "sub", PackedRecipeKind::Sub),
    Requirement::non_canonical_packed("neon", "neg", PackedRecipeKind::Neg),
    Requirement::non_canonical_packed("neon", "mul", PackedRecipeKind::Mul),
    Requirement::non_canonical_packed("neon", "square", PackedRecipeKind::Square),
    Requirement::non_canonical_packed("neon", "halve", PackedRecipeKind::Halve),
    Requirement::non_canonical_packed("neon", "interleave", PackedRecipeKind::Interleave),
    Requirement::non_canonical_packed("avx512", "add", PackedRecipeKind::Add),
    Requirement::non_canonical_packed("avx512", "sub", PackedRecipeKind::Sub),
    Requirement::non_canonical_packed("avx512", "neg", PackedRecipeKind::Neg),
    Requirement::non_canonical_packed("avx512", "mul", PackedRecipeKind::Mul),
    Requirement::non_canonical_packed("avx512", "square", PackedRecipeKind::Square),
    Requirement::non_canonical_packed("avx512", "halve", PackedRecipeKind::Halve),
    Requirement::non_canonical_packed("avx512", "interleave", PackedRecipeKind::Interleave),
];

pub const BABYBEAR_MUL: Requirement = Requirement {
    op: "mul",
    rep: "monty",
    backend: "scalar",
    modulus: 0x7800_0001,
    inputs: &[Ty::U32, Ty::U32],
    outputs: &[Ty::U32],
    recipe: None,
};

/// The operations of the Phase 0 crate.
pub const P0_REQUIRED: &[Requirement] = &[BABYBEAR_MUL];

/// Fixed-signature scalar arithmetic required of the configured BabyBear crate.
pub const BABYBEAR_SCALAR: &[Requirement] = &[
    Requirement {
        op: "add",
        ..BABYBEAR_MUL
    },
    Requirement {
        op: "sub",
        ..BABYBEAR_MUL
    },
    Requirement {
        op: "neg",
        inputs: &[Ty::U32],
        ..BABYBEAR_MUL
    },
    Requirement {
        op: "double",
        inputs: &[Ty::U32],
        ..BABYBEAR_MUL
    },
    BABYBEAR_MUL,
    Requirement {
        op: "square",
        inputs: &[Ty::U32],
        ..BABYBEAR_MUL
    },
    Requirement {
        op: "halve",
        inputs: &[Ty::U32],
        ..BABYBEAR_MUL
    },
    Requirement {
        op: "as_canonical_u32",
        inputs: &[Ty::U32],
        ..BABYBEAR_MUL
    },
    Requirement::recipe("as_canonical_u64", ScalarRecipeKind::AsCanonicalU64),
    Requirement::recipe("exp_u64", ScalarRecipeKind::ExpU64),
    Requirement::recipe("try_inverse", ScalarRecipeKind::TryInverse),
    Requirement::recipe("from_int", ScalarRecipeKind::FromInt),
    Requirement::recipe("from_checked", ScalarRecipeKind::FromChecked),
    Requirement::recipe("from_unchecked", ScalarRecipeKind::FromUnchecked),
];

/// The packed arithmetic and interleave certificates of configured BabyBear.
pub const BABYBEAR_PACKED: &[Requirement] = &[
    Requirement::packed("avx2", "add", PackedRecipeKind::Add),
    Requirement::packed("avx2", "sub", PackedRecipeKind::Sub),
    Requirement::packed("avx2", "neg", PackedRecipeKind::Neg),
    Requirement::packed("avx2", "mul", PackedRecipeKind::Mul),
    Requirement::packed("avx2", "square", PackedRecipeKind::Square),
    Requirement::packed("avx2", "halve", PackedRecipeKind::Halve),
    Requirement::packed("avx2", "interleave", PackedRecipeKind::Interleave),
    Requirement::packed("neon", "add", PackedRecipeKind::Add),
    Requirement::packed("neon", "sub", PackedRecipeKind::Sub),
    Requirement::packed("neon", "neg", PackedRecipeKind::Neg),
    Requirement::packed("neon", "mul", PackedRecipeKind::Mul),
    Requirement::packed("neon", "square", PackedRecipeKind::Square),
    Requirement::packed("neon", "halve", PackedRecipeKind::Halve),
    Requirement::packed("neon", "interleave", PackedRecipeKind::Interleave),
    Requirement::packed("avx512", "add", PackedRecipeKind::Add),
    Requirement::packed("avx512", "sub", PackedRecipeKind::Sub),
    Requirement::packed("avx512", "neg", PackedRecipeKind::Neg),
    Requirement::packed("avx512", "mul", PackedRecipeKind::Mul),
    Requirement::packed("avx512", "square", PackedRecipeKind::Square),
    Requirement::packed("avx512", "halve", PackedRecipeKind::Halve),
    Requirement::packed("avx512", "interleave", PackedRecipeKind::Interleave),
];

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
    Symlink {
        path: PathBuf,
    },
    NotRegularFile {
        path: PathBuf,
    },
    UnknownValue {
        field: &'static str,
        value: String,
    },
    ConstsMismatch {
        key: String,
        expected: Vec<&'static str>,
        found: Vec<String>,
    },
    IrPath {
        cert: String,
        ir: String,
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
            Refusal::Symlink { path } => write!(
                f,
                "{} is a symlink; the manifest and its IR files must not be symlinks",
                path.display()
            ),
            Refusal::NotRegularFile { path } => write!(f, "{} is not a regular file", path.display()),
            Refusal::UnknownValue { field, value } => {
                write!(f, "manifest entry has unknown {field} {value:?}")
            }
            Refusal::ConstsMismatch { key, expected, found } => write!(
                f,
                "manifest entry for {key} has constants {found:?}, expected {expected:?}"
            ),
            Refusal::IrPath { cert, ir } => write!(
                f,
                "manifest entry for {cert:?} has ir {ir:?}, expected \"ir/<cert>.json\" for a cert \
                 name without path separators"
            ),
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

/// The program shape validated before printing.
#[derive(Debug)]
pub enum CollatedCode {
    MersenneScalar,
    GoldilocksScalar,
    StraightLine { program: Program, regs: Vec<Ty> },
    ScalarRecipe(ScalarRecipeKind),
    PackedRecipe(PackedRecipe),
}

/// A required operation whose entry and IR passed collation.
#[derive(Debug)]
pub struct Collated {
    pub required: Requirement,
    pub entry: Entry,
    pub code: CollatedCode,
}

pub fn hex_digest(bytes: &[u8]) -> String {
    hex_bytes(&Sha256::digest(bytes))
}

pub fn hex_bytes(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn read(path: &Path) -> Result<Vec<u8>, Refusal> {
    fs::read(path).map_err(|error| Refusal::Read {
        path: path.to_path_buf(),
        error,
    })
}

/// Reads a file of the manifest directory, refusing a symlink or anything but a regular file,
/// so the bytes read are the ones `lake exe manifest` wrote there.
fn read_regular(path: &Path) -> Result<Vec<u8>, Refusal> {
    let path = path.to_path_buf();
    let meta = fs::symlink_metadata(&path).map_err(|error| Refusal::Read {
        path: path.clone(),
        error,
    })?;
    if meta.file_type().is_symlink() {
        return Err(Refusal::Symlink { path });
    }
    if !meta.is_file() {
        return Err(Refusal::NotRegularFile { path });
    }
    read(&path)
}

/// Serde's derived `Deserialize` also reads a JSON array as a struct, field by field. The
/// schema has objects only, so an array at any of `objects` is refused before typed parsing.
fn check_objects(path: &Path, bytes: &[u8], objects: &[&[&str]]) -> Result<(), Refusal> {
    let value: Value = parse(path, bytes)?;
    match objects
        .iter()
        .find_map(|pattern| find_array(&value, pattern, "$".into()))
    {
        Some(at) => Err(Refusal::Parse {
            path: path.to_path_buf(),
            error: serde::de::Error::custom(format!("{at} is an array, expected an object")),
        }),
        None => Ok(()),
    }
}

/// The location of the first array that `pattern` reaches in `value`.
fn find_array(value: &Value, pattern: &[&str], at: String) -> Option<String> {
    match pattern.split_first() {
        None => value.is_array().then_some(at),
        Some((&"*", rest)) => value
            .as_array()?
            .iter()
            .enumerate()
            .find_map(|(i, v)| find_array(v, rest, format!("{at}[{i}]"))),
        Some((key, rest)) => find_array(value.get(key)?, rest, format!("{at}.{key}")),
    }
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
    configured_inputs_digest(repo, b"")
}

pub fn configured_inputs_digest(repo: &Path, config: &[u8]) -> Result<String, Refusal> {
    let mut paths = lean_source_paths(repo)?;
    paths.extend(["lean-toolchain", "lake-manifest.json", "lakefile.toml"].map(String::from));
    let mut records = input_records(repo, paths)?;
    records.extend(hex_digest(config).as_bytes());
    records.extend(b"<config>\0");
    Ok(hex_digest(&records))
}

pub fn lean_source_digest(repo: &Path) -> Result<String, Refusal> {
    Ok(hex_digest(&input_records(repo, lean_source_paths(repo)?)?))
}

fn lean_source_paths(repo: &Path) -> Result<Vec<String>, Refusal> {
    let mut paths = vec!["StarkFieldGen.lean".into()];
    let root = repo.join("StarkFieldGen");
    let meta = fs::symlink_metadata(&root).map_err(|error| Refusal::Read {
        path: root.clone(),
        error,
    })?;
    if meta.file_type().is_symlink() {
        return Err(Refusal::SymlinkInput { path: root });
    }
    collect_lean_files(repo, "StarkFieldGen", &mut paths)?;
    Ok(paths)
}

fn input_records(repo: &Path, mut paths: Vec<String>) -> Result<Vec<u8>, Refusal> {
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
    Ok(records)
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
    collate_configured(manifest_dir, repo, rev, required, b"").map(|result| result.ops)
}

#[derive(Debug)]
pub struct CollatedManifest {
    pub manifest: Manifest,
    pub bytes: Vec<u8>,
    pub ops: Vec<Collated>,
}

pub fn collate_configured(
    manifest_dir: &Path,
    repo: &Path,
    rev: &str,
    required: &[Requirement],
    config: &[u8],
) -> Result<CollatedManifest, Refusal> {
    let path = manifest_dir.join("manifest.json");
    let bytes = read_regular(&path)?;
    check_objects(&path, &bytes, MANIFEST_OBJECTS)?;
    let header: Header = parse(&path, &bytes)?;
    let version = if config.is_empty() {
        VERSION
    } else {
        CONFIGURED_VERSION
    };
    if header.format != FORMAT || header.version != version {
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
    validate_entries(&manifest.entries, manifest.version)?;
    let expected = configured_inputs_digest(repo, config)?;
    if manifest.inputs_digest != expected {
        return Err(Refusal::InputsDigestMismatch {
            expected,
            found: manifest.inputs_digest,
        });
    }
    let ir_dir = manifest_dir.join("ir");
    if fs::symlink_metadata(&ir_dir).is_ok_and(|m| m.file_type().is_symlink()) {
        return Err(Refusal::Symlink { path: ir_dir });
    }
    let ops = required
        .iter()
        .map(|r| collate_entry(manifest_dir, &manifest.entries, *r))
        .collect::<Result<_, _>>()?;
    Ok(CollatedManifest {
        manifest,
        bytes,
        ops,
    })
}

fn entry_key(e: &Entry) -> String {
    format!("{}/{}/{} mod {:#x}", e.op, e.rep, e.backend, e.modulus.0)
}

/// Checks every entry against the schema, whether or not it is required: known `op`, `rep`,
/// and `backend`, the constants of its representation, an `ir` path of `ir/<cert>.json`, and
/// no two entries with one key.
fn validate_entries(entries: &[Entry], version: u32) -> Result<(), Refusal> {
    let backends = if version == CONFIGURED_VERSION {
        BACKENDS
    } else {
        &["scalar"]
    };
    let ops = if version == CONFIGURED_VERSION {
        OPS
    } else {
        &["mul"]
    };
    let mut keys = std::collections::HashSet::new();
    for e in entries {
        let unknown = |field, value: &str| Refusal::UnknownValue {
            field,
            value: value.to_string(),
        };
        if !ops.contains(&e.op.as_str()) {
            return Err(unknown("op", &e.op));
        }
        if !backends.contains(&e.backend.as_str()) {
            return Err(unknown("backend", &e.backend));
        }
        let &(_, expected) = REPS
            .iter()
            .find(|(rep, _)| *rep == e.rep)
            .ok_or_else(|| unknown("rep", &e.rep))?;
        let found: Vec<String> = e.consts.iter().map(|c| c.name.clone()).collect();
        if found != expected {
            return Err(Refusal::ConstsMismatch {
                key: entry_key(e),
                expected: expected.to_vec(),
                found,
            });
        }
        let plain_cert = !e.cert.is_empty() && !e.cert.contains(['/', '\\', '\0']);
        if !plain_cert || e.ir != format!("ir/{}.json", e.cert) {
            return Err(Refusal::IrPath {
                cert: e.cert.clone(),
                ir: e.ir.clone(),
            });
        }
        if !keys.insert(entry_key(e)) {
            return Err(Refusal::DuplicateEntry { key: entry_key(e) });
        }
    }
    Ok(())
}

fn collate_entry(
    manifest_dir: &Path,
    entries: &[Entry],
    required: Requirement,
) -> Result<Collated, Refusal> {
    // `validate_entries` has refused duplicate keys, so at most one entry matches.
    let entry = entries
        .iter()
        .find(|e| required.matches(e))
        .ok_or_else(|| Refusal::MissingEntry {
            key: required.to_string(),
        })?;
    let path = manifest_dir.join(&entry.ir);
    let bytes = read_regular(&path)?;
    collate_ir(path, &bytes, entry, required)
}

fn collate_ir(
    path: PathBuf,
    bytes: &[u8],
    entry: &Entry,
    required: Requirement,
) -> Result<Collated, Refusal> {
    let shape = if required.recipe.is_some() {
        &[&[][..]][..]
    } else {
        IR_OBJECTS
    };
    check_objects(&path, bytes, shape)?;
    let actual = hex_digest(bytes);
    if actual != entry.ir_digest {
        return Err(Refusal::IrDigestMismatch {
            path,
            expected: entry.ir_digest.clone(),
            actual,
        });
    }
    let non_canonical_scalar = match required.recipe {
        Some(RecipeKind::MersenneScalar) => {
            Some(("sfg-mersenne-scalar-recipe", CollatedCode::MersenneScalar))
        }
        Some(RecipeKind::GoldilocksScalar) => Some((
            "sfg-goldilocks-scalar-recipe",
            CollatedCode::GoldilocksScalar,
        )),
        _ => None,
    };
    if let Some((format, code)) = non_canonical_scalar {
        let program: NonCanonicalScalarRecipe = parse(&path, bytes)?;
        if program.format != format || program.version != 1 {
            return Err(Refusal::UnsupportedIr {
                path,
                format: program.format,
                version: program.version,
            });
        }
        if program.kind != entry.op || program.modulus != entry.modulus {
            return Err(Refusal::SignatureMismatch {
                key: required.to_string(),
                expected: format!("the certified {format} operation and modulus"),
                found: "a different recipe or modulus".into(),
            });
        }
        return Ok(Collated {
            required,
            entry: entry.clone(),
            code,
        });
    }
    if let Some(RecipeKind::Scalar(expected)) = required.recipe {
        let program: ScalarRecipe = parse(&path, bytes)?;
        if program.format != "sfg-scalar-recipe" || program.version != 1 {
            return Err(Refusal::UnsupportedIr {
                path,
                format: program.format,
                version: program.version,
            });
        }
        if program.kind != expected
            || program.modulus != entry.modulus
            || entry.consts.first().is_none_or(|c| c.value != program.mu)
        {
            return Err(Refusal::SignatureMismatch {
                key: required.to_string(),
                expected: "the certified scalar recipe and its parameters".into(),
                found: "a different recipe or parameters".into(),
            });
        }
        return Ok(Collated {
            required,
            entry: entry.clone(),
            code: CollatedCode::ScalarRecipe(program.kind),
        });
    }
    if let Some(RecipeKind::Packed(expected)) = required.recipe {
        let program: PackedRecipe = parse(&path, bytes)?;
        if program.format != "sfg-packed-recipe" || program.version != 1 {
            return Err(Refusal::UnsupportedIr {
                path,
                format: program.format,
                version: program.version,
            });
        }
        if program.kind != expected
            || program.kind.name() != entry.op
            || program.backend != entry.backend
            || program.modulus != entry.modulus
            || entry.consts.first().map(|c| c.value) != program.mu
            || program.instructions.is_empty()
        {
            return Err(Refusal::SignatureMismatch {
                key: required.to_string(),
                expected: "the certified packed recipe and its parameters".into(),
                found: "a different recipe or parameters".into(),
            });
        }
        return Ok(Collated {
            required,
            entry: entry.clone(),
            code: CollatedCode::PackedRecipe(program),
        });
    }
    let header: Header = parse(&path, bytes)?;
    if header.format != ir::FORMAT || header.version != ir::VERSION {
        return Err(Refusal::UnsupportedIr {
            path,
            format: header.format,
            version: header.version,
        });
    }
    let program: Program = parse(&path, bytes)?;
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
        code: CollatedCode::StraightLine { program, regs },
    })
}

pub fn bundled_babybear_mul() -> Result<Collated, Refusal> {
    const PATH: &str = "ir/StarkFieldGen.BabyBear.mulCert.json";
    const MANIFEST: &[u8] = include_bytes!("../tests/fixtures/babybear-mul/manifest.json");
    const IR: &[u8] =
        include_bytes!("../tests/fixtures/babybear-mul/ir/StarkFieldGen.BabyBear.mulCert.json");

    let manifest: Manifest = parse(Path::new("bundled manifest.json"), MANIFEST)?;
    let entry = manifest
        .entries
        .iter()
        .find(|e| BABYBEAR_MUL.matches(e))
        .ok_or_else(|| Refusal::MissingEntry {
            key: BABYBEAR_MUL.to_string(),
        })?;
    collate_ir(PathBuf::from(PATH), IR, entry, BABYBEAR_MUL)
}
