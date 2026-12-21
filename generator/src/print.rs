//! Printing collated IR as a Rust crate.
//!
//! Each instruction becomes one `let` with the fixed template of its op from
//! `docs/SIMDIR.md`, in program order, with no optimization or reordering (SPEC §2, stage 4).

use std::fmt::Write;

use crate::backend::{self, ApprovedBackend};
use crate::config::Integrations;
use crate::ir::{Hex, Op, Operand, Ty};
use crate::manifest::{
    BinomialExtension, Collated, CollatedCode, Mersenne31Constants, ScalarRecipeKind,
    TwoAdicConstants, BABYBEAR_MUL, GOLDILOCKS_MODULUS, KOALABEAR_MODULUS, MERSENNE31_MODULUS,
};

/// The Rust expression for one instruction, from its printed operands.
fn template(op: Op, a: &[String]) -> String {
    match op {
        Op::Add { .. } => format!("{}.wrapping_add({})", a[0], a[1]),
        Op::Sub { .. } => format!("{}.wrapping_sub({})", a[0], a[1]),
        Op::Mul { .. } => format!("{}.wrapping_mul({})", a[0], a[1]),
        Op::MulWide {} => format!("({} as u64) * ({} as u64)", a[0], a[1]),
        Op::MulHi64 {} => format!("((({} as u128) * ({} as u128)) >> 64) as u64", a[0], a[1]),
        Op::AddCarry64 {} => format!("{}.overflowing_add({}).1", a[0], a[1]),
        Op::SubBorrow64 {} => format!("{}.overflowing_sub({}).1", a[0], a[1]),
        Op::And { .. } => format!("{} & {}", a[0], a[1]),
        Op::Shr { k, .. } => format!("{} >> {k}", a[0]),
        Op::Ltu { .. } => format!("{} < {}", a[0], a[1]),
        Op::Select { .. } => format!("if {} {{ {} }} else {{ {} }}", a[0], a[1], a[2]),
        Op::Trunc { dst, .. } | Op::Zext { dst, .. } => {
            format!("{} as {}", a[0], Ty::int(dst).rust())
        }
    }
}

fn operand(arg: Operand, slot: Ty) -> String {
    match (arg, slot) {
        (Operand::Reg(i), _) => format!("r{i}"),
        (Operand::Imm(Hex(v)), Ty::Bool) => (v == 1).to_string(),
        (Operand::Imm(Hex(v)), _) => format!("{v:#x}_{}", slot.rust()),
    }
}

fn tuple(items: &[String]) -> String {
    match items {
        [one] => one.clone(),
        _ => format!("({})", items.join(", ")),
    }
}

/// One `pub fn` named after the operation. Inputs are the parameters `r0`, `r1`, …
pub fn print_fn(c: &Collated) -> String {
    let (prog, regs) = match &c.code {
        CollatedCode::StraightLine { program, regs } => (program, regs),
        CollatedCode::PackedRecipe(_) => {
            unreachable!("packed recipes use the architecture printer")
        }
        CollatedCode::MersenneScalar => return print_mersenne_scalar(c),
        CollatedCode::GoldilocksScalar => return print_goldilocks_scalar(c),
        CollatedCode::ScalarRecipe(kind) => {
            return print_scalar_recipe(*kind, &c.entry.cert, &c.entry.ir_digest)
        }
    };
    let params: Vec<String> = prog
        .inputs
        .iter()
        .enumerate()
        .map(|(i, t)| format!("r{i}: {}", t.rust()))
        .collect();
    let ret: Vec<String> = prog
        .outputs
        .iter()
        .map(|&r| regs[r].rust().to_string())
        .collect();
    let mut out = format!(
        "/// `{}` on {} stored values, printed from `{}` (IR SHA-256 `{}`).\n",
        c.required.op, c.required.rep, c.entry.cert, c.entry.ir_digest
    );
    out += &format!(
        "#[inline]\npub fn {}({}) -> {} {{\n",
        c.required.op,
        params.join(", "),
        tuple(&ret)
    );
    for (j, ins) in prog.body.iter().enumerate() {
        let reg = prog.inputs.len() + j;
        let (slots, ty) = ins.op.sig();
        let args: Vec<String> = ins
            .args
            .iter()
            .zip(slots)
            .map(|(&a, t)| operand(a, t))
            .collect();
        out += &format!(
            "    let r{reg}: {} = {};\n",
            ty.rust(),
            template(ins.op, &args)
        );
    }
    let results: Vec<String> = prog.outputs.iter().map(|r| format!("r{r}")).collect();
    out += &format!("    {}\n}}\n", tuple(&results));
    out
}

fn print_mersenne_scalar(c: &Collated) -> String {
    let body = match c.required.op {
        "add" => {
            r#"#[inline]
pub fn add(a: u32, b: u32) -> u32 {
    // Each input is at most MODULUS. Signed overflow means the sum is greater than MODULUS.
    let (sum, overflow) = (a as i32).overflowing_add(b as i32);
    let sum = sum as u32;
    if overflow { sum.wrapping_sub(MODULUS) } else { sum }
}
"#
        }
        "sub" => {
            r#"#[inline]
pub fn sub(a: u32, b: u32) -> u32 {
    if b <= a { a - b } else { a + MODULUS - b }
}
"#
        }
        "neg" => "#[inline]\npub fn neg(a: u32) -> u32 { MODULUS - a }\n",
        "double" => "#[inline]\npub fn double(a: u32) -> u32 { add(a, a) }\n",
        "mul" => {
            r#"#[inline]
pub fn mul(a: u32, b: u32) -> u32 {
    let product = u64::from(a) * u64::from(b);
    add((product as u32) & MODULUS, (product >> 31) as u32)
}
"#
        }
        "square" => "#[inline]\npub fn square(a: u32) -> u32 { mul(a, a) }\n",
        "halve" => "#[inline]\npub fn halve(a: u32) -> u32 { a / 2 + (a % 2) * (1 << 30) }\n",
        "as_canonical_u32" => {
            r#"#[inline]
pub fn as_canonical_u32(a: u32) -> u32 {
    if a == MODULUS { 0 } else { a }
}
"#
        }
        "as_canonical_u64" => {
            return print_scalar_recipe(
                ScalarRecipeKind::AsCanonicalU64,
                &c.entry.cert,
                &c.entry.ir_digest,
            )
        }
        "exp_u64" => {
            return print_scalar_recipe(ScalarRecipeKind::ExpU64, &c.entry.cert, &c.entry.ir_digest)
        }
        "try_inverse" => {
            r#"pub fn try_inverse(a: u32) -> Option<u32> {
    if as_canonical_u32(a) == 0 { None } else { Some(exp_u64(a, u64::from(MODULUS) - 2)) }
}

pub fn inverse(a: u32) -> u32 {
    try_inverse(a).expect("zero has no multiplicative inverse")
}
"#
        }
        "from_int" => {
            r#"pub fn from_i128(value: i128) -> u32 {
    value.rem_euclid(i128::from(MODULUS)) as u32
}

pub fn from_u128(value: u128) -> u32 {
    (value % u128::from(MODULUS)) as u32
}
"#
        }
        "from_checked" => {
            r#"pub fn from_i128_checked(value: i128) -> Option<u32> {
    let half = i128::from(MODULUS / 2);
    (-half..=half).contains(&value).then(|| from_i128(value))
}

pub fn from_u128_checked(value: u128) -> Option<u32> {
    (value < u128::from(MODULUS)).then(|| from_u128(value))
}
"#
        }
        "from_unchecked" => {
            r#"/// # Safety
/// `value` must be in the inclusive range from `-MODULUS` to `MODULUS`.
pub unsafe fn from_i128_unchecked(value: i128) -> u32 { from_i128(value) }

/// # Safety
/// `value` must be less than `MODULUS`.
pub unsafe fn from_u128_unchecked(value: u128) -> u32 { from_u128(value) }
"#
        }
        _ => unreachable!("the Mersenne31 scalar operation was checked by collation"),
    };
    let mut out = format!(
        "/// Printed from `{}` (IR SHA-256 `{}`).\n{body}",
        c.entry.cert, c.entry.ir_digest
    );
    let conversions = match c.required.op {
        "from_int" => Some(ScalarRecipeKind::FromInt),
        "from_checked" => Some(ScalarRecipeKind::FromChecked),
        "from_unchecked" => Some(ScalarRecipeKind::FromUnchecked),
        _ => None,
    };
    if let Some(kind) = conversions {
        print_integer_methods(&mut out, kind, "u32", true);
    }
    out
}

fn print_goldilocks_scalar(c: &Collated) -> String {
    let body = match c.required.op {
        "add" => {
            r#"#[inline]
pub fn add(a: u64, b: u64) -> u64 {
    #[cfg(all(target_arch = "x86_64", not(target_feature = "avx2")))]
    {
        let mut sum = a;
        // SAFETY: The first correction is added from the carry flag. If that
        // addition carries, the same correction fits in the wrapped result.
        unsafe {
            core::arch::asm!(
                "add {sum}, {correction}",
                "sbb {correction:e}, {correction:e}",
                "add {sum}, {correction}",
                "jnc 2f",
                "add {sum}, {correction}",
                "2:",
                sum = inout(reg) sum,
                correction = inout(reg) b => _,
                options(pure, nomem, nostack),
            );
        }
        sum
    }
    #[cfg(not(all(target_arch = "x86_64", not(target_feature = "avx2"))))]
    {
        let (sum, carry) = a.overflowing_add(b);
        let (sum, carry) = sum.overflowing_add(u64::from(carry) * u64::from(u32::MAX));
        if carry {
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            keep_second_correction_branch();
            #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
            core::hint::cold_path();
            sum + u64::from(u32::MAX)
        } else {
            sum
        }
    }
}
"#
        }
        "sub" => {
            r#"#[inline]
pub fn sub(a: u64, b: u64) -> u64 {
    let (diff, borrow) = a.overflowing_sub(b);
    let (diff, borrow) = diff.overflowing_sub(u64::from(borrow) * u64::from(u32::MAX));
    if borrow {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        keep_second_correction_branch();
        diff - u64::from(u32::MAX)
    } else {
        diff
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline(always)]
fn keep_second_correction_branch() {
    // Keep code for the rare second correction outside the common butterfly path.
    // SAFETY: The empty assembly has no operands and touches no flags, memory or stack.
    unsafe { core::arch::asm!("", options(nomem, nostack, preserves_flags)); }
}
"#
        }
        "neg" => "#[inline]\npub fn neg(a: u64) -> u64 { sub(0, a) }\n",
        "double" => "#[inline]\npub fn double(a: u64) -> u64 { add(a, a) }\n",
        "mul" => {
            r#"#[inline]
pub fn mul(a: u64, b: u64) -> u64 {
    const EPSILON: u64 = u32::MAX as u64;
    let product = u128::from(a) * u128::from(b);
    let hi = (product >> 64) as u64;
    let lo = product as u64;
    // Goldilocks.reduceProduct_single_corrections proves that neither correction wraps.
    let folded = u64::from(hi as u32) * EPSILON;
    reduce_product_limbs(lo, hi >> 32, folded)
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn reduce_product_limbs(lo: u64, high: u64, folded: u64) -> u64 {
    let (mut difference, borrow) = lo.overflowing_sub(high);
    if borrow {
        core::hint::cold_path();
        difference -= u64::from(u32::MAX);
    }
    add_single_carry(difference, folded)
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn add_single_carry(mut sum: u64, mut correction: u64) -> u64 {
    // SAFETY: Both operands are initialized registers. The 32-bit subtraction
    // writes either zero or u32::MAX according to the carry flag.
    unsafe {
        core::arch::asm!(
            "add {sum}, {correction}",
            "sbb {correction:e}, {correction:e}",
            sum = inout(reg) sum,
            correction = inout(reg) correction,
            options(pure, nomem, nostack),
        );
    }
    sum + correction
}

#[cfg(not(target_arch = "x86_64"))]
#[inline(always)]
fn reduce_product_limbs(lo: u64, high: u64, folded: u64) -> u64 {
    let (difference, borrow) = lo.overflowing_sub(high);
    let corrected = difference - u64::from(borrow) * u64::from(u32::MAX);
    let (sum, carry) = corrected.overflowing_add(folded);
    sum + u64::from(carry) * u64::from(u32::MAX)
}
"#
        }
        "square" => "#[inline]\npub fn square(a: u64) -> u64 { mul(a, a) }\n",
        "halve" => {
            r#"#[inline]
pub fn halve(a: u64) -> u64 {
    a / 2 + (a % 2) * (MODULUS / 2 + 1)
}
"#
        }
        "as_canonical_u64" => {
            r#"#[inline]
pub fn as_canonical_u64(a: u64) -> u64 {
    if a < MODULUS { a } else { a - MODULUS }
}
"#
        }
        "exp_u64" => {
            r#"pub fn exp_u64(mut a: u64, mut exponent: u64) -> u64 {
    let mut result = ONE;
    while exponent != 0 {
        if exponent & 1 != 0 {
            result = mul(result, a);
        }
        a = square(a);
        exponent >>= 1;
    }
    result
}
"#
        }
        "try_inverse" => {
            r#"pub fn try_inverse(a: u64) -> Option<u64> {
    if as_canonical_u64(a) == 0 { None } else { Some(exp_u64(a, MODULUS - 2)) }
}

pub fn inverse(a: u64) -> u64 {
    try_inverse(a).expect("zero has no multiplicative inverse")
}
"#
        }
        "from_int" => {
            r#"pub fn from_i128(value: i128) -> u64 {
    value.rem_euclid(i128::from(MODULUS)) as u64
}

pub fn from_u128(value: u128) -> u64 {
    (value % u128::from(MODULUS)) as u64
}
"#
        }
        "from_checked" => {
            r#"pub fn from_i128_checked(value: i128) -> Option<u64> {
    let half = i128::from(MODULUS / 2);
    (-half..=half).contains(&value).then(|| from_i128(value))
}

pub fn from_u128_checked(value: u128) -> Option<u64> {
    (value < u128::from(MODULUS)).then_some(value as u64)
}
"#
        }
        "from_unchecked" => {
            r#"/// # Safety
/// The input must be in the inclusive range from `-MODULUS` to `u64::MAX`.
pub unsafe fn from_i128_unchecked(value: i128) -> u64 { from_i128(value) }

/// # Safety
/// The input must fit in a `u64`.
pub unsafe fn from_u128_unchecked(value: u128) -> u64 { from_u128(value) }
"#
        }
        _ => unreachable!("the Goldilocks scalar operation was checked by collation"),
    };
    let mut out = format!(
        "/// Printed from `{}` (IR SHA-256 `{}`).\n{body}",
        c.entry.cert, c.entry.ir_digest
    );
    let conversions = match c.required.op {
        "from_int" => Some(ScalarRecipeKind::FromInt),
        "from_checked" => Some(ScalarRecipeKind::FromChecked),
        "from_unchecked" => Some(ScalarRecipeKind::FromUnchecked),
        _ => None,
    };
    if let Some(kind) = conversions {
        print_integer_methods(&mut out, kind, "u64", false);
    }
    out
}

fn print_scalar_recipe(kind: ScalarRecipeKind, cert: &str, digest: &str) -> String {
    let mut out = format!("/// Printed from `{cert}` (IR SHA-256 `{digest}`).\n");
    match kind {
        ScalarRecipeKind::ExpU64 => out.push_str(concat!(
            "pub fn exp_u64(a: u32, exponent: u64) -> u32 {\n",
            "    exp_loop(a, exponent, 64)\n",
            "}\n\n",
            "fn exp_loop(a: u32, exponent: u64, fuel: u8) -> u32 {\n",
            "    if fuel == 0 {\n",
            "        return ONE;\n",
            "    }\n",
            "    let acc = exp_loop(mul(a, a), exponent / 2, fuel - 1);\n",
            "    if exponent % 2 == 0 { acc } else { mul(acc, a) }\n",
            "}\n",
        )),
        ScalarRecipeKind::TryInverse => out.push_str(concat!(
            "pub fn try_inverse(a: u32) -> Option<u32> {\n",
            "    if a == 0 { None } else { Some(exp_u64(a, u64::from(MODULUS) - 2)) }\n",
            "}\n\n",
            "pub fn inverse(a: u32) -> u32 {\n",
            "    try_inverse(a).expect(\"zero has no multiplicative inverse\")\n",
            "}\n",
        )),
        ScalarRecipeKind::AsCanonicalU64 => out.push_str(concat!(
            "pub fn as_canonical_u64(a: u32) -> u64 {\n",
            "    u64::from(as_canonical_u32(a))\n",
            "}\n",
        )),
        ScalarRecipeKind::FromInt => out.push_str(concat!(
            "pub fn from_i128(value: i128) -> u32 {\n",
            "    from_u128(value.rem_euclid(i128::from(MODULUS)) as u128)\n",
            "}\n\n",
            "pub fn from_u128(value: u128) -> u32 {\n",
            "    let reduced = (value % u128::from(MODULUS)) as u64;\n",
            "    ((reduced * (1u64 << 32)) % u64::from(MODULUS)) as u32\n",
            "}\n",
        )),
        ScalarRecipeKind::FromChecked => out.push_str(concat!(
            "pub fn from_i128_checked(value: i128) -> Option<u32> {\n",
            "    let half = i128::from(MODULUS / 2);\n",
            "    (-half..=half).contains(&value).then(|| from_i128(value))\n",
            "}\n\n",
            "pub fn from_u128_checked(value: u128) -> Option<u32> {\n",
            "    (value < u128::from(MODULUS)).then(|| from_u128(value))\n",
            "}\n",
        )),
        ScalarRecipeKind::FromUnchecked => out.push_str(concat!(
            "/// # Safety\n",
            "/// `value` must fit in an `i64`.\n",
            "pub unsafe fn from_i128_unchecked(value: i128) -> u32 {\n",
            "    from_i128(value)\n",
            "}\n\n",
            "/// # Safety\n",
            "/// `value` must fit in a `u64`.\n",
            "pub unsafe fn from_u128_unchecked(value: u128) -> u32 {\n",
            "    from_u128(value)\n",
            "}\n",
        )),
    }
    match kind {
        ScalarRecipeKind::FromInt
        | ScalarRecipeKind::FromChecked
        | ScalarRecipeKind::FromUnchecked => {
            print_integer_methods(&mut out, kind, "u32", false);
        }
        _ => {}
    }
    out
}

fn print_integer_methods(out: &mut String, kind: ScalarRecipeKind, word: &str, mersenne31: bool) {
    for (ty, wide, small) in [
        ("i8", "i128", true),
        ("i16", "i128", true),
        ("i32", "i128", false),
        ("i64", "i128", false),
        ("isize", "i128", false),
        ("u8", "u128", true),
        ("u16", "u128", true),
        ("u32", "u128", false),
        ("u64", "u128", false),
        ("usize", "u128", false),
    ] {
        let small = small || word == "u64" && matches!(ty, "i32" | "u32");
        let reduce = format!("from_{wide}(value as {wide})");
        let method = match kind {
            ScalarRecipeKind::FromInt => format!(
                "pub fn from_{ty}(value: {ty}) -> {word} {{
    {reduce}
}}"
            ),
            ScalarRecipeKind::FromChecked => {
                let checked = if small {
                    format!("Some({reduce})")
                } else {
                    format!("from_{wide}_checked(value as {wide})")
                };
                format!(
                    "pub fn from_{ty}_checked(value: {ty}) -> Option<{word}> {{
    {checked}
}}"
                )
            }
            ScalarRecipeKind::FromUnchecked => {
                let safety = if mersenne31 && !small {
                    if wide == "i128" {
                        "The input must be between `-MODULUS` and `MODULUS`, inclusive."
                    } else {
                        "The input must be less than `MODULUS`."
                    }
                } else {
                    "All values of this input type meet the input range."
                };
                format!(
                    concat!(
                        "/// # Safety
",
                        "/// {safety}
",
                        "pub unsafe fn from_{ty}_unchecked(value: {ty}) -> {word} {{
    {reduce}
}}",
                    ),
                    ty = ty,
                    reduce = reduce,
                    safety = safety,
                    word = word,
                )
            }
            _ => unreachable!("integer recipe"),
        };
        writeln!(
            out,
            "
{method}"
        )
        .unwrap();
    }
}

pub fn print_lib(rev: &str, collated: &[Collated]) -> String {
    let modulus = collated.first().map_or(0, |c| c.required.modulus);
    let word = if modulus == GOLDILOCKS_MODULUS {
        "u64"
    } else {
        "u32"
    };
    let mut out = format!(
        "//! Generated by stark-field-gen at revision {rev} from the IR manifest. Do not edit.\n\
         #![no_std]\n\
         #![forbid(unsafe_code)]\n\
         \n\
         /// The modulus `p`.\n\
         pub const MODULUS: {word} = {modulus:#x};\n"
    );
    for c in collated.iter().filter(|c| c.required.backend == "scalar") {
        out += "\n";
        out += &print_fn(c);
    }
    out += "\n#[cfg(test)]\nmod tests;\n";
    out
}

const MUL_TESTS: &str = include_str!("../templates/mul_tests.rs");

/// The files of the generated crate, as paths relative to the crate root and contents.
pub fn print_crate(name: &str, rev: &str, collated: &[Collated]) -> Vec<(&'static str, String)> {
    print_package(name, "0.1.0", "2021", rev, collated)
}

pub fn print_package(
    name: &str,
    version: &str,
    edition: &str,
    rev: &str,
    collated: &[Collated],
) -> Vec<(&'static str, String)> {
    let mersenne31 = collated
        .first()
        .is_some_and(|op| op.required.modulus == MERSENNE31_MODULUS);
    let koala_bear = collated
        .first()
        .is_some_and(|op| op.required.modulus == KOALABEAR_MODULUS);
    let goldilocks = collated
        .first()
        .is_some_and(|op| op.required.modulus == GOLDILOCKS_MODULUS);
    let custom = collated.first().is_some_and(|op| {
        op.required.modulus != BABYBEAR_MUL.modulus && !koala_bear && !mersenne31 && !goldilocks
    });
    let cargo_toml = if custom {
        remove_custom_dependencies(BABYBEAR_TOML, " =")
    } else if goldilocks {
        BABYBEAR_TOML.replace("p3-baby-bear =", "p3-goldilocks =")
    } else if mersenne31 {
        BABYBEAR_TOML.replace("p3-baby-bear =", "p3-mersenne-31 =")
    } else if koala_bear {
        BABYBEAR_TOML.replace("p3-baby-bear =", "p3-koala-bear =")
    } else {
        BABYBEAR_TOML.to_owned()
    };
    let cargo_toml = package_metadata(&cargo_toml, name, version)
        .replace("edition = \"2021\"", &format!("edition = \"{edition}\""));
    let cargo_lock = lockfile(name, version, koala_bear, mersenne31, goldilocks, custom);
    vec![
        ("Cargo.toml", cargo_toml),
        ("Cargo.lock", cargo_lock),
        ("src/lib.rs", print_lib(rev, collated)),
        (
            "src/tests.rs",
            if mersenne31 {
                include_str!("../templates/mersenne31/tests.rs").to_owned()
            } else if goldilocks {
                include_str!("../templates/goldilocks/tests.rs").to_owned()
            } else {
                montgomery_mul_tests(koala_bear, custom)
            },
        ),
    ]
}

fn montgomery_mul_tests(koala_bear: bool, custom: bool) -> String {
    let template = upstream_section(MUL_TESTS, !custom);
    if !koala_bear {
        return template;
    }
    let start = template
        .find("    let vectors:")
        .expect("fixed vector table");
    let end = template
        .find("    for (a, b, expected)")
        .expect("fixed vector check");
    let mut tests = template[..start].replace("0xffffffe is R mod p", "0x1fffffe is R mod p");
    tests.push_str(include_str!("../templates/koalabear_mul_vectors.rs"));
    tests.push_str(&template[end..]);
    tests
}

const BABYBEAR_TOML: &str = include_str!("../templates/babybear/Cargo.toml");
const BABYBEAR_LOCK: &str = include_str!("../templates/babybear/Cargo.lock");

fn package_metadata(template: &str, name: &str, version: &str) -> String {
    template.replace(
        "name = \"sfg-generated-package\"\nversion = \"0.0.0\"",
        &format!("name = \"{name}\"\nversion = \"{version}\""),
    )
}

fn lockfile(
    name: &str,
    version: &str,
    koala_bear: bool,
    mersenne31: bool,
    goldilocks: bool,
    custom: bool,
) -> String {
    let template = if custom {
        let template = BABYBEAR_LOCK
            .split("\n[[package]]\n")
            .filter(|section| {
                ![
                    "bincode",
                    "p3-baby-bear",
                    "p3-mds",
                    "p3-monty-31",
                    "p3-poseidon1",
                    "p3-poseidon2",
                    "p3-symmetric",
                    "thiserror",
                    "thiserror-impl",
                ]
                .iter()
                .any(|name| section.starts_with(&format!("name = {name:?}\n")))
            })
            .collect::<Vec<_>>()
            .join("\n[[package]]\n");
        remove_custom_dependencies(&template, ",")
    } else if goldilocks {
        BABYBEAR_LOCK
            .split("\n[[package]]\n")
            .filter(|section| {
                !section.starts_with("name = \"p3-baby-bear\"\n")
                    && !section.starts_with("name = \"p3-monty-31\"\n")
            })
            .flat_map(|section| {
                let extra = section
                    .starts_with("name = \"p3-matrix\"\n")
                    .then(|| include_str!("../templates/goldilocks/lock-entry.toml").to_owned());
                let section = if section.starts_with("name = \"sfg-generated-package\"\n") {
                    section.replace(" \"p3-baby-bear\",\n", "").replace(
                        " \"p3-field-testing\",\n",
                        " \"p3-field-testing\",\n \"p3-goldilocks\",\n",
                    )
                } else {
                    section.to_owned()
                };
                extra.into_iter().chain([section])
            })
            .collect::<Vec<_>>()
            .join("\n[[package]]\n")
    } else if mersenne31 {
        BABYBEAR_LOCK
            .split("\n[[package]]\n")
            .filter_map(|section| {
                if section.starts_with("name = \"p3-baby-bear\"\n") {
                    return None;
                }
                if section.starts_with("name = \"p3-monty-31\"\n") {
                    return Some(
                        include_str!("../templates/mersenne31/lock-entry.toml").to_owned(),
                    );
                }
                Some(section.replace(" \"p3-baby-bear\",\n", " \"p3-mersenne-31\",\n"))
            })
            .collect::<Vec<_>>()
            .join("\n[[package]]\n")
    } else if koala_bear {
        BABYBEAR_LOCK
            .replace("p3-baby-bear", "p3-koala-bear")
            .replace(
                "923c206a5680448c97314ab1cd86064608988513535a5532e35e1da8258f4a0d",
                "c3e053df3a9e96ccdf9fd25b90e6109b1e08c6f61f285c6b2f360d7099806785",
            )
    } else {
        BABYBEAR_LOCK.to_owned()
    };
    let mut lock = package_metadata(&template, name, version);
    let package = format!("name = \"{name}\"\n");
    for entry in template.split("\n[[package]]\n") {
        let Some(entry) = entry.strip_prefix(&package) else {
            continue;
        };
        let mut fields = entry.lines();
        let Some(locked_version) = fields.next().and_then(|line| locked_field(line, "version"))
        else {
            continue;
        };
        let Some(source) = fields.next().and_then(|line| locked_field(line, "source")) else {
            continue;
        };
        let qualified = if locked_version == version {
            format!("{name} {locked_version} ({source})")
        } else {
            format!("{name} {locked_version}")
        };
        lock = lock.replace(
            &format!("\n \"{name}\",\n"),
            &format!("\n \"{qualified}\",\n"),
        );
        if locked_version == version {
            lock = lock.replace(
                &format!("\n \"{name} {locked_version}\",\n"),
                &format!("\n \"{qualified}\",\n"),
            );
        }
    }
    lock
}

fn remove_custom_dependencies(text: &str, suffix: &str) -> String {
    ["p3-baby-bear", "bincode"]
        .iter()
        .fold(text.to_owned(), |text, dependency| {
            text.split_inclusive('\n')
                .filter(|line| {
                    !line.starts_with(&format!("{dependency}{suffix}"))
                        && !line.starts_with(&format!(" {dependency:?}{suffix}"))
                })
                .collect()
        })
}

fn template_section(text: &str, section: &str, include: bool) -> String {
    let begin = format!("// __sfg_{section}_begin");
    let end = format!("// __sfg_{section}_end");
    let mut emit = true;
    text.split_inclusive('\n')
        .filter(|line| {
            if line.trim_end() == begin {
                emit = include;
                false
            } else if line.trim_end() == end {
                emit = true;
                false
            } else {
                emit
            }
        })
        .collect()
}

pub fn upstream_section(text: &str, include: bool) -> String {
    template_section(text, "upstream", include)
}

fn locked_field<'a>(line: &'a str, field: &str) -> Option<&'a str> {
    let (key, value) = line.split_once(" = ")?;
    (key == field)
        .then_some(value)?
        .strip_prefix('"')?
        .strip_suffix('"')
}

pub fn configure_features(toml: &mut String, integrations: &Integrations) {
    let defaults = [
        (integrations.plonky3_compat, "plonky3"),
        (integrations.serde, "serde"),
        (integrations.bytemuck, "bytemuck"),
        (integrations.rand, "rand"),
    ]
    .iter()
    .filter(|(enabled, _)| *enabled)
    .map(|(_, feature)| format!("{feature:?}"))
    .collect::<Vec<_>>();
    if !defaults.is_empty() {
        *toml = toml.replace(
            "[features]\n",
            &format!("[features]\ndefault = [{}]\n", defaults.join(", ")),
        );
    }
}

fn print_plonky3_tests(body: &str, field: &str) -> String {
    let upstream = field != "CustomPrime";
    let body = upstream_section(body, upstream);
    let mut packing = upstream_section(
        include_str!("../templates/plonky3_packing_tests.rs"),
        upstream,
    )
    .replace("__sfg_field", field);
    if !upstream {
        packing = packing.replace(
            "offset_slice_and_interleave_match_the_pinned_packing",
            "offset_slice_and_interleave_match_lane_pattern",
        );
    }
    if field == "Goldilocks" {
        packing = packing.replace("u32", "u64");
    }
    format!("{body}\n{packing}")
}

pub fn print_packing(
    backends: &[ApprovedBackend],
    collated: &[Collated],
) -> Vec<(&'static str, String)> {
    let custom_modulus = collated
        .first()
        .map(|op| op.required.modulus)
        .filter(|&modulus| ![BABYBEAR_MUL.modulus, KOALABEAR_MODULUS].contains(&modulus));
    let (selection, build) = backend::print_selection(backends, "BabyBear", 32);
    let mut files = vec![
        (
            "src/packing.rs",
            template_section(
                include_str!("../templates/babybear/packing.rs"),
                "extension",
                custom_modulus.is_none(),
            ),
        ),
        ("src/packing_backend.rs", selection),
        (
            "src/differential_tests.rs",
            upstream_section(
                include_str!("../templates/babybear/differential_tests.rs"),
                custom_modulus.is_none(),
            ),
        ),
        (
            "src/babybear_traits.rs",
            include_str!("../templates/babybear/babybear_traits.rs").into(),
        ),
        (
            "src/plonky3.rs",
            include_str!("../templates/babybear/plonky3.rs").into(),
        ),
        (
            "src/plonky3_tests.rs",
            if let Some(modulus) = custom_modulus {
                print_custom_plonky3_tests(modulus)
            } else {
                print_plonky3_tests(
                    include_str!("../templates/babybear/plonky3_tests.rs"),
                    "BabyBear",
                )
            },
        ),
    ];
    if let Some(build) = build {
        files.push(("build.rs", build));
    }
    if !backends.is_empty() {
        files.push(("src/packed_ops.rs", backend::PACKED_OPS.into()));
        files.push((
            "src/packed_tests.rs",
            include_str!("../templates/babybear/packed_tests.rs").into(),
        ));
        files.push((
            "src/plonky3_packed.rs",
            template_section(
                include_str!("../templates/babybear/plonky3_packed.rs"),
                "extension",
                custom_modulus.is_none(),
            ),
        ));
    }
    files.extend(print_native_packing(backends, collated, false));
    if custom_modulus.is_some() {
        for (_, source) in &mut files {
            *source = source.replace("BabyBear", "CustomPrime");
        }
    }
    files
}

fn print_custom_plonky3_tests(modulus: u64) -> String {
    let mut tests = print_plonky3_tests(
        include_str!("../templates/babybear/plonky3_tests.rs"),
        "CustomPrime",
    );
    let start = tests.find("        &[\n").expect("field suite factors");
    let end = tests[start..]
        .find("        ]")
        .expect("field suite factors end")
        + start;
    let mut factors = String::from("        &[\n");
    for (prime, multiplicity) in crate::custom_prime::factor_prime_minus_one(modulus) {
        writeln!(
            factors,
            "            (num_bigint::BigUint::from({prime}u32), {multiplicity}),"
        )
        .unwrap();
    }
    tests.replace_range(start..end, &factors);
    tests
}

pub fn print_mersenne_packing(
    backends: &[ApprovedBackend],
    collated: &[Collated],
    extensions: &[BinomialExtension],
) -> Vec<(&'static str, String)> {
    let (selection, build) = backend::print_selection(backends, "Mersenne31", 32);
    let mut files = vec![
        (
            "src/packing.rs",
            include_str!("../templates/mersenne31/packing.rs").into(),
        ),
        ("src/packing_backend.rs", selection),
    ];
    let scalar = include_str!("../templates/babybear/plonky3.rs")
        .split_once("\nimpl TwoAdicField")
        .expect("the Montgomery adapter has a two-adic implementation")
        .0
        .replace("    TwoAdicField,\n", "")
        .replace("BabyBear", "Mersenne31")
        .replace("u64::from(self.0)", "crate::as_canonical_u64(self.0)")
        .replace(
            "fn to_unique_u32(&self) -> u32 {\n        self.0",
            "fn to_unique_u32(&self) -> u32 {\n        crate::as_canonical_u32(self.0)",
        );
    files.extend([
        ("src/plonky3.rs", scalar),
        (
            "src/traits.rs",
            include_str!("../templates/mersenne31/traits.rs").into(),
        ),
        (
            "src/plonky3_tests.rs",
            print_plonky3_tests(
                include_str!("../templates/mersenne31/plonky3_tests.rs"),
                "Mersenne31",
            ),
        ),
        (
            "src/plonky3_extension.rs",
            include_str!("../templates/mersenne31/plonky3_extension.rs").into(),
        ),
        (
            "src/plonky3_extension_tests.rs",
            include_str!("../templates/mersenne31/plonky3_extension_tests.rs").into(),
        ),
        ("src/extension_data.rs", print_extension_data(extensions)),
    ]);
    if let Some(build) = build {
        files.push((
            "src/plonky3_packed.rs",
            template_section(
                include_str!("../templates/babybear/plonky3_packed.rs"),
                "extension",
                true,
            )
            .replace("BabyBear", "Mersenne31")
            .replace(", PackedValue,", ","),
        ));
        files.push((
            "src/plonky3_packed_extensions.rs",
            include_str!("../templates/babybear/plonky3_packed_extensions.rs")
                .replace("BabyBear", "Mersenne31")
                .replace(", PackedValue,", ","),
        ));
        files.push(("build.rs", build));
        files.push(("src/packed_ops.rs", backend::PACKED_OPS.into()));
        files.push((
            "src/packed_tests.rs",
            include_str!("../templates/mersenne31/packed_tests.rs").into(),
        ));
    }
    files.extend(print_native_packing(backends, collated, true));
    files
}

pub fn print_goldilocks_packing(
    backends: &[ApprovedBackend],
    collated: &[Collated],
    extensions: &[BinomialExtension],
) -> Vec<(&'static str, String)> {
    let (selection, build) = backend::print_selection(backends, "Goldilocks", 64);
    let mut files = vec![
        (
            "src/packing.rs",
            include_str!("../templates/goldilocks/packing.rs").into(),
        ),
        ("src/packing_backend.rs", selection),
        (
            "src/traits.rs",
            include_str!("../templates/goldilocks/traits.rs").into(),
        ),
        (
            "src/plonky3.rs",
            include_str!("../templates/goldilocks/plonky3.rs").into(),
        ),
        (
            "src/plonky3_tests.rs",
            print_plonky3_tests(
                include_str!("../templates/goldilocks/plonky3_tests.rs"),
                "Goldilocks",
            ),
        ),
        ("src/extension_data.rs", print_extension_data(extensions)),
        (
            "src/plonky3_extension.rs",
            include_str!("../templates/babybear/plonky3_extension.rs")
                .replace("BabyBear", "Goldilocks")
                .replace("u32", "u64"),
        ),
        (
            "src/plonky3_extension_tests.rs",
            include_str!("../templates/babybear/plonky3_extension_tests.rs")
                .replace("BabyBear", "Goldilocks")
                .replace("p3_baby_bear", "p3_goldilocks")
                .replace("PrimeField32", "PrimeField64")
                .replace(
                    "a.to_montgomery() == b.to_unique_u32()",
                    "a.as_canonical_u64() == b.as_canonical_u64()",
                )
                .replace(
                    "compare_extension!(degree_four_matches_upstream, 4);",
                    "compare_extension!(degree_two_matches_upstream, 2);",
                )
                .replace(
                    "compare_extension!(degree_eight_matches_upstream, 8);
",
                    "",
                ),
        ),
    ];
    if let Some(build) = build {
        files.extend([
            ("build.rs", build),
            ("src/packed_ops.rs", backend::goldilocks_packed_ops()),
            (
                "src/plonky3_packed.rs",
                template_section(
                    include_str!("../templates/babybear/plonky3_packed.rs"),
                    "extension",
                    true,
                )
                .replace("BabyBear", "Goldilocks")
                .replace(", PackedValue,", ","),
            ),
            (
                "src/plonky3_packed_extensions.rs",
                include_str!("../templates/babybear/plonky3_packed_extensions.rs")
                    .replace("BabyBear", "Goldilocks"),
            ),
            (
                "src/packed_tests.rs",
                include_str!("../templates/goldilocks/packed_tests.rs").into(),
            ),
        ]);
    }
    for approved in backends {
        let backend = approved.backend();
        let (path, source) = match backend {
            backend::Backend::Avx2 => {
                files.push((
                    "src/avx2_intrinsics.rs",
                    include_str!("../templates/goldilocks/avx2_intrinsics.rs").into(),
                ));
                (
                    "src/packing_avx2.rs",
                    include_str!("../templates/goldilocks/avx2.rs"),
                )
            }
            backend::Backend::Avx512 => (
                "src/packing_avx512.rs",
                include_str!("../templates/goldilocks/avx512.rs"),
            ),
            backend::Backend::Neon => (
                "src/packing_neon.rs",
                include_str!("../templates/goldilocks/neon.rs"),
            ),
        };
        let mut module = String::new();
        for op in collated
            .iter()
            .filter(|op| op.required.backend == backend.name())
        {
            write_packed_certificate(&mut module, op);
        }
        module.push_str(source);
        files.push((path, module));
    }
    files
}

fn write_packed_certificate(module: &mut String, op: &Collated) {
    writeln!(
        module,
        "// {}: {} (IR SHA-256 {})",
        op.required.op, op.entry.cert, op.entry.ir_digest
    )
    .unwrap();
}

fn print_native_packing(
    backends: &[ApprovedBackend],
    collated: &[Collated],
    mersenne31: bool,
) -> Vec<(&'static str, String)> {
    let mut files = Vec::new();
    for packed in backends {
        let backend = packed.backend();
        let path = match backend {
            backend::Backend::Avx512 => {
                files.push((
                    "src/avx512_common.rs",
                    include_str!("../templates/babybear/avx512_common.rs").into(),
                ));
                "src/packing_avx512.rs"
            }
            backend::Backend::Avx2 => "src/packing_avx2.rs",
            backend::Backend::Neon => "src/packing_neon.rs",
        };
        let mut ops = collated
            .iter()
            .filter(|c| c.required.backend == backend.name())
            .peekable();
        let first = ops
            .peek()
            .expect("an approved packed backend has certificates");
        let mut module = first.entry.consts.first().map_or_else(String::new, |mu| {
            format!("const MU: u32 = {:#x};\n", mu.value.0)
        });
        for c in ops {
            write_packed_certificate(&mut module, c);
        }
        module += if mersenne31 {
            backend.mersenne_template()
        } else {
            backend.template()
        };
        files.push((path, module));
    }
    files
}

fn print_extension_data(extensions: &[BinomialExtension]) -> String {
    let mut data = String::new();
    for extension in extensions {
        let generator: Vec<_> = extension.generator.iter().map(|word| word.0).collect();
        let high: Vec<Vec<_>> = extension
            .high_two_adic
            .iter()
            .map(|row| row.iter().map(|word| word.0).collect())
            .collect();
        writeln!(
            data,
            "extension_data!({}, {:#x}, {:#x}, {generator:?}, {}, {high:?}, {:?});",
            extension.degree,
            extension.w.0,
            extension.dth_root.0,
            extension.two_adicity,
            extension.algebra_id
        )
        .unwrap();
    }
    data
}

pub fn print_extensions(extensions: &[BinomialExtension]) -> Vec<(&'static str, String)> {
    vec![
        ("src/extension_data.rs", print_extension_data(extensions)),
        (
            "src/plonky3_extension.rs",
            include_str!("../templates/babybear/plonky3_extension.rs").into(),
        ),
        (
            "src/plonky3_packed_extensions.rs",
            include_str!("../templates/babybear/plonky3_packed_extensions.rs").into(),
        ),
        (
            "src/plonky3_extension_tests.rs",
            include_str!("../templates/babybear/plonky3_extension_tests.rs").into(),
        ),
    ]
}

pub const CUSTOM_CONSTANT_TESTS: &str = include_str!("../templates/custom_constants_tests.rs");
pub const CONSTANT_TESTS: &str = include_str!("../templates/babybear/constants_tests.rs");

pub fn print_montgomery_constants(constants: &TwoAdicConstants) -> String {
    print_two_adic_constants(constants, "u32") + "\n#[cfg(test)]\nmod constants_tests;\n"
}

pub fn print_two_adic_constants(constants: &TwoAdicConstants, word: &str) -> String {
    let mut out = String::new();
    for (name, stored) in [
        ("ZERO", constants.zero),
        ("ONE", constants.one),
        ("TWO", constants.two),
        ("NEG_ONE", constants.neg_one),
        ("GENERATOR", constants.generator),
    ] {
        out += &format!("pub const {name}: {word} = {:#x};\n", stored.0);
    }
    out += &format!(
        "pub const TWO_ADICITY: usize = {};\n",
        constants.two_adicity
    );
    out += &format!("pub const TWO_ADIC_GENERATORS: [{word}; TWO_ADICITY + 1] = [\n");
    for generator in &constants.two_adic_generators {
        out += &format!("    {:#x},\n", generator.0);
    }
    out += "];\n";
    out
}

pub fn print_mersenne_constants(constants: &Mersenne31Constants) -> String {
    let mut out = String::new();
    for (name, word) in [
        ("ZERO", constants.zero),
        ("ONE", constants.one),
        ("TWO", constants.two),
        ("NEG_ONE", constants.neg_one),
        ("GENERATOR", constants.generator),
    ] {
        writeln!(out, "pub const {name}: u32 = {:#x};", word.0).unwrap();
    }
    out
}
