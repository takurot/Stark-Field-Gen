//! SimdIR programs as read from the JSON files that `lake exe manifest` writes.
//!
//! The types mirror `StarkFieldGen/IR/Syntax.lean` one to one, and [`Program::check`] re-runs
//! the rules of `wellTyped` from `StarkFieldGen/IR/Check.lean`. The schema is in
//! `docs/SIMDIR.md` ("JSON format").

use std::fmt;

use serde::Deserialize;

pub const FORMAT: &str = "simdir";
pub const VERSION: u32 = 2;

/// A `u64` written as lowercase hex with a `0x` prefix and no leading zeros.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(try_from = "String")]
pub struct Hex(pub u64);

impl TryFrom<String> for Hex {
    type Error = String;

    fn try_from(s: String) -> Result<Self, String> {
        let digits = s
            .strip_prefix("0x")
            .ok_or_else(|| format!("{s:?} has no 0x prefix"))?;
        let canonical = !digits.is_empty()
            && digits
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
            && (digits == "0" || !digits.starts_with('0'));
        if !canonical {
            return Err(format!("{s:?} is not canonical lowercase hex"));
        }
        u64::from_str_radix(digits, 16)
            .map(Hex)
            .map_err(|_| format!("{s:?} does not fit in 64 bits"))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(try_from = "u32")]
pub enum Width {
    W32,
    W64,
}

impl TryFrom<u32> for Width {
    type Error = String;

    fn try_from(bits: u32) -> Result<Self, String> {
        match bits {
            32 => Ok(Width::W32),
            64 => Ok(Width::W64),
            _ => Err(format!("width {bits} is not 32 or 64")),
        }
    }
}

impl Width {
    pub fn bits(self) -> u32 {
        match self {
            Width::W32 => 32,
            Width::W64 => 64,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Ty {
    Bool,
    U32,
    U64,
}

impl Ty {
    pub fn int(w: Width) -> Ty {
        match w {
            Width::W32 => Ty::U32,
            Width::W64 => Ty::U64,
        }
    }

    pub fn bits(self) -> u32 {
        match self {
            Ty::Bool => 1,
            Ty::U32 => 32,
            Ty::U64 => 64,
        }
    }

    pub fn rust(self) -> &'static str {
        match self {
            Ty::Bool => "bool",
            Ty::U32 => "u32",
            Ty::U64 => "u64",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(tag = "kind", rename_all = "camelCase", deny_unknown_fields)]
pub enum Op {
    Add { width: Width },
    Sub { width: Width },
    Mul { width: Width },
    // An empty struct variant, so that `deny_unknown_fields` applies to it.
    MulWide {},
    MulHi64 {},
    AddCarry64 {},
    SubBorrow64 {},
    And { width: Width },
    Shr { width: Width, k: u32 },
    Ltu { width: Width },
    Select { width: Width },
    Trunc { src: Width, dst: Width },
    Zext { src: Width, dst: Width },
}

impl Op {
    /// Operand types and result type, as `Op.sig` in Lean.
    pub fn sig(self) -> (Vec<Ty>, Ty) {
        match self {
            Op::Add { width } | Op::Sub { width } | Op::Mul { width } | Op::And { width } => {
                (vec![Ty::int(width); 2], Ty::int(width))
            }
            Op::MulWide {} => (vec![Ty::U32, Ty::U32], Ty::U64),
            Op::MulHi64 {} => (vec![Ty::U64, Ty::U64], Ty::U64),
            Op::AddCarry64 {} | Op::SubBorrow64 {} => (vec![Ty::U64, Ty::U64], Ty::Bool),
            Op::Shr { width, .. } => (vec![Ty::int(width)], Ty::int(width)),
            Op::Ltu { width } => (vec![Ty::int(width); 2], Ty::Bool),
            Op::Select { width } => (
                vec![Ty::Bool, Ty::int(width), Ty::int(width)],
                Ty::int(width),
            ),
            Op::Trunc { src, dst } | Op::Zext { src, dst } => (vec![Ty::int(src)], Ty::int(dst)),
        }
    }

    /// `Op.valid` in Lean.
    fn valid(self) -> bool {
        match self {
            Op::Shr { width, k } => k < width.bits(),
            Op::Trunc { src, dst } => dst.bits() < src.bits(),
            Op::Zext { src, dst } => src.bits() < dst.bits(),
            _ => true,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase", deny_unknown_fields)]
pub enum Operand {
    Reg(usize),
    Imm(Hex),
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Instr {
    pub op: Op,
    pub args: Vec<Operand>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Program {
    pub format: String,
    pub version: u32,
    pub inputs: Vec<Ty>,
    pub body: Vec<Instr>,
    pub outputs: Vec<usize>,
}

/// Why `wellTyped` rejects a program.
#[derive(Debug, PartialEq, Eq)]
pub enum TypeError {
    InvalidOp {
        instr: usize,
        op: Op,
    },
    Arity {
        instr: usize,
        expected: usize,
        found: usize,
    },
    UndefinedReg {
        instr: usize,
        reg: usize,
    },
    RegType {
        instr: usize,
        reg: usize,
        expected: Ty,
        found: Ty,
    },
    ImmTooWide {
        instr: usize,
        value: u64,
        ty: Ty,
    },
    UndefinedOutput {
        reg: usize,
    },
}

impl fmt::Display for TypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TypeError::InvalidOp { instr, op } => write!(f, "instruction {instr}: invalid {op:?}"),
            TypeError::Arity {
                instr,
                expected,
                found,
            } => {
                write!(
                    f,
                    "instruction {instr}: expected {expected} operands, found {found}"
                )
            }
            TypeError::UndefinedReg { instr, reg } => {
                write!(f, "instruction {instr}: r{reg} is not defined yet")
            }
            TypeError::RegType {
                instr,
                reg,
                expected,
                found,
            } => write!(
                f,
                "instruction {instr}: r{reg} has type {}, expected {}",
                found.rust(),
                expected.rust()
            ),
            TypeError::ImmTooWide { instr, value, ty } => {
                write!(
                    f,
                    "instruction {instr}: immediate {value:#x} does not fit {}",
                    ty.rust()
                )
            }
            TypeError::UndefinedOutput { reg } => write!(f, "output r{reg} is not defined"),
        }
    }
}

fn fits(value: u64, ty: Ty) -> bool {
    ty.bits() == 64 || value < 1 << ty.bits()
}

impl Program {
    /// The type of every register, or the first rule of `wellTyped` the program breaks.
    pub fn check(&self) -> Result<Vec<Ty>, TypeError> {
        let mut regs = self.inputs.clone();
        for (instr, ins) in self.body.iter().enumerate() {
            if !ins.op.valid() {
                return Err(TypeError::InvalidOp { instr, op: ins.op });
            }
            let (arg_tys, out) = ins.op.sig();
            if arg_tys.len() != ins.args.len() {
                return Err(TypeError::Arity {
                    instr,
                    expected: arg_tys.len(),
                    found: ins.args.len(),
                });
            }
            for (&expected, &arg) in arg_tys.iter().zip(&ins.args) {
                match arg {
                    Operand::Reg(reg) => {
                        let found = *regs
                            .get(reg)
                            .ok_or(TypeError::UndefinedReg { instr, reg })?;
                        if found != expected {
                            return Err(TypeError::RegType {
                                instr,
                                reg,
                                expected,
                                found,
                            });
                        }
                    }
                    Operand::Imm(Hex(value)) if !fits(value, expected) => {
                        return Err(TypeError::ImmTooWide {
                            instr,
                            value,
                            ty: expected,
                        });
                    }
                    Operand::Imm(_) => {}
                }
            }
            regs.push(out);
        }
        match self.outputs.iter().find(|&&reg| reg >= regs.len()) {
            Some(&reg) => Err(TypeError::UndefinedOutput { reg }),
            None => Ok(regs),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unary(t: Ty, op: Op, args: &[Operand]) -> Program {
        Program {
            format: FORMAT.into(),
            version: VERSION,
            inputs: vec![t],
            body: vec![Instr {
                op,
                args: args.to_vec(),
            }],
            outputs: vec![1],
        }
    }

    use Operand::{Imm, Reg};
    use Width::{W32, W64};

    #[test]
    fn wide_word_ops_match_their_manifest_signatures() {
        for (name, result) in [
            ("mulHi64", Ty::U64),
            ("addCarry64", Ty::Bool),
            ("subBorrow64", Ty::Bool),
        ] {
            let op: Op = serde_json::from_str(&format!(r#"{{"kind":"{name}"}}"#)).unwrap();
            let good = unary(Ty::U64, op, &[Reg(0), Imm(Hex(u64::MAX))]);
            assert_eq!(good.check().unwrap(), [Ty::U64, result]);
            let bad = unary(Ty::U32, op, &[Reg(0), Imm(Hex(1))]);
            assert!(matches!(bad.check(), Err(TypeError::RegType { .. })));
        }
    }

    // The `example`s of `StarkFieldGen/IR/Check.lean`, in order.
    #[test]
    fn check_agrees_with_the_lean_examples() {
        let cases = [
            (
                unary(Ty::U64, Op::Shr { width: W64, k: 63 }, &[Reg(0)]),
                true,
            ),
            (
                unary(Ty::U64, Op::Shr { width: W64, k: 64 }, &[Reg(0)]),
                false,
            ),
            (
                unary(Ty::U32, Op::Trunc { src: W32, dst: W32 }, &[Reg(0)]),
                false,
            ),
            (
                unary(Ty::U32, Op::Zext { src: W64, dst: W32 }, &[Reg(0)]),
                false,
            ),
            (
                unary(Ty::U32, Op::Add { width: W64 }, &[Reg(0), Reg(0)]),
                false,
            ),
            (
                unary(
                    Ty::U32,
                    Op::Add { width: W32 },
                    &[Reg(0), Imm(Hex(0xffff_ffff))],
                ),
                true,
            ),
            (
                unary(
                    Ty::U32,
                    Op::Add { width: W32 },
                    &[Reg(0), Imm(Hex(0x1_0000_0000))],
                ),
                false,
            ),
            (
                unary(Ty::U32, Op::Add { width: W32 }, &[Reg(0), Reg(1)]),
                false,
            ),
            (unary(Ty::U32, Op::Add { width: W32 }, &[Reg(0)]), false),
            (
                unary(
                    Ty::U32,
                    Op::Select { width: W32 },
                    &[Reg(0), Reg(0), Reg(0)],
                ),
                false,
            ),
            (
                Program {
                    body: vec![],
                    ..unary(Ty::U32, Op::MulWide {}, &[])
                },
                false,
            ),
        ];
        for (i, (prog, well_typed)) in cases.iter().enumerate() {
            assert_eq!(
                prog.check().is_ok(),
                *well_typed,
                "case {i}: {:?}",
                prog.check()
            );
        }
    }

    #[test]
    fn bool_immediates_must_be_zero_or_one() {
        let sel = |c| {
            unary(
                Ty::U32,
                Op::Select { width: W32 },
                &[Imm(Hex(c)), Reg(0), Reg(0)],
            )
        };
        assert!(sel(1).check().is_ok());
        assert!(sel(2).check().is_err());
    }

    #[test]
    fn hex_accepts_only_the_canonical_form() {
        let parse = |s: &str| Hex::try_from(s.to_string());
        assert_eq!(parse("0x0"), Ok(Hex(0)));
        assert_eq!(parse("0x78000001"), Ok(Hex(0x7800_0001)));
        assert_eq!(parse("0xffffffffffffffff"), Ok(Hex(u64::MAX)));
        for bad in [
            "78000001",
            "0x",
            "0x00",
            "0x01",
            "0xFF",
            "0x1_0",
            "0x10000000000000000",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn unknown_fields_are_rejected() {
        let op = |s| serde_json::from_str::<Op>(s);
        assert!(op(r#"{"kind":"shr","width":64,"k":32}"#).is_ok());
        assert!(op(r#"{"kind":"shr","width":64,"k":32,"x":1}"#).is_err());
        assert!(op(r#"{"kind":"mulWide","width":64}"#).is_err());
        assert!(op(r#"{"kind":"div","width":64}"#).is_err());
        assert!(serde_json::from_str::<Operand>(r#"{"reg":1,"imm":"0x0"}"#).is_err());
    }
}
