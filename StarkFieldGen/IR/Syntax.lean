/-!
# SimdIR syntax

A program is a straight-line list of instructions in SSA form. Registers are numbered in
definition order: the program inputs take `r0, …, r(n-1)`, and instruction `j` writes
`r(n+j)`. Every instruction has exactly one result, so the printer emits one `let` per
instruction. `docs/SIMDIR.md` lists each operation with its Rust template.
-/

namespace StarkFieldGen.IR

inductive Width where
  | w32
  | w64
  deriving DecidableEq, Repr

def Width.bits : Width → Nat
  | .w32 => 32
  | .w64 => 64

/-- Register type. A `bool` holds `0` or `1`. -/
inductive Ty where
  | bool
  | int (w : Width)
  deriving DecidableEq, Repr

@[match_pattern] abbrev Ty.u32 : Ty := .int .w32
@[match_pattern] abbrev Ty.u64 : Ty := .int .w64

def Ty.bits : Ty → Nat
  | .bool => 1
  | .int w => w.bits

inductive Op where
  | add (w : Width)
  | sub (w : Width)
  | mul (w : Width)
  | mulWide
  /-- The high half of a 64 × 64-bit unsigned product. Use `.mul .w64` for its low half. -/
  | mulHi64
  | addCarry64
  | subBorrow64
  | and (w : Width)
  /-- Logical right shift by the constant `k`, which is not an operand. -/
  | shr (w : Width) (k : Nat)
  | ltu (w : Width)
  /-- `select c x y` is `x` when `c` is true, else `y`. -/
  | select (w : Width)
  | trunc (src dst : Width)
  | zext (src dst : Width)
  deriving DecidableEq, Repr

inductive Operand where
  | reg (i : Nat)
  | imm (v : Nat)
  deriving DecidableEq, Repr

structure Instr where
  op : Op
  args : List Operand
  deriving DecidableEq, Repr

structure Program where
  inputs : List Ty
  body : List Instr
  /-- Registers returned, in order. -/
  outputs : List Nat
  deriving DecidableEq, Repr

def Op.sig : Op → List Ty × Ty
  | .add w | .sub w | .mul w | .and w => ([.int w, .int w], .int w)
  | .mulWide => ([.u32, .u32], .u64)
  | .mulHi64 => ([.u64, .u64], .u64)
  | .addCarry64 | .subBorrow64 => ([.u64, .u64], .bool)
  | .shr w _ => ([.int w], .int w)
  | .ltu w => ([.int w, .int w], .bool)
  | .select w => ([.bool, .int w, .int w], .int w)
  | .trunc src dst | .zext src dst => ([.int src], .int dst)

def Op.outTy (op : Op) : Ty := op.sig.2

end StarkFieldGen.IR
