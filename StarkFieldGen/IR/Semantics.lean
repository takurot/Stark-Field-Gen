import StarkFieldGen.IR.Syntax

/-!
# SimdIR semantics

Values are `Nat`s. Each operation computes an exact result and the evaluator masks it to the
output width, which is where wrapping and truncation happen. On a well-typed program every
register therefore holds a value below `2 ^ bits` of its type, matching the Rust value the
printer produces. This evaluator is the executable reference the generated crate is tested
against.
-/

namespace StarkFieldGen.IR

/-- Unmasked result, or `none` on an arity mismatch. -/
def Op.apply : Op → List Nat → Option Nat
  | .add _, [x, y] => some (x + y)
  | .sub w, [x, y] => some (x + 2 ^ w.bits - y)
  | .mul _, [x, y] => some (x * y)
  | .mulWide, [x, y] => some (x * y)
  | .mulHi64, [x, y] => some ((x * y) / 2 ^ 64)
  | .addCarry64, [x, y] => some (if 2 ^ 64 ≤ x + y then 1 else 0)
  | .subBorrow64, [x, y] => some (if x < y then 1 else 0)
  | .and _, [x, y] => some (x &&& y)
  | .shr _ k, [x] => some (x >>> k)
  | .ltu _, [x, y] => some (if x < y then 1 else 0)
  | .select _, [c, x, y] => some (if c = 1 then x else y)
  | .trunc _ _, [x] => some x
  | .zext _ _, [x] => some x
  | _, _ => none

def Operand.read (regs : List Nat) : Operand → Option Nat
  | .reg i => regs[i]?
  | .imm v => some v

def Instr.eval (regs : List Nat) (ins : Instr) : Option Nat := do
  let xs ← ins.args.mapM (Operand.read regs)
  let r ← ins.op.apply xs
  pure (r % 2 ^ ins.op.outTy.bits)

/-- Runs the body from the given registers and returns the full register file. -/
def execBody (regs : List Nat) : List Instr → Option (List Nat)
  | [] => some regs
  | ins :: rest => do
    let v ← ins.eval regs
    execBody (regs ++ [v]) rest

def inputsFit : List Ty → List Nat → Bool
  | [], [] => true
  | t :: ts, v :: vs => decide (v < 2 ^ t.bits) && inputsFit ts vs
  | _, _ => false

/-- Program outputs, or `none` when the inputs do not match the declared input types. -/
def eval (prog : Program) (inputs : List Nat) : Option (List Nat) :=
  if inputsFit prog.inputs inputs then do
    let regs ← execBody inputs prog.body
    prog.outputs.mapM (regs[·]?)
  else none

section Examples

private def unary (t : Ty) (ins : Instr) : Program :=
  { inputs := [t], body := [ins], outputs := [1] }

example : eval (unary .u32 ⟨.add .w32, [.reg 0, .imm 1]⟩) [0xffffffff] = some [0] := by decide
example : eval (unary .u32 ⟨.sub .w32, [.imm 0, .reg 0]⟩) [1] = some [0xffffffff] := by decide
example : eval (unary .u32 ⟨.mulWide, [.reg 0, .reg 0]⟩) [0xffffffff] =
    some [0xfffffffe00000001] := by decide
example : eval (unary .u64 ⟨.trunc .w64 .w32, [.reg 0]⟩) [0x123456789] = some [0x23456789] := by
  decide
example : eval (unary .u64 ⟨.shr .w64 32, [.reg 0]⟩) [0x123456789] = some [1] := by decide
example : eval (unary .u32 ⟨.add .w32, [.reg 0, .reg 0]⟩) [0x100000000] = none := by decide
example : eval (unary .u32 ⟨.add .w32, [.reg 0, .reg 0]⟩) [1, 2] = none := by decide
example : eval (unary .u32 ⟨.add .w32, [.reg 0]⟩) [1] = none := by decide

example : Instr.eval [0xffffffffffffffff, 0xffffffffffffffff]
    ⟨.mulHi64, [.reg 0, .reg 1]⟩ = some 0xfffffffffffffffe := by decide
example : Instr.eval [0xffffffffffffffff, 1]
    ⟨.addCarry64, [.reg 0, .reg 1]⟩ = some 1 := by decide
example : Instr.eval [0xffffffffffffffff, 0]
    ⟨.addCarry64, [.reg 0, .reg 1]⟩ = some 0 := by decide
example : Instr.eval [0, 1] ⟨.subBorrow64, [.reg 0, .reg 1]⟩ = some 1 := by decide

end Examples

end StarkFieldGen.IR
