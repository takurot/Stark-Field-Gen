import StarkFieldGen.IR.Syntax

/-!
# SimdIR type checker

`wellTyped` accepts exactly the programs whose every instruction has a Rust template that
computes the same value as `Op.apply` followed by the output mask. It rejects shifts by the
full width or more, `trunc`/`zext` that do not change the width, immediates that do not fit
their operand type, operands of the wrong type, reads of undefined registers, and arity
mismatches.
-/

namespace StarkFieldGen.IR

def Op.valid : Op → Bool
  | .shr w k => k < w.bits
  | .trunc src dst => dst.bits < src.bits
  | .zext src dst => src.bits < dst.bits
  | _ => true

def Operand.hasTy (ctx : List Ty) (t : Ty) : Operand → Bool
  | .reg i => ctx[i]? == some t
  | .imm v => decide (v < 2 ^ t.bits)

def argsHaveTys (ctx : List Ty) : List Ty → List Operand → Bool
  | [], [] => true
  | t :: ts, a :: as => a.hasTy ctx t && argsHaveTys ctx ts as
  | _, _ => false

/-- Result type of `ins` in register context `ctx`, or `none` if it is ill-typed. -/
def Instr.check (ctx : List Ty) (ins : Instr) : Option Ty :=
  if ins.op.valid && argsHaveTys ctx ins.op.sig.1 ins.args then some ins.op.outTy else none

/-- Types of the full register file, or `none` if some instruction is ill-typed. -/
def checkBody (ctx : List Ty) : List Instr → Option (List Ty)
  | [] => some ctx
  | ins :: rest => do
    let t ← ins.check ctx
    checkBody (ctx ++ [t]) rest

def wellTyped (prog : Program) : Bool :=
  match checkBody prog.inputs prog.body with
  | some ctx => prog.outputs.all (· < ctx.length)
  | none => false

section Examples

private def unary (t : Ty) (ins : Instr) : Program :=
  { inputs := [t], body := [ins], outputs := [1] }

example : wellTyped (unary .u64 ⟨.shr .w64 63, [.reg 0]⟩) = true := by decide
example : wellTyped (unary .u64 ⟨.shr .w64 64, [.reg 0]⟩) = false := by decide
example : wellTyped (unary .u32 ⟨.trunc .w32 .w32, [.reg 0]⟩) = false := by decide
example : wellTyped (unary .u32 ⟨.zext .w64 .w32, [.reg 0]⟩) = false := by decide
example : wellTyped (unary .u32 ⟨.add .w64, [.reg 0, .reg 0]⟩) = false := by decide
example : wellTyped (unary .u32 ⟨.add .w32, [.reg 0, .imm 0xffffffff]⟩) = true := by decide
example : wellTyped (unary .u32 ⟨.add .w32, [.reg 0, .imm 0x100000000]⟩) = false := by decide
example : wellTyped (unary .u32 ⟨.add .w32, [.reg 0, .reg 1]⟩) = false := by decide
example : wellTyped (unary .u32 ⟨.add .w32, [.reg 0]⟩) = false := by decide
example : wellTyped (unary .u32 ⟨.select .w32, [.reg 0, .reg 0, .reg 0]⟩) = false := by decide
example : wellTyped { inputs := [.u32], body := [], outputs := [1] } = false := by decide

end Examples

end StarkFieldGen.IR
