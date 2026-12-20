import StarkFieldGen.IR.Syntax

namespace StarkFieldGen.IR

/-- Instruction forms accepted as input to the syntactic timing check. Control flow and
memory operations can be inspected here without adding them to the executable SimdIR. -/
inductive CandidateInstr where
  | instruction (instr : Instr)
  | branch (condition : Operand)
  | load (address : Operand)
  | store (address value : Operand)
  | divide (dividend divisor : Operand)

private def Operand.isImmediate : Operand → Bool
  | .imm _ => true
  | .reg _ => false

private def Op.isFixedTime : Op → Bool
  | .add _ | .sub _ | .mul _ | .mulWide | .mulHi64 | .addCarry64 | .subBorrow64
  | .and _ | .shr _ _ | .ltu _ | .select _ | .trunc _ _ | .zext _ _ => true

def CandidateInstr.isConstantTime : CandidateInstr → Bool
  | .instruction instr => instr.op.isFixedTime
  | .branch condition => condition.isImmediate
  | .load address | .store address _ => address.isImmediate
  | .divide _ _ => false

def checkConstantTime (body : List CandidateInstr) : Bool :=
  body.all CandidateInstr.isConstantTime

def Program.isConstantTime (prog : Program) : Bool :=
  checkConstantTime (prog.body.map .instruction)

theorem Program.isConstantTime_eq_true (prog : Program) : prog.isConstantTime = true := by
  unfold Program.isConstantTime checkConstantTime
  induction prog.body with
  | nil => rfl
  | cons instr rest ih =>
    have fixedTime : instr.op.isFixedTime = true := by cases instr.op <;> rfl
    simp [CandidateInstr.isConstantTime, fixedTime, ih]

section Examples

private def selectInstruction : CandidateInstr :=
  .instruction ⟨.select .w32, [.reg 0, .reg 1, .reg 2]⟩

example : checkConstantTime [selectInstruction] = true := by decide

example : checkConstantTime [selectInstruction, .branch (.reg 0)] = false := by decide

example : checkConstantTime [.branch (.imm 1), .store (.imm 0) (.reg 0)] = true := by decide

example : checkConstantTime [.load (.reg 0)] = false := by decide

example : checkConstantTime [.store (.reg 0) (.imm 1)] = false := by decide

example : checkConstantTime [.divide (.reg 0) (.imm 2)] = false := by decide

end Examples

end StarkFieldGen.IR
