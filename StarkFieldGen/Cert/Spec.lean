import StarkFieldGen.IR.Semantics
import StarkFieldGen.IR.Check
import StarkFieldGen.Field.Monty
import StarkFieldGen.Cert.ScalarRecipe
import StarkFieldGen.Cert.PackedRecipe
import StarkFieldGen.Cert.NonCanonicalRecipe
import StarkFieldGen.Cert.GoldilocksScalarRecipe

/-!
# Required statements for certificates

`Required p rep backend op prog` is the statement a certificate must prove about `prog`
(SPEC §4.3). It is fixed here per operation kind, so a certificate cannot weaken it. The only
hypotheses are `V p` membership of the inputs (SPEC §4.1).

Besides the value statements, `Required` fixes the checked signature of `prog`. Otherwise a
program that appends `zext32_64` to the correct result and returns a `u64` would satisfy the
value statements, because `eval` returns plain `Nat`s.
-/

namespace StarkFieldGen

open IR Monty

/-- Checked input and output types of `prog`, or `none` if it is ill-typed. -/
def IR.Program.sig? (prog : Program) : Option (List Ty × List Ty) := do
  let ctx ← checkBody prog.inputs prog.body
  let outs ← prog.outputs.mapM (ctx[·]?)
  pure (prog.inputs, outs)

inductive Rep where
  | monty | nonCanonical
  deriving DecidableEq, Repr

/-- Validated parameters of a representation. A certificate carries them, so its modulus meets the
side conditions of its representation. For Montgomery these rule out a degenerate `p` such as
`0`, for which `V p` is empty and `Required` would hold vacuously. -/
abbrev RepParams : Rep → ℕ → Type
  | .monty, p => {mu : ℕ // Monty.Params p mu}
  | .nonCanonical, p => PLift (p = Mersenne31.p ∨ p = Goldilocks.p)

inductive Backend where
  | scalar | avx2 | avx512 | neon
  deriving DecidableEq, Repr

inductive OpKind where
  | add | sub | neg | double | mul | square | halve | asCanonicalU32
  | scalarRecipe (kind : ScalarRecipeKind)
  | packedRecipe (kind : PackedRecipeKind)
  | mersenneScalar (kind : Mersenne31.ScalarKind)
  | goldilocksScalar (kind : Goldilocks.ScalarKind)
  | goldilocksPacked (kind : PackedRecipeKind)
  | mersennePacked (kind : PackedRecipeKind)
  deriving DecidableEq, Repr

inductive CertifiedCode where
  | straightLine (program : Program)
  | mersenneScalar (kind : Mersenne31.ScalarKind)
  | goldilocksScalar (kind : Goldilocks.ScalarKind)
  | goldilocksPacked (kind : PackedRecipeKind)
  | mersennePacked (kind : PackedRecipeKind)
  | scalarRecipe (code : ScalarRecipe)
  | avx2Recipe (code : PackedRecipe)
  | avx512Recipe (code : PackedRecipe)
  | neonRecipe (code : PackedRecipe)

instance : Coe Program CertifiedCode where
  coe := .straightLine

private def Unary (p : ℕ) (prog : Program) (f : ZMod p → ZMod p) : Prop :=
  wellTyped prog = true ∧ prog.sig? = some ([.u32], [.u32]) ∧
  ∀ a, a ∈ V p →
    ∃ c, eval prog [a] = some [c] ∧ c ∈ V p ∧ interp p c = f (interp p a)

private def Binary (p : ℕ) (prog : Program) (f : ZMod p → ZMod p → ZMod p) : Prop :=
  wellTyped prog = true ∧ prog.sig? = some ([.u32, .u32], [.u32]) ∧
  ∀ a b, a ∈ V p → b ∈ V p →
    ∃ c, eval prog [a, b] = some [c] ∧ c ∈ V p ∧ interp p c = f (interp p a) (interp p b)

def Required (p : ℕ) : Rep → Backend → OpKind → CertifiedCode → Prop
  | .monty, .scalar, .add, .straightLine prog => Binary p prog (· + ·)
  | .monty, .scalar, .sub, .straightLine prog => Binary p prog (· - ·)
  | .monty, .scalar, .neg, .straightLine prog => Unary p prog (- ·)
  | .monty, .scalar, .double, .straightLine prog => Unary p prog (fun a => a + a)
  | .monty, .scalar, .mul, .straightLine prog => Binary p prog (· * ·)
  | .monty, .scalar, .square, .straightLine prog => Unary p prog (· ^ (2 : ℕ))
  | .monty, .scalar, .halve, .straightLine prog => Unary p prog (· * (2 : ZMod p)⁻¹)
  | .monty, .scalar, .asCanonicalU32, .straightLine prog =>
    wellTyped prog = true ∧ prog.sig? = some ([.u32], [.u32]) ∧
    ∀ a, a ∈ V p → ∃ c, eval prog [a] = some [c] ∧ c < p ∧ c = (interp p a).val
  | .monty, .scalar, .scalarRecipe kind, .scalarRecipe code => code.Correct p kind
  | .monty, .avx2, .packedRecipe kind, .avx2Recipe code => code.Avx2Correct p kind
  | .monty, .avx512, .packedRecipe kind, .avx512Recipe code => code.Avx512Correct p kind
  | .monty, .neon, .packedRecipe kind, .neonRecipe code => code.NeonCorrect p kind
  | .nonCanonical, .scalar, .mersenneScalar kind, .mersenneScalar code =>
    p = Mersenne31.p ∧ code = kind ∧ kind.Correct
  | .nonCanonical, .scalar, .goldilocksScalar kind, .goldilocksScalar code =>
    p = Goldilocks.p ∧ code = kind ∧ kind.Correct
  | .nonCanonical, .avx2, .goldilocksPacked kind, .goldilocksPacked code =>
    p = Goldilocks.p ∧ code = kind ∧ goldilocksAvx2Correct kind
  | .nonCanonical, .avx2, .mersennePacked kind, .mersennePacked code =>
    p = Mersenne31.p ∧ code = kind ∧ mersenneAvx2Correct kind
  | .nonCanonical, .avx512, .mersennePacked kind, .mersennePacked code =>
    p = Mersenne31.p ∧ code = kind ∧ mersenneAvx512Correct kind
  | .nonCanonical, .neon, .mersennePacked kind, .mersennePacked code =>
    p = Mersenne31.p ∧ code = kind ∧ mersenneNeonCorrect kind
  | .nonCanonical, .neon, .goldilocksPacked kind, .goldilocksPacked code =>
    p = Goldilocks.p ∧ code = kind ∧ goldilocksNeonCorrect kind

  | .nonCanonical, .avx512, .goldilocksPacked kind, .goldilocksPacked code =>
    p = Goldilocks.p ∧ code = kind ∧ goldilocksAvx512Correct kind
  | _, _, _, _ => False

end StarkFieldGen
