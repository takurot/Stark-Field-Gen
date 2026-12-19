import StarkFieldGen.Field.GoldilocksScalar

namespace StarkFieldGen.Goldilocks

/-- Goldilocks scalar recipes identify the exact storage-level operations proved here. -/
inductive ScalarKind where
  | add | sub | neg | double | mul | square | halve | asCanonicalU64
  | expU64 | tryInverse | fromInt | fromChecked | fromUnchecked
  deriving DecidableEq, Repr

def ScalarKind.name : ScalarKind → String
  | .add => "add"
  | .sub => "sub"
  | .neg => "neg"
  | .double => "double"
  | .mul => "mul"
  | .square => "square"
  | .halve => "halve"
  | .asCanonicalU64 => "as_canonical_u64"
  | .expU64 => "exp_u64"
  | .tryInverse => "try_inverse"
  | .fromInt => "from_int"
  | .fromChecked => "from_checked"
  | .fromUnchecked => "from_unchecked"

private def unary (f : ℕ → ℕ) (spec : ZMod p → ZMod p) : Prop :=
  ∀ a, a ∈ V → f a ∈ V ∧ interp (f a) = spec (interp a)

private def binary (f : ℕ → ℕ → ℕ) (spec : ZMod p → ZMod p → ZMod p) : Prop :=
  ∀ a b, a ∈ V → b ∈ V → f a b ∈ V ∧ interp (f a b) = spec (interp a) (interp b)

def ScalarKind.Correct : ScalarKind → Prop
  | .add => binary Goldilocks.add (· + ·)
  | .sub => binary Goldilocks.sub (· - ·)
  | .neg => unary Goldilocks.neg (- ·)
  | .double => unary Goldilocks.double (fun a => a + a)
  | .mul => binary Goldilocks.mul (· * ·) ∧ ∀ a b, a ∈ V → b ∈ V →
      a * b < 2 ^ 128 ∧ (a * b / radix) % limb * epsilon < radix
  | .square => unary Goldilocks.square (· ^ (2 : ℕ))
  | .halve => unary Goldilocks.halve (· * (2 : ZMod p)⁻¹)
  | .asCanonicalU64 =>
    ∀ a, a ∈ V → canonical a < p ∧ canonical a = (interp a).val
  | .expU64 => ∀ a, a ∈ V → ∀ e : UInt64,
    Goldilocks.expU64 a e ∈ V ∧ interp (Goldilocks.expU64 a e) = interp a ^ e.toNat
  | .tryInverse => ∀ a, a ∈ V →
    (Goldilocks.tryInverse a = none ↔ interp a = 0) ∧
      ∀ c, Goldilocks.tryInverse a = some c → c ∈ V ∧ interp c = (interp a)⁻¹
  | .fromInt => ∀ n : ℤ, Goldilocks.fromInt n ∈ V ∧ interp (Goldilocks.fromInt n) = (n : ZMod p)
  | .fromChecked => ∀ signed width n,
    ((∃ c, Goldilocks.fromChecked signed width n = some c) ↔ Monty.checkedRange p signed width n = true) ∧
      ∀ c, Goldilocks.fromChecked signed width n = some c → c ∈ V ∧ interp c = (n : ZMod p)
  | .fromUnchecked => ∀ signed width n (h : uncheckedRange signed width n),
    Goldilocks.fromUnchecked h ∈ V ∧ interp (Goldilocks.fromUnchecked h) = (n : ZMod p)

theorem ScalarKind.correct : ∀ kind : ScalarKind, kind.Correct
  | .add => fun _ _ => add_correct
  | .sub => fun _ _ => sub_correct
  | .neg => fun _ => neg_correct
  | .double => fun _ => double_correct
  | .mul => ⟨fun _ _ => mul_correct, fun a b ha hb =>
      ⟨mul_product_fits ha hb, limb_product_fits (a * b / radix)⟩⟩
  | .square => fun _ => square_correct
  | .halve => fun _ => halve_correct
  | .asCanonicalU64 => fun _ => canonical_correct
  | .expU64 => fun _ => expU64_correct
  | .tryInverse => fun _ ha => ⟨tryInverse_none_iff ha, fun _ => tryInverse_correct ha⟩
  | .fromInt => fromInt_correct
  | .fromChecked => fun s w n => ⟨fromChecked_accepts_iff s w n, fun _ => fromChecked_correct⟩
  | .fromUnchecked => fun _ _ _ => fromUnchecked_correct

end StarkFieldGen.Goldilocks
