import StarkFieldGen.Field.Mersenne31Scalar

namespace StarkFieldGen.Mersenne31

/-- Mersenne31 scalar recipes identify the exact storage-level operations proved here. -/
inductive ScalarKind where
  | add | sub | neg | double | mul | square | halve | asCanonicalU32 | asCanonicalU64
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
  | .asCanonicalU32 => "as_canonical_u32"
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
  | .add => binary add (· + ·) ∧ ∀ a b, a ∈ V → b ∈ V → a + b < 2 ^ 32
  | .sub => binary sub (· - ·) ∧ ∀ a, a ∈ V → a + p < 2 ^ 32
  | .neg => unary neg (- ·)
  | .double => unary double (fun a => a + a)
  | .mul => binary mul (· * ·) ∧ ∀ a b, a ∈ V → b ∈ V →
      a * b < 2 ^ 64 ∧ (a * b) % radix + (a * b) / radix ≤ 2 * p
  | .square => unary square (· ^ (2 : ℕ))
  | .halve => unary halve (· * (2 : ZMod p)⁻¹)
  | .asCanonicalU32 | .asCanonicalU64 =>
    ∀ a, a ∈ V → canonical a < p ∧ canonical a = (interp a).val
  | .expU64 => ∀ a, a ∈ V → ∀ e : UInt64,
    expU64 a e ∈ V ∧ interp (expU64 a e) = interp a ^ e.toNat
  | .tryInverse => ∀ a, a ∈ V →
    (tryInverse a = none ↔ interp a = 0) ∧
      ∀ c, tryInverse a = some c → c ∈ V ∧ interp c = (interp a)⁻¹
  | .fromInt => ∀ n : ℤ, fromInt n ∈ V ∧ interp (fromInt n) = (n : ZMod p)
  | .fromChecked => ∀ signed width n,
    ((∃ c, fromChecked signed width n = some c) ↔ Monty.checkedRange p signed width n = true) ∧
      ∀ c, fromChecked signed width n = some c → c ∈ V ∧ interp c = (n : ZMod p)
  | .fromUnchecked => ∀ signed width n (h : uncheckedRange signed width n),
    fromUnchecked h ∈ V ∧ interp (fromUnchecked h) = (n : ZMod p)

theorem ScalarKind.correct : ∀ kind : ScalarKind, kind.Correct
  | .add => ⟨fun _ _ => add_correct, fun _ _ => add_fits_u32⟩
  | .sub => ⟨fun _ _ => sub_correct, fun _ => sub_fits_u32⟩
  | .neg => fun _ => neg_correct
  | .double => fun _ => double_correct
  | .mul => ⟨fun _ _ => mul_correct, fun _ _ ha hb =>
      ⟨mul_product_fits_u64 ha hb, mul_fold_fits_u32 ha hb⟩⟩
  | .square => fun _ => square_correct
  | .halve => fun _ => halve_correct
  | .asCanonicalU32 | .asCanonicalU64 => fun _ => canonical_correct
  | .expU64 => fun _ => expU64_correct
  | .tryInverse => fun _ ha => ⟨tryInverse_none_iff ha, fun _ => tryInverse_correct ha⟩
  | .fromInt => fromInt_correct
  | .fromChecked => fun s w n => ⟨fromChecked_accepts_iff s w n, fun _ => fromChecked_correct⟩
  | .fromUnchecked => fun _ _ _ => fromUnchecked_correct

end StarkFieldGen.Mersenne31
