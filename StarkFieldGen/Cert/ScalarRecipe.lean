import StarkFieldGen.Ops.MontyPower
import StarkFieldGen.Ops.MontyConvert

namespace StarkFieldGen

open Monty

/-- Scalar programs whose control flow or integer widths extend beyond straight-line word IR. -/
inductive ScalarRecipeKind where
  | expU64 | tryInverse | fromInt | fromChecked | fromUnchecked | asCanonicalU64
  deriving DecidableEq, Repr

structure ScalarRecipe where
  kind : ScalarRecipeKind
  p : ℕ
  mu : ℕ

def ScalarRecipeKind.name : ScalarRecipeKind → String
  | .expU64 => "exp_u64"
  | .tryInverse => "try_inverse"
  | .fromInt => "from_int"
  | .fromChecked => "from_checked"
  | .fromUnchecked => "from_unchecked"
  | .asCanonicalU64 => "as_canonical_u64"

def ScalarRecipe.Correct (p : ℕ) (kind : ScalarRecipeKind) (code : ScalarRecipe) : Prop :=
  code.kind = kind ∧ code.p = p ∧
    match kind with
    | .expU64 => ∀ a, a ∈ V p → ∀ e : UInt64,
        let c := expU64 code.p code.mu a e
        c ∈ V p ∧ interp p c = interp p a ^ e.toNat
    | .tryInverse => ∀ a, a ∈ V p →
        let result := tryInverse code.p code.mu a
        (result = none ↔ interp p a = 0) ∧
          ∀ c, result = some c → c ∈ V p ∧ interp p c = (interp p a)⁻¹
    | .fromInt => ∀ n : ℤ,
        let c := fromInt code.p n
        c ∈ V p ∧ interp p c = (n : ZMod p)
    | .fromChecked => ∀ signed width n,
        let result := fromChecked code.p signed width n
        ((∃ c, result = some c) ↔ checkedRange p signed width n = true) ∧
          ∀ c, result = some c → c ∈ V p ∧ interp p c = (n : ZMod p)
    | .fromUnchecked => ∀ signed width n (hn : uncheckedRange signed width n),
        let c := fromUnchecked code.p hn
        c ∈ V p ∧ interp p c = (n : ZMod p)
    | .asCanonicalU64 => ∀ a, a ∈ V p →
        ∃ c, IR.eval (canonicalProg code.p code.mu) [a] = some [c] ∧
          (UInt64.ofNat c).toNat = (interp p a).val

theorem scalarRecipe_correct {p mu : ℕ} (h : Params p mu) (kind : ScalarRecipeKind) :
    ScalarRecipe.Correct p kind ⟨kind, p, mu⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  cases kind with
  | expU64 => exact fun _ ha e => expU64_correct h ha e
  | tryInverse =>
    exact fun _ ha => ⟨tryInverse_none_iff h ha, fun _ hc => tryInverse_correct h ha hc⟩
  | fromInt => exact fun n => (fromInt_correct h n).2
  | fromChecked =>
    exact fun s w n => ⟨fromChecked_accepts_iff p s w n, fun _ hc => fromChecked_correct h hc⟩
  | fromUnchecked => exact fun _ _ _ hn => fromUnchecked_correct h hn
  | asCanonicalU64 =>
    intro a ha
    obtain ⟨c, he, _, h64⟩ := canonical_widths h ha
    exact ⟨c, he, h64⟩

end StarkFieldGen
