import StarkFieldGen.Ops.MontyMul
import Mathlib.FieldTheory.Finite.Basic

namespace StarkFieldGen.Monty

private def expLoop (p mu : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => R % p
  | fuel + 1, a, e =>
    let acc := expLoop p mu fuel (montyRef p mu a a) (e / 2)
    if e % 2 = 0 then acc else montyRef p mu acc a

def expU64 (p mu a : ℕ) (e : UInt64) : ℕ := expLoop p mu 64 a e.toNat

private theorem expLoop_correct {p mu : ℕ} (h : Params p mu) :
    ∀ fuel a e : ℕ, a ∈ V p → e < 2 ^ fuel →
      expLoop p mu fuel a e ∈ V p ∧ interp p (expLoop p mu fuel a e) = interp p a ^ e
  | 0, a, e, _, he => by
    rw [Nat.pow_zero] at he
    have hz : e = 0 := by omega
    exact ⟨Nat.mod_lt R h.prime.pos, by
      rw [hz, pow_zero]
      simp [expLoop, interp, ZMod.natCast_mod, R_mul_inv h.odd]⟩
  | fuel + 1, a, e, ha, he => by
    have hb := montyRef_mem_V h ha ha
    have he' : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    obtain ⟨hv, hi⟩ := expLoop_correct h fuel (montyRef p mu a a) (e / 2) hb he'
    rw [interp_montyRef h ha ha, ← pow_two, ← pow_mul] at hi
    rw [expLoop]
    split
    · rename_i heven
      exact ⟨hv, by rwa [show 2 * (e / 2) = e by omega] at hi⟩
    · rename_i hodd
      refine ⟨montyRef_mem_V h hv ha, ?_⟩
      rw [interp_montyRef h hv ha, hi, ← pow_succ]
      congr 1
      omega

theorem expU64_correct {p mu a : ℕ} (h : Params p mu) (ha : a ∈ V p) (e : UInt64) :
    expU64 p mu a e ∈ V p ∧ interp p (expU64 p mu a e) = interp p a ^ e.toNat :=
  expLoop_correct h 64 a e.toNat ha e.toBitVec.isLt

def tryInverse (p mu a : ℕ) : Option ℕ :=
  if a = 0 then none else some (expLoop p mu 64 a (p - 2))

private theorem interp_eq_zero {p mu a : ℕ} (h : Params p mu) (ha : a ∈ V p) :
    interp p a = 0 ↔ a = 0 := by
  refine ⟨fun hz => ?_, fun hz => by simp [hz, interp]⟩
  have hp : p ≠ 0 := Nat.ne_of_gt h.prime.pos
  let _ : NeZero p := ⟨hp⟩
  have hcast : (a : ZMod p) = 0 := by
    have hzMul := congrArg (· * (R : ZMod p)) hz
    have hR : (R : ZMod p)⁻¹ * (R : ZMod p) = 1 := by rw [mul_comm, R_mul_inv h.odd]
    simpa only [interp, mul_assoc, hR, mul_one, zero_mul] using hzMul
  have hv := congrArg ZMod.val hcast
  exact (Nat.mod_eq_of_lt ha).symm.trans (by simpa [ZMod.val_natCast] using hv)

theorem tryInverse_none_iff {p mu a : ℕ} (h : Params p mu) (ha : a ∈ V p) :
    tryInverse p mu a = none ↔ interp p a = 0 := by
  rw [interp_eq_zero h ha]
  by_cases hz : a = 0 <;> simp [tryInverse, hz]

theorem tryInverse_correct {p mu a c : ℕ} (h : Params p mu) (ha : a ∈ V p)
    (hc : tryInverse p mu a = some c) :
    c ∈ V p ∧ interp p c = (interp p a)⁻¹ := by
  have hz : a ≠ 0 := by intro hzero; simp [tryInverse, hzero] at hc
  have hn : interp p a ≠ 0 := fun hzero => hz ((interp_eq_zero h ha).1 hzero)
  have hlt : p - 2 < 2 ^ 64 := by have hp := h.lt; omega
  obtain ⟨hv, hi⟩ := expLoop_correct h 64 a (p - 2) ha hlt
  simp only [tryInverse, hz, ite_false, Option.some.injEq] at hc
  rw [← hc]
  let _ : Fact p.Prime := ⟨h.prime⟩
  refine ⟨hv, (mul_eq_one_iff_eq_inv₀ hn).1 ?_⟩
  have hp := h.prime.two_le
  rw [hi, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hn

end StarkFieldGen.Monty
