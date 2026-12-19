import StarkFieldGen.Field.Goldilocks
import StarkFieldGen.Ops.MontyConvert

namespace StarkFieldGen.Goldilocks

local instance : Fact p.Prime := ⟨p_prime⟩

private def expLoop : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => ONE
  | fuel + 1, a, e =>
    let acc := expLoop fuel (mul a a) (e / 2)
    if e % 2 = 0 then acc else mul acc a

def expU64 (a : ℕ) (e : UInt64) : ℕ := expLoop 64 a e.toNat

private theorem expLoop_correct :
    ∀ fuel a e, a ∈ V → e < 2 ^ fuel →
      expLoop fuel a e ∈ V ∧ interp (expLoop fuel a e) = interp a ^ e
  | 0, a, e, _, he => by
    have hz : e = 0 := by simpa using he
    exact ⟨(by decide : ONE ∈ V), by simp [expLoop, ONE, hz, interp_eq_cast]⟩
  | fuel + 1, a, e, ha, he => by
    have ⟨hb, hs⟩ := mul_correct ha ha
    have he' : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
    obtain ⟨hv, hi⟩ := expLoop_correct fuel (mul a a) (e / 2) hb he'
    rw [hs, ← pow_two, ← pow_mul] at hi
    rw [expLoop]
    split
    · rename_i h
      exact ⟨hv, by rwa [show 2 * (e / 2) = e by omega] at hi⟩
    · rename_i h
      have ⟨hc, hm⟩ := mul_correct hv ha
      exact ⟨hc, by rw [hm, hi, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]⟩

theorem expU64_correct {a : ℕ} (ha : a ∈ V) (e : UInt64) :
    expU64 a e ∈ V ∧ interp (expU64 a e) = interp a ^ e.toNat :=
  expLoop_correct 64 a e.toNat ha e.toBitVec.isLt

def tryInverse (a : ℕ) : Option ℕ :=
  if canonical a = 0 then none else some (expLoop 64 a (p - 2))

private theorem canonical_eq_zero {a : ℕ} (ha : a ∈ V) :
    canonical a = 0 ↔ interp a = 0 := by
  simpa [canonical, interp_eq_cast] using
    (canonical_equivalence (b := 0) ha (by decide : 0 ∈ V))

theorem tryInverse_none_iff {a : ℕ} (ha : a ∈ V) :
    tryInverse a = none ↔ interp a = 0 := by
  rw [← canonical_eq_zero ha]
  by_cases h : canonical a = 0 <;> simp [tryInverse, h]

theorem tryInverse_correct {a c : ℕ} (ha : a ∈ V) (hc : tryInverse a = some c) :
    c ∈ V ∧ interp c = (interp a)⁻¹ := by
  have hn : interp a ≠ 0 := by
    intro hz
    have := (tryInverse_none_iff ha).2 hz
    rw [hc] at this
    contradiction
  have hcanon := mt (canonical_eq_zero ha).1 hn
  simp only [tryInverse, hcanon, ite_false, Option.some.injEq] at hc
  obtain ⟨hv, hi⟩ := expLoop_correct 64 a (p - 2) ha (by decide)
  rw [← hc]
  refine ⟨hv, (mul_eq_one_iff_eq_inv₀ hn).1 ?_⟩
  rw [hi, ← pow_succ, show p - 2 + 1 = p - 1 by decide]
  exact ZMod.pow_card_sub_one_eq_one hn

theorem both_storage_zeroes_have_no_inverse :
    tryInverse 0 = none ∧ tryInverse p = none := by
  constructor
  · exact (tryInverse_none_iff (by decide)).2 (by rw [interp_eq_cast, Nat.cast_zero])
  · exact (tryInverse_none_iff (by decide)).2 (by rw [interp_eq_cast, ZMod.natCast_self])

def fromInt (n : ℤ) : ℕ := (n % (p : ℤ)).toNat

theorem fromInt_correct (n : ℤ) : fromInt n ∈ V ∧ interp (fromInt n) = (n : ZMod p) := by
  have hn := Int.emod_nonneg n (by decide : (p : ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < p)
  refine ⟨(by
    change (n % (p : ℤ)).toNat < radix
    simp only [p, radix] at *
    omega), ?_⟩
  rw [interp_eq_cast, fromInt, ← Int.cast_natCast, Int.toNat_of_nonneg hn, ZMod.intCast_mod]

open Monty (QuotientWidth fitsInteger checkedRange)

def fromChecked (signed : Bool) (width : QuotientWidth) (n : ℤ) : Option ℕ :=
  if checkedRange p signed width n then some (fromInt n) else none

theorem fromChecked_accepts_iff (signed : Bool) (width : QuotientWidth) (n : ℤ) :
    (∃ c, fromChecked signed width n = some c) ↔ checkedRange p signed width n = true := by
  unfold fromChecked
  split <;> simp_all

theorem fromChecked_correct {signed width n c} (hc : fromChecked signed width n = some c) :
    c ∈ V ∧ interp c = (n : ZMod p) := by
  unfold fromChecked at hc
  split at hc
  · rw [← Option.some.inj hc]
    exact fromInt_correct n
  · contradiction

/-- Safety domains from the pinned quotient map. The 64-bit methods accept every input.
The 128-bit methods have narrower preconditions. -/
def uncheckedRange (signed : Bool) (width : QuotientWidth) (n : ℤ) : Prop :=
  match width with
  | .w8 | .w16 | .w32 | .w64 => fitsInteger signed width n
  | .w128 => if signed then -(p : ℤ) ≤ n ∧ n < (radix : ℤ)
             else fitsInteger false .w64 n

/-- Reducing the full input also covers the pinned unchecked methods' safety domain. -/
def fromUnchecked {signed width n} (_ : uncheckedRange signed width n) : ℕ := fromInt n

theorem fromUnchecked_correct {signed width n} (h : uncheckedRange signed width n) :
    fromUnchecked h ∈ V ∧ interp (fromUnchecked h) = (n : ZMod p) :=
  fromInt_correct n

end StarkFieldGen.Goldilocks
