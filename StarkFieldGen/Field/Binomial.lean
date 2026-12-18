import StarkFieldGen.Field.PowMod
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Finite.Basic

namespace StarkFieldGen.Binomial

open Polynomial IntermediateField

abbrev Base (p : ℕ) := ZMod p

variable {p : ℕ} [Fact p.Prime]

theorem notPower {a : Base p} {m e : ℕ}
    (hm : m ≠ 0) (he : m * e = p - 1) (ha : a ≠ 0) (hw : a ^ e ≠ 1) :
    ∀ x : Base p, x ^ m ≠ a := by
  intro x hx
  have hx0 : x ≠ 0 := by
    intro h0
    exact ha (by simpa [h0, zero_pow hm] using hx.symm)
  apply hw
  rw [← hx, ← pow_mul, he]
  exact ZMod.pow_card_sub_one_eq_one hx0

theorem doubleDegree {w : Base p} {m : ℕ} (hm : 0 < m) (even : Even m)
    (notSquare : ∀ x : Base p, x ^ 2 ≠ -w)
    (hirr : Irreducible ((X : (Base p)[X]) ^ m - C w)) :
    Irreducible ((X : (Base p)[X]) ^ (2 * m) - C w) := by
  apply X_pow_mul_sub_C_irreducible hirr
  intro E _ _ x hx
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b hb
  have hxIntegral : IsIntegral (Base p) x := by
    by_contra hn
    exact (monic_X_pow_sub_C w hm.ne').ne_zero
      (hx.symm.trans (minpoly.eq_zero hn))
  apply notSquare (Algebra.norm (Base p) b)
  rw [← map_pow, hb, ← adjoin.powerBasis_gen hxIntegral,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  simp [minpoly_gen, hx, ne_of_lt hm, even.neg_pow]

noncomputable def binomial (p d w : ℕ) : (Base p)[X] := X ^ d - C (w : Base p)

abbrev BinomialField (p d w : ℕ) := AdjoinRoot (binomial p d w)

theorem binomial_root_pow (p d w : ℕ) :
    (AdjoinRoot.root (binomial p d w)) ^ d = algebraMap (Base p) (BinomialField p d w) (w : Base p) := by
  have h := AdjoinRoot.eval₂_root (binomial p d w)
  rw [binomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, ← AdjoinRoot.algebraMap_eq] at h
  exact sub_eq_zero.mp h

noncomputable def twoAdicTerm (p d w c i : ℕ) : BinomialField p d w :=
  algebraMap (Base p) (BinomialField p d w) (c : Base p) * AdjoinRoot.root (binomial p d w) ^ i

theorem square_wrapped {p d w c i c' i' : ℕ} (hpow : i * 2 = d + i')
    (hc : (c : Base p) ^ 2 * (w : Base p) = c') :
    twoAdicTerm p d w c i ^ 2 = twoAdicTerm p d w c' i' := by
  rw [twoAdicTerm, mul_pow, ← map_pow, ← pow_mul, hpow, pow_add, binomial_root_pow,
    ← mul_assoc, ← map_mul, hc, twoAdicTerm]

theorem square_unwrapped {p d w c i c' i' : ℕ} (hpow : i * 2 = i')
    (hc : (c : Base p) ^ 2 = c') :
    twoAdicTerm p d w c i ^ 2 = twoAdicTerm p d w c' i' := by
  rw [twoAdicTerm, mul_pow, ← map_pow, ← pow_mul, hpow, hc, twoAdicTerm]

theorem order_square_step {M : Type} [Monoid M] {x : M} {k : ℕ}
    (h : orderOf (x ^ 2) = 2 ^ (k + 1)) : orderOf x = 2 ^ (k + 2) := by
  apply orderOf_eq_of_pow_and_pow_div_prime (Nat.pow_pos (by decide))
  · rw [pow_succ', pow_mul, ← h, pow_orderOf_eq_one]
  · intro q hq hdiv
    have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow hdiv)
    subst q
    rw [pow_succ', Nat.mul_div_cancel_left _ (by decide : 0 < 2), pow_succ', pow_mul]
    intro he
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [h] at hd
    have hsmall : 2 ^ k < 2 ^ (k + 1) := by
      rw [pow_succ']
      have hpos := Nat.pow_pos (n := k) (by decide : 0 < 2)
      omega
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pow_pos (by decide)) hsmall) hd

end StarkFieldGen.Binomial
