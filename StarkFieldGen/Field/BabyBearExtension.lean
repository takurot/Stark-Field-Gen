import StarkFieldGen.Field.BabyBear
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases

namespace StarkFieldGen.BabyBear

open Polynomial IntermediateField

local instance : Fact p.Prime := ⟨p_prime⟩

abbrev Base := ZMod p

private theorem notPower {a : Base} {m e : ℕ}
    (hm : m ≠ 0) (he : m * e = p - 1) (ha : a ≠ 0) (hw : a ^ e ≠ 1) :
    ∀ x : Base, x ^ m ≠ a := by
  intro x hx
  have hx0 : x ≠ 0 := by
    intro h0
    exact ha (by simpa [h0, zero_pow hm] using hx.symm)
  apply hw
  rw [← hx, ← pow_mul, he]
  exact ZMod.pow_card_sub_one_eq_one hx0

private theorem eleven_not_square : ∀ x : Base, x ^ 2 ≠ 11 :=
  notPower (e := (p - 1) / 2) (by decide) (by decide) (by decide)
    (natCast_pow_ne_one (b := 11) 32 (by decide) (by decide))

private theorem neg_eleven_not_square : ∀ x : Base, x ^ 2 ≠ -11 := by
  have hcast : ((p - 11 : ℕ) : Base) = -11 := by
    rw [Nat.cast_sub (show 11 ≤ p by decide), ZMod.natCast_self, zero_sub]
    rfl
  rw [← hcast]
  exact notPower (e := (p - 1) / 2) (by decide) (by decide) (by decide)
    (natCast_pow_ne_one (b := p - 11) 32 (by decide) (by decide))

private theorem doubleDegree {m : ℕ} (hm : 0 < m) (even : Even m)
    (hirr : Irreducible ((X : Base[X]) ^ m - C 11)) :
    Irreducible ((X : Base[X]) ^ (2 * m) - C 11) := by
  apply X_pow_mul_sub_C_irreducible hirr
  intro E _ _ x hx
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b hb
  have hxIntegral : IsIntegral Base x := by
    by_contra hn
    exact (monic_X_pow_sub_C (11 : Base) hm.ne').ne_zero
      (hx.symm.trans (minpoly.eq_zero hn))
  apply neg_eleven_not_square (Algebra.norm Base b)
  rw [← map_pow, hb, ← adjoin.powerBasis_gen hxIntegral,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  simp [minpoly_gen, hx, ne_of_lt hm, even.neg_pow]

theorem irreducible_binomial_four : Irreducible ((X : Base[X]) ^ 4 - C 11) :=
  doubleDegree (m := 2) (by decide) ⟨1, rfl⟩
    (X_pow_sub_C_irreducible_of_prime Nat.prime_two eleven_not_square)

theorem irreducible_binomial_five : Irreducible ((X : Base[X]) ^ 5 - C 2) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_five
    (notPower (e := (p - 1) / 5) (by decide) (by decide) (by decide)
      (natCast_pow_ne_one (b := 2) 32 (by decide) (by decide)))

theorem irreducible_binomial_eight : Irreducible ((X : Base[X]) ^ 8 - C 11) :=
  doubleDegree (m := 4) (by decide) ⟨2, rfl⟩ irreducible_binomial_four

theorem binomial_root_four : IsPrimitiveRoot (1728404513 : Base) 4 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide) (natCast_pow_eq_one 4 (by decide) (by decide)) ?_
  intro k h0 h1
  interval_cases k <;> exact natCast_pow_ne_one 4 (by decide) (by decide)

theorem binomial_root_five : IsPrimitiveRoot (815036133 : Base) 5 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide) (natCast_pow_eq_one 4 (by decide) (by decide)) ?_
  intro k h0 h1
  interval_cases k <;> exact natCast_pow_ne_one 4 (by decide) (by decide)

theorem binomial_root_eight : IsPrimitiveRoot (420899707 : Base) 8 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide) (natCast_pow_eq_one 4 (by decide) (by decide)) ?_
  intro k h0 h1
  interval_cases k <;> exact natCast_pow_ne_one 4 (by decide) (by decide)

noncomputable def binomial (d w : ℕ) : Base[X] := X ^ d - C (w : Base)

abbrev BinomialField (d w : ℕ) := AdjoinRoot (binomial d w)

theorem binomial_root_pow (d w : ℕ) :
    (AdjoinRoot.root (binomial d w)) ^ d = algebraMap Base (BinomialField d w) (w : Base) := by
  have h := AdjoinRoot.eval₂_root (binomial d w)
  rw [binomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, ← AdjoinRoot.algebraMap_eq] at h
  exact sub_eq_zero.mp h

noncomputable def twoAdicTerm (d w c i : ℕ) : BinomialField d w :=
  algebraMap Base (BinomialField d w) (c : Base) * AdjoinRoot.root (binomial d w) ^ i

private theorem square_wrapped {d w c i c' i' : ℕ} (hpow : i * 2 = d + i')
    (hc : (c : Base) ^ 2 * (w : Base) = c') :
    twoAdicTerm d w c i ^ 2 = twoAdicTerm d w c' i' := by
  rw [twoAdicTerm, mul_pow, ← map_pow, ← pow_mul, hpow, pow_add, binomial_root_pow,
    ← mul_assoc, ← map_mul, hc, twoAdicTerm]

private theorem square_unwrapped {d w c i c' i' : ℕ} (hpow : i * 2 = i')
    (hc : (c : Base) ^ 2 = c') :
    twoAdicTerm d w c i ^ 2 = twoAdicTerm d w c' i' := by
  rw [twoAdicTerm, mul_pow, ← map_pow, ← pow_mul, hpow, hc, twoAdicTerm]

private theorem order_square_step {M : Type} [Monoid M] {x : M} {k : ℕ}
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

private theorem order_base_term {d w : ℕ} (hirr : Irreducible (binomial d w)) :
    orderOf (twoAdicTerm d w 440564289 0) = 2 ^ 27 := by
  let : Fact (Irreducible (binomial d w)) := ⟨hirr⟩
  have h := twoAdicGenerator_order 27 (by decide : 27 ≤ twoAdicity)
  change orderOf (Monty.interp p (encode 440564289)) = 2 ^ 27 at h
  rw [interp_encode] at h
  simp only [twoAdicTerm, pow_zero, mul_one]
  exact (orderOf_injective (algebraMap Base (BinomialField d w)).toMonoidHom
    (FaithfulSMul.algebraMap_injective Base (BinomialField d w)) _).trans h

theorem binomial_four_twoAdic28 : orderOf (twoAdicTerm 4 11 1996171314 2) = 2 ^ 28 := by
  apply order_square_step (k := 26)
  rw [square_wrapped (show 2 * 2 = 4 + 0 by decide) (c' := 440564289) (by decide)]
  exact order_base_term irreducible_binomial_four

theorem binomial_four_twoAdic29 : orderOf (twoAdicTerm 4 11 124907976 3) = 2 ^ 29 := by
  apply order_square_step (k := 27)
  rw [square_wrapped (show 3 * 2 = 4 + 2 by decide) (c' := 1996171314) (by decide)]
  exact binomial_four_twoAdic28

theorem binomial_eight_twoAdic28 : orderOf (twoAdicTerm 8 11 1996171314 4) = 2 ^ 28 := by
  apply order_square_step (k := 26)
  rw [square_wrapped (show 4 * 2 = 8 + 0 by decide) (c' := 440564289) (by decide)]
  exact order_base_term irreducible_binomial_eight

theorem binomial_eight_twoAdic29 : orderOf (twoAdicTerm 8 11 124907976 6) = 2 ^ 29 := by
  apply order_square_step (k := 27)
  rw [square_wrapped (show 6 * 2 = 8 + 4 by decide) (c' := 1996171314) (by decide)]
  exact binomial_eight_twoAdic28

theorem binomial_eight_twoAdic30 : orderOf (twoAdicTerm 8 11 518392818 3) = 2 ^ 30 := by
  apply order_square_step (k := 28)
  rw [square_unwrapped (show 3 * 2 = 6 by decide) (c' := 124907976) (by decide)]
  exact binomial_eight_twoAdic29

end StarkFieldGen.BabyBear
