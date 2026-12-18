import StarkFieldGen.Field.Binomial
import StarkFieldGen.Field.KoalaBear
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases

namespace StarkFieldGen.KoalaBear

open Polynomial IntermediateField
open Binomial (notPower doubleDegree square_wrapped order_square_step)

local instance : Fact p.Prime := ⟨p_prime⟩

abbrev Base := ZMod p

private theorem three_not_square : ∀ x : Base, x ^ 2 ≠ 3 :=
  notPower (e := (p - 1) / 2) (by decide) (by decide) (by decide)
    (natCast_pow_ne_one (b := 3) 32 (by decide) (by decide))

private theorem neg_three_not_square : ∀ x : Base, x ^ 2 ≠ -3 := by
  have hcast : ((p - 3 : ℕ) : Base) = -3 := by
    rw [Nat.cast_sub (show 3 ≤ p by decide), ZMod.natCast_self, zero_sub]
    rfl
  rw [← hcast]
  exact notPower (e := (p - 1) / 2) (by decide) (by decide) (by decide)
    (natCast_pow_ne_one (b := p - 3) 32 (by decide) (by decide))

theorem irreducible_binomial_four : Irreducible ((X : Base[X]) ^ 4 - C 3) :=
  doubleDegree (m := 2) (by decide) ⟨1, rfl⟩ neg_three_not_square
    (X_pow_sub_C_irreducible_of_prime Nat.prime_two three_not_square)

theorem irreducible_binomial_eight : Irreducible ((X : Base[X]) ^ 8 - C 3) :=
  doubleDegree (m := 4) (by decide) ⟨2, rfl⟩ neg_three_not_square irreducible_binomial_four

theorem binomial_root_four : IsPrimitiveRoot (2113994754 : Base) 4 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide) (natCast_pow_eq_one 4 (by decide) (by decide)) ?_
  intro k h0 h1
  interval_cases k <;> exact natCast_pow_ne_one 4 (by decide) (by decide)

theorem binomial_root_eight : IsPrimitiveRoot (1748172362 : Base) 8 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide) (natCast_pow_eq_one 4 (by decide) (by decide)) ?_
  intro k h0 h1
  interval_cases k <;> exact natCast_pow_ne_one 4 (by decide) (by decide)

noncomputable abbrev binomial := Binomial.binomial p

abbrev BinomialField := Binomial.BinomialField p

noncomputable abbrev twoAdicTerm := Binomial.twoAdicTerm p

private theorem order_base_term {d w : ℕ} (hirr : Irreducible (binomial d w)) :
    orderOf (twoAdicTerm d w 1791270792 0) = 2 ^ 24 := by
  let : Fact (Irreducible (binomial d w)) := ⟨hirr⟩
  have h := twoAdicGenerator_order 24 (by decide : 24 ≤ twoAdicity)
  change orderOf (Monty.interp p (encode 1791270792)) = 2 ^ 24 at h
  rw [interp_encode] at h
  simp only [Binomial.twoAdicTerm, pow_zero, mul_one]
  exact (orderOf_injective (algebraMap Base (BinomialField d w)).toMonoidHom
    (FaithfulSMul.algebraMap_injective Base (BinomialField d w)) _).trans h

theorem binomial_four_twoAdic25 : orderOf (twoAdicTerm 4 3 1759267465 2) = 2 ^ 25 := by
  apply order_square_step (k := 23)
  rw [square_wrapped (show 2 * 2 = 4 + 0 by decide) (c' := 1791270792) (by decide)]
  exact order_base_term irreducible_binomial_four

theorem binomial_four_twoAdic26 : orderOf (twoAdicTerm 4 3 777715144 3) = 2 ^ 26 := by
  apply order_square_step (k := 24)
  rw [square_wrapped (show 3 * 2 = 4 + 2 by decide) (c' := 1759267465) (by decide)]
  exact binomial_four_twoAdic25

theorem binomial_eight_twoAdic25 : orderOf (twoAdicTerm 8 3 1759267465 4) = 2 ^ 25 := by
  apply order_square_step (k := 23)
  rw [square_wrapped (show 4 * 2 = 8 + 0 by decide) (c' := 1791270792) (by decide)]
  exact order_base_term irreducible_binomial_eight

theorem binomial_eight_twoAdic26 : orderOf (twoAdicTerm 8 3 777715144 6) = 2 ^ 26 := by
  apply order_square_step (k := 24)
  rw [square_wrapped (show 6 * 2 = 8 + 4 by decide) (c' := 1759267465) (by decide)]
  exact binomial_eight_twoAdic25

theorem binomial_eight_twoAdic27 : orderOf (twoAdicTerm 8 3 14348907 7) = 2 ^ 27 := by
  apply order_square_step (k := 25)
  rw [square_wrapped (show 7 * 2 = 8 + 6 by decide) (c' := 777715144) (by decide)]
  exact binomial_eight_twoAdic26

end StarkFieldGen.KoalaBear
