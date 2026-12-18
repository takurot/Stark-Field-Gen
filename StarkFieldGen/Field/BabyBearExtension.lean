import StarkFieldGen.Field.Binomial
import StarkFieldGen.Field.BabyBear
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases

namespace StarkFieldGen.BabyBear

open Polynomial IntermediateField
open Binomial (notPower doubleDegree square_wrapped square_unwrapped order_square_step)

local instance : Fact p.Prime := ⟨p_prime⟩

abbrev Base := ZMod p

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

theorem irreducible_binomial_four : Irreducible ((X : Base[X]) ^ 4 - C 11) :=
  doubleDegree (m := 2) (by decide) ⟨1, rfl⟩ neg_eleven_not_square
    (X_pow_sub_C_irreducible_of_prime Nat.prime_two eleven_not_square)

theorem irreducible_binomial_five : Irreducible ((X : Base[X]) ^ 5 - C 2) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_five
    (notPower (e := (p - 1) / 5) (by decide) (by decide) (by decide)
      (natCast_pow_ne_one (b := 2) 32 (by decide) (by decide)))

theorem irreducible_binomial_eight : Irreducible ((X : Base[X]) ^ 8 - C 11) :=
  doubleDegree (m := 4) (by decide) ⟨2, rfl⟩ neg_eleven_not_square irreducible_binomial_four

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

noncomputable abbrev binomial := Binomial.binomial p

abbrev BinomialField := Binomial.BinomialField p

noncomputable abbrev twoAdicTerm := Binomial.twoAdicTerm p

private theorem order_base_term {d w : ℕ} (hirr : Irreducible (binomial d w)) :
    orderOf (twoAdicTerm d w 440564289 0) = 2 ^ 27 := by
  let : Fact (Irreducible (binomial d w)) := ⟨hirr⟩
  have h := twoAdicGenerator_order 27 (by decide : 27 ≤ twoAdicity)
  change orderOf (Monty.interp p (encode 440564289)) = 2 ^ 27 at h
  rw [interp_encode] at h
  simp only [Binomial.twoAdicTerm, pow_zero, mul_one]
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
