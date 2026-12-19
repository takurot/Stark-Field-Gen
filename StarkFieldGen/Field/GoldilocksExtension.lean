import StarkFieldGen.Field.Binomial
import StarkFieldGen.Field.Goldilocks
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.IntervalCases

namespace StarkFieldGen.Goldilocks

open Polynomial
open Binomial (notPower square_wrapped order_square_step)

abbrev Base := ZMod p

set_option maxRecDepth 4096 in
theorem irreducible_binomial_two : Irreducible (Binomial.binomial p 2 7) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two
    (notPower (e := (p - 1) / 2) (by decide) (by decide) (by decide)
      (natCast_pow_ne_one (b := 7) 64 (by decide) (by decide)))

set_option maxRecDepth 4096 in
theorem irreducible_binomial_five : Irreducible (Binomial.binomial p 5 3) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_five
    (notPower (e := (p - 1) / 5) (by decide) (by decide) (by decide)
      (natCast_pow_ne_one (b := 3) 64 (by decide) (by decide)))

theorem binomial_root_two : IsPrimitiveRoot (18446744069414584320 : Base) 2 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide) (natCast_pow_eq_one 4 (by decide) (by decide)) ?_
  intro k h0 h1
  interval_cases k <;> exact natCast_pow_ne_one 4 (by decide) (by decide)

theorem binomial_root_five : IsPrimitiveRoot (1041288259238279555 : Base) 5 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide) (natCast_pow_eq_one 4 (by decide) (by decide)) ?_
  intro k h0 h1
  interval_cases k <;> exact natCast_pow_ne_one 4 (by decide) (by decide)

theorem binomial_two_adic33 :
    orderOf (Binomial.twoAdicTerm p 2 7 15659105665374529263 1) = 2 ^ 33 := by
  let : Fact (Irreducible (Binomial.binomial p 2 7)) := ⟨irreducible_binomial_two⟩
  apply order_square_step (k := 31)
  rw [square_wrapped (show 2 * 1 = 2 + 0 by decide) (c' := 1753635133440165772) (by decide)]
  have h := twoAdicGenerator_order 32 (by decide : 32 ≤ twoAdicity)
  change orderOf ((1753635133440165772 : ℕ) : Base) = 2 ^ 32 at h
  simp only [Binomial.twoAdicTerm, pow_zero, mul_one]
  exact (orderOf_injective (algebraMap Base (Binomial.BinomialField p 2 7)).toMonoidHom
    (FaithfulSMul.algebraMap_injective Base (Binomial.BinomialField p 2 7)) _).trans h

end StarkFieldGen.Goldilocks
