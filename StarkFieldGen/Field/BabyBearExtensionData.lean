import StarkFieldGen.Field.BabyBearExtensionOrders

namespace StarkFieldGen.BabyBear

open BinomialPowers

/-- Constants for a power basis, with proofs for the polynomial and stored generators. -/
structure ExtensionData (degree w : ℕ) where
  irreducible : Irreducible (binomial degree w)
  dthRoot : ℕ
  dthRoot_order : IsPrimitiveRoot (dthRoot : Base) degree
  generator : Words degree
  generator_order : orderOf (eval (w := w) generator) = p ^ degree - 1
  highTwoAdic : List (ℕ × ℕ)
  twoAdicity_exact :
    2 ^ (twoAdicity + highTwoAdic.length) ∣ p ^ degree - 1 ∧
      ¬2 ^ (twoAdicity + highTwoAdic.length + 1) ∣ p ^ degree - 1
  highTwoAdic_order : ∀ i : Fin highTwoAdic.length,
    let (c, e) := highTwoAdic.get i
    orderOf (twoAdicTerm degree w c e) = 2 ^ (twoAdicity + i.val + 1)

def degreeFourData : ExtensionData 4 11 where
  irreducible := irreducible_binomial_four
  dthRoot := 1728404513
  dthRoot_order := binomial_root_four
  generator := degreeFourGenerator
  generator_order := binomial_four_generator_order
  highTwoAdic := [(1996171314, 2), (124907976, 3)]
  twoAdicity_exact := by decide
  highTwoAdic_order := by
    intro i
    rcases ((by decide) : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · exact binomial_four_twoAdic28
    · exact binomial_four_twoAdic29

def degreeFiveData : ExtensionData 5 2 where
  irreducible := irreducible_binomial_five
  dthRoot := 815036133
  dthRoot_order := binomial_root_five
  generator := degreeFiveGenerator
  generator_order := binomial_five_generator_order
  highTwoAdic := []
  twoAdicity_exact := by decide
  highTwoAdic_order := fun i => Fin.elim0 i

def degreeEightData : ExtensionData 8 11 where
  irreducible := irreducible_binomial_eight
  dthRoot := 420899707
  dthRoot_order := binomial_root_eight
  generator := degreeEightGenerator
  generator_order := binomial_eight_generator_order
  highTwoAdic := [(1996171314, 4), (124907976, 6), (518392818, 3)]
  twoAdicity_exact := by decide
  highTwoAdic_order := by
    intro i
    rcases ((by decide) : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl
    · exact binomial_eight_twoAdic28
    · exact binomial_eight_twoAdic29
    · exact binomial_eight_twoAdic30

end StarkFieldGen.BabyBear
