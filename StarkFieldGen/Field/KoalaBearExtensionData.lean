import StarkFieldGen.Field.ExtensionData
import StarkFieldGen.Field.KoalaBearExtensionOrders

namespace StarkFieldGen.KoalaBear

open BinomialPowers

abbrev ExtensionData := Binomial.ExtensionData p twoAdicity

def degreeFourData : ExtensionData 4 3 where
  irreducible := irreducible_binomial_four
  dthRoot := 2113994754
  dthRoot_order := binomial_root_four
  generator := degreeFourGenerator
  generator_order := binomial_four_generator_order
  highTwoAdic := [(1759267465, 2), (777715144, 3)]
  twoAdicity_exact := by decide
  highTwoAdic_order := by
    intro i
    rcases ((by decide) : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · exact binomial_four_twoAdic25
    · exact binomial_four_twoAdic26

def degreeEightData : ExtensionData 8 3 where
  irreducible := irreducible_binomial_eight
  dthRoot := 1748172362
  dthRoot_order := binomial_root_eight
  generator := degreeEightGenerator
  generator_order := binomial_eight_generator_order
  highTwoAdic := [(1759267465, 4), (777715144, 6), (14348907, 7)]
  twoAdicity_exact := by decide
  highTwoAdic_order := by
    intro i
    rcases ((by decide) : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl
    · exact binomial_eight_twoAdic25
    · exact binomial_eight_twoAdic26
    · exact binomial_eight_twoAdic27

end StarkFieldGen.KoalaBear
