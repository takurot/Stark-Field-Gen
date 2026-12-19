import StarkFieldGen.Field.ExtensionData
import StarkFieldGen.Field.GoldilocksExtension
import StarkFieldGen.Field.GoldilocksExtensionOrders

namespace StarkFieldGen.Goldilocks

abbrev ExtensionData := Binomial.ExtensionData p twoAdicity

def degreeTwoData : ExtensionData 2 7 where
  irreducible := irreducible_binomial_two
  dthRoot := 18446744069414584320
  dthRoot_order := binomial_root_two
  generator := degreeTwoGenerator
  generator_order := binomial_two_generator_order
  highTwoAdic := [(15659105665374529263, 1)]
  twoAdicity_exact := by decide
  highTwoAdic_order := by
    intro i
    have h : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact binomial_two_adic33

def degreeFiveData : ExtensionData 5 3 where
  irreducible := irreducible_binomial_five
  dthRoot := 1041288259238279555
  dthRoot_order := binomial_root_five
  generator := degreeFiveGenerator
  generator_order := binomial_five_generator_order
  highTwoAdic := []
  twoAdicity_exact := by decide
  highTwoAdic_order := fun i => Fin.elim0 i

end StarkFieldGen.Goldilocks
