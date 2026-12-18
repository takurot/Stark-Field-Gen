import StarkFieldGen.Field.BinomialPowers

namespace StarkFieldGen.Binomial

open Powers

/-- Constants for a power basis, with proofs for the polynomial and stored generators. -/
structure ExtensionData (p twoAdicity degree w : ℕ) where
  irreducible : Irreducible (binomial p degree w)
  dthRoot : ℕ
  dthRoot_order : IsPrimitiveRoot (dthRoot : Base p) degree
  generator : Words degree
  generator_order : orderOf (eval (p := p) (w := w) generator) = p ^ degree - 1
  highTwoAdic : List (ℕ × ℕ)
  twoAdicity_exact :
    2 ^ (twoAdicity + highTwoAdic.length) ∣ p ^ degree - 1 ∧
      ¬2 ^ (twoAdicity + highTwoAdic.length + 1) ∣ p ^ degree - 1
  highTwoAdic_order : ∀ i : Fin highTwoAdic.length,
    let (c, e) := highTwoAdic.get i
    orderOf (twoAdicTerm p degree w c e) = 2 ^ (twoAdicity + i.val + 1)

end StarkFieldGen.Binomial
