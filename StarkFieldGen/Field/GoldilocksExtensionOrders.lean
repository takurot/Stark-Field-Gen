import StarkFieldGen.Field.GoldilocksExtensionFactors
import StarkFieldGen.Field.GoldilocksExtensionOrderTraces

namespace StarkFieldGen.Goldilocks

open Binomial.Powers StarkFieldGen.Goldilocks.ExtensionFactors
open StarkFieldGen.ExtensionFactors (generator_order_from_factors)

private theorem eval_single_one {d w : ℕ} (hd : 0 < d) : eval (p := p) (w := w) (single ⟨0, hd⟩ 1) = 1 := by
  change Binomial.Powers.eval (p := p) (w := w) (single ⟨0, hd⟩ 1) = 1
  rw [Binomial.Powers.eval_single]
  simp [Binomial.twoAdicTerm]

private theorem power_ne_one {d w exp : ℕ} (hd : 0 < d) {x : Binomial.BinomialField p d w}
    {result : Words d} (h : x ^ exp = eval (p := p) (w := w) result) (j : Fin d)
    (hj : result.get j % p ≠ (single ⟨0, hd⟩ 1).get j % p) : x ^ exp ≠ 1 := by
  intro hx
  apply hj
  exact eval_eq_coefficient p_prime hd (h.symm.trans (hx.trans (eval_single_one hd).symm)) j

theorem binomial_two_generator_order :
    orderOf (eval (p := p) (w := 7) degreeTwoGenerator) = p ^ 2 - 1 := by
  refine generator_order_from_factors (by decide) degree2 degree2_product degree2_primes ?_ ?_
  · exact degreeTwoFull.trans (by
      rw [← eval_single_one (d := 2) (w := 7) (by decide)]
      congr 1 <;> decide)
  · intro f hf
    simp only [degree2, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact power_ne_one (by decide) degreeTwoDiv2 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeTwoDiv3 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeTwoDiv5 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeTwoDiv7 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeTwoDiv17 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeTwoDiv179 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeTwoDiv257 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeTwoDiv65537 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeTwoDiv7361031152998637 ⟨0, by decide⟩ (by decide)

theorem binomial_five_generator_order :
    orderOf (eval (p := p) (w := 3) degreeFiveGenerator) = p ^ 5 - 1 := by
  refine generator_order_from_factors (by decide) degree5 degree5_product degree5_primes ?_ ?_
  · exact degreeFiveFull.trans (by
      rw [← eval_single_one (d := 5) (w := 3) (by decide)]
      congr 1 <;> decide)
  · intro f hf
    simp only [degree5, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact power_ne_one (by decide) degreeFiveDiv2 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFiveDiv3 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFiveDiv5 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFiveDiv17 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFiveDiv257 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFiveDiv45971 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFiveDiv65537 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFiveDiv255006435240067831 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFiveDiv280083648770327405561 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFiveDiv7053197395277272939628824863222181 ⟨0, by decide⟩ (by decide)

end StarkFieldGen.Goldilocks
