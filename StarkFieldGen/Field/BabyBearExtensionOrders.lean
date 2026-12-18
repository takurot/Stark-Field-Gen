import StarkFieldGen.Field.BabyBearExtensionFactors
import StarkFieldGen.Field.BabyBearExtensionOrderTraces

namespace StarkFieldGen.BabyBear

open BinomialPowers ExtensionFactors

private theorem eval_single_one {d w : ℕ} (hd : 0 < d) : eval (w := w) (single ⟨0, hd⟩ 1) = 1 := by
  rw [eval_single]
  simp [twoAdicTerm]

private theorem power_ne_one {d w exp : ℕ} (hd : 0 < d) {x : BinomialField d w}
    {result : Words d} (h : x ^ exp = eval (w := w) result) (j : Fin d)
    (hj : result.get j % p ≠ (single ⟨0, hd⟩ 1).get j % p) : x ^ exp ≠ 1 := by
  intro hx
  apply hj
  exact eval_eq_coefficient hd (h.symm.trans (hx.trans (eval_single_one hd).symm)) j

private theorem generator_order_from_factors {M : Type} [Monoid M] {x : M} {n : ℕ}
    (hn : 0 < n) (factors : List (ℕ × ℕ)) (hprod : product factors = n)
    (hprimes : ∀ f ∈ factors, f.1.Prime)
    (hpow : x ^ n = 1) (hdiv : ∀ f ∈ factors, x ^ (n / f.1) ≠ 1) :
    orderOf x = n := by
  apply orderOf_eq_of_pow_and_pow_div_prime hn hpow
  intro q hq hdvd
  rw [← hprod] at hdvd
  obtain ⟨f, hf, rfl⟩ := prime_mem_of_dvd hq hprimes hdvd
  exact hdiv f hf

theorem binomial_four_generator_order :
    orderOf (eval (w := 11) degreeFourGenerator) = p ^ 4 - 1 := by
  refine generator_order_from_factors (by decide) degree4 degree4_product degree4_primes ?_ ?_
  · exact degreeFourFull.trans (by rw [← eval_single_one (d := 4) (w := 11) (by decide)]; congr 1 <;> decide)
  · intro f hf
    simp only [degree4, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact power_ne_one (by decide) degreeFourDiv2 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFourDiv3 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFourDiv5 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFourDiv31 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFourDiv97 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFourDiv12241 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFourDiv32472031 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFourDiv1706804017873 ⟨0, by decide⟩ (by decide)

theorem binomial_five_generator_order :
    orderOf (eval (w := 2) degreeFiveGenerator) = p ^ 5 - 1 := by
  refine generator_order_from_factors (by decide) degree5 degree5_product degree5_primes ?_ ?_
  · exact degreeFiveFull.trans (by rw [← eval_single_one (d := 5) (w := 2) (by decide)]; congr 1 <;> decide)
  · intro f hf
    simp only [degree5, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact power_ne_one (by decide) degreeFiveDiv2 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFiveDiv3 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFiveDiv5 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFiveDiv26321 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFiveDiv1081891 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeFiveDiv115384818561587951104978331 ⟨0, by decide⟩ (by decide)

theorem binomial_eight_generator_order :
    orderOf (eval (w := 11) degreeEightGenerator) = p ^ 8 - 1 := by
  refine generator_order_from_factors (by decide) degree8 degree8_product degree8_primes ?_ ?_
  · exact degreeEightFull.trans (by rw [← eval_single_one (d := 8) (w := 11) (by decide)]; congr 1 <;> decide)
  · intro f hf
    simp only [degree8, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact power_ne_one (by decide) degreeEightDiv2 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeEightDiv3 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeEightDiv5 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeEightDiv17 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeEightDiv31 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeEightDiv97 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeEightDiv12241 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeEightDiv32472031 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeEightDiv1666201 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeEightDiv74565857 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeEightDiv1706804017873 ⟨0, by decide⟩ (by decide)
    · exact power_ne_one (by decide) degreeEightDiv3889181823063218424889 ⟨0, by decide⟩ (by decide)

end StarkFieldGen.BabyBear
