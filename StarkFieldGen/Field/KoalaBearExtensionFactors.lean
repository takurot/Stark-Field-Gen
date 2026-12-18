import StarkFieldGen.Field.KoalaBear
import StarkFieldGen.Field.ExtensionFactors

namespace StarkFieldGen.KoalaBear.ExtensionFactors

open StarkFieldGen.ExtensionFactors

set_option maxRecDepth 4096

private theorem prime_4357 : Nat.Prime 4357 := by
  refine primeFromFactors 2 [(2, 2), (3, 2), (11, 2)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_78427 : Nat.Prime 78427 := by
  refine primeFromFactors 3 [(2, 1), (3, 2), (4357, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_4357 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_1254833 : Nat.Prime 1254833 := by
  refine primeFromFactors 3 [(2, 4), (78427, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> first | exact prime_78427 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide

private theorem prime_1511 : Nat.Prime 1511 := by
  refine primeFromFactors 11 [(2, 1), (5, 1), (151, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_6131 : Nat.Prime 6131 := by
  refine primeFromFactors 2 [(2, 1), (5, 1), (613, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_2803561 : Nat.Prime 2803561 := by
  refine primeFromFactors 7 [(2, 3), (3, 1), (5, 1), (61, 1), (383, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_28035611 : Nat.Prime 28035611 := by
  refine primeFromFactors 7 [(2, 1), (5, 1), (2803561, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_2803561 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_453990990362758349 : Nat.Prime 453990990362758349 := by
  refine primeFromFactors 2 [(2, 2), (19, 1), (23, 1), (1511, 1), (6131, 1), (28035611, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1511 | exact prime_6131 | exact prime_28035611 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_2029 : Nat.Prime 2029 := by
  refine primeFromFactors 2 [(2, 2), (3, 1), (13, 2)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_16339 : Nat.Prime 16339 := by
  refine primeFromFactors 2 [(2, 1), (3, 1), (7, 1), (389, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_1481 : Nat.Prime 1481 := by
  refine primeFromFactors 3 [(2, 3), (5, 1), (37, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_6442351 : Nat.Prime 6442351 := by
  refine primeFromFactors 3 [(2, 1), (3, 1), (5, 2), (29, 1), (1481, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1481 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_1657 : Nat.Prime 1657 := by
  refine primeFromFactors 11 [(2, 3), (3, 2), (23, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_1033 : Nat.Prime 1033 := by
  refine primeFromFactors 5 [(2, 3), (3, 1), (43, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_4133 : Nat.Prime 4133 := by
  refine primeFromFactors 2 [(2, 2), (1033, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> first | exact prime_1033 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide

private theorem prime_24799 : Nat.Prime 24799 := by
  refine primeFromFactors 6 [(2, 1), (3, 1), (4133, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_4133 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_164367773 : Nat.Prime 164367773 := by
  refine primeFromFactors 2 [(2, 2), (1657, 1), (24799, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_1657 | exact prime_24799 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_36831859309387 : Nat.Prime 36831859309387 := by
  refine primeFromFactors 2 [(2, 1), (3, 2), (59, 1), (211, 1), (164367773, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_164367773 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_147327437237549 : Nat.Prime 147327437237549 := by
  refine primeFromFactors 2 [(2, 2), (36831859309387, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> first | exact prime_36831859309387 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide

private theorem prime_32535394408506261212106060682547 : Nat.Prime 32535394408506261212106060682547 := by
  refine primeFromFactors 2 [(2, 1), (11, 1), (47, 1), (2029, 1), (16339, 1), (6442351, 1), (147327437237549, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2029 | exact prime_16339 | exact prime_6442351 | exact prime_147327437237549 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_260283155268050089696848485460377 : Nat.Prime 260283155268050089696848485460377 := by
  refine primeFromFactors 3 [(2, 3), (32535394408506261212106060682547, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> first | exact prime_32535394408506261212106060682547 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide

def degree4 : List (ℕ × ℕ) := [(2, 26), (3, 1), (5, 1), (127, 1), (283, 1), (1254833, 1), (453990990362758349, 1)]

theorem degree4_product : product degree4 = p ^ 4 - 1 := by decide

theorem degree4_primes : ∀ f ∈ degree4, f.1.Prime := by
  intro f hf
  simp only [degree4, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1254833 | exact prime_453990990362758349 | decide

def degree8 : List (ℕ × ℕ) := [(2, 27), (3, 1), (5, 1), (17, 2), (127, 1), (137, 1), (283, 1), (1254833, 1), (453990990362758349, 1), (260283155268050089696848485460377, 1)]

theorem degree8_product : product degree8 = p ^ 8 - 1 := by decide

theorem degree8_primes : ∀ f ∈ degree8, f.1.Prime := by
  intro f hf
  simp only [degree8, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1254833 | exact prime_453990990362758349 | exact prime_260283155268050089696848485460377 | decide

end StarkFieldGen.KoalaBear.ExtensionFactors
