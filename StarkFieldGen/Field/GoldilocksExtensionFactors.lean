import StarkFieldGen.Field.ExtensionFactors
import StarkFieldGen.Field.Goldilocks

namespace StarkFieldGen.Goldilocks.ExtensionFactors

open StarkFieldGen.ExtensionFactors (primeFromFactors product)

set_option maxRecDepth 8192

private theorem prime_3511 : Nat.Prime 3511 := by
  refine primeFromFactors 7 [(2, 1), (3, 3), (5, 1), (13, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_4597 : Nat.Prime 4597 := by
  refine primeFromFactors 5 [(2, 2), (3, 1), (383, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_5653 : Nat.Prime 5653 := by
  refine primeFromFactors 5 [(2, 2), (3, 2), (157, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_7829 : Nat.Prime 7829 := by
  refine primeFromFactors 2 [(2, 2), (19, 1), (103, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_10303 : Nat.Prime 10303 := by
  refine primeFromFactors 3 [(2, 1), (3, 1), (17, 1), (101, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_16693 : Nat.Prime 16693 := by
  refine primeFromFactors 2 [(2, 2), (3, 1), (13, 1), (107, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_21067 : Nat.Prime 21067 := by
  refine primeFromFactors 2 [(2, 1), (3, 1), (3511, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_3511 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_45971 : Nat.Prime 45971 := by
  refine primeFromFactors 2 [(2, 1), (5, 1), (4597, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_4597 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_56531 : Nat.Prime 56531 := by
  refine primeFromFactors 2 [(2, 1), (5, 1), (5653, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_5653 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_65537 : Nat.Prime 65537 := by
  refine primeFromFactors 3 [(2, 16)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl <;> decide

private theorem prime_108499 : Nat.Prime 108499 := by
  refine primeFromFactors 14 [(2, 1), (3, 1), (13, 2), (107, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_216973 : Nat.Prime 216973 := by
  refine primeFromFactors 6 [(2, 2), (3, 3), (7, 2), (41, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_612137 : Nat.Prime 612137 := by
  refine primeFromFactors 3 [(2, 3), (7, 1), (17, 1), (643, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_10699921 : Nat.Prime 10699921 := by
  refine primeFromFactors 26 [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (193, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_120798179 : Nat.Prime 120798179 := by
  refine primeFromFactors 2 [(2, 1), (47, 1), (61, 1), (21067, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact prime_21067 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_241596359 : Nat.Prime 241596359 := by
  refine primeFromFactors 7 [(2, 1), (120798179, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> first | exact prime_120798179 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide

private theorem prime_1030329031273 : Nat.Prime 1030329031273 := by
  refine primeFromFactors 5 [(2, 3), (3, 1), (97, 1), (7829, 1), (56531, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_7829 | exact prime_56531 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_4781970170137 : Nat.Prime 4781970170137 := by
  refine primeFromFactors 5 [(2, 3), (3, 2), (108499, 1), (612137, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact prime_108499 | exact prime_612137 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_459069136333153 : Nat.Prime 459069136333153 := by
  refine primeFromFactors 5 [(2, 5), (3, 1), (4781970170137, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_4781970170137 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_772746773454751 : Nat.Prime 772746773454751 := by
  refine primeFromFactors 3 [(2, 1), (3, 1), (5, 3), (1030329031273, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact prime_1030329031273 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_7361031152998637 : Nat.Prime 7361031152998637 := by
  refine primeFromFactors 2 [(2, 2), (10303, 1), (16693, 1), (10699921, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact prime_10303 | exact prime_16693 | exact prime_10699921 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_85386859357966459 : Nat.Prime 85386859357966459 := by
  refine primeFromFactors 3 [(2, 1), (3, 1), (31, 1), (459069136333153, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact prime_459069136333153 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_255006435240067831 : Nat.Prime 255006435240067831 := by
  refine primeFromFactors 3 [(2, 1), (3, 1), (5, 1), (11, 1), (772746773454751, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_772746773454751 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_40302597616960168649 : Nat.Prime 40302597616960168649 := by
  refine primeFromFactors 3 [(2, 3), (59, 1), (85386859357966459, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_85386859357966459 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_280083648770327405561 : Nat.Prime 280083648770327405561 := by
  refine primeFromFactors 3 [(2, 3), (5, 1), (223, 1), (599, 1), (216973, 1), (241596359, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_216973 | exact prime_241596359 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_1468443280342871376802207051 : Nat.Prime 1468443280342871376802207051 := by
  refine primeFromFactors 2 [(2, 1), (3, 1), (5, 2), (23, 1), (59, 1), (179, 1), (40302597616960168649, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_40302597616960168649 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_7053197395277272939628824863222181 : Nat.Prime 7053197395277272939628824863222181 := by
  refine primeFromFactors 6 [(2, 2), (3, 1), (5, 1), (17, 2), (277, 1), (1468443280342871376802207051, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1468443280342871376802207051 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def degree2 : List (ℕ × ℕ) := [(2, 33), (3, 1), (5, 1), (7, 1), (17, 1), (179, 1), (257, 1), (65537, 1), (7361031152998637, 1)]

theorem degree2_product : product degree2 = p ^ 2 - 1 := by decide

theorem degree2_primes : ∀ f ∈ degree2, f.1.Prime := by
  intro f hf
  simp only [degree2, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_65537 | exact prime_7361031152998637 | decide

def degree5 : List (ℕ × ℕ) := [(2, 32), (3, 1), (5, 2), (17, 1), (257, 1), (45971, 1), (65537, 1), (255006435240067831, 1), (280083648770327405561, 1), (7053197395277272939628824863222181, 1)]

theorem degree5_product : product degree5 = p ^ 5 - 1 := by decide

theorem degree5_primes : ∀ f ∈ degree5, f.1.Prime := by
  intro f hf
  simp only [degree5, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_45971 | exact prime_65537 | exact prime_255006435240067831 | exact prime_280083648770327405561 | exact prime_7053197395277272939628824863222181 | decide

end StarkFieldGen.Goldilocks.ExtensionFactors
