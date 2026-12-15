import StarkFieldGen.Field.BabyBear

namespace StarkFieldGen.BabyBear.ExtensionFactors

set_option maxRecDepth 4096

def product (factors : List (ℕ × ℕ)) : ℕ := (factors.map fun (q, e) => q ^ e).prod

theorem prime_mem_of_dvd {q : ℕ} (hq : q.Prime) {factors : List (ℕ × ℕ)}
    (known : ∀ f ∈ factors, f.1.Prime) (h : q ∣ product factors) :
    ∃ f ∈ factors, q = f.1 := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons f fs ih =>
    change q ∣ f.1 ^ f.2 * product fs at h
    rcases hq.dvd_mul.mp h with hf | hs
    · exact ⟨f, .head _, (Nat.prime_dvd_prime_iff_eq hq (known f (.head _))).mp
        (hq.dvd_of_dvd_pow hf)⟩
    · obtain ⟨g, hg, eq⟩ := ih (fun g hg => known g (.tail _ hg)) hs
      exact ⟨g, .tail _ hg, eq⟩

private theorem primeFromFactors {n : ℕ} (witness : ℕ) (factors : List (ℕ × ℕ))
    (hn : n < 2 ^ 128) (hproduct : product factors = n - 1)
    (hprimes : ∀ f ∈ factors, f.1.Prime)
    (hpow : powMod n 128 witness (n - 1) = 1 % n)
    (hdiv : ∀ f ∈ factors, powMod n 128 witness ((n - 1) / f.1) ≠ 1 % n) :
    n.Prime := by
  have hbound : n - 1 < 2 ^ 128 := lt_of_le_of_lt (Nat.sub_le _ _) hn
  apply lucas_primality n (witness : ZMod n) (natCast_pow_eq_one 128 hbound hpow)
  intro q hq hqdiv
  rw [← hproduct] at hqdiv
  obtain ⟨f, hf, rfl⟩ := prime_mem_of_dvd hq hprimes hqdiv
  exact natCast_pow_ne_one 128 (lt_of_le_of_lt (Nat.div_le_self _ _) hbound) (hdiv f hf)

private theorem prime_12241 : Nat.Prime 12241 := by
  refine primeFromFactors 7 [(2, 4), (3, 2), (5, 1), (17, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_1801 : Nat.Prime 1801 := by
  refine primeFromFactors 11 [(2, 3), (3, 2), (5, 2)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_32472031 : Nat.Prime 32472031 := by
  refine primeFromFactors 6 [(2, 1), (3, 1), (5, 1), (601, 1), (1801, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1801 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_37591 : Nat.Prime 37591 := by
  refine primeFromFactors 6 [(2, 1), (3, 1), (5, 1), (7, 1), (179, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_945929 : Nat.Prime 945929 := by
  refine primeFromFactors 3 [(2, 3), (317, 1), (373, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_1706804017873 : Nat.Prime 1706804017873 := by
  refine primeFromFactors 7 [(2, 4), (3, 1), (37591, 1), (945929, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact prime_37591 | exact prime_945929 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_26321 : Nat.Prime 26321 := by
  refine primeFromFactors 3 [(2, 4), (5, 1), (7, 1), (47, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_2003 : Nat.Prime 2003 := by
  refine primeFromFactors 5 [(2, 1), (7, 1), (11, 1), (13, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_4007 : Nat.Prime 4007 := by
  refine primeFromFactors 5 [(2, 1), (2003, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> first | exact prime_2003 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide

private theorem prime_1081891 : Nat.Prime 1081891 := by
  refine primeFromFactors 2 [(2, 1), (3, 3), (5, 1), (4007, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact prime_4007 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_2203 : Nat.Prime 2203 := by
  refine primeFromFactors 5 [(2, 1), (3, 1), (367, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_269052391 : Nat.Prime 269052391 := by
  refine primeFromFactors 3 [(2, 1), (3, 2), (5, 1), (23, 1), (59, 1), (2203, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2203 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_13990724333 : Nat.Prime 13990724333 := by
  refine primeFromFactors 2 [(2, 2), (13, 1), (269052391, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_269052391 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_1249 : Nat.Prime 1249 := by
  refine primeFromFactors 7 [(2, 5), (3, 1), (13, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_424661 : Nat.Prime 424661 := by
  refine primeFromFactors 2 [(2, 2), (5, 1), (17, 1), (1249, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact prime_1249 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_716633 : Nat.Prime 716633 := by
  refine primeFromFactors 3 [(2, 3), (7, 1), (67, 1), (191, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_3043260864131 : Nat.Prime 3043260864131 := by
  refine primeFromFactors 2 [(2, 1), (5, 1), (424661, 1), (716633, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact prime_424661 | exact prime_716633 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_115384818561587951104978331 : Nat.Prime 115384818561587951104978331 := by
  refine primeFromFactors 2 [(2, 1), (5, 1), (271, 1), (13990724333, 1), (3043260864131, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13990724333 | exact prime_3043260864131 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_2777 : Nat.Prime 2777 := by
  refine primeFromFactors 3 [(2, 3), (347, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide

private theorem prime_1666201 : Nat.Prime 1666201 := by
  refine primeFromFactors 7 [(2, 3), (3, 1), (5, 2), (2777, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact prime_2777 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_2719 : Nat.Prime 2719 := by
  refine primeFromFactors 3 [(2, 1), (3, 2), (151, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_74565857 : Nat.Prime 74565857 := by
  refine primeFromFactors 3 [(2, 5), (857, 1), (2719, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_2719 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_1283 : Nat.Prime 1283 := by
  refine primeFromFactors 2 [(2, 1), (641, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide

private theorem prime_2423 : Nat.Prime 2423 := by
  refine primeFromFactors 5 [(2, 1), (7, 1), (173, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_17579 : Nat.Prime 17579 := by
  refine primeFromFactors 2 [(2, 1), (11, 1), (17, 1), (47, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem prime_35159 : Nat.Prime 35159 := by
  refine primeFromFactors 11 [(2, 1), (17579, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> first | exact prime_17579 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide

private theorem prime_1069 : Nat.Prime 1069 := by
  refine primeFromFactors 6 [(2, 2), (3, 1), (89, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_12829 : Nat.Prime 12829 := by
  refine primeFromFactors 2 [(2, 2), (3, 1), (1069, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_1069 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_23913257 : Nat.Prime 23913257 := by
  refine primeFromFactors 3 [(2, 3), (233, 1), (12829, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> first | exact prime_12829 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide

private theorem prime_126304943591297039 : Nat.Prime 126304943591297039 := by
  refine primeFromFactors 7 [(2, 1), (31, 1), (2423, 1), (35159, 1), (23913257, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2423 | exact prime_35159 | exact prime_23913257 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_3889181823063218424889 : Nat.Prime 3889181823063218424889 := by
  refine primeFromFactors 7 [(2, 3), (3, 1), (1283, 1), (126304943591297039, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact prime_1283 | exact prime_126304943591297039 | decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

def degree4 : List (ℕ × ℕ) := [(2, 29), (3, 1), (5, 1), (31, 1), (97, 1), (12241, 1), (32472031, 1), (1706804017873, 1)]
theorem degree4_product : product degree4 = p ^ 4 - 1 := by decide
theorem degree4_primes : ∀ f ∈ degree4, f.1.Prime := by
  intro f hf
  simp only [degree4, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_12241 | exact prime_32472031 | exact prime_1706804017873 | decide

def degree5 : List (ℕ × ℕ) := [(2, 27), (3, 1), (5, 2), (26321, 1), (1081891, 1), (115384818561587951104978331, 1)]
theorem degree5_product : product degree5 = p ^ 5 - 1 := by decide
theorem degree5_primes : ∀ f ∈ degree5, f.1.Prime := by
  intro f hf
  simp only [degree5, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_26321 | exact prime_1081891 | exact prime_115384818561587951104978331 | decide

def degree8 : List (ℕ × ℕ) := [(2, 30), (3, 1), (5, 1), (17, 1), (31, 1), (97, 1), (12241, 1), (32472031, 1), (1666201, 1), (74565857, 1), (1706804017873, 1), (3889181823063218424889, 1)]
theorem degree8_product : product degree8 = p ^ 8 - 1 := by decide
theorem degree8_primes : ∀ f ∈ degree8, f.1.Prime := by
  intro f hf
  simp only [degree8, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_12241 | exact prime_32472031 | exact prime_1666201 | exact prime_74565857 | exact prime_1706804017873 | exact prime_3889181823063218424889 | decide

end StarkFieldGen.BabyBear.ExtensionFactors
