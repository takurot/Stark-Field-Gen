import StarkFieldGen.Field.PowMod
import Mathlib.NumberTheory.LucasPrimality

namespace StarkFieldGen.ExtensionFactors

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

theorem primeFromFactors {n : ℕ} (witness : ℕ) (factors : List (ℕ × ℕ))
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

theorem generator_order_from_factors {M : Type} [Monoid M] {x : M} {n : ℕ}
    (hn : 0 < n) (factors : List (ℕ × ℕ)) (hprod : product factors = n)
    (hprimes : ∀ f ∈ factors, f.1.Prime)
    (hpow : x ^ n = 1) (hdiv : ∀ f ∈ factors, x ^ (n / f.1) ≠ 1) :
    orderOf x = n := by
  apply orderOf_eq_of_pow_and_pow_div_prime hn hpow
  intro q hq hdvd
  rw [← hprod] at hdvd
  obtain ⟨f, hf, rfl⟩ := prime_mem_of_dvd hq hprimes hdvd
  exact hdiv f hf

end StarkFieldGen.ExtensionFactors
