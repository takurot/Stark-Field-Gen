import StarkFieldGen.Field.Monty
import StarkFieldGen.Field.PowMod
import Mathlib.NumberTheory.LucasPrimality

/-!
# BabyBear constants

`p = 2^31 - 2^27 + 1` and `μ = p⁻¹ mod 2^32` (SPEC §3.1). Primality uses the Lucas test with
witness 31 and `p - 1 = 2^27 · 3 · 5`, because `norm_num`'s primality extension overflows the
kernel stack on 31-bit numbers.
-/

namespace StarkFieldGen.BabyBear

def p : ℕ := 0x78000001

def mu : ℕ := 0x88000001

theorem p_sub_one : p - 1 = 2 ^ 27 * 3 * 5 := by decide

theorem prime_dvd_p_sub_one {q : ℕ} (hq : q.Prime) (h : q ∣ p - 1) : q = 2 ∨ q = 3 ∨ q = 5 := by
  rw [p_sub_one] at h
  rcases hq.dvd_mul.1 h with h | h
  · rcases hq.dvd_mul.1 h with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h))
  · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).1 h))

theorem p_prime : p.Prime := by
  refine lucas_primality p ((31 : ℕ) : ZMod p) (natCast_pow_eq_one 32 (by decide) (by decide)) ?_
  intro q hq h
  rcases prime_dvd_p_sub_one hq h with rfl | rfl | rfl <;>
    exact natCast_pow_ne_one 32 (by decide) (by decide)

theorem params : Monty.Params p mu where
  prime := p_prime
  odd := by decide
  lt := by decide
  mu_lt := by decide
  mu_mul := by decide

end StarkFieldGen.BabyBear
