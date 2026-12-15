import StarkFieldGen.Field.Monty
import StarkFieldGen.Field.PowMod
import Mathlib.GroupTheory.OrderOfElement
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

def twoAdicity : ℕ := 27

private def generatorBase : ℕ := 31

theorem p_sub_one : p - 1 = 2 ^ twoAdicity * 3 * 5 := by decide

theorem prime_dvd_p_sub_one {q : ℕ} (hq : q.Prime) (h : q ∣ p - 1) : q = 2 ∨ q = 3 ∨ q = 5 := by
  rw [p_sub_one] at h
  rcases hq.dvd_mul.1 h with h | h
  · rcases hq.dvd_mul.1 h with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h))
  · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).1 h))

private theorem generator_pow_eq_one : (generatorBase : ZMod p) ^ (p - 1) = 1 :=
  natCast_pow_eq_one 32 (by decide) (by decide)

private theorem generator_pow_div_prime {q : ℕ} (hq : q.Prime) (h : q ∣ p - 1) :
    (generatorBase : ZMod p) ^ ((p - 1) / q) ≠ 1 := by
  rcases prime_dvd_p_sub_one hq h with rfl | rfl | rfl <;>
    exact natCast_pow_ne_one 32 (by decide) (by decide)

theorem p_prime : p.Prime :=
  lucas_primality p (generatorBase : ZMod p) generator_pow_eq_one
    fun _ => generator_pow_div_prime

theorem params : Monty.Params p mu where
  prime := p_prime
  odd := by decide
  lt := by decide
  mu_lt := by decide
  mu_mul := by decide

def encode (n : ℕ) : ℕ := n * Monty.R % p

theorem encode_mem_V (n : ℕ) : encode n ∈ Monty.V p :=
  Nat.mod_lt _ (by decide)

theorem interp_encode (n : ℕ) : Monty.interp p (encode n) = (n : ZMod p) := by
  rw [Monty.interp, encode, ZMod.natCast_mod, Nat.cast_mul, mul_assoc,
    Monty.R_mul_inv params.odd, mul_one]

def ZERO : ℕ := encode 0
def ONE : ℕ := encode 1
def TWO : ℕ := encode 2
def NEG_ONE : ℕ := encode (p - 1)
def GENERATOR : ℕ := encode generatorBase

theorem interp_zero : Monty.interp p ZERO = 0 := by simp [ZERO, interp_encode]
theorem interp_one : Monty.interp p ONE = 1 := by simp [ONE, interp_encode]
theorem interp_two : Monty.interp p TWO = 2 := by simp [TWO, interp_encode]
theorem interp_neg_one : Monty.interp p NEG_ONE = -1 := by
  rw [NEG_ONE, interp_encode, Nat.cast_sub (show 1 ≤ p by decide),
    ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem generator_order : orderOf (Monty.interp p GENERATOR) = p - 1 := by
  rw [GENERATOR, interp_encode]
  exact orderOf_eq_of_pow_and_pow_div_prime (by decide) generator_pow_eq_one
    fun _ => generator_pow_div_prime

def twoAdicGenerator (k : ℕ) : ℕ :=
  encode (powMod p 32 generatorBase ((p - 1) / 2 ^ k))

theorem twoAdicGenerator_order (k : ℕ) (hk : k ≤ twoAdicity) :
    orderOf (Monty.interp p (twoAdicGenerator k)) = 2 ^ k := by
  have hbound : (p - 1) / 2 ^ k < 2 ^ 32 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have horder : orderOf (generatorBase : ZMod p) = p - 1 := by
    simpa only [GENERATOR, interp_encode] using generator_order
  have hdvd : 2 ^ k ∣ p - 1 := by
    rw [p_sub_one]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hk) 3) 5
  rw [twoAdicGenerator, interp_encode, powMod_eq p 32 _ _ hbound,
    ZMod.natCast_mod, Nat.cast_pow, ← horder]
  exact orderOf_pow_orderOf_div (by rw [horder]; decide) (by rwa [horder])

def twoAdicGenerators : List ℕ := (List.range (twoAdicity + 1)).map twoAdicGenerator

theorem twoAdicGenerators_order (k : ℕ) (hk : k < twoAdicGenerators.length) :
    orderOf (Monty.interp p twoAdicGenerators[k]) = 2 ^ k := by
  have hbits : k < twoAdicity + 1 := by
    simpa only [twoAdicGenerators, List.length_map, List.length_range] using hk
  simpa only [twoAdicGenerators, List.getElem_map, List.getElem_range] using
    twoAdicGenerator_order k (Nat.le_of_lt_succ hbits)

end StarkFieldGen.BabyBear
