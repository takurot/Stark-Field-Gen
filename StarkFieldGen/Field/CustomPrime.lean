import StarkFieldGen.Field.Monty
import StarkFieldGen.Field.PowMod
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factors

namespace StarkFieldGen.CustomPrime

/-- A complete factorization and the modular powers required by the Lucas criterion. -/
structure Witness (p g : ℕ) where
  factors : List ℕ
  product : factors.prod = p - 1
  fullPower : powMod p 32 g (p - 1) = 1 % p
  checks : factors.Forall fun q => q.Prime ∧ powMod p 32 g ((p - 1) / q) ≠ 1 % p

theorem fullPower {p g : ℕ} (w : Witness p g) (hwidth : p < 2 ^ 32) :
    (g : ZMod p) ^ (p - 1) = 1 :=
  natCast_pow_eq_one 32 (lt_of_le_of_lt (Nat.sub_le ..) hwidth) w.fullPower

theorem powerDivPrime {p g q : ℕ} (w : Witness p g) (hwidth : p < 2 ^ 32)
    (hq : q.Prime) (hdvd : q ∣ p - 1) : (g : ZMod p) ^ ((p - 1) / q) ≠ 1 := by
  have hc := List.forall_iff_forall_mem.mp w.checks
  have hmem : q ∈ w.factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun r hr => Nat.prime_iff.mp (hc r hr).1) (by rwa [w.product])
  exact natCast_pow_ne_one 32
    (lt_of_le_of_lt ((Nat.div_le_self ..).trans (Nat.sub_le ..)) hwidth) (hc q hmem).2

theorem prime {p g : ℕ} (w : Witness p g) (hwidth : p < 2 ^ 32) : p.Prime :=
  lucas_primality p (g : ZMod p) (fullPower w hwidth) fun _ => powerDivPrime w hwidth

theorem generator_order {p g : ℕ} (w : Witness p g) (hwidth : p < 2 ^ 32)
    (hp : 1 < p) : orderOf (g : ZMod p) = p - 1 :=
  orderOf_eq_of_pow_and_pow_div_prime (by omega) (fullPower w hwidth)
    fun _ => powerDivPrime w hwidth

def encode (p n : ℕ) : ℕ := n * Monty.R % p

theorem interp_encode {p n : ℕ} (hodd : p % 2 = 1) :
    Monty.interp p (encode p n) = (n : ZMod p) := by
  rw [Monty.interp, encode, ZMod.natCast_mod, Nat.cast_mul, mul_assoc,
    Monty.R_mul_inv hodd, mul_one]

def twoAdicGenerator (p g k : ℕ) : ℕ :=
  encode p (powMod p 32 g ((p - 1) / 2 ^ k))

theorem twoAdicGenerator_order {p g k : ℕ} (w : Witness p g) (hp : 1 < p)
    (hwidth : p < 2 ^ 32) (hodd : p % 2 = 1) (hdiv : 2 ^ k ∣ p - 1) :
    orderOf (Monty.interp p (twoAdicGenerator p g k)) = 2 ^ k := by
  have hbound : (p - 1) / 2 ^ k < 2 ^ 32 :=
    lt_of_le_of_lt ((Nat.div_le_self ..).trans (Nat.sub_le ..)) hwidth
  have horder := generator_order w hwidth hp
  rw [twoAdicGenerator, interp_encode hodd, powMod_eq p 32 _ _ hbound,
    ZMod.natCast_mod, Nat.cast_pow, ← horder]
  exact orderOf_pow_orderOf_div (by rw [horder]; omega) (by rwa [horder])

end StarkFieldGen.CustomPrime
