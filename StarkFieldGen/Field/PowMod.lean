import Mathlib.Data.ZMod.Basic

/-!
# Modular powers by repeated squaring

Lucas primality certificates need facts such as `(31 : ZMod p) ^ (p - 1) = 1` for a 31-bit
`p`. Reducing `^` on `ZMod p` directly recurses on the exponent in unary. `powMod` needs one
step per bit, so `decide` can check its value with a few dozen small `Nat` operations.
-/

namespace StarkFieldGen

/-- `b ^ e % m` when `e < 2 ^ fuel`. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    let r := powMod m fuel (b * b % m) (e / 2)
    if e % 2 = 0 then r else r * b % m

theorem powMod_eq (m : ℕ) : ∀ fuel b e, e < 2 ^ fuel → powMod m fuel b e = b ^ e % m
  | 0, b, e, he => by
    rw [Nat.pow_zero] at he
    rw [show e = 0 by omega, Nat.pow_zero, powMod]
  | fuel + 1, b, e, he => by
    have he' : e / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at he; omega
    have hsq : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
    simp only [powMod, powMod_eq m fuel _ _ he', hsq]
    split
    · rw [show 2 * (e / 2) = e by omega]
    · rw [Nat.mod_mul_mod, ← Nat.pow_succ, show (2 * (e / 2)).succ = e by omega]

theorem natCast_pow_eq_one_iff {n b e : ℕ} : (b : ZMod n) ^ e = 1 ↔ b ^ e % n = 1 % n := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']

theorem natCast_pow_eq_one {n b e : ℕ} (fuel : ℕ) (he : e < 2 ^ fuel)
    (h : powMod n fuel b e = 1 % n) : (b : ZMod n) ^ e = 1 := by
  rwa [natCast_pow_eq_one_iff, ← powMod_eq n fuel b e he]

theorem natCast_pow_ne_one {n b e : ℕ} (fuel : ℕ) (he : e < 2 ^ fuel)
    (h : powMod n fuel b e ≠ 1 % n) : (b : ZMod n) ^ e ≠ 1 := by
  rwa [ne_eq, natCast_pow_eq_one_iff, ← powMod_eq n fuel b e he]

end StarkFieldGen
