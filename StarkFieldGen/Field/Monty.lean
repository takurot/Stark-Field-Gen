import Mathlib.Data.ZMod.Basic

/-!
# Montgomery representation with `R = 2^32`

The definitions take `p` and `μ` as parameters (SPEC §1.3). A concrete field proves `Params`
for its constants and reuses every theorem stated over `Params`.
-/

namespace StarkFieldGen.Monty

def R : ℕ := 2 ^ 32

/-- Side conditions of the subtractive Montgomery reduction with `μ = p⁻¹ mod 2^32`
(SPEC §3.1). -/
structure Params (p mu : ℕ) : Prop where
  prime : p.Prime
  odd : p % 2 = 1
  lt : p < 2 ^ 31
  mu_lt : mu < 2 ^ 32
  mu_mul : mu * p % 2 ^ 32 = 1

/-- Valid stored values. -/
def V (p : ℕ) : Set ℕ := {a | a < p}

/-- The field element a stored value represents, `a · R⁻¹`. -/
def interp (p a : ℕ) : ZMod p := a * (R : ZMod p)⁻¹

theorem R_isUnit {p : ℕ} (hp : p % 2 = 1) : IsUnit (R : ZMod p) := by
  have h2 : Nat.Coprime 2 p := by rw [Nat.Coprime, Nat.gcd_rec, hp, Nat.gcd_one_left]
  exact (ZMod.isUnit_iff_coprime R p).2 (Nat.Coprime.pow_left 32 h2)

theorem R_mul_inv {p : ℕ} (hp : p % 2 = 1) : (R : ZMod p) * (R : ZMod p)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (R_isUnit hp)

end StarkFieldGen.Monty
