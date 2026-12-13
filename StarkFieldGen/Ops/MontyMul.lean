import StarkFieldGen.IR.Semantics
import StarkFieldGen.IR.Check
import StarkFieldGen.Field.BabyBear

/-!
# Scalar Montgomery multiplication

`mulProg p mu` is the subtractive Montgomery product of SPEC §3.1, written as a `SimdIR`
program that follows Plonky3's `monty_reduce` line for line. The theorems take `p` and `mu`
as parameters under `Monty.Params` and are then specialized to BabyBear:

* Theorem 1 (`mulProg_mem_V`): the output stays in `V p`.
* Theorem 2 (`mulProg_interp`): the output represents the product in `ZMod p`.
* Theorem 3 (`mulProg_exact`): each intermediate register holds the exact integer value the
  algorithm assumes. The subtraction and the final correction add wrap exactly in the borrow
  case. The product `x * mu` may wrap on its own, which is harmless because only its low 32 bits
  (`t`) are used.
-/

namespace StarkFieldGen

open IR Monty

def mulProg (p mu : ℕ) : Program where
  inputs := [.u32, .u32]
  body := [
    ⟨.mulWide, [.reg 0, .reg 1]⟩,
    ⟨.mul .w64, [.reg 2, .imm mu]⟩,
    ⟨.and .w64, [.reg 3, .imm 0xffffffff]⟩,
    ⟨.mul .w64, [.reg 4, .imm p]⟩,
    ⟨.sub .w64, [.reg 2, .reg 5]⟩,
    ⟨.ltu .w64, [.reg 2, .reg 5]⟩,
    ⟨.shr .w64 32, [.reg 6]⟩,
    ⟨.trunc .w64 .w32, [.reg 8]⟩,
    ⟨.select .w32, [.reg 7, .imm p, .imm 0]⟩,
    ⟨.add .w32, [.reg 9, .reg 10]⟩]
  outputs := [11]

/-- Values of registers `r2` to `r11` of `mulProg`, in order. -/
structure MontyTrace where
  x : ℕ
  xmu : ℕ
  t : ℕ
  u : ℕ
  d : ℕ
  borrow : ℕ
  dhi : ℕ
  hi : ℕ
  corr : ℕ
  out : ℕ

/-- The registers of `mulProg`, computed with the same masks as `eval`. -/
def montyTrace (p mu a b : ℕ) : MontyTrace :=
  let x := a * b % 2 ^ 64
  let xmu := x * mu % 2 ^ 64
  let t := (xmu &&& 0xffffffff) % 2 ^ 64
  let u := t * p % 2 ^ 64
  let d := (x + 2 ^ 64 - u) % 2 ^ 64
  let borrow := (if x < u then 1 else 0) % 2 ^ 1
  let dhi := (d >>> 32) % 2 ^ 64
  let hi := dhi % 2 ^ 32
  let corr := (if borrow = 1 then p else 0) % 2 ^ 32
  ⟨x, xmu, t, u, d, borrow, dhi, hi, corr, (hi + corr) % 2 ^ 32⟩

def MontyTrace.regs (a b : ℕ) (tr : MontyTrace) : List ℕ :=
  [a, b, tr.x, tr.xmu, tr.t, tr.u, tr.d, tr.borrow, tr.dhi, tr.hi, tr.corr, tr.out]

def montyRef (p mu a b : ℕ) : ℕ := (montyTrace p mu a b).out

theorem execBody_mulProg (p mu a b : ℕ) :
    execBody [a, b] (mulProg p mu).body = some ((montyTrace p mu a b).regs a b) := rfl

theorem eval_mulProg {p mu a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    eval (mulProg p mu) [a, b] = some [montyRef p mu a b] := by
  have hfit : inputsFit (mulProg p mu).inputs [a, b] = true := by
    simp only [mulProg, inputsFit, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ha, hb⟩
  rw [eval, hfit]
  rfl

section Steps

/-! Each register in terms of earlier ones, with bit operations replaced by arithmetic. -/

variable (p mu a b : ℕ)

theorem montyTrace_x : (montyTrace p mu a b).x = a * b % 2 ^ 64 := rfl

theorem montyTrace_t : (montyTrace p mu a b).t = (montyTrace p mu a b).x * mu % 2 ^ 32 := by
  change ((a * b % 2 ^ 64) * mu % 2 ^ 64 &&& 0xffffffff) % 2 ^ 64 = (a * b % 2 ^ 64) * mu % 2 ^ 32
  rw [show (0xffffffff : ℕ) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem montyTrace_u : (montyTrace p mu a b).u = (montyTrace p mu a b).t * p % 2 ^ 64 := rfl

theorem montyTrace_d :
    (montyTrace p mu a b).d =
      ((montyTrace p mu a b).x + 2 ^ 64 - (montyTrace p mu a b).u) % 2 ^ 64 := rfl

theorem montyTrace_borrow :
    (montyTrace p mu a b).borrow =
      if (montyTrace p mu a b).x < (montyTrace p mu a b).u then 1 else 0 := by
  change (if (montyTrace p mu a b).x < (montyTrace p mu a b).u then 1 else 0) % 2 ^ 1 = _
  by_cases hc : (montyTrace p mu a b).x < (montyTrace p mu a b).u <;> simp [hc]

theorem montyTrace_hi : (montyTrace p mu a b).hi = (montyTrace p mu a b).d / 2 ^ 32 % 2 ^ 32 := by
  change ((montyTrace p mu a b).d >>> 32) % 2 ^ 64 % 2 ^ 32 = _
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem montyTrace_corr :
    (montyTrace p mu a b).corr =
      if (montyTrace p mu a b).x < (montyTrace p mu a b).u then p % 2 ^ 32 else 0 := by
  change (if (montyTrace p mu a b).borrow = 1 then p else 0) % 2 ^ 32 = _
  rw [montyTrace_borrow]
  by_cases hc : (montyTrace p mu a b).x < (montyTrace p mu a b).u <;> simp [hc]

theorem montyTrace_out :
    (montyTrace p mu a b).out = ((montyTrace p mu a b).hi + (montyTrace p mu a b).corr) % 2 ^ 32 :=
  rfl

end Steps

section Exact

variable {p mu a b : ℕ}

private theorem lt_two_pow_32 (h : Params p mu) (ha : a ∈ V p) : a < 2 ^ 32 := by
  have := h.lt
  change a < p at ha
  omega

private theorem mul_lt (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) : a * b < p * 2 ^ 31 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt (Nat.lt_trans hb h.lt)))
    (Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos 31))

private theorem t_lt : (montyTrace p mu a b).t < 2 ^ 32 := by
  rw [montyTrace_t]
  exact Nat.mod_lt _ (Nat.two_pow_pos 32)

/-- Theorem 3: `mul_wide` does not wrap. -/
theorem montyTrace_x_eq (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    (montyTrace p mu a b).x = a * b := by
  have := mul_lt h ha hb
  have := h.lt
  rw [montyTrace_x]
  omega

/-- Theorem 3: the `and64` mask keeps `x · μ mod 2^32`. -/
theorem montyTrace_t_eq (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    (montyTrace p mu a b).t = a * b * mu % 2 ^ 32 := by
  rw [montyTrace_t, montyTrace_x_eq h ha hb]

/-- Theorem 3: the second `mul64` does not wrap. -/
theorem montyTrace_u_eq (h : Params p mu) :
    (montyTrace p mu a b).u = (montyTrace p mu a b).t * p := by
  have := Nat.mul_lt_mul_of_pos_right (t_lt (p := p) (mu := mu) (a := a) (b := b)) h.prime.pos
  have := h.lt
  rw [montyTrace_u]
  omega

/-- Theorem 3: `x - u` is divisible by `2^32`, because `μ · p ≡ 1`. -/
theorem montyTrace_x_modEq_u (h : Params p mu) :
    (montyTrace p mu a b).x ≡ (montyTrace p mu a b).u [MOD 2 ^ 32] := by
  rw [montyTrace_u_eq h, montyTrace_t]
  change (montyTrace p mu a b).x % 2 ^ 32 = (montyTrace p mu a b).x * mu % 2 ^ 32 * p % 2 ^ 32
  rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, h.mu_mul, Nat.mul_one, Nat.mod_mod]

private theorem spec (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    let tr := montyTrace p mu a b
    tr.d + tr.u = tr.x + 2 ^ 64 * tr.borrow ∧
    2 ^ 32 * tr.hi = tr.d ∧
    tr.out + 2 ^ 32 * tr.borrow = tr.hi + tr.corr ∧
    2 ^ 32 * tr.out + tr.u = tr.x + 2 ^ 32 * p * tr.borrow ∧
    tr.out < p := by
  dsimp only
  have hx := montyTrace_x_eq h ha hb
  have hab := mul_lt h ha hb
  have hu := montyTrace_u_eq (a := a) (b := b) h
  have hup := Nat.mul_lt_mul_of_pos_right (t_lt (p := p) (mu := mu) (a := a) (b := b)) h.prime.pos
  have hmod : (montyTrace p mu a b).x % 2 ^ 32 = (montyTrace p mu a b).u % 2 ^ 32 :=
    montyTrace_x_modEq_u h
  have hp := h.lt
  have hd := montyTrace_d p mu a b
  have hborrow := montyTrace_borrow p mu a b
  have hhi := montyTrace_hi p mu a b
  have hcorr := montyTrace_corr p mu a b
  have hout := montyTrace_out p mu a b
  -- omega reads `x / 2 ^ 32` as an atom but `x / 4294967296` as a division.
  simp only [Nat.reducePow] at hhi
  by_cases hc : (montyTrace p mu a b).x < (montyTrace p mu a b).u
  · rw [ite_eq_left hc] at hborrow hcorr
    rw [hborrow]
    omega
  · rw [ite_eq_right hc] at hborrow hcorr
    rw [hborrow]
    omega

/-- Theorem 3: `sub64` wraps exactly when `borrow` is set. -/
theorem montyTrace_d_eq (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    (montyTrace p mu a b).d + (montyTrace p mu a b).u =
      (montyTrace p mu a b).x + 2 ^ 64 * (montyTrace p mu a b).borrow :=
  (spec h ha hb).1

/-- Theorem 3: `shr64` drops only zero bits and `trunc64_32` drops nothing. -/
theorem montyTrace_hi_eq (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    2 ^ 32 * (montyTrace p mu a b).hi = (montyTrace p mu a b).d :=
  (spec h ha hb).2.1

/-- Theorem 3: `add32` wraps exactly when `borrow` is set. -/
theorem montyTrace_out_eq (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    (montyTrace p mu a b).out + 2 ^ 32 * (montyTrace p mu a b).borrow =
      (montyTrace p mu a b).hi + (montyTrace p mu a b).corr :=
  (spec h ha hb).2.2.1

/-- The Montgomery identity `2^32 · out + t · p = a · b + 2^32 · p · borrow`. -/
theorem montyTrace_identity (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    2 ^ 32 * (montyTrace p mu a b).out + (montyTrace p mu a b).t * p =
      a * b + 2 ^ 32 * p * (montyTrace p mu a b).borrow := by
  rw [← montyTrace_u_eq h, ← montyTrace_x_eq h ha hb]
  exact (spec h ha hb).2.2.2.1

theorem montyRef_mem_V (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    montyRef p mu a b ∈ V p :=
  (spec h ha hb).2.2.2.2

theorem interp_montyRef (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    interp p (montyRef p mu a b) = interp p a * interp p b := by
  have hkey := congrArg (Nat.cast : ℕ → ZMod p) (montyTrace_identity h ha hb)
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul,
    add_zero] at hkey
  change (R : ZMod p) * (montyRef p mu a b : ZMod p) = a * b at hkey
  have hR := R_mul_inv (p := p) h.odd
  simp only [interp]
  calc (montyRef p mu a b : ZMod p) * (R : ZMod p)⁻¹
      = (montyRef p mu a b : ZMod p) * ((R : ZMod p) * (R : ZMod p)⁻¹) * (R : ZMod p)⁻¹ := by
        rw [hR, mul_one]
    _ = (R : ZMod p) * (montyRef p mu a b : ZMod p) * ((R : ZMod p)⁻¹ * (R : ZMod p)⁻¹) := by
        simp only [mul_comm, mul_assoc, mul_left_comm]
    _ = a * (R : ZMod p)⁻¹ * (b * (R : ZMod p)⁻¹) := by
        rw [hkey, mul_mul_mul_comm]

end Exact

section Program

variable {p mu a b : ℕ}

/-- Theorem 1. -/
theorem mulProg_mem_V (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    ∃ c, eval (mulProg p mu) [a, b] = some [c] ∧ c ∈ V p :=
  ⟨_, eval_mulProg (lt_two_pow_32 h ha) (lt_two_pow_32 h hb), montyRef_mem_V h ha hb⟩

/-- Theorem 2. -/
theorem mulProg_interp (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    ∃ c, eval (mulProg p mu) [a, b] = some [c] ∧ interp p c = interp p a * interp p b :=
  ⟨_, eval_mulProg (lt_two_pow_32 h ha) (lt_two_pow_32 h hb), interp_montyRef h ha hb⟩

/-- Theorem 3, bundled: the registers of `mulProg` are `montyTrace`, and its intermediates
match exact integer values. -/
theorem mulProg_exact (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    let tr := montyTrace p mu a b
    execBody [a, b] (mulProg p mu).body = some (tr.regs a b) ∧
    tr.x = a * b ∧
    tr.t = a * b * mu % 2 ^ 32 ∧
    tr.u = tr.t * p ∧
    tr.x ≡ tr.u [MOD 2 ^ 32] ∧
    tr.borrow = (if tr.x < tr.u then 1 else 0) ∧
    tr.d + tr.u = tr.x + 2 ^ 64 * tr.borrow ∧
    2 ^ 32 * tr.hi = tr.d ∧
    tr.out + 2 ^ 32 * tr.borrow = tr.hi + tr.corr :=
  ⟨execBody_mulProg p mu a b, montyTrace_x_eq h ha hb, montyTrace_t_eq h ha hb,
    montyTrace_u_eq h, montyTrace_x_modEq_u h, montyTrace_borrow p mu a b,
    montyTrace_d_eq h ha hb, montyTrace_hi_eq h ha hb, montyTrace_out_eq h ha hb⟩

end Program

namespace BabyBear

theorem mulProg_wellTyped : wellTyped (mulProg p mu) = true := by decide

variable {a b : ℕ}

theorem mulProg_mem_V (ha : a ∈ V p) (hb : b ∈ V p) :
    ∃ c, eval (mulProg p mu) [a, b] = some [c] ∧ c ∈ V p :=
  StarkFieldGen.mulProg_mem_V params ha hb

theorem mulProg_interp (ha : a ∈ V p) (hb : b ∈ V p) :
    ∃ c, eval (mulProg p mu) [a, b] = some [c] ∧ interp p c = interp p a * interp p b :=
  StarkFieldGen.mulProg_interp params ha hb

theorem mulProg_exact (ha : a ∈ V p) (hb : b ∈ V p) :
    let tr := montyTrace p mu a b
    execBody [a, b] (mulProg p mu).body = some (tr.regs a b) ∧
    tr.x = a * b ∧
    tr.t = a * b * mu % 2 ^ 32 ∧
    tr.u = tr.t * p ∧
    tr.x ≡ tr.u [MOD 2 ^ 32] ∧
    tr.borrow = (if tr.x < tr.u then 1 else 0) ∧
    tr.d + tr.u = tr.x + 2 ^ 64 * tr.borrow ∧
    2 ^ 32 * tr.hi = tr.d ∧
    tr.out + 2 ^ 32 * tr.borrow = tr.hi + tr.corr :=
  StarkFieldGen.mulProg_exact params ha hb

end BabyBear

end StarkFieldGen
