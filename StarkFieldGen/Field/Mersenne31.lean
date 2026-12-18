import StarkFieldGen.Field.ExtensionFactors
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-! Mersenne31 uses all 31-bit words, with both zero and the modulus representing zero. -/

namespace StarkFieldGen.Mersenne31

def p : ℕ := 0x7fffffff

def radix : ℕ := 2 ^ 31

def V : Set ℕ := {a | a < radix}

instance (a : ℕ) : Decidable (a ∈ V) := inferInstanceAs (Decidable (a < radix))

def interp (a : ℕ) : ZMod p := (a % p : ℕ)

def ZERO : ℕ := 0
def ONE : ℕ := 1
def TWO : ℕ := 2
def NEG_ONE : ℕ := p - 1
def GENERATOR : ℕ := 7

private def factors : List (ℕ × ℕ) :=
  [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]

private theorem factors_product : ExtensionFactors.product factors = p - 1 := by decide

private theorem factors_prime : ∀ f ∈ factors, f.1.Prime := by
  intro f hf
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem generator_pow : (GENERATOR : ZMod p) ^ (p - 1) = 1 :=
  natCast_pow_eq_one 32 (by decide) (by decide)

private theorem generator_pow_div : ∀ f ∈ factors,
    (GENERATOR : ZMod p) ^ ((p - 1) / f.1) ≠ 1 := by
  intro f hf
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact natCast_pow_ne_one 32 (by decide) (by decide)

theorem p_prime : p.Prime := by
  refine lucas_primality p (GENERATOR : ZMod p) generator_pow ?_
  intro q hq h
  rw [← factors_product] at h
  obtain ⟨f, hf, rfl⟩ := ExtensionFactors.prime_mem_of_dvd hq factors_prime h
  exact generator_pow_div f hf

local instance : Fact p.Prime := ⟨p_prime⟩

theorem interp_eq_cast (a : ℕ) : interp a = (a : ZMod p) :=
  ZMod.natCast_mod a p

theorem generator_order : orderOf (interp GENERATOR) = p - 1 := by
  rw [interp_eq_cast]
  exact ExtensionFactors.generator_order_from_factors
    (by decide) factors factors_product factors_prime generator_pow generator_pow_div

theorem basic_constants :
    ZERO ∈ V ∧ ONE ∈ V ∧ TWO ∈ V ∧ NEG_ONE ∈ V ∧ GENERATOR ∈ V ∧
      interp ZERO = 0 ∧ interp ONE = 1 ∧ interp TWO = 2 ∧ interp NEG_ONE = -1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [interp_eq_cast, ZERO, Nat.cast_zero]
  · rw [interp_eq_cast, ONE, Nat.cast_one]
  · rw [interp_eq_cast, TWO, Nat.cast_two]
  · rw [interp_eq_cast, NEG_ONE, Nat.cast_sub (by decide : 1 ≤ p),
      ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem le_modulus {a : ℕ} (ha : a ∈ V) : a ≤ p := by
  change a < radix at ha
  exact Nat.le_of_lt_succ ha

theorem mem_of_le_modulus {a : ℕ} (ha : a ≤ p) : a ∈ V :=
  Nat.lt_succ_of_le ha

/-- The comparison is sufficient over the admitted storage range. -/
def canonical (a : ℕ) : ℕ := if a = p then 0 else a

theorem canonical_eq_mod {a : ℕ} (ha : a ∈ V) : canonical a = a % p := by
  have hp := le_modulus ha
  by_cases h : a = p
  · simp [canonical, h]
  · exact (ite_eq_right h).trans (Nat.mod_eq_of_lt (lt_of_le_of_ne hp h)).symm

theorem canonical_correct {a : ℕ} (ha : a ∈ V) :
    canonical a < p ∧ canonical a = (interp a).val := by
  rw [canonical_eq_mod ha, interp_eq_cast, ZMod.val_natCast]
  exact ⟨Nat.mod_lt _ p_prime.pos, rfl⟩

theorem canonical_equivalence {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) :
    canonical a = canonical b ↔ interp a = interp b := by
  rw [(canonical_correct ha).2, (canonical_correct hb).2]
  exact ⟨fun h => ZMod.val_injective p h, congrArg ZMod.val⟩

private def reduceSum (n : ℕ) : ℕ := if p ≤ n then n - p else n

private theorem reduceSum_correct {n : ℕ} (hn : n ≤ 2 * p) :
    reduceSum n ∈ V ∧ interp (reduceSum n) = (n : ZMod p) := by
  by_cases h : p ≤ n
  · simp only [reduceSum, ite_eq_left h, interp_eq_cast]
    refine ⟨mem_of_le_modulus (by omega), ?_⟩
    rw [Nat.cast_sub h, ZMod.natCast_self, sub_zero]
  · exact ⟨mem_of_le_modulus (by simpa [reduceSum, h] using (le_of_lt (lt_of_not_ge h))),
      by rw [reduceSum, ite_eq_right h, interp_eq_cast]⟩

def add (a b : ℕ) : ℕ := reduceSum (a + b)

theorem add_fits_u32 {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) : a + b < 2 ^ 32 :=
  (Nat.add_le_add (le_modulus ha) (le_modulus hb)).trans_lt (by decide)

theorem add_correct {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) :
    add a b ∈ V ∧ interp (add a b) = interp a + interp b := by
  have hbound := Nat.add_le_add (le_modulus ha) (le_modulus hb)
  obtain ⟨hv, hi⟩ := reduceSum_correct (n := a + b) (by simpa [two_mul] using hbound)
  exact ⟨hv, hi.trans (by rw [Nat.cast_add, interp_eq_cast, interp_eq_cast])⟩

def sub (a b : ℕ) : ℕ := if b ≤ a then a - b else a + p - b

theorem sub_fits_u32 {a : ℕ} (ha : a ∈ V) : a + p < 2 ^ 32 :=
  add_fits_u32 ha (mem_of_le_modulus le_rfl)

theorem sub_correct {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) :
    sub a b ∈ V ∧ interp (sub a b) = interp a - interp b := by
  have ha' := le_modulus ha
  have hb' := le_modulus hb
  unfold sub
  split
  · rename_i h
    exact ⟨mem_of_le_modulus (by omega), by simp only [interp_eq_cast, Nat.cast_sub h]⟩
  · rename_i h
    exact ⟨mem_of_le_modulus (by omega), by
      simp only [interp_eq_cast, Nat.cast_sub (show b ≤ a + p by omega),
        Nat.cast_add, ZMod.natCast_self, add_zero]⟩

def neg (a : ℕ) : ℕ := p - a

theorem neg_correct {a : ℕ} (ha : a ∈ V) : neg a ∈ V ∧ interp (neg a) = -interp a := by
  refine ⟨mem_of_le_modulus (Nat.sub_le ..), ?_⟩
  simp only [neg, interp_eq_cast, Nat.cast_sub (le_modulus ha), ZMod.natCast_self, zero_sub]

def double (a : ℕ) : ℕ := add a a

theorem double_correct {a : ℕ} (ha : a ∈ V) :
    double a ∈ V ∧ interp (double a) = interp a + interp a :=
  add_correct ha ha

def mul (a b : ℕ) : ℕ :=
  let x := a * b
  reduceSum (x % radix + x / radix)

theorem mul_product_fits_u64 {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) :
    a * b < 2 ^ 64 :=
  (Nat.mul_le_mul (le_modulus ha) (le_modulus hb)).trans_lt (by decide)

theorem mul_fold_fits_u32 {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) :
    (a * b) % radix + (a * b) / radix ≤ 2 * p := by
  have hlo : a * b % radix ≤ p := le_modulus (Nat.mod_lt _ (by decide : 0 < radix))
  have hhi : a * b / radix ≤ p :=
    (Nat.div_le_div_right (Nat.mul_le_mul (le_modulus ha) (le_modulus hb))).trans (by decide)
  omega

theorem mul_correct {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) :
    mul a b ∈ V ∧ interp (mul a b) = interp a * interp b := by
  obtain ⟨hv, hi⟩ := reduceSum_correct (mul_fold_fits_u32 ha hb)
  refine ⟨hv, hi.trans ?_⟩
  have hr : (radix : ZMod p) = 1 := by decide
  calc
    ((a * b % radix + a * b / radix : ℕ) : ZMod p) =
        ((a * b % radix + radix * (a * b / radix) : ℕ) : ZMod p) := by
          simp only [Nat.cast_add, Nat.cast_mul, hr, one_mul]
    _ = interp a * interp b := by
      rw [Nat.mod_add_div, Nat.cast_mul, interp_eq_cast, interp_eq_cast]

def square (a : ℕ) : ℕ := mul a a

theorem square_correct {a : ℕ} (ha : a ∈ V) : square a ∈ V ∧ interp (square a) = interp a ^ 2 := by
  simpa [square, pow_two] using mul_correct ha ha

def halve (a : ℕ) : ℕ := a / 2 + (a % 2) * (radix / 2)

theorem halve_correct {a : ℕ} (ha : a ∈ V) :
    halve a ∈ V ∧ interp (halve a) = interp a * (2 : ZMod p)⁻¹ := by
  have ha' := le_modulus ha
  have hp : p = 2147483647 := rfl
  have hh : radix / 2 = 1073741824 := rfl
  have htwo : (2 : ZMod p) ≠ 0 := by decide
  have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have h : 2 * halve a = a + (a % 2) * p := by
    rcases hmod with h | h <;> simp only [halve, h, zero_mul, one_mul, add_zero, hp, hh] <;> omega
  refine ⟨mem_of_le_modulus ?_, ?_⟩
  · rcases hmod with h | h <;> simp only [halve, h, zero_mul, one_mul, add_zero, hp, hh] <;> omega
  · apply (eq_mul_inv_iff_mul_eq₀ htwo).2
    rw [mul_comm, interp_eq_cast, interp_eq_cast, ← Nat.cast_two, ← Nat.cast_mul, h]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]

end StarkFieldGen.Mersenne31
