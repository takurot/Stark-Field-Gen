import StarkFieldGen.Field.ExtensionFactors
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-! Goldilocks uses every 64-bit word, including non-canonical representatives. -/

namespace StarkFieldGen.Goldilocks

def limb : ℕ := 2 ^ 32
def radix : ℕ := 2 ^ 64
def epsilon : ℕ := limb - 1
def p : ℕ := 0xffffffff00000001

def V : Set ℕ := {a | a < radix}

instance (a : ℕ) : Decidable (a ∈ V) := inferInstanceAs (Decidable (a < radix))

def interp (a : ℕ) : ZMod p := (a : ZMod p)

def ZERO : ℕ := 0
def ONE : ℕ := 1
def TWO : ℕ := 2
def NEG_ONE : ℕ := p - 1
def GENERATOR : ℕ := 7
def twoAdicity : ℕ := 32

private def factors : List (ℕ × ℕ) :=
  [(2, 32), (3, 1), (5, 1), (17, 1), (257, 1), (65537, 1)]

private theorem factors_product : ExtensionFactors.product factors = p - 1 := by decide

private theorem factors_prime : ∀ f ∈ factors, f.1.Prime := by
  intro f hf
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
private theorem generator_pow : (GENERATOR : ZMod p) ^ (p - 1) = 1 :=
  natCast_pow_eq_one 64 (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem generator_pow_div : ∀ f ∈ factors,
    (GENERATOR : ZMod p) ^ ((p - 1) / f.1) ≠ 1 := by
  intro f hf
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact natCast_pow_ne_one 64 (by decide) (by decide)

theorem p_prime : p.Prime := by
  refine lucas_primality p (GENERATOR : ZMod p) generator_pow ?_
  intro q hq h
  rw [← factors_product] at h
  obtain ⟨f, hf, rfl⟩ := ExtensionFactors.prime_mem_of_dvd hq factors_prime h
  exact generator_pow_div f hf

instance : Fact p.Prime := ⟨p_prime⟩

theorem interp_eq_cast (a : ℕ) : interp a = (a : ZMod p) := rfl

theorem generator_order : orderOf (interp GENERATOR) = p - 1 :=
  ExtensionFactors.generator_order_from_factors
    (by decide) factors factors_product factors_prime generator_pow generator_pow_div

def twoAdicGenerator (k : ℕ) : ℕ :=
  powMod p 64 GENERATOR ((p - 1) / 2 ^ k)

theorem twoAdicGenerator_order (k : ℕ) (hk : k ≤ twoAdicity) :
    orderOf (interp (twoAdicGenerator k)) = 2 ^ k := by
  have hbound : (p - 1) / 2 ^ k < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have horder : orderOf (GENERATOR : ZMod p) = p - 1 := generator_order
  have hdvd : 2 ^ k ∣ p - 1 := by
    rw [show p - 1 = 2 ^ twoAdicity * 0xffffffff by decide]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hk) _
  rw [interp_eq_cast, twoAdicGenerator, powMod_eq p 64 _ _ hbound,
    ZMod.natCast_mod, Nat.cast_pow, ← horder]
  exact orderOf_pow_orderOf_div (by rw [horder]; decide) (by rwa [horder])

def twoAdicGenerators : List ℕ := (List.range (twoAdicity + 1)).map twoAdicGenerator

theorem twoAdicGenerators_order (k : ℕ) (hk : k < twoAdicGenerators.length) :
    orderOf (interp twoAdicGenerators[k]) = 2 ^ k := by
  have hbits : k < twoAdicity + 1 := by
    simpa only [twoAdicGenerators, List.length_map, List.length_range] using hk
  simpa only [twoAdicGenerators, List.getElem_map, List.getElem_range] using
    twoAdicGenerator_order k (Nat.le_of_lt_succ hbits)

theorem basic_constants :
    ZERO ∈ V ∧ ONE ∈ V ∧ TWO ∈ V ∧ NEG_ONE ∈ V ∧ GENERATOR ∈ V ∧
      interp ZERO = 0 ∧ interp ONE = 1 ∧ interp TWO = 2 ∧ interp NEG_ONE = -1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [interp_eq_cast, ZERO, Nat.cast_zero]
  · rw [interp_eq_cast, ONE, Nat.cast_one]
  · rw [interp_eq_cast, TWO, Nat.cast_two]
  · rw [interp_eq_cast, NEG_ONE, Nat.cast_sub (by decide : 1 ≤ p),
      ZMod.natCast_self, Nat.cast_one, zero_sub]

def canonical (a : ℕ) : ℕ := if a < p then a else a - p

theorem canonical_eq_mod {a : ℕ} (ha : a ∈ V) : canonical a = a % p := by
  change a < radix at ha
  by_cases h : a < p
  · simp [canonical, h, Nat.mod_eq_of_lt h]
  · have hle : p ≤ a := Nat.le_of_not_gt h
    have hsmall : a - p < p := by simp only [radix, p] at *; omega
    rw [canonical, ite_eq_right h]
    calc
      a - p = (a - p) % p := (Nat.mod_eq_of_lt hsmall).symm
      _ = (a - p + p) % p := (Nat.add_mod_right _ _).symm
      _ = a % p := by rw [Nat.sub_add_cancel hle]

theorem canonical_correct {a : ℕ} (ha : a ∈ V) :
    canonical a < p ∧ canonical a = (interp a).val := by
  rw [canonical_eq_mod ha, interp_eq_cast, ZMod.val_natCast]
  exact ⟨Nat.mod_lt _ p_prime.pos, rfl⟩

theorem canonical_equivalence {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) :
    canonical a = canonical b ↔ interp a = interp b := by
  rw [(canonical_correct ha).2, (canonical_correct hb).2]
  exact ⟨fun h => ZMod.val_injective p h, congrArg ZMod.val⟩

def add (a b : ℕ) : ℕ :=
  let sum := a + b
  if sum < radix then sum else
    let t := sum - radix + epsilon
    if t < radix then t else t - radix + epsilon

def sub (a b : ℕ) : ℕ :=
  if b ≤ a then a - b else
    let t := radix + a - b
    if epsilon ≤ t then t - epsilon else radix + t - epsilon - epsilon

private theorem cast_eq_of_add_p {a b : ℕ} (h : a + p = b) :
    (a : ZMod p) = (b : ZMod p) := by
  rw [← h, Nat.cast_add, ZMod.natCast_self, add_zero]

theorem add_correct {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) :
    add a b ∈ V ∧ interp (add a b) = interp a + interp b := by
  change a < radix at ha
  change b < radix at hb
  suffices h : add a b < radix ∧ (add a b : ZMod p) = (↑(a + b) : ZMod p) by
    exact ⟨h.1, h.2.trans (Nat.cast_add a b)⟩
  simp only [add]
  split
  · rename_i h
    exact ⟨h, rfl⟩
  · rename_i h
    split
    · rename_i ht
      exact ⟨ht, cast_eq_of_add_p (by simp only [radix, epsilon, limb, p] at *; omega)⟩
    · rename_i ht
      refine ⟨by simp only [radix, epsilon, limb, p] at *; omega, ?_⟩
      exact (cast_eq_of_add_p (b := a + b - radix + epsilon)
        (by simp only [radix, epsilon, limb, p] at *; omega)).trans
        (cast_eq_of_add_p (by simp only [radix, epsilon, limb, p] at *; omega))

theorem sub_correct {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) :
    sub a b ∈ V ∧ interp (sub a b) = interp a - interp b := by
  change a < radix at ha
  change b < radix at hb
  suffices h : sub a b < radix ∧ ((sub a b + b : ℕ) : ZMod p) = (a : ZMod p) by
    exact ⟨h.1, eq_sub_of_add_eq (by simpa only [interp_eq_cast, Nat.cast_add] using h.2)⟩
  simp only [sub]
  split
  · rename_i h
    exact ⟨by omega, by rw [Nat.sub_add_cancel h]⟩
  · rename_i h
    split
    · rename_i ht
      refine ⟨by simp only [radix, epsilon, limb, p] at *; omega, ?_⟩
      exact (cast_eq_of_add_p (a := a) (by simp only [radix, epsilon, limb, p] at *; omega)).symm
    · rename_i ht
      refine ⟨by simp only [radix, epsilon, limb, p] at *; omega, ?_⟩
      exact ((cast_eq_of_add_p (b := a + p) rfl).trans
        (cast_eq_of_add_p (by simp only [radix, epsilon, limb, p] at *; omega))).symm

def neg (a : ℕ) : ℕ := sub 0 a
def double (a : ℕ) : ℕ := add a a

theorem neg_correct {a : ℕ} (ha : a ∈ V) :
    neg a ∈ V ∧ interp (neg a) = -interp a := by
  simpa [neg, interp_eq_cast] using sub_correct (by decide : 0 ∈ V) ha

theorem double_correct {a : ℕ} (ha : a ∈ V) :
    double a ∈ V ∧ interp (double a) = interp a + interp a :=
  add_correct ha ha

/-- Reduce the high word using 2^64 = 2^32 - 1 and 2^32 * (2^32 - 1) = -1 in the field. -/
def reduceProduct (lo hi : ℕ) : ℕ :=
  add (sub lo (hi / limb)) (hi % limb * epsilon)

/-- The high limb bounds rule out a second borrow or carry in product reduction. -/
theorem reduceProduct_single_corrections {lo hi : ℕ}
    (hlo : lo < radix) (hhi : hi < radix) :
    reduceProduct lo hi =
      let q := hi / limb
      let t := if q ≤ lo then lo - q else radix + lo - q - epsilon
      let s := t + (hi % limb * epsilon)
      if s < radix then s else s - radix + epsilon := by
  have hquot : hi / limb ≤ epsilon := by
    simp only [limb, epsilon, radix] at *
    omega
  have hrem : hi % limb ≤ epsilon := by
    have h := Nat.mod_lt hi (by decide : 0 < limb)
    simp only [epsilon] at *
    omega
  have hfold : hi % limb * epsilon ≤ radix - epsilon :=
    (Nat.mul_le_mul_right epsilon hrem).trans (by decide)
  have hs : sub lo (hi / limb) =
      if hi / limb ≤ lo then lo - hi / limb else radix + lo - hi / limb - epsilon := by
    unfold sub
    split
    · rfl
    · rw [ite_eq_left (by simp only [radix, epsilon, limb] at *; omega)]
  have ht : sub lo (hi / limb) < radix :=
    (sub_correct (show lo ∈ V from hlo) (show hi / limb ∈ V from
      lt_of_le_of_lt (Nat.div_le_self _ _) hhi)).1
  change add (sub lo (hi / limb)) (hi % limb * epsilon) = _
  dsimp only
  rw [← hs]
  have hrad : epsilon ≤ radix := by decide
  by_cases h : sub lo (hi / limb) + hi % limb * epsilon < radix
  · simp only [add, h, ite_true]
  · have hsingle : sub lo (hi / limb) + hi % limb * epsilon - radix + epsilon < radix := by
      omega
    simp only [add, h, hsingle, ite_false, ite_true]

def mul (a b : ℕ) : ℕ :=
  let product := a * b
  reduceProduct (product % radix) (product / radix)

theorem limb_product_fits (hi : ℕ) : hi % limb * epsilon < radix := by
  have h := Nat.mod_lt hi (by decide : 0 < limb)
  simp only [radix, epsilon, limb] at *
  omega

theorem reduceProduct_correct {lo hi : ℕ} (hlo : lo < radix) (hhi : hi < radix) :
    reduceProduct lo hi ∈ V ∧ interp (reduceProduct lo hi) = (↑(lo + radix * hi) : ZMod p) := by
  have hquot : hi / limb ∈ V := lt_of_le_of_lt (Nat.div_le_self _ _) hhi
  obtain ⟨hsub, hs⟩ := sub_correct (show lo ∈ V from hlo) hquot
  obtain ⟨hv, ha⟩ := add_correct hsub (show hi % limb * epsilon ∈ V from limb_product_fits hi)
  refine ⟨hv, ?_⟩
  have hr : (radix : ZMod p) = (epsilon : ZMod p) := by decide
  have hcarry : (limb : ZMod p) * ↑epsilon = -1 := by decide
  have hh : (↑hi : ZMod p) = ↑(hi % limb) + ↑limb * ↑(hi / limb) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  simp only [reduceProduct, ha, hs, interp_eq_cast, Nat.cast_add, Nat.cast_mul]
  rw [hr, hh, mul_add, ← mul_assoc, mul_comm (epsilon : ZMod p) ↑limb, hcarry]
  ring

theorem mul_product_fits {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) :
    a * b < 2 ^ 128 := by
  change a * b < radix * radix
  exact Nat.mul_lt_mul_of_lt_of_lt ha hb

/-- The equal cross products in a square share a single 32-bit multiplication. -/
theorem square_words (a : ℕ) :
    let lo := a % limb
    let hi := a / limb
    let ll := lo * lo
    let cross := lo * hi
    let hh := hi * hi
    (ll + cross * 2 ^ 33) % radix = a * a % radix ∧
      hh + (cross + ll / 2 ^ 33) / 2 ^ 31 = a * a / radix := by
  let ll := (a % limb) * (a % limb)
  let cross := (a % limb) * (a / limb)
  let hh := (a / limb) * (a / limb)
  let middle := cross + ll / 2 ^ 33
  let low := ll % 2 ^ 33 + middle % 2 ^ 31 * 2 ^ 33
  have hlow : low < radix := by
    have h₁ := Nat.mod_lt ll (by decide : 0 < 2 ^ 33)
    have h₂ := Nat.mod_lt middle (by decide : 0 < 2 ^ 31)
    simp only [low, radix]
    omega
  have hsplit : ll + cross * 2 ^ 33 = low + radix * (middle / 2 ^ 31) := by
    have h₁ := Nat.mod_add_div ll (2 ^ 33)
    have h₂ := Nat.mod_add_div middle (2 ^ 31)
    simp only [low, middle, radix] at *
    omega
  have hprod : a * a = ll + cross * 2 ^ 33 + hh * radix := by
    calc
      a * a = (a % limb + limb * (a / limb)) * (a % limb + limb * (a / limb)) := by
        rw [Nat.mod_add_div]
      _ = _ := by simp only [ll, cross, hh, limb, radix]; ring
  have hfull : a * a = low + radix * (hh + middle / 2 ^ 31) := by
    rw [hprod, hsplit]
    ring
  change (ll + cross * 2 ^ 33) % radix = a * a % radix ∧
    hh + middle / 2 ^ 31 = a * a / radix
  rw [hsplit, hfull]
  simp only [radix] at *
  omega

/-- Combine four limb products with the carry from each cross term. -/
theorem product_words (a b : ℕ) :
    let ll := (a % limb) * (b % limb)
    let lh := (a % limb) * (b / limb)
    let hl := (a / limb) * (b % limb)
    let hh := (a / limb) * (b / limb)
    let t₀ := hl + ll / limb
    let t₁ := lh + t₀ % limb
    ll % limb + t₁ % limb * limb = a * b % radix ∧
      hh + t₀ / limb + t₁ / limb = a * b / radix := by
  let ll := (a % limb) * (b % limb)
  let lh := (a % limb) * (b / limb)
  let hl := (a / limb) * (b % limb)
  let hh := (a / limb) * (b / limb)
  let t₀ := hl + ll / limb
  let t₁ := lh + t₀ % limb
  let low := ll % limb + t₁ % limb * limb
  have hlow : low < radix := by
    have h₀ := Nat.mod_lt ll (by decide : 0 < limb)
    have h₁ := Nat.mod_lt t₁ (by decide : 0 < limb)
    simp only [low, limb, radix] at *
    omega
  have hcombine : a * b = low + radix * (hh + t₀ / limb + t₁ / limb) := by
    have hrad : radix = limb * limb := rfl
    calc
      _ = (a % limb + limb * (a / limb)) * (b % limb + limb * (b / limb)) := by
        simp only [Nat.mod_add_div]
      _ = ll + (lh + hl) * limb + hh * radix := by
        dsimp only [ll, lh, hl, hh]
        rw [hrad]
        ring
      _ = ll % limb + limb * (lh + t₀) + hh * radix := by
        have hll := Nat.mod_add_div ll limb
        conv_lhs => rw [← hll]
        dsimp only [t₀]
        ring
      _ = ll % limb + limb * (t₁ + limb * (t₀ / limb)) + hh * radix := by
        have ht := Nat.mod_add_div t₀ limb
        conv_lhs => rw [← ht]
        dsimp only [t₁]
        ring
      _ = low + radix * (hh + t₀ / limb + t₁ / limb) := by
        have ht := Nat.mod_add_div t₁ limb
        conv_lhs => rw [← ht]
        dsimp only [low]
        rw [hrad]
        ring
  change low = a * b % radix ∧ hh + t₀ / limb + t₁ / limb = a * b / radix
  rw [hcombine]
  simp only [radix] at *
  omega

theorem mul_correct {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) :
    mul a b ∈ V ∧ interp (mul a b) = interp a * interp b := by
  unfold mul
  obtain ⟨hv, hi⟩ := reduceProduct_correct (Nat.mod_lt _ (by decide : 0 < radix))
    (show a * b / radix < radix by
      have h := mul_product_fits ha hb
      simp only [radix] at *
      omega)
  exact ⟨hv, by rwa [Nat.mod_add_div, Nat.cast_mul] at hi⟩

def square (a : ℕ) : ℕ := mul a a

theorem square_correct {a : ℕ} (ha : a ∈ V) :
    square a ∈ V ∧ interp (square a) = interp a ^ 2 := by
  simpa [square, pow_two] using mul_correct ha ha

def halve (a : ℕ) : ℕ := a / 2 + (a % 2) * ((p + 1) / 2)

theorem halve_correct {a : ℕ} (ha : a ∈ V) :
    halve a ∈ V ∧ interp (halve a) = interp a * (2 : ZMod p)⁻¹ := by
  change a < radix at ha
  have hp : p = 18446744069414584321 := rfl
  have hh : (p + 1) / 2 = 9223372034707292161 := rfl
  have htwo : (2 : ZMod p) ≠ 0 := by decide
  have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
  refine ⟨?_, (eq_mul_inv_iff_mul_eq₀ htwo).2 ?_⟩
  · change halve a < radix
    rcases hmod with he | ho
    · simp only [halve, he, hh, radix] at *
      omega
    · simp only [halve, ho, hh, radix] at *
      omega
  rw [interp_eq_cast, interp_eq_cast, ← Nat.cast_two, ← Nat.cast_mul]
  rcases hmod with he | ho
  · congr 1
    simp only [halve, he]
    omega
  · symm
    apply cast_eq_of_add_p
    simp only [halve, ho, hh, hp]
    omega

example : canonical (add 0xffffffffffffffff 0xffffffffffffffff) = 0x1fffffffc := by decide
example : canonical (sub 0 0xffffffffffffffff) = 0xfffffffe00000003 := by decide
example : canonical (mul 0xffffffffffffffff 0xffffffffffffffff) = 0xfffffffc00000004 := by decide
example : canonical (add 0 p) = 0 := by decide

end StarkFieldGen.Goldilocks
