import StarkFieldGen.Field.Mersenne31
import StarkFieldGen.Ops.AVX2Monty
import StarkFieldGen.Ops.NEONMonty
import StarkFieldGen.Ops.Interleave

namespace StarkFieldGen.Mersenne31

/-- Both lane outputs are valid and represent the same field element. -/
def Equivalent (a b : ℕ) : Prop := a ∈ V ∧ b ∈ V ∧ interp a = interp b

theorem equiv_self {a : ℕ} (ha : a ∈ V) : Equivalent a a := ⟨ha, ha, rfl⟩

private theorem reduce_add {a b : ℕ} :
    (if a + b < p then a + b else a + b - p) = add a b := by
  unfold add reduceSum
  by_cases h : a + b < p <;> simp [h, Nat.not_le_of_lt, Nat.le_of_not_gt]

private theorem reduce_sub {a b : ℕ} :
    (if a < b then a + p - b else a - b) = sub a b := by
  unfold sub
  by_cases h : a < b <;> simp [h, Nat.not_le_of_lt, Nat.le_of_not_gt]

private theorem neg_equiv {a : ℕ} (ha : a ∈ V) :
    Equivalent (if a = 0 then 0 else p - a) (neg a) := by
  by_cases h : a = 0
  · subst a
    refine ⟨by decide, (neg_correct ha).1, ?_⟩
    change interp 0 = interp p
    simp only [interp_eq_cast, ZMod.natCast_self, Nat.cast_zero]
  · rw [ite_eq_right h]
    exact equiv_self (neg_correct ha).1

namespace AVX2

open IR.AVX2
open Monty.AVX2 (add_lane sub_lane neg_lane halve_lane lowWord wideProduct maskEven maskOdd pair_even pair_odd reduceWord reduceWord_lane)

def add := Monty.AVX2.add p
def sub := Monty.AVX2.sub p
def neg := Monty.AVX2.neg p
def halve := Monty.AVX2.halve p

private def fold (words : Lanes64) : Lanes32 :=
  let lo := andSi256 (toLanes32 words) (fun _ => BitVec.ofNat 32 p)
  let hi := toLanes32 (srliEpi64 31 words)
  addEpi32 lo hi

def mul (a b : Lanes32) : Lanes32 :=
  let even := fold (mulEpu32 a b)
  let odd := fold (mulEpu32 (movehdupPs a) (movehdupPs b))
  let folded := blendEpi32 0xaa even (slliEpi64By32 odd)
  reduceWord p folded

def square (a : Lanes32) : Lanes32 := mul a a

private theorem fold_even (words : Lanes64) (i : Fin 4) (h : (words i).toNat ≤ p * p) :
    (fold words (even i)).toNat = (words i).toNat % radix + (words i).toNat / radix := by
  have hhi : (words i).toNat / radix ≤ p :=
    (Nat.div_le_div_right h).trans (by decide)
  have hlo : (words i).toNat % radix ≤ p := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  simp only [fold, addEpi32, BitVec.toNat_add, andSi256, BitVec.toNat_and, lowWord,
    srliEpi64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (BitVec.ofNat 32 p).toNat = 2 ^ 31 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  have hradix : radix = 2 ^ 31 := rfl
  rw [← hradix, Nat.mod_mod_of_dvd _ (by decide : radix ∣ 2 ^ 32)]
  rw [Nat.mod_eq_of_lt (show (words i).toNat / radix < 2 ^ 32 from hhi.trans_lt (by decide))]
  exact Nat.mod_eq_of_lt ((Nat.add_le_add hlo hhi).trans_lt (by decide))

private theorem fold_lane (a b : Lanes32) (i : Fin 8)
    (ha : (a i).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    let x := (a i).toNat * (b i).toNat
    (blendEpi32 0xaa (fold (mulEpu32 a b))
      (slliEpi64By32 (fold (mulEpu32 (movehdupPs a) (movehdupPs b)))) i).toNat =
        x % radix + x / radix := by
  have hmul := Nat.mul_le_mul (le_modulus ha) (le_modulus hb)
  let j : Fin 4 := ⟨i.val / 2, by omega⟩
  by_cases hj : i.val % 2 = 0
  · have hi : i = even j := Fin.ext (by simp only [even, j]; omega)
    rw [hi] at hmul ⊢
    simp only [blendEpi32, maskEven, Bool.false_eq_true, ite_false]
    rw [fold_even _ j (by rwa [wideProduct]), wideProduct]
  · have hi : i = odd j := Fin.ext (by simp only [odd, j]; omega)
    rw [hi] at hmul ⊢
    have hpar : (odd j).val % 2 ≠ 0 := by simp only [odd]; omega
    simp only [blendEpi32, maskOdd, ite_true, slliEpi64By32, hpar, ite_false, pair_odd]
    rw [fold_even _ j (by simpa only [wideProduct, movehdupPs, pair_even] using hmul)]
    simp only [wideProduct, movehdupPs, pair_even]

private theorem mul_lane (a b : Lanes32) (i : Fin 8)
    (ha : (a i).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    (mul a b i).toNat = Mersenne31.mul (a i).toNat (b i).toNat := by
  rw [mul, reduceWord_lane (by decide), fold_lane a b i ha hb]
  exact reduce_add

theorem add_equivalent (a b : Lanes32) (i : Fin 8)
    (ha : (a i).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    Equivalent (add a b i).toNat (Mersenne31.add (a i).toNat (b i).toNat) := by
  rw [add, add_lane i (by decide) (le_modulus ha) (le_modulus hb), reduce_add]
  exact equiv_self (add_correct ha hb).1

theorem sub_equivalent (a b : Lanes32) (i : Fin 8)
    (ha : (a i).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    Equivalent (sub a b i).toNat (Mersenne31.sub (a i).toNat (b i).toNat) := by
  rw [sub, sub_lane i (by decide) (le_modulus ha) (le_modulus hb), reduce_sub]
  exact equiv_self (sub_correct ha hb).1

theorem neg_equivalent (a : Lanes32) (i : Fin 8) (ha : (a i).toNat ∈ V) :
    Equivalent (neg a i).toNat (Mersenne31.neg (a i).toNat) := by
  rw [neg, neg_lane i (by decide) (le_modulus ha)]
  exact neg_equiv ha

theorem mul_equivalent (a b : Lanes32) (i : Fin 8)
    (ha : (a i).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    Equivalent (mul a b i).toNat (Mersenne31.mul (a i).toNat (b i).toNat) := by
  rw [mul_lane a b i ha hb]
  exact equiv_self (mul_correct ha hb).1

theorem square_equivalent (a : Lanes32) (i : Fin 8) (ha : (a i).toNat ∈ V) :
    Equivalent (square a i).toNat (Mersenne31.square (a i).toNat) :=
  mul_equivalent a a i ha ha

theorem halve_equivalent (a : Lanes32) (i : Fin 8) (ha : (a i).toNat ∈ V) :
    Equivalent (halve a i).toNat (Mersenne31.halve (a i).toNat) := by
  rw [halve, halve_lane i (by decide) (le_modulus ha)]
  have heq : (a i).toNat / 2 + (if (a i).toNat % 2 = 0 then 0 else (p + 1) / 2) = Mersenne31.halve (a i).toNat := by
    have h : (a i).toNat % 2 = 0 ∨ (a i).toNat % 2 = 1 := by omega
    rcases h with h | h <;> simp [Mersenne31.halve, h, p, radix]
  rw [heq]
  exact equiv_self (halve_correct ha).1

end AVX2

namespace NEON

open IR.NEON
open Monty.NEON (add_lane sub_lane neg_lane halve_lane signedOfCanonical
  doublingHighNoSaturation reduceWord reduceWord_lane)

def add := Monty.NEON.add p
def sub := Monty.NEON.sub p
def neg := Monty.NEON.neg p
def halve := Monty.NEON.halve p

def mul (a b : Lanes) : Lanes :=
  let high := vqdmulhq_s32 a b
  let product := vmulq_s32 a b
  let folded := vmlsq_u32 product high (vdupq_n_u32 (UInt32.ofNat p))
  reduceWord p folded

def square (a : Lanes) : Lanes := mul a a

private theorem high_lane (a b : Lanes) (i : Fin 4)
    (ha : (a i).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    (vqdmulhq_s32 a b i).toNat = ((a i).toNat * (b i).toNat) / radix := by
  have hhi : ((a i).toNat * (b i).toNat) / radix ≤ p :=
    (Nat.div_le_div_right (Nat.mul_le_mul (le_modulus ha) (le_modulus hb))).trans (by decide)
  rw [doublingHighNoSaturation a b i hb, signedOfCanonical (a i) ha, signedOfCanonical (b i) hb]
  have h : (2 * ((a i).toNat : ℤ) * ((b i).toNat : ℤ)) / 0x100000000 =
      (↑(((a i).toNat * (b i).toNat) / radix) : ℤ) := by
    push_cast [radix]
    rw [mul_assoc]
    omega
  rw [h]
  have hlim : ((↑(((a i).toNat * (b i).toNat) / radix) : ℤ)) < 0x100000000 := by
    exact_mod_cast hhi.trans_lt (by decide : p < 0x100000000)
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlim, Int.toNat_natCast,
    UInt32.toNat_ofNat_of_lt' (hhi.trans_lt (by decide))]

private theorem fold_lane (a b : Lanes) (i : Fin 4)
    (ha : (a i).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    let x := (a i).toNat * (b i).toNat
    (vmlsq_u32 (vmulq_s32 a b) (vqdmulhq_s32 a b) (vdupq_n_u32 (UInt32.ofNat p)) i).toNat =
      x % radix + x / radix := by
  let x := (a i).toNat * (b i).toNat
  let high := x / radix
  let folded := x % radix + high
  have hsplit : x = folded + high * p := by
    have h := Nat.mod_add_div x radix
    change x % radix + radix * high = x at h
    rw [show radix = 1 + p by decide, Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.mul_comm p] at h
    exact h.symm
  have hhigh : vqdmulhq_s32 a b i = UInt32.ofNat high := by
    simpa only [UInt32.ofNat_toNat] using congrArg UInt32.ofNat (high_lane a b i ha hb)
  have hproduct : vmulq_s32 a b i = UInt32.ofNat x := by
    simp [vmulq_s32, x, UInt32.ofNat_mul]
  have hword := congrArg UInt32.ofNat hsplit
  rw [UInt32.ofNat_add] at hword
  change (vmulq_s32 a b i - vqdmulhq_s32 a b i * UInt32.ofNat p).toNat = folded
  rw [hhigh, hproduct, ← UInt32.ofNat_mul, hword, UInt32.add_sub_cancel]
  exact UInt32.toNat_ofNat_of_lt' ((mul_fold_fits_u32 ha hb).trans_lt (by decide))

private theorem mul_lane (a b : Lanes) (i : Fin 4)
    (ha : (a i).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    (mul a b i).toNat = Mersenne31.mul (a i).toNat (b i).toNat := by
  rw [mul, reduceWord_lane (by decide), fold_lane a b i ha hb]
  exact reduce_add

theorem add_equivalent (a b : Lanes) (i : Fin 4)
    (ha : (a i).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    Equivalent (add a b i).toNat (Mersenne31.add (a i).toNat (b i).toNat) := by
  rw [add, add_lane i (by decide) (le_modulus ha) (le_modulus hb), reduce_add]
  exact equiv_self (add_correct ha hb).1

theorem sub_equivalent (a b : Lanes) (i : Fin 4)
    (ha : (a i).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    Equivalent (sub a b i).toNat (Mersenne31.sub (a i).toNat (b i).toNat) := by
  rw [sub, sub_lane i (by decide) (le_modulus ha) (le_modulus hb), reduce_sub]
  exact equiv_self (sub_correct ha hb).1

theorem neg_equivalent (a : Lanes) (i : Fin 4) (ha : (a i).toNat ∈ V) :
    Equivalent (neg a i).toNat (Mersenne31.neg (a i).toNat) := by
  rw [neg, neg_lane i (by decide) (le_modulus ha)]
  exact neg_equiv ha

theorem mul_equivalent (a b : Lanes) (i : Fin 4)
    (ha : (a i).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    Equivalent (mul a b i).toNat (Mersenne31.mul (a i).toNat (b i).toNat) := by
  rw [mul_lane a b i ha hb]
  exact equiv_self (mul_correct ha hb).1

theorem square_equivalent (a : Lanes) (i : Fin 4) (ha : (a i).toNat ∈ V) :
    Equivalent (square a i).toNat (Mersenne31.square (a i).toNat) :=
  mul_equivalent a a i ha ha

theorem halve_equivalent (a : Lanes) (i : Fin 4) (ha : (a i).toNat ∈ V) :
    Equivalent (halve a i).toNat (Mersenne31.halve (a i).toNat) := by
  rw [halve, halve_lane i (by decide) (le_modulus ha)]
  have heq : ((a i).toNat + (if (a i).toNat % 2 = 0 then 0 else p)) / 2 = Mersenne31.halve (a i).toNat := by
    have h : (a i).toNat % 2 = 0 ∨ (a i).toNat % 2 = 1 := by omega
    rcases h with h | h <;> simp [Mersenne31.halve, h, p, radix] <;> omega
  rw [heq]
  exact equiv_self (halve_correct ha).1

end NEON

end StarkFieldGen.Mersenne31
