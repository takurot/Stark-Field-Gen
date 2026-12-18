import StarkFieldGen.Field.Mersenne31
import StarkFieldGen.Ops.AVX2Monty
import StarkFieldGen.Ops.NEONMonty
import StarkFieldGen.Ops.Interleave

namespace StarkFieldGen.Mersenne31

/-- Both lane outputs are valid and represent the same field element. -/
def Equivalent (a b : ℕ) : Prop := a ∈ V ∧ b ∈ V ∧ interp a = interp b

theorem equiv_self {a : ℕ} (ha : a ∈ V) : Equivalent a a := ⟨ha, ha, rfl⟩

private theorem reduce_equiv {n : ℕ} (h : reduceSum n ∈ V) :
    Equivalent (if n < p then n else n - p) (reduceSum n) := by
  by_cases heq : n = p
  · subst n
    simp only [lt_irrefl, ite_false, Nat.sub_self, reduceSum]
    refine ⟨by decide, by decide, ?_⟩
    simp only [interp_eq_cast, ZMod.natCast_self, Nat.cast_zero]
  · have he : (if n < p then n else n - p) = reduceSum n := by
      by_cases hn : n < p
      · simp [reduceSum, hn, Nat.not_lt_of_ge hn.le]
      · have hp : p < n := by omega
        simp [reduceSum, hn, hp]
    rw [he]
    exact equiv_self h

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
open Monty.AVX2 (add_lane sub_lane neg_lane halve_lane lowWord highWord wideProduct
  maskEven maskOdd pair_even pair_odd reduceWord reduceWord_lane)

def add := Monty.AVX2.add p
def sub := Monty.AVX2.sub p
def neg := Monty.AVX2.neg p
def halve := Monty.AVX2.halve p

private def oddProducts (a b : Lanes32) : Lanes64 :=
  mulEpu32 (toLanes32 (srliEpi64 31 (toLanes64 a))) (movehdupPs b)

private def folded (a b : Lanes32) : Lanes32 :=
  let evenWords := mulEpu32 a b
  let oddWords := oddProducts a b
  let lo := blendEpi32 0xaa (toLanes32 evenWords) (toLanes32 (slliEpi64 31 oddWords))
  let hi := blendEpi32 0xaa (toLanes32 (srliEpi64 31 evenWords)) (toLanes32 oddWords)
  addEpi32 (andSi256 lo (fun _ => BitVec.ofNat 32 p)) hi

def mul (a b : Lanes32) : Lanes32 := reduceWord p (folded a b)

def square (a : Lanes32) : Lanes32 := mul a a

private theorem extractDoubledOdd (lo hi : BitVec 32) (h : lo.ult 0x80000000 = true) :
    ((((hi.zeroExtend 64 <<< 32) ||| lo.zeroExtend 64) >>> 31).extractLsb' 0 32) =
      hi <<< 1 := by
  have ht : lo.toNat < 2 ^ 31 := by simpa [BitVec.ult_eq_decide] using h
  have htop : lo.getLsbD 31 = false := by
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow ht
  apply BitVec.eq_of_getLsbD_eq
  intro i hiBound
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    Nat.zero_add, hiBound, decide_true, Bool.true_and]
  by_cases hz : i = 0
  · subst i
    simp [htop, ← BitVec.getLsbD_eq_getElem]
  · have hidx : 31 + i - 32 = i - 1 := by omega
    have hlo := BitVec.getLsbD_of_ge lo (31 + i) (by omega)
    simp [show ¬ i < 1 by omega, show 31 + i < 64 by omega,
      show ¬ 31 + i < 32 by omega, hidx, show i - 1 < 64 by omega, hlo]

private theorem oddProducts_nat (a b : Lanes32) (j : Fin 4)
    (he : (a (even j)).toNat ∈ V) (ho : (a (odd j)).toNat ∈ V) :
    (oddProducts a b j).toNat = 2 * ((a (odd j)).toNat * (b (odd j)).toNat) := by
  rw [oddProducts, wideProduct]
  simp only [movehdupPs, pair_even, toLanes32, srliEpi64, toLanes64, show (even j).val % 2 = 0 by simp [even], Nat.mul_zero]
  have h : (a (even j)).ult 0x80000000 = true := by
    simpa [BitVec.ult_eq_decide, V, radix] using he
  rw [extractDoubledOdd _ _ h, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
    have := le_modulus ho
    change (a (odd j)).toNat * 2 < 4294967296
    change (a (odd j)).toNat ≤ 2147483647 at this
    omega)]
  ac_rfl

private theorem oddLow (words : Lanes64) (j : Fin 4) :
    (toLanes32 (slliEpi64 31 words) (odd j)).toNat = ((words j).toNat / 2) % 2 ^ 32 := by
  simp only [toLanes32, pair_odd, slliEpi64, show (odd j).val % 2 = 1 by simp only [odd]; omega, Nat.mul_one]
  have h (x : BitVec 64) : ((x <<< 31).extractLsb' 32 32) = (x >>> 1).extractLsb' 0 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      Nat.zero_add, hi, decide_true, Bool.true_and, show 32 + i < 64 by omega,
      show ¬ 32 + i < 31 by omega, decide_false, Bool.not_false, show 32 + i - 31 = 1 + i by omega]
  rw [h, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]
  simp [Nat.shiftRight_eq_div_pow]

private theorem foldWords (lo hi : BitVec 32) (x : ℕ) (hx : x ≤ p * p)
    (hlo : lo.toNat = x % 2 ^ 32) (hhi : hi.toNat = x / radix) :
    (((lo &&& BitVec.ofNat 32 p) + hi).toNat) = x % radix + x / radix := by
  have hlim : x / radix ≤ p := (Nat.div_le_div_right hx).trans (by decide)
  simp only [BitVec.toNat_add, BitVec.toNat_and, hlo, hhi]
  rw [show (BitVec.ofNat 32 p).toNat = 2 ^ 31 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  change ((x % 2 ^ 32) % radix + x / radix) % 2 ^ 32 = _
  rw [Nat.mod_mod_of_dvd _ (by decide : radix ∣ 2 ^ 32)]
  have hlo_bound : x % radix ≤ p := le_modulus (Nat.mod_lt _ (by decide))
  exact Nat.mod_eq_of_lt ((Nat.add_le_add hlo_bound hlim).trans_lt (by decide))

private theorem fold_lane (a b : Lanes32) (i : Fin 8)
    (ha : ∀ j, (a j).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    (folded a b i).toNat = ((a i).toNat * (b i).toNat) % radix +
      ((a i).toNat * (b i).toNat) / radix := by
  have hmul := Nat.mul_le_mul (le_modulus (ha i)) (le_modulus hb)
  let j : Fin 4 := ⟨i.val / 2, by omega⟩
  by_cases hj : i.val % 2 = 0
  · have hi : i = even j := Fin.ext (by simp only [even, j]; omega)
    rw [hi] at hmul ⊢
    simp only [folded, addEpi32, andSi256, blendEpi32, maskEven, Bool.false_eq_true, ite_false]
    apply foldWords _ _ _ hmul
    · rw [lowWord, wideProduct]
    · rw [lowWord, srliEpi64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, wideProduct]
      exact Nat.mod_eq_of_lt ((Nat.div_le_div_right hmul).trans_lt (by decide))
  · have hi : i = odd j := Fin.ext (by simp only [odd, j]; omega)
    rw [hi] at hmul ⊢
    simp only [folded, addEpi32, andSi256, blendEpi32, maskOdd, ite_true]
    apply foldWords _ _ _ hmul
    · rw [oddLow, oddProducts_nat a b j (ha _) (ha _)]
      omega
    · rw [highWord, oddProducts_nat a b j (ha _) (ha _)]
      change (2 * ((a (odd j)).toNat * (b (odd j)).toNat)) / 4294967296 =
        ((a (odd j)).toNat * (b (odd j)).toNat) / 2147483648
      omega

theorem add_equivalent (a b : Lanes32) (i : Fin 8)
    (ha : (a i).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    Equivalent (add a b i).toNat (Mersenne31.add (a i).toNat (b i).toNat) := by
  rw [add, add_lane i (by decide) (le_modulus ha) (le_modulus hb)]
  exact reduce_equiv (add_correct ha hb).1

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
    (ha : ∀ j, (a j).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    Equivalent (mul a b i).toNat (Mersenne31.mul (a i).toNat (b i).toNat) := by
  rw [mul, reduceWord_lane (by decide), fold_lane a b i ha hb]
  exact reduce_equiv (mul_correct (ha i) hb).1

theorem square_equivalent (a : Lanes32) (i : Fin 8) (ha : ∀ j, (a j).toNat ∈ V) :
    Equivalent (square a i).toNat (Mersenne31.square (a i).toNat) :=
  mul_equivalent a a i ha (ha i)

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

theorem add_equivalent (a b : Lanes) (i : Fin 4)
    (ha : (a i).toNat ∈ V) (hb : (b i).toNat ∈ V) :
    Equivalent (add a b i).toNat (Mersenne31.add (a i).toNat (b i).toNat) := by
  rw [add, add_lane i (by decide) (le_modulus ha) (le_modulus hb)]
  exact reduce_equiv (add_correct ha hb).1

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
  rw [mul, reduceWord_lane (by decide), fold_lane a b i ha hb]
  exact reduce_equiv (mul_correct ha hb).1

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
