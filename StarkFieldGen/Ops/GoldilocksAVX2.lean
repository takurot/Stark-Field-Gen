import StarkFieldGen.Field.Goldilocks
import StarkFieldGen.Ops.AVX2Monty
import StarkFieldGen.Ops.Interleave

namespace StarkFieldGen.Goldilocks.AVX2

open IR.AVX2
open Monty.AVX2 (lowWord wideProduct)

private def splat (n : ℕ) : Lanes64 := fun _ => BitVec.ofNat 64 n

def add (a b : Lanes64) : Lanes64 :=
  let sum := addEpi64 a b
  let fix := andEpi64 (carryEpu64 a b) (splat epsilon)
  let t := addEpi64 sum fix
  addEpi64 t (andEpi64 (carryEpu64 sum fix) (splat epsilon))

def sub (a b : Lanes64) : Lanes64 :=
  let diff := subEpi64 a b
  let fix := andEpi64 (borrowEpu64 a b) (splat epsilon)
  let t := subEpi64 diff fix
  subEpi64 t (andEpi64 (borrowEpu64 diff fix) (splat epsilon))

def neg (a : Lanes64) : Lanes64 := sub (splat 0) a

def mul (a b : Lanes64) : Lanes64 :=
  let (lo, hi) := mulWideEpu64 a b
  let highLimb := srliEpi64 32 hi
  let lowLimb := andMask32 hi
  -- (lowLimb << 32) - lowLimb = lowLimb * (2^32 - 1).
  add (sub lo highLimb) (subEpi64 (slliEpi64 32 lowLimb) lowLimb)

def square (a : Lanes64) : Lanes64 := mul a a

def addOnce (a b : Lanes64) : Lanes64 :=
  addEpi64 (addEpi64 a b) (andEpi64 (carryEpu64 a b) (splat epsilon))

def subOnce (a b : Lanes64) : Lanes64 :=
  subEpi64 (subEpi64 a b) (andEpi64 (borrowEpu64 a b) (splat epsilon))

def canonicalize (a : Lanes64) : Lanes64 :=
  addEpi64 a (andEpi64 (cmpltEpu64 (splat (p - 1)) a) (splat epsilon))

def addCanonical (a b : Lanes64) : Lanes64 := addOnce a (canonicalize b)

private def shiftSign (a : Lanes64) : Lanes64 := xorEpi64 a (splat (2 ^ 63))

private def canonicalizeShifted (a : Lanes64) : Lanes64 :=
  let shifted := shiftSign a
  addEpi64 shifted
    (andEpi64 (cmpgtEpi64 shifted (shiftSign (splat (p - 1)))) (splat epsilon))

def addShifted (a b : Lanes64) : Lanes64 :=
  let canonical := canonicalizeShifted b
  let sum := addEpi64 a canonical
  shiftSign (addEpi64 sum (srliEpi64 32 (cmpgtEpi64 canonical sum)))

def subCanonical (a b : Lanes64) : Lanes64 := subOnce a (canonicalize b)

def subShifted (a b : Lanes64) : Lanes64 :=
  let lhs := shiftSign a
  let rhs := canonicalizeShifted b
  let diff := subEpi64 lhs rhs
  subEpi64 diff (srliEpi64 32 (cmpgtEpi64 rhs lhs))

def negShifted (a : Lanes64) : Lanes64 := subShifted (splat 0) a

private def mul32 (a b : Lanes64) : Lanes64 := mulEpu32 (toLanes32 a) (toLanes32 b)

def reduceOnce (lo hi : Lanes64) : Lanes64 :=
  addOnce (subOnce lo (srliEpi64 32 hi)) (mul32 hi (splat epsilon))

def reduceShifted (lo hi : Lanes64) : Lanes64 :=
  let shifted := shiftSign lo
  let diff := subEpi64 shifted (srliEpi64 32 hi)
  let corrected := subEpi64 diff (srliEpi64 32 (cmpgtEpi64 diff shifted))
  let sum := addEpi64 corrected (mul32 hi (splat epsilon))
  shiftSign (addEpi64 sum (srliEpi64 32 (cmpgtEpi64 corrected sum)))

def wideProductFast (a b : Lanes64) : Lanes64 × Lanes64 :=
  let upperA := srliEpi64 32 a
  let upperB := srliEpi64 32 b
  let ll := mul32 a b
  let lh := mul32 a upperB
  let hl := mul32 upperA b
  let hh := mul32 upperA upperB
  let t₀ := addEpi64 hl (srliEpi64 32 ll)
  let t₁ := addEpi64 lh (andMask32 t₀)
  (addEpi64 (andMask32 ll) (slliEpi64 32 t₁),
    addEpi64 (addEpi64 hh (srliEpi64 32 t₀)) (srliEpi64 32 t₁))

def mulOnce (a b : Lanes64) : Lanes64 :=
  let (lo, hi) := wideProductFast a b
  reduceOnce lo hi

def mulShifted (a b : Lanes64) : Lanes64 :=
  let (lo, hi) := wideProductFast a b
  reduceShifted lo hi

def squareWide (a : Lanes64) : Lanes64 × Lanes64 :=
  let upper := srliEpi64 32 a
  let ll := mul32 a a
  let cross := mul32 a upper
  let hh := mul32 upper upper
  let middle := addEpi64 cross (srliEpi64 33 ll)
  (addEpi64 ll (slliEpi64 33 cross), addEpi64 hh (srliEpi64 31 middle))

def squareOnce (a : Lanes64) : Lanes64 :=
  let (lo, hi) := squareWide a
  reduceOnce lo hi

def squareShifted (a : Lanes64) : Lanes64 :=
  let (lo, hi) := squareWide a
  reduceShifted lo hi

def halve (a : Lanes64) : Lanes64 :=
  let parity := andEpi64 a (splat 1)
  let oddMask := cmpgtEpi64 parity (splat 0)
  addEpi64 (srliEpi64 1 a) (andEpi64 oddMask (splat ((p + 1) / 2)))

/-- For the same AVX2 instructions, a block of 64-bit words is two 32-bit lanes per word. -/
def interleave (a b : Lanes64) : ℕ → Option (Lanes64 × Lanes64)
  | 1 => some (toLanes64 (unpackloEpi64 (toLanes32 a) (toLanes32 b)),
      toLanes64 (unpackhiEpi64 (toLanes32 a) (toLanes32 b)))
  | 2 =>
    let a32 := toLanes32 a
    let b32 := toLanes32 b
    let t := permute2x128_21 a32 b32
    some (toLanes64 (blendEpi32 0xf0 a32 t), toLanes64 (blendEpi32 0xf0 t b32))
  | 4 => some (a, b)
  | _ => none

private theorem flipSign (word : BitVec 64) :
    (word ^^^ (0x8000000000000000 : BitVec 64)).toInt =
      (word.toNat : Int) - 0x8000000000000000 := by
  let flipped := word ^^^ (0x8000000000000000 : BitVec 64)
  have hlo : flipped.toNat % 2 ^ 63 = word.toNat % 2 ^ 63 := by
    rw [show flipped.toNat = word.toNat ^^^ (2 ^ 63) by rfl, Nat.xor_mod_two_pow]
    simp
  have hhi : flipped.toNat / 2 ^ 63 = word.toNat / 2 ^ 63 ^^^ 1 := by
    rw [show flipped.toNat = word.toNat ^^^ (2 ^ 63) by rfl, Nat.xor_div_two_pow]
    rfl
  have hw := word.isLt
  have hf := flipped.isLt
  change flipped.toInt = _
  rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide]
  by_cases small : word.toNat < 2 ^ 63
  · rw [Nat.div_eq_of_lt small] at hhi
    simp at hhi
    simp
    omega
  · have hi : word.toNat / 2 ^ 63 = 1 := by omega
    rw [hi] at hhi
    simp at hhi
    simp
    omega

private theorem signedFlippedCompare (a b : BitVec 64) :
    (a ^^^ (0x8000000000000000 : BitVec 64)).slt (b ^^^ (0x8000000000000000 : BitVec 64)) =
      a.ult b := by
  simp only [BitVec.slt, BitVec.ult, flipSign, decide_eq_decide]
  omega

private theorem sign_as_add (a : BitVec 64) :
    (a ^^^ 0x8000000000000000) = a + 0x8000000000000000 := by
  apply BitVec.eq_of_toInt_eq
  rw [flipSign, BitVec.toInt_add, BitVec.toInt_eq_toNat_bmod a,
    show (0x8000000000000000 : BitVec 64).toInt = -(2 ^ 63) by decide, Int.bmod_add_bmod]
  symm
  have ha := a.isLt
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem shift_add_left (a b : Lanes64) :
    addEpi64 (shiftSign a) b = shiftSign (addEpi64 a b) := by
  funext i
  change (a i ^^^ 0x8000000000000000) + b i =
    (a i + b i) ^^^ 0x8000000000000000
  simp only [sign_as_add]
  rw [BitVec.add_assoc (a i) 0x8000000000000000 (b i),
    BitVec.add_comm (0x8000000000000000 : BitVec 64) (b i), ← BitVec.add_assoc]

private theorem shift_add_right (a b : Lanes64) :
    addEpi64 a (shiftSign b) = shiftSign (addEpi64 a b) := by
  funext i
  change a i + (b i ^^^ 0x8000000000000000) =
    (a i + b i) ^^^ 0x8000000000000000
  simp only [sign_as_add, BitVec.add_assoc]

private theorem shift_sub_left (a b : Lanes64) :
    subEpi64 (shiftSign a) b = shiftSign (subEpi64 a b) := by
  funext i
  change (a i ^^^ 0x8000000000000000) - b i =
    (a i - b i) ^^^ 0x8000000000000000
  simp only [sign_as_add, BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc (a i) 0x8000000000000000 (-b i),
    BitVec.add_comm (0x8000000000000000 : BitVec 64) (-b i), ← BitVec.add_assoc]

private theorem shift_sub_both (a b : Lanes64) :
    subEpi64 (shiftSign a) (shiftSign b) = subEpi64 a b := by
  funext i
  change (a i ^^^ 0x8000000000000000) - (b i ^^^ 0x8000000000000000) = a i - b i
  simp only [sign_as_add]
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem shift_twice (a : Lanes64) : shiftSign (shiftSign a) = a := by
  funext i
  simp only [shiftSign, xorEpi64, splat, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private def correction (flag : Bool) : ℕ := if flag then epsilon else 0

theorem mask_correction (flag : Bool) (n : ℕ) (hn : n < radix) :
    ((if flag then (-1 : BitVec 64) else 0) &&& BitVec.ofNat 64 n).toNat =
      if flag then n else 0 := by
  cases flag
  · simp
  · change ((-1 : BitVec 64) &&& BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_and, show (-1 : BitVec 64).toNat = 2 ^ 64 - 1 by decide]
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
      Nat.mod_mod]
    exact Nat.mod_eq_of_lt hn

theorem compareMask (a b : Lanes64) (i : Fin 4) :
    cmpltEpu64 a b i = if (a i).toNat < (b i).toNat then (-1 : BitVec 64) else 0 := by
  simp only [cmpltEpu64, cmpgtEpi64, xorEpi64, signedFlippedCompare, BitVec.ult_eq_decide,
    decide_eq_true_eq]

private theorem addBits (a b : Lanes64) (i : Fin 4) :
    (addEpi64 a b i).toNat = ((a i).toNat + (b i).toNat) % radix := rfl

private theorem subBits (a b : Lanes64) (i : Fin 4) :
    (subEpi64 a b i).toNat = (radix + (a i).toNat - (b i).toNat) % radix := by
  have h : (b i).toNat < radix := (b i).isLt
  rw [subEpi64, BitVec.toNat_sub]
  change (radix - (b i).toNat + (a i).toNat) % radix = _
  congr 1
  omega

private theorem carryCorrection (a b : Lanes64) (i : Fin 4) :
    (andEpi64 (carryEpu64 a b) (splat epsilon) i).toNat =
      correction (decide (radix ≤ (a i).toNat + (b i).toNat)) := by
  rw [andEpi64, carryEpu64, compareMask]
  have ha := (a i).isLt
  have hb := (b i).isLt
  rw [addBits]
  have h : ((a i).toNat + (b i).toNat) % radix < (a i).toNat ↔
      radix ≤ (a i).toNat + (b i).toNat := by
    change (a i).toNat < radix at ha
    change (b i).toNat < radix at hb
    simp only [radix] at *
    omega
  simp only [h, splat, correction]
  simpa only [decide_eq_true_eq] using mask_correction
    (decide (radix ≤ (a i).toNat + (b i).toNat)) epsilon (by decide)

private theorem borrowCorrection (a b : Lanes64) (i : Fin 4) :
    (andEpi64 (borrowEpu64 a b) (splat epsilon) i).toNat =
      correction (decide ((a i).toNat < (b i).toNat)) := by
  rw [andEpi64, borrowEpu64, compareMask]
  simp only [splat, correction]
  simpa only [decide_eq_true_eq] using mask_correction
    (decide ((a i).toNat < (b i).toNat)) epsilon (by decide)

private theorem mod_eq_sub_once {n : ℕ} (lower : radix ≤ n) (upper : n < radix + radix) :
    n % radix = n - radix := by
  rw [Nat.mod_eq_sub_mod lower, Nat.mod_eq_of_lt (by omega)]

private theorem add_lane_model (a b : ℕ) (ha : a < radix) (hb : b < radix) :
    let sum := (a + b) % radix
    let fix := correction (decide (radix ≤ a + b))
    let t := (sum + fix) % radix
    (t + correction (decide (radix ≤ sum + fix))) % radix = Goldilocks.add a b := by
  by_cases h : a + b < radix
  · simp only [Goldilocks.add, h, ite_true, correction, Nat.not_le_of_lt h, decide_false,
      Bool.false_eq_true, ite_false, Nat.add_zero, Nat.mod_eq_of_lt h]
  · have hs := mod_eq_sub_once (Nat.le_of_not_gt h) (show a + b < radix + radix by omega)
    simp only [Goldilocks.add, h, ite_false, correction, Nat.le_of_not_gt h, decide_true, ite_true,
      hs, decide_eq_true_eq]
    let t := a + b - radix + epsilon
    change (t % radix + (if radix ≤ t then epsilon else 0)) % radix =
      if t < radix then t else t - radix + epsilon
    by_cases ht : t < radix
    · rw [ite_eq_left ht, ite_eq_right (Nat.not_le_of_lt ht), Nat.mod_eq_of_lt ht, Nat.add_zero]
      exact Nat.mod_eq_of_lt ht
    · have he : epsilon + epsilon < radix := by decide
      have ht_bound : t < radix + epsilon := by dsimp only [t]; omega
      rw [ite_eq_right ht, ite_eq_left (Nat.le_of_not_gt ht),
        mod_eq_sub_once (Nat.le_of_not_gt ht) (by omega)]
      exact Nat.mod_eq_of_lt (by omega)

private theorem sub_with_wrap {r a b : ℕ} (ha : a < r) (hab : b ≤ a) :
    (r + a - b) % r = a - b := by
  rw [Nat.add_sub_assoc hab, Nat.add_mod_left, Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt ha)]

private theorem shrCompare (a b : Lanes64) :
    srliEpi64 32 (cmpltEpu64 a b) = andEpi64 (cmpltEpu64 a b) (splat epsilon) := by
  funext i
  simp only [srliEpi64, andEpi64, compareMask, splat]
  split <;> decide

private theorem borrow_after_sub (a b : Lanes64) :
    cmpltEpu64 a (subEpi64 a b) = cmpltEpu64 a b := by
  funext i
  have ha : (a i).toNat < radix := (a i).isLt
  have hb : (b i).toNat < radix := (b i).isLt
  simp only [compareMask, subBits]
  by_cases h : (a i).toNat < (b i).toNat
  · have hdiff : radix + (a i).toNat - (b i).toNat < radix := by omega
    rw [Nat.mod_eq_of_lt hdiff, ite_eq_left h, ite_eq_left (by omega)]
  · rw [sub_with_wrap ha (Nat.le_of_not_gt h), ite_eq_right h, ite_eq_right (by omega)]

private theorem shiftSubOnce (a b : Lanes64) :
    subEpi64 (subEpi64 (shiftSign a) b)
      (srliEpi64 32 (cmpgtEpi64 (subEpi64 (shiftSign a) b) (shiftSign a))) =
        shiftSign (subOnce a b) := by
  rw [shift_sub_left]
  change subEpi64 (shiftSign (subEpi64 a b))
    (srliEpi64 32 (cmpltEpu64 a (subEpi64 a b))) = _
  rw [borrow_after_sub, shrCompare, shift_sub_left]
  rfl

private theorem shiftAddOnce (a b : Lanes64) :
    addEpi64 (addEpi64 (shiftSign a) b)
      (srliEpi64 32 (cmpgtEpi64 (shiftSign a) (addEpi64 (shiftSign a) b))) =
        shiftSign (addOnce a b) := by
  rw [shift_add_left]
  change addEpi64 (shiftSign (addEpi64 a b))
    (srliEpi64 32 (cmpltEpu64 (addEpi64 a b) a)) = _
  rw [shrCompare, shift_add_left]
  rfl

private theorem addOnce_comm (a b : Lanes64) : addOnce a b = addOnce b a := by
  funext i
  simp only [addOnce, addEpi64, andEpi64, carryEpu64, compareMask, BitVec.toNat_add]
  simp only [BitVec.add_comm (a i) (b i)]
  have ha : (a i).toNat < radix := (a i).isLt
  have hb : (b i).toNat < radix := (b i).isLt
  have h :
      ((a i).toNat + (b i).toNat) % radix < (a i).toNat ↔
        ((b i).toNat + (a i).toNat) % radix < (b i).toNat := by
    rw [Nat.add_comm (a i).toNat (b i).toNat]
    by_cases hsum : (b i).toNat + (a i).toNat < radix
    · rw [Nat.mod_eq_of_lt hsum]
      omega
    · rw [mod_eq_sub_once (Nat.le_of_not_gt hsum) (by omega)]
      omega
  exact congrArg (fun correction : BitVec 64 => b i + a i + (correction &&& splat epsilon i))
    (if_congr h rfl rfl)

private theorem canonicalizeShifted_eq (a : Lanes64) :
    canonicalizeShifted a = shiftSign (canonicalize a) := by
  unfold canonicalizeShifted
  rw [shift_add_left]
  rfl

private theorem addShifted_eq (a b : Lanes64) : addShifted a b = addCanonical a b := by
  simp only [addShifted, canonicalizeShifted_eq, addCanonical]
  rw [show addEpi64 a (shiftSign (canonicalize b)) =
      addEpi64 (shiftSign (canonicalize b)) a from funext (fun i => BitVec.add_comm _ _),
    shiftAddOnce, shift_twice, addOnce_comm]

private theorem subShifted_eq (a b : Lanes64) : subShifted a b = subCanonical a b := by
  simp only [subShifted, canonicalizeShifted_eq, shift_sub_both]
  change subEpi64 (subEpi64 a (canonicalize b))
    (srliEpi64 32 (cmpltEpu64 a (canonicalize b))) = _
  rw [shrCompare]
  rfl

private theorem reduceShifted_eq (lo hi : Lanes64) : reduceShifted lo hi = reduceOnce lo hi := by
  simp only [reduceShifted, shiftSubOnce, shiftAddOnce, shift_twice, reduceOnce]

private theorem sub_corrections (r e a b : ℕ) (ha : a < r) (hb : b < r) (he : e + e ≤ r) :
    let d := (r + a - b) % r
    let c := if a < b then e else 0
    let t := (r + d - c) % r
    (r + t - (if d < c then e else 0)) % r =
      if b ≤ a then a - b else
        let d := r + a - b
        if e ≤ d then d - e else r + d - e - e := by
  by_cases h : b ≤ a
  · have hdiff := sub_with_wrap ha h
    have hlt : a - b < r := (Nat.sub_le _ _).trans_lt ha
    simp only [h, ite_true, Nat.not_lt_of_ge h, ite_false, hdiff, Nat.sub_zero,
      Nat.not_lt_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  · let d := r + a - b
    have hb' : b ≤ r + a := hb.le.trans (Nat.le_add_right _ _)
    have hd : d < r :=
      (Nat.sub_lt_iff_lt_add hb').mpr (Nat.add_lt_add_left (Nat.lt_of_not_ge h) r)
    simp only [h, ite_false, Nat.lt_of_not_ge h, ite_true,
      show (r + a - b) % r = d from Nat.mod_eq_of_lt hd]
    change (r + (r + d - e) % r - (if d < e then e else 0)) % r =
      if e ≤ d then d - e else r + d - e - e
    by_cases hfix : e ≤ d
    · have hdiff := sub_with_wrap hd hfix
      have hlt : d - e < r := (Nat.sub_le _ _).trans_lt hd
      rw [ite_eq_right (Nat.not_lt_of_ge hfix), ite_eq_left hfix, hdiff,
        sub_with_wrap hlt (Nat.zero_le _), Nat.sub_zero]
    · have hsmall : d < e := Nat.lt_of_not_ge hfix
      have hlimit : e ≤ r := (Nat.le_add_right _ _).trans he
      have hwrap : r + d - e < r :=
        (Nat.sub_lt_iff_lt_add (hlimit.trans (Nat.le_add_right _ _))).mpr
          (Nat.add_lt_add_left hsmall r)
      have hnext : e ≤ r + d - e := Nat.le_sub_of_add_le' (he.trans (Nat.le_add_right _ _))
      simp only [hfix, hsmall, ite_eq_left, Nat.mod_eq_of_lt hwrap]
      exact sub_with_wrap hwrap hnext

private theorem sub_lane_model (a b : ℕ) (ha : a < radix) (hb : b < radix) :
    let diff := (radix + a - b) % radix
    let fix := correction (decide (a < b))
    let t := (radix + diff - fix) % radix
    (radix + t - correction (decide (diff < fix))) % radix = Goldilocks.sub a b := by
  simp only [correction, decide_eq_true_eq, Goldilocks.sub]
  exact sub_corrections radix epsilon a b ha hb (by decide)

private theorem add_lane (a b : Lanes64) (i : Fin 4) :
    (add a b i).toNat = Goldilocks.add (a i).toNat (b i).toNat := by
  simp only [add, addBits, carryCorrection]
  exact add_lane_model _ _ (a i).isLt (b i).isLt

private theorem sub_lane (a b : Lanes64) (i : Fin 4) :
    (sub a b i).toNat = Goldilocks.sub (a i).toNat (b i).toNat := by
  simp only [sub, subBits, borrowCorrection]
  exact sub_lane_model _ _ (a i).isLt (b i).isLt

private theorem andLow (a : Lanes64) (i : Fin 4) :
    (andMask32 a i).toNat = (a i).toNat % limb := by
  simp only [andMask32, andEpi64, BitVec.toNat_and]
  rw [show (0xffffffff : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem right32 (a : Lanes64) (i : Fin 4) :
    (srliEpi64 32 a i).toNat = (a i).toNat / limb := by
  rw [srliEpi64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem left32 (a : Lanes64) (i : Fin 4) :
    (slliEpi64 32 a i).toNat = ((a i).toNat * limb) % radix := by
  rw [slliEpi64, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rfl

private theorem right32_lt (a : Lanes64) (i : Fin 4) : (a i).toNat / limb < limb := by
  have h : (a i).toNat < radix := (a i).isLt
  simp only [limb, radix] at *
  omega

private theorem addOnce_lane (a b : Lanes64) (i : Fin 4)
    (hb : (b i).toNat ≤ radix - epsilon) :
    (addOnce a b i).toNat = Goldilocks.add (a i).toNat (b i).toNat := by
  have ha : (a i).toNat < radix := (a i).isLt
  have hrad : epsilon ≤ radix := by decide
  let s := (a i).toNat + (b i).toNat
  simp only [addOnce, addBits, carryCorrection, correction, decide_eq_true_eq, Goldilocks.add]
  change (s % radix + (if radix ≤ s then epsilon else 0)) % radix =
    if s < radix then s else
      if s - radix + epsilon < radix then s - radix + epsilon
      else s - radix + epsilon - radix + epsilon
  by_cases h : s < radix
  · simp only [h, Nat.not_le_of_lt h, ite_false, ite_true, Nat.add_zero, Nat.mod_eq_of_lt h]
  · have hsum : s < radix + radix := by dsimp only [s]; omega
    have ht : s - radix + epsilon < radix := by dsimp only [s] at *; omega
    simp only [h, Nat.le_of_not_gt h, ite_false, ite_true,
      mod_eq_sub_once (Nat.le_of_not_gt h) hsum, ht, Nat.mod_eq_of_lt ht]

private theorem subOnce_lane (a b : Lanes64) (i : Fin 4) (hb : (b i).toNat ≤ p) :
    (subOnce a b i).toNat = Goldilocks.sub (a i).toNat (b i).toNat := by
  have ha : (a i).toNat < radix := (a i).isLt
  have hb' : (b i).toNat < radix := (b i).isLt
  let d := radix + (a i).toNat - (b i).toNat
  simp only [subOnce, subBits, borrowCorrection, correction, decide_eq_true_eq, Goldilocks.sub]
  change (radix + d % radix - (if (a i).toNat < (b i).toNat then epsilon else 0)) % radix =
    if (b i).toNat ≤ (a i).toNat then (a i).toNat - (b i).toNat else
      if epsilon ≤ d then d - epsilon else radix + d - epsilon - epsilon
  by_cases h : (b i).toNat ≤ (a i).toNat
  · have hd := sub_with_wrap ha h
    have hlt : (a i).toNat - (b i).toNat < radix := (Nat.sub_le _ _).trans_lt ha
    simp only [h, Nat.not_lt_of_ge h, ite_false, ite_true, hd, d, Nat.sub_zero,
      Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  · have hd : d < radix := by dsimp only [d]; omega
    have he : epsilon ≤ d := by simp only [d, p, radix, epsilon, limb] at *; omega
    simp only [h, Nat.lt_of_not_ge h, ite_false, ite_true, he, Nat.mod_eq_of_lt hd]
    exact sub_with_wrap hd he

private theorem mul32_lane (a b : Lanes64) (i : Fin 4) :
    (mul32 a b i).toNat = (a i).toNat % limb * ((b i).toNat % limb) := by
  rw [mul32, wideProduct, lowWord, lowWord]
  rfl

private theorem reduceOnce_lane (lo hi : Lanes64) (i : Fin 4) :
    (reduceOnce lo hi i).toNat = Goldilocks.reduceProduct (lo i).toNat (hi i).toNat := by
  have hlow := Nat.mod_lt (hi i).toNat (by decide : 0 < limb)
  have hfold : (mul32 hi (splat epsilon) i).toNat = (hi i).toNat % limb * epsilon := by
    rw [mul32_lane, show (splat epsilon i).toNat % limb = epsilon by
      change (BitVec.ofNat 64 epsilon).toNat % limb = epsilon
      decide]
  have hsmall : (hi i).toNat % limb * epsilon ≤ radix - epsilon := by
    have hle : (hi i).toNat % limb ≤ epsilon := by simp only [epsilon] at *; omega
    exact (Nat.mul_le_mul_right epsilon hle).trans (by decide)
  have hhigh : (srliEpi64 32 hi i).toNat ≤ epsilon := by
    rw [right32]
    have h := right32_lt hi i
    simp only [epsilon] at *
    omega
  unfold reduceOnce Goldilocks.reduceProduct
  rw [addOnce_lane _ _ _ (hfold.symm ▸ hsmall), subOnce_lane _ _ _ (hhigh.trans (by decide)), hfold, right32]

set_option maxRecDepth 4096 in
private theorem wideProductHalves (a b : Lanes64) (i : Fin 4) :
    ((mulWideEpu64 a b).1 i).toNat = ((a i).toNat * (b i).toNat) % radix ∧
    ((mulWideEpu64 a b).2 i).toNat = ((a i).toNat * (b i).toNat) / radix := by
  let al := (a i).toNat % limb
  let ah := (a i).toNat / limb
  let bl := (b i).toNat % limb
  let bh := (b i).toNat / limb
  let ll := al * bl
  let lh := al * bh
  let hl := ah * bl
  let hh := ah * bh
  let middle := ll / limb + (lh % limb + hl % limb)
  let lo := ll % limb + middle % limb * limb
  let hi := hh + (lh / limb + (hl / limb + middle / limb))
  have hal := Nat.mod_lt (a i).toNat (by decide : 0 < limb)
  have hbl := Nat.mod_lt (b i).toNat (by decide : 0 < limb)
  have hah := right32_lt a i
  have hbh := right32_lt b i
  have hll : ll < radix := by
    change ll < limb * limb
    exact Nat.mul_lt_mul_of_lt_of_lt hal hbl
  have hlh : lh < radix := by
    change lh < limb * limb
    exact Nat.mul_lt_mul_of_lt_of_lt hal hbh
  have hhl : hl < radix := by
    change hl < limb * limb
    exact Nat.mul_lt_mul_of_lt_of_lt hah hbl
  have hhh : hh < radix := by
    change hh < limb * limb
    exact Nat.mul_lt_mul_of_lt_of_lt hah hbh
  have hmid : middle < radix := by
    have hll' : ll / limb < limb := by simp only [limb, radix] at *; omega
    have h1 := Nat.mod_lt lh (by decide : 0 < limb)
    have h2 := Nat.mod_lt hl (by decide : 0 < limb)
    dsimp only [middle]
    simp only [limb, radix] at *
    omega
  have hlo : lo < radix := by
    have h1 := Nat.mod_lt ll (by decide : 0 < limb)
    have h2 := Nat.mod_lt middle (by decide : 0 < limb)
    dsimp only [lo]
    simp only [limb, radix] at *
    omega
  have hcombine : lo + radix * hi = (a i).toNat * (b i).toNat := by
    have hr : radix = limb * limb := rfl
    have ha : al + limb * ah = (a i).toNat := Nat.mod_add_div _ _
    have hb : bl + limb * bh = (b i).toNat := Nat.mod_add_div _ _
    calc
      lo + radix * hi =
          ll % limb + limb * (middle % limb + limb * (middle / limb)) +
            radix * (hh + lh / limb + hl / limb) := by dsimp only [lo, hi]; rw [hr]; ring
      _ = (ll % limb + limb * (ll / limb)) +
            limb * ((lh % limb + limb * (lh / limb)) + (hl % limb + limb * (hl / limb))) +
            radix * hh := by rw [Nat.mod_add_div, hr]; dsimp only [middle]; ring
      _ = (al + limb * ah) * (bl + limb * bh) := by
        simp only [Nat.mod_add_div]
        dsimp only [ll, lh, hl, hh]
        rw [hr]
        ring
      _ = _ := by rw [ha, hb]
  have hbound : (a i).toNat * (b i).toNat < radix * radix :=
    Nat.mul_lt_mul_of_lt_of_lt (a i).isLt (b i).isLt
  have hhi : hi < radix := by
    simp only [radix] at *
    omega
  have hfull : ((a i).toNat * (b i).toNat) % radix = lo ∧
      ((a i).toNat * (b i).toNat) / radix = hi := by
    rw [← hcombine]
    simp only [radix] at *
    omega
  simp only [mulWideEpu64, addBits, left32, right32, andLow, wideProduct, lowWord]
  rw [show (a i).toNat / limb % 2 ^ 32 = _ from Nat.mod_eq_of_lt (right32_lt a i),
    show (b i).toNat / limb % 2 ^ 32 = _ from Nat.mod_eq_of_lt (right32_lt b i)]
  change
    ((ll % limb + (((ll / limb + ((lh % limb + hl % limb) % radix)) % radix) * limb) % radix) % radix) = _ ∧
    (hh + ((lh / limb + ((hl / limb + (ll / limb + ((lh % limb + hl % limb) % radix)) % radix / limb) % radix)) % radix)) % radix = _
  have hcross : lh % limb + hl % limb < radix := by
    have h1 := Nat.mod_lt lh (by decide : 0 < limb)
    have h2 := Nat.mod_lt hl (by decide : 0 < limb)
    simp only [limb, radix] at *
    omega
  rw [Nat.mod_eq_of_lt hcross, Nat.mod_eq_of_lt hmid]
  have hshift : middle * limb % radix = middle % limb * limb := by
    simp only [limb, radix]
    omega
  rw [hshift]
  have houter : lh / limb + (hl / limb + middle / limb) < radix :=
    (Nat.le_add_left _ hh).trans_lt hhi
  have hinner : hl / limb + middle / limb < radix :=
    (Nat.le_add_left _ (lh / limb)).trans_lt houter
  rw [Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hinner, Nat.mod_eq_of_lt houter, Nat.mod_eq_of_lt hhi]
  exact ⟨hfull.1.symm, hfull.2.symm⟩

private theorem mul_lane (a b : Lanes64) (i : Fin 4) :
    (mul a b i).toNat = Goldilocks.mul (a i).toNat (b i).toNat := by
  let prod := mulWideEpu64 a b
  have ⟨hlo, hhi⟩ := wideProductHalves a b i
  have hlow := Nat.mod_lt (prod.2 i).toNat (by decide : 0 < limb)
  have hshift : (prod.2 i).toNat % limb * limb < radix :=
    by
      change (prod.2 i).toNat % limb * limb < limb * limb
      exact Nat.mul_lt_mul_of_pos_right hlow (by decide)
  have hfold : (radix + (prod.2 i).toNat % limb * limb - (prod.2 i).toNat % limb) % radix =
      (prod.2 i).toNat % limb * epsilon := by
    simp only [radix, limb, epsilon] at *
    omega
  simp only [mul, add_lane, sub_lane, right32, subBits, left32, andLow]
  rw [show ((mulWideEpu64 a b).2 i).toNat % limb * limb % radix = _ from Nat.mod_eq_of_lt hshift,
    show (radix + ((mulWideEpu64 a b).2 i).toNat % limb * limb - _ ) % radix = _ from hfold, hlo, hhi]
  rfl

private theorem halve_lane (a : Lanes64) (i : Fin 4) :
    (halve a i).toNat = Goldilocks.halve (a i).toNat := by
  have ha : (a i).toNat < radix := (a i).isLt
  have hparity : (andEpi64 a (splat 1) i).toNat = (a i).toNat % 2 := by
    simp only [andEpi64, splat, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 1).toNat = 2 ^ 1 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have hsign : (andEpi64 a (splat 1) i).toInt = ((a i).toNat % 2 : ℕ) := by
    rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, hparity]
    simp
    omega
  have hh : (p + 1) / 2 < radix := by decide
  have hmask : cmpgtEpi64 (andEpi64 a (splat 1)) (splat 0) i =
      if (a i).toNat % 2 = 1 then (-1 : BitVec 64) else 0 := by
    have hzero : (splat 0 i).toInt = 0 := rfl
    simp only [cmpgtEpi64, BitVec.slt, hsign, hzero, decide_eq_true_eq]
    have hiff : (0 : Int) < ↑((a i).toNat % 2) ↔ (a i).toNat % 2 = 1 := by omega
    simp only [hiff]
  simp only [halve, addBits, srliEpi64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [andEpi64, hmask]
  have hc := mask_correction (decide ((a i).toNat % 2 = 1)) ((p + 1) / 2) hh
  simp only [decide_eq_true_eq] at hc
  rw [show splat ((p + 1) / 2) i = BitVec.ofNat 64 ((p + 1) / 2) from rfl, hc]
  simp only [Goldilocks.halve, p, radix]
  split_ifs <;> omega

/-- Both words are valid and denote the same field element. -/
def Equivalent (a b : ℕ) : Prop := a ∈ V ∧ b ∈ V ∧ interp a = interp b

private theorem equiv_self {a : ℕ} (h : a ∈ V) : Equivalent a a := ⟨h, h, rfl⟩

theorem add_equivalent (a b : Lanes64) (i : Fin 4) :
    Equivalent (add a b i).toNat (Goldilocks.add (a i).toNat (b i).toNat) := by
  rw [add_lane]
  exact equiv_self (add_correct (a i).isLt (b i).isLt).1

private theorem canonicalize_lane (a : Lanes64) (i : Fin 4) :
    (canonicalize a i).toNat = Goldilocks.canonical (a i).toNat := by
  have ha : (a i).toNat < radix := (a i).isLt
  let x := (a i).toNat
  have hcmp : (splat (p - 1) i).toNat < x ↔ p ≤ x := by
    have hv : (splat (p - 1) i).toNat = p - 1 := by
      change (BitVec.ofNat 64 (p - 1)).toNat = p - 1
      decide
    rw [hv]
    have hp : 0 < p := by decide
    omega
  simp only [canonicalize, addBits, andEpi64, compareMask]
  have hc := mask_correction (decide (p ≤ x)) epsilon (by decide)
  simp only [decide_eq_true_eq] at hc
  change (x + ((if p ≤ x then (-1 : BitVec 64) else 0) &&& BitVec.ofNat 64 epsilon).toNat) % radix = _
  rw [hc]
  change (x + (if p ≤ x then epsilon else 0)) % radix = if x < p then x else x - p
  by_cases h : x < p
  · rw [ite_eq_right (Nat.not_le_of_lt h), ite_eq_left h, Nat.add_zero, Nat.mod_eq_of_lt ha]
  · have hp : p = radix - epsilon := by decide
    have he : epsilon < radix := by decide
    have hwrap : radix ≤ x + epsilon := by omega
    have hbound : x + epsilon < radix + radix := by omega
    rw [ite_eq_left (Nat.le_of_not_gt h), mod_eq_sub_once hwrap hbound, ite_eq_right h]
    omega

theorem addCanonical_equivalent (a b : Lanes64) (i : Fin 4) :
    Equivalent (addCanonical a b i).toNat (Goldilocks.add (a i).toNat (b i).toNat) := by
  have hb : (b i).toNat ∈ V := (b i).isLt
  have hbound : (canonicalize b i).toNat ≤ radix - epsilon := by
    rw [canonicalize_lane]
    exact (canonical_correct hb).1.le.trans (by decide)
  have hinterp : interp (Goldilocks.canonical (b i).toNat) = interp (b i).toNat := by
    rw [canonical_eq_mod hb, interp_eq_cast, interp_eq_cast, ZMod.natCast_mod]
  rw [addCanonical, addOnce_lane _ _ _ hbound, canonicalize_lane]
  obtain ⟨h₁, e₁⟩ := add_correct (a i).isLt
    (show Goldilocks.canonical (b i).toNat ∈ V from (canonical_correct hb).1.trans (by decide))
  obtain ⟨h₂, e₂⟩ := add_correct (a i).isLt hb
  exact ⟨h₁, h₂, e₁.trans (by rw [hinterp, e₂])⟩

theorem addShifted_equivalent (a b : Lanes64) (i : Fin 4) :
    Equivalent (addShifted a b i).toNat (Goldilocks.add (a i).toNat (b i).toNat) := by
  rw [addShifted_eq]
  exact addCanonical_equivalent a b i

theorem subCanonical_equivalent (a b : Lanes64) (i : Fin 4) :
    Equivalent (subCanonical a b i).toNat (Goldilocks.sub (a i).toNat (b i).toNat) := by
  have hb : (b i).toNat ∈ V := (b i).isLt
  have hbound : (canonicalize b i).toNat ≤ p := by
    rw [canonicalize_lane]
    exact (canonical_correct hb).1.le
  have hinterp : interp (Goldilocks.canonical (b i).toNat) = interp (b i).toNat := by
    rw [canonical_eq_mod hb, interp_eq_cast, interp_eq_cast, ZMod.natCast_mod]
  rw [subCanonical, subOnce_lane _ _ _ hbound, canonicalize_lane]
  obtain ⟨h₁, e₁⟩ := sub_correct (a i).isLt
    (show Goldilocks.canonical (b i).toNat ∈ V from (canonical_correct hb).1.trans (by decide))
  obtain ⟨h₂, e₂⟩ := sub_correct (a i).isLt hb
  exact ⟨h₁, h₂, e₁.trans (by rw [hinterp, e₂])⟩

theorem subShifted_equivalent (a b : Lanes64) (i : Fin 4) :
    Equivalent (subShifted a b i).toNat (Goldilocks.sub (a i).toNat (b i).toNat) := by
  rw [subShifted_eq]
  exact subCanonical_equivalent a b i

theorem negShifted_equivalent (a : Lanes64) (i : Fin 4) :
    Equivalent (negShifted a i).toNat (Goldilocks.neg (a i).toNat) :=
  subShifted_equivalent (splat 0) a i

theorem sub_equivalent (a b : Lanes64) (i : Fin 4) :
    Equivalent (sub a b i).toNat (Goldilocks.sub (a i).toNat (b i).toNat) := by
  rw [sub_lane]
  exact equiv_self (sub_correct (a i).isLt (b i).isLt).1

theorem neg_equivalent (a : Lanes64) (i : Fin 4) :
    Equivalent (neg a i).toNat (Goldilocks.neg (a i).toNat) := by
  rw [neg, sub_lane]
  exact equiv_self (neg_correct (a i).isLt).1

theorem mul_equivalent (a b : Lanes64) (i : Fin 4) :
    Equivalent (mul a b i).toNat (Goldilocks.mul (a i).toNat (b i).toNat) := by
  rw [mul_lane]
  exact equiv_self (mul_correct (a i).isLt (b i).isLt).1

set_option maxRecDepth 4096 in
private theorem wideProductFast_lanes (a b : Lanes64) (i : Fin 4) :
    ((wideProductFast a b).1 i).toNat = (a i).toNat * (b i).toNat % radix ∧
      ((wideProductFast a b).2 i).toNat = (a i).toNat * (b i).toNat / radix := by
  let al := (a i).toNat % limb
  let bl := (b i).toNat % limb
  let ah := (a i).toNat / limb
  let bh := (b i).toNat / limb
  let ll := al * bl
  let lh := al * bh
  let hl := ah * bl
  let hh := ah * bh
  let t₀ := hl + ll / limb
  let t₁ := lh + t₀ % limb
  have hal : al ≤ epsilon := by have h := Nat.mod_lt (a i).toNat (by decide : 0 < limb); unfold al epsilon; omega
  have hbl : bl ≤ epsilon := by have h := Nat.mod_lt (b i).toNat (by decide : 0 < limb); unfold bl epsilon; omega
  have hah : ah ≤ epsilon := by have h := right32_lt a i; unfold ah epsilon; omega
  have hbh : bh ≤ epsilon := by have h := right32_lt b i; unfold bh epsilon; omega
  have hll : ll ≤ epsilon * epsilon := Nat.mul_le_mul hal hbl
  have hlh : lh ≤ epsilon * epsilon := Nat.mul_le_mul hal hbh
  have hhl : hl ≤ epsilon * epsilon := Nat.mul_le_mul hah hbl
  have ht₀ : t₀ < radix := by simp only [t₀, radix, epsilon, limb] at *; omega
  have ht₁ : t₁ < radix := by
    have h := Nat.mod_lt t₀ (by decide : 0 < limb)
    simp only [t₁, radix, epsilon, limb] at *
    omega
  have hlow : ll % limb + t₁ % limb * limb < radix := by
    have h₁ := Nat.mod_lt ll (by decide : 0 < limb)
    have h₂ := Nat.mod_lt t₁ (by decide : 0 < limb)
    simp only [limb, radix] at *
    omega
  obtain ⟨hloWord, hhiWord⟩ := Goldilocks.product_words (a i).toNat (b i).toNat
  have hhigh : hh + t₀ / limb + t₁ / limb < radix := by
    rw [show hh + t₀ / limb + t₁ / limb = _ from hhiWord]
    have hprod := Goldilocks.mul_product_fits (a i).isLt (b i).isLt
    simp only [radix] at *
    omega
  have hupperA : (srliEpi64 32 a i).toNat % limb = ah := by
    rw [right32, Nat.mod_eq_of_lt (right32_lt a i)]
  have hupperB : (srliEpi64 32 b i).toNat % limb = bh := by
    rw [right32, Nat.mod_eq_of_lt (right32_lt b i)]
  simp only [wideProductFast, addBits, mul32_lane, andLow]
  simp only [left32, right32, addBits, mul32_lane, andLow]
  rw [Nat.mod_eq_of_lt (right32_lt a i), Nat.mod_eq_of_lt (right32_lt b i)]
  change (ll % limb + ((lh + t₀ % radix % limb) % radix * limb) % radix) % radix = _ ∧
    (((hh + t₀ % radix / limb) % radix) + (lh + t₀ % radix % limb) % radix / limb) % radix = _
  rw [Nat.mod_eq_of_lt ht₀]
  change (ll % limb + (t₁ % radix * limb) % radix) % radix = _ ∧
    (((hh + t₀ / limb) % radix) + t₁ % radix / limb) % radix = _
  rw [Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hhigh),
    Nat.mod_eq_of_lt hhigh]
  have hshift : (t₁ * limb) % radix = t₁ % limb * limb := by
    simp only [limb, radix]
    omega
  rw [hshift, Nat.mod_eq_of_lt hlow]
  exact ⟨hloWord, hhiWord⟩

theorem mulOnce_equivalent (a b : Lanes64) (i : Fin 4) :
    Equivalent (mulOnce a b i).toNat (Goldilocks.mul (a i).toNat (b i).toNat) := by
  have ⟨hlo, hhi⟩ := wideProductFast_lanes a b i
  simp only [mulOnce, reduceOnce_lane, hlo, hhi, Goldilocks.mul]
  exact equiv_self (mul_correct (a i).isLt (b i).isLt).1

theorem mulShifted_equivalent (a b : Lanes64) (i : Fin 4) :
    Equivalent (mulShifted a b i).toNat (Goldilocks.mul (a i).toNat (b i).toNat) := by
  simpa only [mulShifted, reduceShifted_eq, mulOnce] using mulOnce_equivalent a b i

private theorem leftShift_lane (a : Lanes64) (n : ℕ) (i : Fin 4) :
    (slliEpi64 n a i).toNat = ((a i).toNat * 2 ^ n) % radix := by
  rw [slliEpi64, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rfl

private theorem rightShift_lane (a : Lanes64) (n : ℕ) (i : Fin 4) :
    (srliEpi64 n a i).toNat = (a i).toNat / 2 ^ n := by
  rw [srliEpi64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

set_option maxRecDepth 8192 in
private theorem squareWide_lanes (a : Lanes64) (i : Fin 4) :
    ((squareWide a).1 i).toNat = (a i).toNat * (a i).toNat % radix ∧
      ((squareWide a).2 i).toNat = (a i).toNat * (a i).toNat / radix := by
  let lo := (a i).toNat % limb
  let hi := (a i).toNat / limb
  let ll := lo * lo
  let cross := lo * hi
  let hh := hi * hi
  let middle := cross + ll / 2 ^ 33
  have hrad : (a i).toNat < radix := (a i).isLt
  have hlo : lo ≤ epsilon := by have h := Nat.mod_lt (a i).toNat (by decide : 0 < limb); unfold lo epsilon; omega
  have hhi : hi ≤ epsilon := by have h := right32_lt a i; unfold hi epsilon; omega
  have hll : ll ≤ epsilon * epsilon := Nat.mul_le_mul hlo hlo
  have hcross : cross ≤ epsilon * epsilon := Nat.mul_le_mul hlo hhi
  have hmiddle : middle < radix := by
    simp only [middle, radix, epsilon, limb] at *
    omega
  obtain ⟨hloWord, hhiWord⟩ := Goldilocks.square_words (a i).toNat
  have hhigh : hh + middle / 2 ^ 31 < radix := by
    rw [show hh + middle / 2 ^ 31 = _ from hhiWord]
    have hprod := Goldilocks.mul_product_fits hrad hrad
    simp only [radix] at *
    omega
  have hupper : (srliEpi64 32 a i).toNat % limb = hi := by
    rw [right32, Nat.mod_eq_of_lt (right32_lt a i)]
  simp only [squareWide, addBits, mul32_lane, hupper]
  simp only [leftShift_lane, rightShift_lane, addBits, mul32_lane]
  rw [show (a i).toNat / 2 ^ 32 % limb = hi by simpa only [rightShift_lane] using hupper]
  change (ll + cross * 2 ^ 33 % radix) % radix = _ ∧
    (hh + middle % radix / 2 ^ 31) % radix = _
  rw [Nat.mod_eq_of_lt hmiddle, Nat.mod_eq_of_lt hhigh]
  refine ⟨?_, hhiWord⟩
  calc
    _ = (ll + cross * 2 ^ 33) % radix := by
      rw [Nat.add_mod_mod]
    _ = _ := hloWord

theorem squareOnce_equivalent (a : Lanes64) (i : Fin 4) :
    Equivalent (squareOnce a i).toNat (Goldilocks.square (a i).toNat) := by
  have ⟨hlo, hhi⟩ := squareWide_lanes a i
  simp only [squareOnce, reduceOnce_lane, hlo, hhi, Goldilocks.square, Goldilocks.mul]
  exact equiv_self (mul_correct (a i).isLt (a i).isLt).1

theorem squareShifted_equivalent (a : Lanes64) (i : Fin 4) :
    Equivalent (squareShifted a i).toNat (Goldilocks.square (a i).toNat) := by
  simpa only [squareShifted, reduceShifted_eq, squareOnce] using squareOnce_equivalent a i

theorem square_equivalent (a : Lanes64) (i : Fin 4) :
    Equivalent (square a i).toNat (Goldilocks.square (a i).toNat) :=
  mul_equivalent a a i

theorem halve_equivalent (a : Lanes64) (i : Fin 4) :
    Equivalent (halve a i).toNat (Goldilocks.halve (a i).toNat) := by
  rw [halve_lane]
  exact equiv_self (halve_correct (a i).isLt).1

private theorem blocks (k : Nat) (hk : Interleave.validBlock 4 k) :
    k = 1 ∨ k = 2 ∨ k = 4 := by
  have hbound := Nat.le_of_dvd (by decide : 0 < 4) hk.2
  exact (by decide : ∀ i : Fin 5, 0 < i.val ∧ i.val ∣ 4 →
    i.val = 1 ∨ i.val = 2 ∨ i.val = 4) ⟨k, by omega⟩ hk

private theorem recombine (word : BitVec 64) :
    (((word.extractLsb' 32 32).zeroExtend 64 <<< 32) |||
      (word.extractLsb' 0 32).zeroExtend 64) = word := by
  calc
    _ = (word.extractLsb' 32 32 ++ word.extractLsb' 0 32 : BitVec 64) := by
      simp only [BitVec.append_def, BitVec.shiftLeftZeroExtend_eq, BitVec.setWidth'_eq,
        BitVec.zeroExtend_eq_setWidth]
    _ = _ := BitVec.extractLsb'_append_extractLsb'

theorem interleave_correct (a b : Lanes64) (k : ℕ) :
    (Interleave.validBlock 4 k →
      interleave a b k = some (Interleave.reference k a b false, Interleave.reference k a b true)) ∧
    (¬Interleave.validBlock 4 k → interleave a b k = none) := by
  refine ⟨?_, ?_⟩
  · intro hk
    rcases blocks k hk with rfl | rfl | rfl <;>
      apply congrArg some <;> apply Prod.ext <;> funext i <;>
      rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with
        rfl | rfl | rfl | rfl <;>
      first | rfl | exact recombine _
  · intro invalid
    unfold interleave
    split <;> first | rfl | exact (invalid (by unfold Interleave.validBlock; decide)).elim

end StarkFieldGen.Goldilocks.AVX2
