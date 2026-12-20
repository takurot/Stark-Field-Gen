import StarkFieldGen.IR.AVX512
import StarkFieldGen.Ops.AVX2Monty
import StarkFieldGen.Ops.Mersenne31Packed
import StarkFieldGen.Ops.Interleave
import Mathlib.Tactic.FinCases

namespace StarkFieldGen.AVX512Field31

open IR.AVX512

private def splat (n : ℕ) : Lanes32 := fun _ => BitVec.ofNat 32 n

def reduce (p : ℕ) (x : Lanes32) : Lanes32 := minEpu32 x (subEpi32 x (splat p))

def canonicalize (p : ℕ) (x : Lanes32) : Lanes32 := minEpu32 x (addEpi32 x (splat p))

def add (p : ℕ) (a b : Lanes32) : Lanes32 := reduce p (addEpi32 a b)

def sub (p : ℕ) (a b : Lanes32) : Lanes32 := canonicalize p (subEpi32 a b)

def neg (p : ℕ) (a : Lanes32) : Lanes32 :=
  maskSubEpi32 (splat 0) (testEpi32Mask a a) (splat p) a

def halve (p : ℕ) (a : Lanes32) : Lanes32 :=
  let half := srliEpi32 1 a
  maskAddEpi32 half (testEpi32Mask a (splat 1)) half (splat ((p + 1) / 2))

private def modulusMultiple (p mu : ℕ) (product : Lanes64) : Lanes64 :=
  let q := mulEpu32 (toLanes32 product) (splat mu)
  mulEpu32 (toLanes32 q) (splat p)

private def interleaveHigh (even odd : Lanes64) : Lanes32 :=
  maskMoveHighDupPs (toLanes32 odd) 0x5555 (toLanes32 even)

private def montySub (p : ℕ) (product multiple : Lanes32) : Lanes32 :=
  let difference := subEpi32 product multiple
  maskAddEpi32 difference (cmpltEpu32Mask product multiple) difference (splat p)

def montyMul (p mu : ℕ) (a b : Lanes32) : Lanes32 :=
  let even := mulEpu32 a b
  let odd := mulEpu32 (movehdupPs a) (movehdupPs b)
  montySub p (interleaveHigh even odd)
    (interleaveHigh (modulusMultiple p mu even) (modulusMultiple p mu odd))

def montySquare (p mu : ℕ) (a : Lanes32) : Lanes32 := montyMul p mu a a

private def mersenneMulReference (a b : Lanes32) : Lanes32 :=
  let even := mulEpu32 a b
  let odd := mulEpu32 (toLanes32 (srliEpi64 31 (toLanes64 a))) (movehdupPs b)
  let lo := maskBlendEpi32 0xaaaa (toLanes32 even) (toLanes32 (slliEpi64 31 odd))
  let hi := maskBlendEpi32 0xaaaa (toLanes32 (srliEpi64 31 even)) (toLanes32 odd)
  reduce Mersenne31.p (addEpi32 (andEpi32 lo (splat Mersenne31.p)) hi)

def mersenneMul (a b : Lanes32) : Lanes32 :=
  let doubledEven := toLanes32 (mulEpu32 (addEpi32 a a) b)
  let doubledOdd := toLanes32 (mulEpu32 (toLanes32 (srliEpi64 31 (toLanes64 a))) (movehdupPs b))
  let lo := srliEpi32 1 (maskMoveLowDupPs doubledEven 0xaaaa doubledOdd)
  let hi := maskMoveHighDupPs doubledOdd 0x5555 doubledEven
  reduce Mersenne31.p (addEpi32 lo hi)

def mersenneSquare (a : Lanes32) : Lanes32 := mersenneMul a a

/-- The index is local to this permute, with the high selector choosing the second input. -/
private def interleaveIndex (block : ℕ) (second : Bool) : Lanes32 := fun i =>
  let source := Interleave.source 16 block second i.val
  BitVec.ofNat 32 ((if source.1 then 16 else 0) + source.2)

def interleave (a b : Lanes32) : ℕ → Option (Lanes32 × Lanes32)
  | 1 => some (permutex2varEpi32 a (interleaveIndex 1 false) b,
      permutex2varEpi32 a (interleaveIndex 1 true) b)
  | 2 => some (permutex2varEpi32 a (interleaveIndex 2 false) b,
      permutex2varEpi32 a (interleaveIndex 2 true) b)
  | 4 => some (permutex2varEpi32 a (interleaveIndex 4 false) b,
      permutex2varEpi32 a (interleaveIndex 4 true) b)
  | 8 => some (permutex2varEpi32 a (interleaveIndex 8 false) b,
      permutex2varEpi32 a (interleaveIndex 8 true) b)
  | 16 => some (a, b)
  | _ => none

def join32 (upper : Bool) (i : Fin 8) : Fin 16 :=
  ⟨(if upper then 8 else 0) + i.val, by cases upper <;> simp <;> omega⟩

private def join64 (upper : Bool) (i : Fin 4) : Fin 8 :=
  ⟨(if upper then 4 else 0) + i.val, by cases upper <;> simp <;> omega⟩

def half32 (upper : Bool) (a : Lanes32) : IR.AVX2.Lanes32 :=
  fun i => a (join32 upper i)

private def half64 (upper : Bool) (a : Lanes64) : IR.AVX2.Lanes64 :=
  fun i => a (join64 upper i)

theorem everyLane (i : Fin 16) : ∃ upper j, join32 upper j = i := by
  let j : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  refine ⟨decide (8 ≤ i.val), j, Fin.ext ?_⟩
  have hi := i.isLt
  simp only [join32, j, decide_eq_true_eq]
  split <;> omega

private theorem half_wordAdd (upper : Bool) (a b : Lanes32) :
    half32 upper (addEpi32 a b) = IR.AVX2.addEpi32 (half32 upper a) (half32 upper b) := rfl

private theorem half_wordSub (upper : Bool) (a b : Lanes32) :
    half32 upper (subEpi32 a b) = IR.AVX2.subEpi32 (half32 upper a) (half32 upper b) := rfl

private theorem half_wordMin (upper : Bool) (a b : Lanes32) :
    half32 upper (minEpu32 a b) = IR.AVX2.minEpu32 (half32 upper a) (half32 upper b) := rfl

private theorem half_wordAnd (upper : Bool) (a b : Lanes32) :
    half32 upper (andEpi32 a b) = IR.AVX2.andSi256 (half32 upper a) (half32 upper b) := rfl

private theorem half_shiftRight (upper : Bool) (a : Lanes64) (n : ℕ) :
    half64 upper (srliEpi64 n a) = IR.AVX2.srliEpi64 n (half64 upper a) := rfl

private theorem half_shiftLeft (upper : Bool) (a : Lanes64) (n : ℕ) :
    half64 upper (slliEpi64 n a) = IR.AVX2.slliEpi64 n (half64 upper a) := rfl

private theorem half_extract (upper : Bool) (a : Lanes64) :
    half32 upper (toLanes32 a) = IR.AVX2.toLanes32 (half64 upper a) := by
  funext i
  cases upper <;> fin_cases i <;> rfl

private theorem half_pack (upper : Bool) (a : Lanes32) :
    half64 upper (toLanes64 a) = IR.AVX2.toLanes64 (half32 upper a) := by
  have word (x y : BitVec 32) : (x ++ y : BitVec 64) =
      (x.zeroExtend 64 <<< (32 : Nat)) ||| y.zeroExtend 64 := by
    simp only [BitVec.append_def, BitVec.shiftLeftZeroExtend_eq, BitVec.setWidth'_eq,
      BitVec.zeroExtend_eq_setWidth]
  funext i
  cases upper <;> fin_cases i <;> exact word _ _

private theorem half_product (upper : Bool) (a b : Lanes32) :
    half64 upper (mulEpu32 a b) = IR.AVX2.mulEpu32 (half32 upper a) (half32 upper b) := by
  funext i
  cases upper <;> fin_cases i <;> rfl

private theorem half_dup (upper : Bool) (a : Lanes32) :
    half32 upper (movehdupPs a) = IR.AVX2.movehdupPs (half32 upper a) := by
  funext i
  cases upper <;> fin_cases i <;> rfl

private theorem half_blend (upper : Bool) (a b : Lanes32) :
    half32 upper (maskBlendEpi32 0xaaaa a b) =
      IR.AVX2.blendEpi32 0xaa (half32 upper a) (half32 upper b) := by
  funext i
  cases upper <;> fin_cases i <;> rfl

private theorem mask_lane {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (maskOfFn f).getLsbD i.val = f i := by
  simp only [maskOfFn, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

theorem add_lane (p : ℕ) (a b : Lanes32) (i : Fin 16) :
    (add p a b i).toNat = (Monty.AVX2.add p (fun _ => a i) (fun _ => b i) 0).toNat := rfl

theorem sub_lane (p : ℕ) (a b : Lanes32) (i : Fin 16) :
    (sub p a b i).toNat = (Monty.AVX2.sub p (fun _ => a i) (fun _ => b i) 0).toNat := rfl

private theorem word_eq_zero (x : BitVec 32) : x = 0 ↔ x.toNat = 0 := by
  constructor
  · intro h
    simp [h]
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa using h

theorem neg_lane {p : ℕ} {a : Lanes32} (i : Fin 16) (hp : p < 2 ^ 31)
    (ha : (a i).toNat ≤ p) :
    (neg p a i).toNat = if (a i).toNat = 0 then 0 else p - (a i).toNat := by
  have hp' : (BitVec.ofNat 32 p).toNat = p :=
    Nat.mod_eq_of_lt (show p < 2 ^ 32 by omega)
  have hle : a i ≤ BitVec.ofNat 32 p := BitVec.le_def.mpr (by rwa [hp'])
  have test : a i ≠ 0 ↔ (a i).toNat ≠ 0 := not_congr (word_eq_zero (a i))
  simp only [neg, maskSubEpi32, maskBlendEpi32, testEpi32Mask, mask_lane,
    BitVec.and_self, bne_iff_ne, splat, subEpi32, test]
  by_cases h : (a i).toNat = 0
  · rw [ite_eq_right (not_not_intro h), ite_eq_left h]
    rfl
  · rw [ite_eq_left h, ite_eq_right h, BitVec.toNat_sub_of_le hle, hp']

theorem halve_lane {p : ℕ} {a : Lanes32} (i : Fin 16) (hp : p < 2 ^ 31)
    (ha : (a i).toNat ≤ p) :
    (halve p a i).toNat =
      (a i).toNat / 2 + (if (a i).toNat % 2 = 0 then 0 else (p + 1) / 2) := by
  have hparity : ((a i) &&& 1#32).toNat = (a i).toNat % 2 := by simp
  have test : ((a i) &&& 1#32) ≠ 0 ↔ (a i).toNat % 2 ≠ 0 :=
    not_congr ((word_eq_zero _).trans (by rw [hparity]))
  have coreHalf : (a i >>> (1 : ℕ)).toNat = (a i).toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlimit : (p + 1) / 2 < 2 ^ 32 := by omega
  simp only [halve, maskAddEpi32, maskBlendEpi32, testEpi32Mask, mask_lane, bne_iff_ne,
    srliEpi32, addEpi32, splat, test]
  by_cases even : (a i).toNat % 2 = 0
  · rw [ite_eq_right (not_not_intro even), ite_eq_left even, Nat.add_zero]
    exact coreHalf
  · rw [ite_eq_left even, ite_eq_right even, BitVec.toNat_add, coreHalf, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlimit]
    exact Nat.mod_eq_of_lt (by omega)

private theorem lowWord (a : Lanes64) (i : Fin 8) :
    (toLanes32 a (even i)).toNat = (a i).toNat % 2 ^ 32 := by
  unfold toLanes32
  have pair : (⟨(even i).val / 2, by omega⟩ : Fin 8) = i := by apply Fin.ext; simp [even]
  rw [pair, BitVec.extractLsb'_toNat]
  simp [even]

private theorem highWord (a : Lanes64) (i : Fin 8) :
    (toLanes32 a (odd i)).toNat = (a i).toNat / 2 ^ 32 := by
  unfold toLanes32
  have pair : (⟨(odd i).val / 2, by omega⟩ : Fin 8) = i := by
    apply Fin.ext
    simp only [odd]
    omega
  have parity : (odd i).val % 2 = 1 := by simp only [odd]; omega
  rw [pair, BitVec.extractLsb'_toNat, parity, Nat.shiftRight_eq_div_pow]
  have hi := (a i).isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem wideProduct (a b : Lanes32) (i : Fin 8) :
    (mulEpu32 a b i).toNat = (a (even i)).toNat * (b (even i)).toNat := by
  have h := Nat.mul_lt_mul_of_lt_of_lt (a (even i)).isLt (b (even i)).isLt
  rw [mulEpu32, BitVec.toNat_mul_of_lt] <;>
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
  exact h

private theorem modulusMultiple_word {p mu : ℕ} (hp : p < 2 ^ 32) (hm : mu < 2 ^ 32)
    (product : Lanes64) (i : Fin 8) :
    (modulusMultiple p mu product i).toNat = ((product i).toNat * mu % 2 ^ 32) * p := by
  simp only [modulusMultiple, wideProduct, lowWord, splat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hm, Nat.mod_mul_mod]

private theorem interleaveHigh_even (u v : Lanes64) (i : Fin 8) :
    interleaveHigh u v (even i) = toLanes32 u (odd i) := by
  fin_cases i <;> rfl

private theorem interleaveHigh_odd (u v : Lanes64) (i : Fin 8) :
    interleaveHigh u v (odd i) = toLanes32 v (odd i) := by
  fin_cases i <;> rfl

private theorem duplicate_even (a : Lanes32) (i : Fin 8) :
    movehdupPs a (even i) = a (odd i) := by
  fin_cases i <;> rfl

private theorem packedHigh_lane (kernel : Lanes32 → Lanes32 → Lanes64) (ref : ℕ → ℕ → ℕ)
    (h : ∀ x y j, (kernel x y j).toNat = ref (x (even j)).toNat (y (even j)).toNat)
    (a b : Lanes32) (i : Fin 16) :
    (interleaveHigh (kernel a b) (kernel (movehdupPs a) (movehdupPs b)) i).toNat =
      ref (a i).toNat (b i).toNat / 2 ^ 32 := by
  let j : Fin 8 := ⟨i.val / 2, by omega⟩
  by_cases he : i.val % 2 = 0
  · have hi : i = even j := Fin.ext (by simp only [even, j]; omega)
    rw [hi, interleaveHigh_even, highWord, h]
  · have hi : i = odd j := Fin.ext (by simp only [odd, j]; omega)
    rw [hi, interleaveHigh_odd, highWord, h, duplicate_even, duplicate_even]

private theorem montySub_lane {p : ℕ} (hp : p < 2 ^ 31) (a b : Lanes32) (i : Fin 16)
    (ha : (a i).toNat < p) (hb : (b i).toNat < p) :
    (montySub p a b i).toNat =
      if (a i).toNat < (b i).toNat then (a i).toNat + p - (b i).toNat
      else (a i).toNat - (b i).toNat := by
  let x := (a i).toNat
  let y := (b i).toNat
  have hword : (BitVec.ofNat 32 p).toNat = p :=
    Nat.mod_eq_of_lt (show p < 2 ^ 32 by omega)
  simp only [montySub, maskAddEpi32, maskBlendEpi32, cmpltEpu32Mask, mask_lane,
    addEpi32, subEpi32, splat, BitVec.ult_eq_decide, decide_eq_true_eq]
  change (if x < y then a i - b i + BitVec.ofNat 32 p else a i - b i).toNat =
    if x < y then x + p - y else x - y
  by_cases h : x < y
  · simp only [h, ite_true, BitVec.toNat_add, BitVec.toNat_sub, hword]
    change ((2 ^ 32 - y + x) % 2 ^ 32 + p) % 2 ^ 32 = x + p - y
    rw [Nat.mod_eq_of_lt (show 2 ^ 32 - y + x < 2 ^ 32 by omega)]
    rw [show 2 ^ 32 - y + x + p = (x + p - y) + 2 ^ 32 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show x + p - y < 2 ^ 32 by omega)]
  · simp only [h, ite_false, BitVec.toNat_sub]
    change (2 ^ 32 - y + x) % 2 ^ 32 = x - y
    rw [show 2 ^ 32 - y + x = (x - y) + 2 ^ 32 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show x - y < 2 ^ 32 by omega)]

private theorem montyMul_lane {p mu : ℕ} (hp : p < 2 ^ 31) (hm : mu < 2 ^ 32)
    (a b : Lanes32) (i : Fin 16) (ha : (a i).toNat < p) (hb : (b i).toNat < p) :
    let t := (a i).toNat * (b i).toNat
    let u := (t * mu % 2 ^ 32) * p
    (montyMul p mu a b i).toNat =
      if t / 2 ^ 32 < u / 2 ^ 32 then t / 2 ^ 32 + p - u / 2 ^ 32
      else t / 2 ^ 32 - u / 2 ^ 32 := by
  have hp32 : p < 2 ^ 32 := by omega
  have hproduct := packedHigh_lane mulEpu32 (· * ·) wideProduct a b i
  have hmultiple := packedHigh_lane (fun x y => modulusMultiple p mu (mulEpu32 x y))
    (fun x y => (x * y * mu % 2 ^ 32) * p)
    (fun x y j => by rw [modulusMultiple_word hp32 hm, wideProduct]) a b i
  have ht : ((a i).toNat * (b i).toNat) / 2 ^ 32 < p := by
    apply Nat.div_lt_of_lt_mul
    exact Nat.mul_lt_mul_of_lt_of_lt (ha.trans hp32) hb
  have hu : ((a i).toNat * (b i).toNat * mu % 2 ^ 32) * p / 2 ^ 32 < p := by
    apply Nat.div_lt_of_lt_mul
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by omega)
  unfold montyMul
  rw [montySub_lane hp _ _ i (hproduct.symm ▸ ht) (hmultiple.symm ▸ hu), hproduct, hmultiple]

theorem montyMul_half_lane {p mu : ℕ} (h : Monty.Params p mu) (a b : Lanes32)
    (upper : Bool) (i : Fin 8) (ha : (a (join32 upper i)).toNat < p)
    (hb : (b (join32 upper i)).toNat < p) :
    (montyMul p mu a b (join32 upper i)).toNat =
      (Monty.AVX2.mul p mu (half32 upper a) (half32 upper b) i).toNat := by
  rw [montyMul_lane h.lt h.mu_lt a b (join32 upper i) ha hb,
    Monty.AVX2.mul_lane i h.lt h.mu_lt ha hb]
  rfl

private theorem mersenneDoubleEven (a b : Lanes32) (ha : ∀ i, (a i).toNat ∈ Mersenne31.V) :
    mulEpu32 (addEpi32 a a) b = slliEpi64 1 (mulEpu32 a b) := by
  funext i
  let x := a (even i)
  let y := (b (even i)).zeroExtend 64
  have hx := Mersenne31.le_modulus (ha (even i))
  have doubled : (x + x).zeroExtend 64 = x.zeroExtend 64 + x.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),
      BitVec.toNat_add]
    have h32 : x.toNat + x.toNat < 2 ^ 32 := by
      change x.toNat ≤ Mersenne31.p at hx
      unfold Mersenne31.p at hx
      omega
    rw [Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (show x.toNat + x.toNat < 2 ^ 64 by omega)]
  change (x + x).zeroExtend 64 * y = (x.zeroExtend 64 * y) <<< (1 : Nat)
  rw [doubled, BitVec.add_mul, BitVec.shiftLeft_eq_mul_twoPow]
  let product := x.zeroExtend 64 * y
  change product + product = product * (2 : BitVec 64)
  rw [show (2 : BitVec 64) = 1 + 1 by decide, BitVec.mul_add]
  change product + product = product * (1#64) + product * (1#64)
  rw [BitVec.mul_one]

private theorem mersenneLowMask (i : ℕ) (hi : i < 32) :
    (0x7fffffff : BitVec 32).getLsbD i = decide (i < 31) := by
  change (BitVec.ofNat 32 (2 ^ 31 - 1)).getLsbD i = _
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]

private theorem mersenneLowEven (word : BitVec 64) :
    ((word <<< (1 : Nat)).extractLsb' 0 32) >>> (1 : Nat) =
      word.extractLsb' 0 32 &&& (0x7fffffff : BitVec 32) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_and, Nat.zero_add, mersenneLowMask i hi]
  have range : decide (1 + i < 32) = decide (i < 31) := by
    simp only [decide_eq_decide]
    omega
  simp only [range, hi, show 1 + i < 64 by omega, show ¬1 + i < 1 by omega,
    show 1 + i - 1 = i by omega, decide_true, decide_false, Bool.not_false, Bool.true_and,
    Bool.and_comm]

private theorem mersenneLowOdd (word : BitVec 64) :
    (word.extractLsb' 0 32) >>> (1 : Nat) =
      (word <<< (31 : Nat)).extractLsb' 32 32 &&& (0x7fffffff : BitVec 32) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_and, Nat.zero_add, mersenneLowMask i hi]
  have range : decide (1 + i < 32) = decide (i < 31) := by
    simp only [decide_eq_decide]
    omega
  simp only [range, hi, show 32 + i < 64 by omega, show ¬32 + i < 31 by omega,
    show 32 + i - 31 = 1 + i by omega, decide_true, decide_false, Bool.not_false, Bool.true_and,
    Bool.and_comm]

private theorem mersenneHighEven (word : BitVec 64) :
    (word <<< (1 : Nat)).extractLsb' 32 32 =
      (word >>> (31 : Nat)).extractLsb' 0 32 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    Nat.zero_add, hi, show 32 + i < 64 by omega, show ¬32 + i < 1 by omega,
    show 32 + i - 1 = 31 + i by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]

private theorem everyPair (i : Fin 16) : ∃ j : Fin 8, i = even j ∨ i = odd j := by
  let j : Fin 8 := ⟨i.val / 2, by omega⟩
  exact ⟨j, by
    by_cases he : i.val % 2 = 0
    · exact Or.inl (Fin.ext (by simp only [even, j]; omega))
    · exact Or.inr (Fin.ext (by simp only [odd, j]; omega))⟩

private theorem evenPair (i : Fin 8) :
    (⟨(even i).val / 2, by omega⟩ : Fin 8) = i := by
  apply Fin.ext
  simp [even]

private theorem oddPair (i : Fin 8) :
    (⟨(odd i).val / 2, by omega⟩ : Fin 8) = i := by
  apply Fin.ext
  change (2 * i.val + 1) / 2 = i.val
  omega

private theorem extractEven (a : Lanes64) (i : Fin 8) :
    toLanes32 a (even i) = (a i).extractLsb' 0 32 := by
  simp only [toLanes32, evenPair, show (even i).val % 2 = 0 by simp [even], Nat.mul_zero]

private theorem extractOdd (a : Lanes64) (i : Fin 8) :
    toLanes32 a (odd i) = (a i).extractLsb' 32 32 := by
  simp only [toLanes32, oddPair, show (odd i).val % 2 = 1 by simp [odd], Nat.mul_one]

private theorem mergeMasks (i : Fin 8) :
    (0xaaaa : Mask32).getLsbD (even i).val = false ∧
    (0xaaaa : Mask32).getLsbD (odd i).val = true ∧
    (0x5555 : Mask32).getLsbD (even i).val = true ∧
    (0x5555 : Mask32).getLsbD (odd i).val = false := by fin_cases i <;> decide

private theorem mersenneLowMerge (a b : Lanes64) :
    srliEpi32 1 (maskMoveLowDupPs (toLanes32 (slliEpi64 1 a)) 0xaaaa (toLanes32 b)) =
      andEpi32 (maskBlendEpi32 0xaaaa (toLanes32 a) (toLanes32 (slliEpi64 31 b)))
        (splat Mersenne31.p) := by
  funext lane
  obtain ⟨i, rfl | rfl⟩ := everyPair lane
  · simp only [srliEpi32, andEpi32, maskMoveLowDupPs, maskBlendEpi32, (mergeMasks i).1,
      Bool.false_eq_true, ite_false, extractEven]
    exact mersenneLowEven (a i)
  · simp only [srliEpi32, andEpi32, maskMoveLowDupPs, maskBlendEpi32, (mergeMasks i).2.1,
      ite_true, oddPair, extractEven, extractOdd]
    exact mersenneLowOdd (b i)

private theorem mersenneHighMerge (a b : Lanes64) :
    maskMoveHighDupPs (toLanes32 b) 0x5555 (toLanes32 (slliEpi64 1 a)) =
      maskBlendEpi32 0xaaaa (toLanes32 (srliEpi64 31 a)) (toLanes32 b) := by
  funext lane
  obtain ⟨i, rfl | rfl⟩ := everyPair lane
  · simp only [maskMoveHighDupPs, maskBlendEpi32, (mergeMasks i).1, (mergeMasks i).2.2.1,
      Bool.false_eq_true, ite_false, ite_true, movehdupPs, evenPair, extractEven, extractOdd]
    exact mersenneHighEven (a i)
  · simp only [maskMoveHighDupPs, maskBlendEpi32, (mergeMasks i).2.1, (mergeMasks i).2.2.2,
      Bool.false_eq_true, ite_false, ite_true]

theorem mersenneMul_half (a b : Lanes32) (upper : Bool) (ha : ∀ i, (a i).toNat ∈ Mersenne31.V) :
    half32 upper (mersenneMul a b) = Mersenne31.AVX2.mul (half32 upper a) (half32 upper b) := by
  have reference : mersenneMul a b = mersenneMulReference a b := by
    simp only [mersenneMul, mersenneMulReference, mersenneDoubleEven a b ha, mersenneLowMerge,
      mersenneHighMerge]
  rw [reference]
  simp only [mersenneMulReference, reduce, half_wordMin, half_wordAdd, half_wordSub, half_wordAnd,
    half_blend, half_extract, half_product, half_shiftRight, half_shiftLeft, half_pack, half_dup]
  rfl

theorem interleave_correct (a b : Lanes32) (k : ℕ) :
    (Interleave.validBlock 16 k →
      interleave a b k = some (Interleave.reference k a b false, Interleave.reference k a b true)) ∧
    (¬Interleave.validBlock 16 k → interleave a b k = none) := by
  refine ⟨?_, ?_⟩
  · intro hk
    have hbound := Nat.le_of_dvd (by decide : 0 < 16) hk.2
    have cases : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16 :=
      (by decide : ∀ i : Fin 17, 0 < i.val ∧ i.val ∣ 16 →
        i.val = 1 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 8 ∨ i.val = 16) ⟨k, by omega⟩ hk
    rcases cases with rfl | rfl | rfl | rfl | rfl <;>
      apply congrArg some <;> apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  · intro invalid
    unfold interleave
    split <;> first | rfl | exact (invalid (by unfold Interleave.validBlock; decide)).elim

end StarkFieldGen.AVX512Field31
