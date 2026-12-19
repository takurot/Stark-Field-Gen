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

private def montyEven (p mu : ℕ) (a b : Lanes32) : Lanes32 :=
  let product := toLanes32 (mulEpu32 a b)
  let q := toLanes32 (mulEpu32 product (splat mu))
  let qp := toLanes32 (mulEpu32 q (splat p))
  subEpi32 product qp

def montyMul (p mu : ℕ) (a b : Lanes32) : Lanes32 :=
  let even := movehdupPs (montyEven p mu a b)
  let odd := montyEven p mu (movehdupPs a) (movehdupPs b)
  canonicalize p (maskBlendEpi32 0xaaaa even odd)

def montySquare (p mu : ℕ) (a : Lanes32) : Lanes32 := montyMul p mu a a

def mersenneMul (a b : Lanes32) : Lanes32 :=
  let even := mulEpu32 a b
  let odd := mulEpu32 (toLanes32 (srliEpi64 31 (toLanes64 a))) (movehdupPs b)
  let lo := maskBlendEpi32 0xaaaa (toLanes32 even) (toLanes32 (slliEpi64 31 odd))
  let hi := maskBlendEpi32 0xaaaa (toLanes32 (srliEpi64 31 even)) (toLanes32 odd)
  reduce Mersenne31.p (addEpi32 (andEpi32 lo (splat Mersenne31.p)) hi)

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

theorem montyMul_half (p mu : ℕ) (a b : Lanes32) (upper : Bool) :
    half32 upper (montyMul p mu a b) = Monty.AVX2.mul p mu (half32 upper a) (half32 upper b) := by
  simp only [montyMul, canonicalize, half_wordMin, half_wordAdd, half_blend, half_dup, montyEven,
    half_wordSub, half_extract, half_product]
  rfl

theorem mersenneMul_half (a b : Lanes32) (upper : Bool) :
    half32 upper (mersenneMul a b) = Mersenne31.AVX2.mul (half32 upper a) (half32 upper b) := by
  simp only [mersenneMul, reduce, half_wordMin, half_wordAdd, half_wordSub, half_wordAnd, half_blend,
    half_extract, half_product, half_shiftRight, half_shiftLeft, half_pack, half_dup]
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
