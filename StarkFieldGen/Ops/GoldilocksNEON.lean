import StarkFieldGen.IR.NEON
import StarkFieldGen.Ops.GoldilocksAVX2

namespace StarkFieldGen.Goldilocks.NEON

open IR.NEON

private def splat (n : ℕ) : Lanes64 := vdupq_n_u64 (BitVec.ofNat 64 n)

def add (a b : Lanes64) : Lanes64 :=
  let sum := vaddq_u64 a b
  let fix := vandq_u64 (vcltq_u64 sum a) (splat epsilon)
  let t := vaddq_u64 sum fix
  vaddq_u64 t (vandq_u64 (vcltq_u64 t sum) (splat epsilon))

def sub (a b : Lanes64) : Lanes64 :=
  let diff := vsubq_u64 a b
  let fix := vandq_u64 (vcltq_u64 a b) (splat epsilon)
  let t := vsubq_u64 diff fix
  vsubq_u64 t (vandq_u64 (vcltq_u64 diff fix) (splat epsilon))

def neg (a : Lanes64) : Lanes64 := sub (splat 0) a

private def mul32 (a b : Lanes64) : Lanes64 := vmull_u32 (vmovn_u64 a) (vmovn_u64 b)
private def andLow (a : Lanes64) : Lanes64 := vandq_u64 a (splat epsilon)

private def wideProduct (a b : Lanes64) : Lanes64 × Lanes64 :=
  let ah := vshrq_n_u64 32 a
  let bh := vshrq_n_u64 32 b
  let ll := mul32 a b
  let lh := mul32 a bh
  let hl := mul32 ah b
  let hh := mul32 ah bh
  let middle := vaddq_u64 (vshrq_n_u64 32 ll) (vaddq_u64 (andLow lh) (andLow hl))
  (vaddq_u64 (andLow ll) (vshlq_n_u64 32 middle),
    vaddq_u64 hh (vaddq_u64 (vshrq_n_u64 32 lh)
      (vaddq_u64 (vshrq_n_u64 32 hl) (vshrq_n_u64 32 middle))))

def mul (a b : Lanes64) : Lanes64 :=
  let (lo, hi) := wideProduct a b
  let lowLimb := andLow hi
  add (sub lo (vshrq_n_u64 32 hi)) (vsubq_u64 (vshlq_n_u64 32 lowLimb) lowLimb)

def square (a : Lanes64) : Lanes64 := mul a a

def halve (a : Lanes64) : Lanes64 :=
  vaddq_u64 (vshrq_n_u64 1 a) (vandq_u64 (vtstq_u64 a (splat 1)) (splat ((p + 1) / 2)))

def interleave (a b : Lanes64) : ℕ → Option (Lanes64 × Lanes64)
  | 1 => some (vtrn1q_words64 a b, vtrn2q_words64 a b)
  | 2 => some (a, b)
  | _ => none

/-- Project a NEON lane onto a constant AVX2 vector to reuse proofs of lane-wise operations. -/
private def lane (i : Fin 2) (a : Lanes64) : IR.AVX2.Lanes64 := fun _ => a i

private theorem lane_addWord (i : Fin 2) (a b : Lanes64) :
    lane i (vaddq_u64 a b) = IR.AVX2.addEpi64 (lane i a) (lane i b) := rfl

private theorem lane_subWord (i : Fin 2) (a b : Lanes64) :
    lane i (vsubq_u64 a b) = IR.AVX2.subEpi64 (lane i a) (lane i b) := rfl

private theorem lane_andWord (i : Fin 2) (a b : Lanes64) :
    lane i (vandq_u64 a b) = IR.AVX2.andEpi64 (lane i a) (lane i b) := rfl

private theorem lane_right (i : Fin 2) (n : ℕ) (a : Lanes64) :
    lane i (vshrq_n_u64 n a) = IR.AVX2.srliEpi64 n (lane i a) := rfl

private theorem lane_left (i : Fin 2) (n : ℕ) (a : Lanes64) :
    lane i (vshlq_n_u64 n a) = IR.AVX2.slliEpi64 n (lane i a) := rfl

private theorem lane_andLow (i : Fin 2) (a : Lanes64) :
    lane i (andLow a) = IR.AVX2.andMask32 (lane i a) := rfl

private theorem lane_compare (i : Fin 2) (a b : Lanes64) :
    lane i (vcltq_u64 a b) = IR.AVX2.cmpltEpu64 (lane i a) (lane i b) := by
  funext j
  simp only [AVX2.compareMask, lane, vcltq_u64, BitVec.ult_eq_decide, decide_eq_true_eq]
  rfl

private theorem lane_mul32 (i : Fin 2) (a b : Lanes64) :
    lane i (mul32 a b) = IR.AVX2.mulEpu32
      (IR.AVX2.toLanes32 (lane i a)) (IR.AVX2.toLanes32 (lane i b)) := by
  funext j
  fin_cases j <;> rfl

private theorem lane_wide (i : Fin 2) (a b : Lanes64) :
    (lane i (wideProduct a b).1, lane i (wideProduct a b).2) =
      IR.AVX2.mulWideEpu64 (lane i a) (lane i b) := by
  simp only [wideProduct, IR.AVX2.mulWideEpu64, lane_addWord, lane_left, lane_right,
    lane_andLow, lane_mul32]

private theorem lane_add (i : Fin 2) (a b : Lanes64) :
    lane i (add a b) = AVX2.add (lane i a) (lane i b) := by
  simp only [add, lane_andWord, lane_addWord, lane_compare]
  rfl

private theorem lane_sub (i : Fin 2) (a b : Lanes64) :
    lane i (sub a b) = AVX2.sub (lane i a) (lane i b) := by
  simp only [sub, lane_andWord, lane_subWord, lane_compare]
  rfl

private theorem lane_mul (i : Fin 2) (a b : Lanes64) :
    lane i (mul a b) = AVX2.mul (lane i a) (lane i b) := by
  have lo := congrArg Prod.fst (lane_wide i a b)
  have hi := congrArg Prod.snd (lane_wide i a b)
  simp only [mul, lane_add, lane_sub, lane_right, lane_left, lane_andLow, lane_subWord] at *
  rw [lo, hi]
  rfl

theorem add_equivalent (a b : Lanes64) (i : Fin 2) :
    AVX2.Equivalent (add a b i).toNat (Goldilocks.add (a i).toNat (b i).toNat) := by
  change AVX2.Equivalent (lane i (add a b) 0).toNat _
  rw [lane_add]
  exact AVX2.add_equivalent (lane i a) (lane i b) 0

theorem sub_equivalent (a b : Lanes64) (i : Fin 2) :
    AVX2.Equivalent (sub a b i).toNat (Goldilocks.sub (a i).toNat (b i).toNat) := by
  change AVX2.Equivalent (lane i (sub a b) 0).toNat _
  rw [lane_sub]
  exact AVX2.sub_equivalent (lane i a) (lane i b) 0

theorem neg_equivalent (a : Lanes64) (i : Fin 2) :
    AVX2.Equivalent (neg a i).toNat (Goldilocks.neg (a i).toNat) :=
  sub_equivalent (splat 0) a i

theorem mul_equivalent (a b : Lanes64) (i : Fin 2) :
    AVX2.Equivalent (mul a b i).toNat (Goldilocks.mul (a i).toNat (b i).toNat) := by
  change AVX2.Equivalent (lane i (mul a b) 0).toNat _
  rw [lane_mul]
  exact AVX2.mul_equivalent (lane i a) (lane i b) 0

theorem square_equivalent (a : Lanes64) (i : Fin 2) :
    AVX2.Equivalent (square a i).toNat (Goldilocks.square (a i).toNat) :=
  mul_equivalent a a i

theorem halve_equivalent (a : Lanes64) (i : Fin 2) :
    AVX2.Equivalent (halve a i).toNat (Goldilocks.halve (a i).toNat) := by
  let x := a i
  let c := (p + 1) / 2
  have hparity : (x &&& BitVec.ofNat 64 1).toNat = x.toNat % 2 := by simp
  have htest : x &&& BitVec.ofNat 64 1 ≠ 0 ↔ x.toNat % 2 ≠ 0 := by
    apply not_congr
    rw [← hparity]
    exact ⟨fun h => by simp [h], fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩
  have correction :
      (vandq_u64 (vtstq_u64 a (splat 1)) (splat c) i).toNat = x.toNat % 2 * c := by
    change (((if x &&& BitVec.ofNat 64 1 ≠ 0 then -1 else 0) &&& BitVec.ofNat 64 c)).toNat =
      x.toNat % 2 * c
    simp only [htest]
    have mask := AVX2.mask_correction (decide (x.toNat % 2 ≠ 0)) c (show (p + 1) / 2 < radix by decide)
    simp only [decide_eq_true_eq] at mask
    rw [mask]
    have parity := Nat.mod_lt x.toNat (by decide : 0 < 2)
    by_cases even : x.toNat % 2 = 0
    · rw [ite_eq_right (not_not_intro even), even, Nat.zero_mul]
    · have odd : x.toNat % 2 = 1 := by omega
      rw [ite_eq_left even, odd, Nat.one_mul]
  have valid := (halve_correct x.isLt).1
  have hword : (halve a i).toNat = Goldilocks.halve x.toNat := by
    simp only [halve, vaddq_u64, vshrq_n_u64, BitVec.toNat_add, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    change (x.toNat / 2 + (vandq_u64 (vtstq_u64 a (splat 1)) (splat c) i).toNat) % radix = _
    rw [correction]
    exact Nat.mod_eq_of_lt valid
  rw [hword]
  exact ⟨valid, valid, rfl⟩

theorem interleave_correct (a b : Lanes64) (k : ℕ) :
    (Interleave.validBlock 2 k →
      interleave a b k = some (Interleave.reference k a b false, Interleave.reference k a b true)) ∧
    (¬Interleave.validBlock 2 k → interleave a b k = none) := by
  refine ⟨?_, ?_⟩
  · intro hk
    have hbound := Nat.le_of_dvd (by decide : 0 < 2) hk.2
    have hpos := hk.1
    have blocks : k = 1 ∨ k = 2 := by omega
    rcases blocks with rfl | rfl <;> apply congrArg some <;> apply Prod.ext <;>
      funext i <;> fin_cases i <;> rfl
  · intro invalid
    unfold interleave
    split <;> first | rfl | exact (invalid (by unfold Interleave.validBlock; decide)).elim

end StarkFieldGen.Goldilocks.NEON
