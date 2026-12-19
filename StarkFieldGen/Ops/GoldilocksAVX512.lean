import StarkFieldGen.IR.AVX512
import StarkFieldGen.Ops.GoldilocksAVX2

namespace StarkFieldGen.Goldilocks.AVX512

open IR.AVX512

private def splat (n : ℕ) : Lanes64 := fun _ => BitVec.ofNat 64 n

private def maskedConstant (mask : Mask64) (value : ℕ) : Lanes64 :=
  maskAddEpi64 (splat 0) mask (splat 0) (splat value)

def add (a b : Lanes64) : Lanes64 :=
  let sum := addEpi64 a b
  let fix := maskedConstant (cmpltEpu64Mask sum a) epsilon
  let t := addEpi64 sum fix
  maskAddEpi64 t (cmpltEpu64Mask t sum) t (splat epsilon)

def sub (a b : Lanes64) : Lanes64 :=
  let diff := subEpi64 a b
  let fix := maskedConstant (cmpltEpu64Mask a b) epsilon
  let t := subEpi64 diff fix
  maskSubEpi64 t (cmpltEpu64Mask diff fix) t (splat epsilon)

def neg (a : Lanes64) : Lanes64 := sub (splat 0) a

private def mul32 (a b : Lanes64) : Lanes64 := mulEpu32 (toLanes32 a) (toLanes32 b)
private def andLow (a : Lanes64) : Lanes64 := andEpi64 a (splat epsilon)

private def wideProduct (a b : Lanes64) : Lanes64 × Lanes64 :=
  let upperA := srliEpi64 32 a
  let upperB := srliEpi64 32 b
  let ll := mul32 a b
  let lh := mul32 a upperB
  let hl := mul32 upperA b
  let hh := mul32 upperA upperB
  let middle := addEpi64 (srliEpi64 32 ll) (addEpi64 (andLow lh) (andLow hl))
  (addEpi64 (andLow ll) (slliEpi64 32 middle),
    addEpi64 hh (addEpi64 (srliEpi64 32 lh)
      (addEpi64 (srliEpi64 32 hl) (srliEpi64 32 middle))))

def mul (a b : Lanes64) : Lanes64 :=
  let (lo, hi) := wideProduct a b
  let lowLimb := andLow hi
  add (sub lo (srliEpi64 32 hi)) (subEpi64 (slliEpi64 32 lowLimb) lowLimb)

def square (a : Lanes64) : Lanes64 := mul a a

def addOnce (a b : Lanes64) : Lanes64 :=
  let sum := addEpi64 a b
  maskAddEpi64 sum (cmpltEpu64Mask sum a) sum (splat epsilon)

def subOnce (a b : Lanes64) : Lanes64 :=
  let diff := subEpi64 a b
  maskSubEpi64 diff (cmpltEpu64Mask a b) diff (splat epsilon)

private def canonicalize (a : Lanes64) : Lanes64 :=
  maskSubEpi64 a (cmpgeEpu64Mask a (splat p)) a (splat p)

def addCanonical (a b : Lanes64) : Lanes64 :=
  let sum := addEpi64 a (canonicalize b)
  maskSubEpi64 sum (cmpltEpu64Mask sum a) sum (splat p)

def subCanonical (a b : Lanes64) : Lanes64 := subOnce a (canonicalize b)

def negCanonical (a : Lanes64) : Lanes64 := subCanonical (splat 0) a

def reduceOnce (lo hi : Lanes64) : Lanes64 :=
  addOnce (subOnce lo (srliEpi64 32 hi)) (mul32 hi (splat epsilon))

private def wideProductWords (a b upperA upperB : Lanes32) : Lanes64 × Lanes64 :=
  let ll := mulEpu32 a b
  let lh := mulEpu32 a upperB
  let hl := mulEpu32 upperA b
  let hh := mulEpu32 upperA upperB
  let t₀ := addEpi64 hl (srliEpi64 32 ll)
  let t₁ := addEpi64 lh (andLow t₀)
  (addEpi64 (andLow ll) (slliEpi64 32 t₁),
    addEpi64 (addEpi64 hh (srliEpi64 32 t₀)) (srliEpi64 32 t₁))

private def wideProductFast (a b : Lanes64) : Lanes64 × Lanes64 :=
  let wordsA := toLanes32 a
  let wordsB := toLanes32 b
  wideProductWords wordsA wordsB (movehdupPs wordsA) (movehdupPs wordsB)

def mulOnce (a b : Lanes64) : Lanes64 :=
  let (lo, hi) := wideProductFast a b
  reduceOnce lo hi

private def squareWords (a upper : Lanes32) : Lanes64 × Lanes64 :=
  let ll := mulEpu32 a a
  let cross := mulEpu32 a upper
  let hh := mulEpu32 upper upper
  let middle := addEpi64 cross (srliEpi64 33 ll)
  (addEpi64 ll (slliEpi64 33 cross), addEpi64 hh (srliEpi64 31 middle))

private def squareWide (a : Lanes64) : Lanes64 × Lanes64 :=
  let words := toLanes32 a
  squareWords words (movehdupPs words)

def squareOnce (a : Lanes64) : Lanes64 :=
  let (lo, hi) := squareWide a
  reduceOnce lo hi

def halve (a : Lanes64) : Lanes64 :=
  let half := srliEpi64 1 a
  maskAddEpi64 half (testEpi64Mask a (splat 1)) half (splat ((p + 1) / 2))

private def interleaveIndex (block : ℕ) (second : Bool) : Lanes64 := fun i =>
  let source := Interleave.source 8 block second i.val
  BitVec.ofNat 64 ((if source.1 then 8 else 0) + source.2)

def interleave (a b : Lanes64) : ℕ → Option (Lanes64 × Lanes64)
  | 1 => some (permutex2varEpi64 a (interleaveIndex 1 false) b,
      permutex2varEpi64 a (interleaveIndex 1 true) b)
  | 2 => some (permutex2varEpi64 a (interleaveIndex 2 false) b,
      permutex2varEpi64 a (interleaveIndex 2 true) b)
  | 4 => some (permutex2varEpi64 a (interleaveIndex 4 false) b,
      permutex2varEpi64 a (interleaveIndex 4 true) b)
  | 8 => some (a, b)
  | _ => none

private def join (upper : Bool) (i : Fin 4) : Fin 8 :=
  ⟨(if upper then 4 else 0) + i.val, by cases upper <;> simp <;> omega⟩

private def half (upper : Bool) (a : Lanes64) : IR.AVX2.Lanes64 :=
  fun i => a (join upper i)

private theorem everyLane (i : Fin 8) : ∃ upper j, join upper j = i := by
  let j : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  refine ⟨decide (4 ≤ i.val), j, Fin.ext ?_⟩
  have hi := i.isLt
  simp only [join, j, decide_eq_true_eq]
  split <;> omega

private theorem mask_lane {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (maskOfFn f).getLsbD i.val = f i := by
  simp only [maskOfFn, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

private theorem half_addWord (k : Bool) (a b : Lanes64) :
    half k (addEpi64 a b) = IR.AVX2.addEpi64 (half k a) (half k b) := rfl

private theorem half_subWord (k : Bool) (a b : Lanes64) :
    half k (subEpi64 a b) = IR.AVX2.subEpi64 (half k a) (half k b) := rfl

private theorem half_left (k : Bool) (n : ℕ) (a : Lanes64) :
    half k (slliEpi64 n a) = IR.AVX2.slliEpi64 n (half k a) := rfl

private theorem half_right (k : Bool) (n : ℕ) (a : Lanes64) :
    half k (srliEpi64 n a) = IR.AVX2.srliEpi64 n (half k a) := rfl

private theorem half_andLow (k : Bool) (a : Lanes64) :
    half k (andLow a) = IR.AVX2.andMask32 (half k a) := rfl

private theorem half_mul32 (k : Bool) (a b : Lanes64) :
    half k (mul32 a b) = IR.AVX2.mulEpu32
      (IR.AVX2.toLanes32 (half k a)) (IR.AVX2.toLanes32 (half k b)) := by
  funext i
  cases k <;> fin_cases i <;> rfl

private theorem half_wide (k : Bool) (a b : Lanes64) :
    (half k (wideProduct a b).1, half k (wideProduct a b).2) =
      IR.AVX2.mulWideEpu64 (half k a) (half k b) := by
  simp only [wideProduct, IR.AVX2.mulWideEpu64, half_addWord, half_left, half_right,
    half_andLow, half_mul32]

private theorem half_masked (k : Bool) (a b : Lanes64) (e : ℕ) :
    half k (maskedConstant (cmpltEpu64Mask a b) e) =
      IR.AVX2.andEpi64 (IR.AVX2.cmpltEpu64 (half k a) (half k b)) (fun _ => BitVec.ofNat 64 e) := by
  funext i
  simp only [maskedConstant, half, maskAddEpi64, cmpltEpu64Mask, mask_lane, splat, BitVec.zero_add,
    IR.AVX2.andEpi64, AVX2.compareMask, BitVec.ult_eq_decide, decide_eq_true_eq]
  by_cases h : (a (join k i)).toNat < (b (join k i)).toNat
  · simp only [h, ite_true]
    change BitVec.ofNat 64 e = BitVec.allOnes 64 &&& BitVec.ofNat 64 e
    exact BitVec.allOnes_and.symm
  · simp only [h, ite_false]
    change 0#64 = 0#64 &&& BitVec.ofNat 64 e
    exact BitVec.zero_and.symm

private theorem masked_add (a c d : Lanes64) (v : ℕ) :
    maskAddEpi64 a (cmpltEpu64Mask c d) a (splat v) =
      addEpi64 a (maskedConstant (cmpltEpu64Mask c d) v) := by
  funext i
  simp only [maskAddEpi64, maskedConstant, splat, BitVec.zero_add, addEpi64]
  split <;> simp

private theorem masked_sub (a c d : Lanes64) (v : ℕ) :
    maskSubEpi64 a (cmpltEpu64Mask c d) a (splat v) =
      subEpi64 a (maskedConstant (cmpltEpu64Mask c d) v) := by
  funext i
  simp only [maskSubEpi64, maskAddEpi64, maskedConstant, splat, BitVec.zero_add, subEpi64]
  split <;> simp

private theorem half_add (k : Bool) (a b : Lanes64) :
    half k (add a b) = AVX2.add (half k a) (half k b) := by
  simp only [add, masked_add, half_addWord, half_masked]
  rfl

private theorem half_sub (k : Bool) (a b : Lanes64) :
    half k (sub a b) = AVX2.sub (half k a) (half k b) := by
  simp only [sub, masked_sub, half_subWord, half_masked]
  rfl

private theorem half_mul (k : Bool) (a b : Lanes64) :
    half k (mul a b) = AVX2.mul (half k a) (half k b) := by
  have lo := congrArg Prod.fst (half_wide k a b)
  have hi := congrArg Prod.snd (half_wide k a b)
  simp only [mul, half_add, half_sub, half_right, half_left, half_andLow, half_subWord] at *
  rw [lo, hi]
  rfl

private theorem half_addOnce (k : Bool) (a b : Lanes64) :
    half k (addOnce a b) = AVX2.addOnce (half k a) (half k b) := by
  simp only [addOnce, masked_add, half_addWord, half_masked]
  rfl

private theorem half_subOnce (k : Bool) (a b : Lanes64) :
    half k (subOnce a b) = AVX2.subOnce (half k a) (half k b) := by
  simp only [subOnce, masked_sub, half_subWord, half_masked]
  rfl

private theorem subtract_modulus_eq_add_epsilon (a : Lanes64) (mask : Mask64) :
    maskSubEpi64 a mask a (splat p) = maskAddEpi64 a mask a (splat epsilon) := by
  funext i
  simp only [maskSubEpi64, maskAddEpi64, splat, BitVec.sub_eq_add_neg]
  rfl

private theorem canonical_mask (a : Lanes64) :
    cmpgeEpu64Mask a (splat p) = cmpltEpu64Mask (splat (p - 1)) a := by
  unfold cmpgeEpu64Mask cmpltEpu64Mask
  congr 1
  funext i
  simp only [splat, BitVec.ult_eq_decide, ← decide_not]
  have hp : (BitVec.ofNat 64 p).toNat = p := by decide
  have hprev : (BitVec.ofNat 64 (p - 1)).toNat = p - 1 := by decide
  have h : (¬ (a i).toNat < p) ↔ p - 1 < (a i).toNat := by
    rw [Nat.not_lt, Nat.lt_iff_add_one_le, Nat.sub_add_cancel (by decide : 1 ≤ p)]
  simp only [hp, hprev, h]

private theorem half_canonicalize (k : Bool) (a : Lanes64) :
    half k (canonicalize a) = AVX2.canonicalize (half k a) := by
  simp only [canonicalize, canonical_mask, subtract_modulus_eq_add_epsilon, masked_add,
    half_addWord, half_masked]
  rfl

theorem addCanonical_equivalent (a b : Lanes64) (i : Fin 8) :
    AVX2.Equivalent (addCanonical a b i).toNat (Goldilocks.add (a i).toNat (b i).toNat) := by
  obtain ⟨k, j, rfl⟩ := everyLane i
  change AVX2.Equivalent (half k (addCanonical a b) j).toNat _
  rw [show addCanonical a b = addOnce a (canonicalize b) by
    simp only [addCanonical, subtract_modulus_eq_add_epsilon, addOnce]]
  simp only [half_addOnce, half_canonicalize]
  exact AVX2.addCanonical_equivalent (half k a) (half k b) j

theorem subCanonical_equivalent (a b : Lanes64) (i : Fin 8) :
    AVX2.Equivalent (subCanonical a b i).toNat (Goldilocks.sub (a i).toNat (b i).toNat) := by
  obtain ⟨k, j, rfl⟩ := everyLane i
  change AVX2.Equivalent (half k (subCanonical a b) j).toNat _
  simp only [subCanonical, half_subOnce, half_canonicalize]
  exact AVX2.subCanonical_equivalent (half k a) (half k b) j

theorem negCanonical_equivalent (a : Lanes64) (i : Fin 8) :
    AVX2.Equivalent (negCanonical a i).toNat (Goldilocks.neg (a i).toNat) :=
  subCanonical_equivalent (splat 0) a i

private theorem half_reduceOnce (k : Bool) (lo hi : Lanes64) :
    half k (reduceOnce lo hi) = AVX2.reduceOnce (half k lo) (half k hi) := by
  simp only [reduceOnce, half_addOnce, half_subOnce, half_right, half_mul32]
  rfl

private theorem upperWord (a : Lanes64) (i : Fin 8) :
    movehdupPs (toLanes32 a) (even i) = toLanes32 (srliEpi64 32 a) (even i) := by
  have heven : (⟨(even i).val / 2, by omega⟩ : Fin 8) = i :=
    Fin.ext (by simp [even])
  have hodd : (⟨(odd i).val / 2, by omega⟩ : Fin 8) = i :=
    Fin.ext (by simp only [odd]; omega)
  have hoddBit : (odd i).val % 2 = 1 := by simp only [odd]; omega
  have hevenBit : (even i).val % 2 = 0 := by simp [even]
  apply BitVec.eq_of_toNat_eq
  simp only [movehdupPs, heven, toLanes32, hodd, hoddBit, hevenBit, Nat.mul_one, Nat.mul_zero,
    srliEpi64, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

private theorem mulWords_congr {a b a' b' : Lanes32}
    (ha : ∀ i, a (even i) = a' (even i)) (hb : ∀ i, b (even i) = b' (even i)) :
    mulEpu32 a b = mulEpu32 a' b' := by
  funext i
  simp only [mulEpu32, ha i, hb i]

private theorem mul32_words (a b : Lanes64) :
    mulEpu32 (toLanes32 a) (toLanes32 b) = mul32 a b := rfl

private theorem half_wideFast (k : Bool) (a b : Lanes64) :
    (half k (wideProductFast a b).1, half k (wideProductFast a b).2) =
      AVX2.wideProductFast (half k a) (half k b) := by
  simp only [wideProductFast, wideProductWords]
  rw [mulWords_congr (fun _ => rfl) (upperWord b),
    mulWords_congr (upperWord a) (fun _ => rfl), mulWords_congr (upperWord a) (upperWord b)]
  change (half k (wideProductWords (toLanes32 a) (toLanes32 b)
      (toLanes32 (srliEpi64 32 a)) (toLanes32 (srliEpi64 32 b))).1,
    half k (wideProductWords (toLanes32 a) (toLanes32 b)
      (toLanes32 (srliEpi64 32 a)) (toLanes32 (srliEpi64 32 b))).2) = _
  simp only [wideProductWords, mul32_words, half_addWord, half_left, half_right, half_andLow, half_mul32]
  rfl

theorem mulOnce_equivalent (a b : Lanes64) (i : Fin 8) :
    AVX2.Equivalent (mulOnce a b i).toNat (Goldilocks.mul (a i).toNat (b i).toNat) := by
  obtain ⟨k, j, rfl⟩ := everyLane i
  change AVX2.Equivalent (half k (mulOnce a b) j).toNat _
  have lo := congrArg Prod.fst (half_wideFast k a b)
  have hi := congrArg Prod.snd (half_wideFast k a b)
  simp only [mulOnce, half_reduceOnce] at *
  rw [lo, hi]
  exact AVX2.mulOnce_equivalent (half k a) (half k b) j

private theorem half_squareWide (k : Bool) (a : Lanes64) :
    (half k (squareWide a).1, half k (squareWide a).2) = AVX2.squareWide (half k a) := by
  simp only [squareWide, squareWords]
  rw [mulWords_congr (fun _ => rfl) (upperWord a), mulWords_congr (upperWord a) (upperWord a)]
  change (half k (squareWords (toLanes32 a) (toLanes32 (srliEpi64 32 a))).1,
    half k (squareWords (toLanes32 a) (toLanes32 (srliEpi64 32 a))).2) = _
  simp only [squareWords, mul32_words, half_addWord, half_left, half_right, half_mul32]
  rfl

theorem squareOnce_equivalent (a : Lanes64) (i : Fin 8) :
    AVX2.Equivalent (squareOnce a i).toNat (Goldilocks.square (a i).toNat) := by
  obtain ⟨k, j, rfl⟩ := everyLane i
  change AVX2.Equivalent (half k (squareOnce a) j).toNat _
  have lo := congrArg Prod.fst (half_squareWide k a)
  have hi := congrArg Prod.snd (half_squareWide k a)
  simp only [squareOnce, half_reduceOnce] at *
  rw [lo, hi]
  exact AVX2.squareOnce_equivalent (half k a) j

theorem add_equivalent (a b : Lanes64) (i : Fin 8) :
    AVX2.Equivalent (add a b i).toNat (Goldilocks.add (a i).toNat (b i).toNat) := by
  obtain ⟨k, j, rfl⟩ := everyLane i
  change AVX2.Equivalent (half k (add a b) j).toNat _
  rw [half_add]
  exact AVX2.add_equivalent (half k a) (half k b) j

theorem sub_equivalent (a b : Lanes64) (i : Fin 8) :
    AVX2.Equivalent (sub a b i).toNat (Goldilocks.sub (a i).toNat (b i).toNat) := by
  obtain ⟨k, j, rfl⟩ := everyLane i
  change AVX2.Equivalent (half k (sub a b) j).toNat _
  rw [half_sub]
  exact AVX2.sub_equivalent (half k a) (half k b) j

theorem neg_equivalent (a : Lanes64) (i : Fin 8) :
    AVX2.Equivalent (neg a i).toNat (Goldilocks.neg (a i).toNat) :=
  sub_equivalent (splat 0) a i

theorem mul_equivalent (a b : Lanes64) (i : Fin 8) :
    AVX2.Equivalent (mul a b i).toNat (Goldilocks.mul (a i).toNat (b i).toNat) := by
  obtain ⟨k, j, rfl⟩ := everyLane i
  change AVX2.Equivalent (half k (mul a b) j).toNat _
  rw [half_mul]
  exact AVX2.mul_equivalent (half k a) (half k b) j

theorem square_equivalent (a : Lanes64) (i : Fin 8) :
    AVX2.Equivalent (square a i).toNat (Goldilocks.square (a i).toNat) :=
  mul_equivalent a a i

theorem halve_equivalent (a : Lanes64) (i : Fin 8) :
    AVX2.Equivalent (halve a i).toNat (Goldilocks.halve (a i).toNat) := by
  have ha := (a i).isLt
  have hlimit : ((p + 1) / 2) < 2 ^ 64 := by decide
  have hparity : ((a i) &&& BitVec.ofNat 64 1).toNat = (a i).toNat % 2 := by simp
  have htest : ((a i) &&& BitVec.ofNat 64 1) ≠ 0 ↔ (a i).toNat % 2 ≠ 0 := by
    apply not_congr
    rw [← hparity]
    exact ⟨fun h => by simp [h], fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩
  have hhalf : (a i >>> (1 : ℕ)).toNat = (a i).toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hword : (halve a i).toNat = Goldilocks.halve (a i).toNat := by
    simp only [halve, maskAddEpi64, testEpi64Mask, mask_lane, splat, bne_iff_ne, htest,
      srliEpi64, Goldilocks.halve]
    by_cases even : (a i).toNat % 2 = 0
    · rw [ite_eq_right (not_not_intro even), hhalf, even, Nat.zero_mul, Nat.add_zero]
    · have bound := Nat.mod_lt (a i).toNat (by decide : 0 < 2)
      have odd : (a i).toNat % 2 = 1 := by omega
      rw [ite_eq_left even, BitVec.toNat_add, hhalf, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlimit, odd, Nat.one_mul]
      have valid := (halve_correct ha).1
      change Goldilocks.halve (a i).toNat < 2 ^ 64 at valid
      exact Nat.mod_eq_of_lt (by simpa only [Goldilocks.halve, odd, Nat.one_mul] using valid)
  rw [hword]
  have hv := (halve_correct (a i).isLt).1
  exact ⟨hv, hv, rfl⟩

theorem interleave_correct (a b : Lanes64) (k : ℕ) :
    (Interleave.validBlock 8 k →
      interleave a b k = some (Interleave.reference k a b false, Interleave.reference k a b true)) ∧
    (¬Interleave.validBlock 8 k → interleave a b k = none) := by
  refine ⟨?_, ?_⟩
  · intro hk
    have hbound := Nat.le_of_dvd (by decide : 0 < 8) hk.2
    have blocks : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 :=
      (by decide : ∀ i : Fin 9, 0 < i.val ∧ i.val ∣ 8 →
        i.val = 1 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 8) ⟨k, by omega⟩ hk
    rcases blocks with rfl | rfl | rfl | rfl <;>
      apply congrArg some <;> apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  · intro invalid
    unfold interleave
    split <;> first | rfl | exact (invalid (by unfold Interleave.validBlock; decide)).elim

end StarkFieldGen.Goldilocks.AVX512
