import StarkFieldGen.IR.AVX2
import StarkFieldGen.Ops.MontyMul

namespace StarkFieldGen.Monty.AVX2

open IR.AVX2

private def splat (n : Nat) : Lanes32 := fun _ => BitVec.ofNat 32 n

def reduceWord (p : Nat) (t : Lanes32) : Lanes32 :=
  minEpu32 t (subEpi32 t (splat p))

def add (p : Nat) (a b : Lanes32) : Lanes32 :=
  reduceWord p (addEpi32 a b)

private def canonicalize (p : Nat) (t : Lanes32) : Lanes32 :=
  minEpu32 t (addEpi32 t (splat p))

def sub (p : Nat) (a b : Lanes32) : Lanes32 :=
  canonicalize p (subEpi32 a b)

def neg (p : Nat) (a : Lanes32) : Lanes32 :=
  signEpi32 (subEpi32 (splat p) a) a

def halve (p : Nat) (a : Lanes32) : Lanes32 :=
  let parity := andSi256 a (splat 1)
  addEpi32 (srliEpi32 1 a) (signEpi32 (splat ((p + 1) / 2)) parity)

private def evenProduct (p mu : Nat) (a b : Lanes32) : Lanes32 :=
  let product := toLanes32 (mulEpu32 a b)
  let q := toLanes32 (mulEpu32 product (splat mu))
  let qp := toLanes32 (mulEpu32 q (splat p))
  subEpi32 product qp

private def unreduced (p mu : Nat) (a b : Lanes32) : Lanes32 :=
  let even := movehdupPs (evenProduct p mu a b)
  let odd := evenProduct p mu (movehdupPs a) (movehdupPs b)
  blendEpi32 0xaa even odd

def mul (p mu : Nat) (a b : Lanes32) : Lanes32 :=
  canonicalize p (unreduced p mu a b)

def square (p mu : Nat) (a : Lanes32) : Lanes32 := mul p mu a a

private theorem unsignedMin (x y : BitVec 32) :
    (if x.ult y then x else y).toNat = min x.toNat y.toNat := by
  simp only [BitVec.ult_iff_toNat_lt]
  split
  · rename_i h
    exact (Nat.min_eq_left (Nat.le_of_lt h)).symm
  · rename_i h
    exact (Nat.min_eq_right (Nat.le_of_not_gt h)).symm

theorem reduceWord_lane {p : Nat} (hp : p < 2 ^ 31) (t : Lanes32) (i : Fin 8) :
    (reduceWord p t i).toNat = if (t i).toNat < p then (t i).toNat else (t i).toNat - p := by
  let x := t i
  let prime := BitVec.ofNat 32 p
  have hx := x.isLt
  have hprime : prime.toNat = p := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change (if x.ult (x - prime) then x else x - prime).toNat = _
  rw [unsignedMin, BitVec.toNat_sub, hprime]
  by_cases h : x.toNat < p
  · rw [ite_eq_left h, Nat.mod_eq_of_lt (show 2 ^ 32 - p + x.toNat < 2 ^ 32 by omega)]
    exact Nat.min_eq_left (by omega)
  · rw [ite_eq_right h, show 2 ^ 32 - p + x.toNat = (x.toNat - p) + 2 ^ 32 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show x.toNat - p < 2 ^ 32 by omega)]
    exact Nat.min_eq_right (by omega)

theorem add_lane {p : Nat} {a b : Lanes32} (i : Fin 8)
    (hp : p < 2 ^ 31) (ha : (a i).toNat ≤ p) (hb : (b i).toNat ≤ p) :
    (add p a b i).toNat =
      if (a i).toNat + (b i).toNat < p then (a i).toNat + (b i).toNat
      else (a i).toNat + (b i).toNat - p := by
  rw [add, reduceWord_lane hp]
  simp only [addEpi32, BitVec.toNat_add_of_lt (show (a i).toNat + (b i).toNat < 2 ^ 32 by omega)]

theorem sub_lane {p : Nat} {a b : Lanes32} (i : Fin 8)
    (hp : p < 2 ^ 31) (ha : (a i).toNat ≤ p) (hb : (b i).toNat ≤ p) :
    (sub p a b i).toNat =
      if (a i).toNat < (b i).toNat then (a i).toNat + p - (b i).toNat
      else (a i).toNat - (b i).toNat := by
  let x := a i
  let y := b i
  let prime := BitVec.ofNat 32 p
  change x.toNat ≤ p at ha
  change y.toNat ≤ p at hb
  have hprime : prime.toNat = p := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change (if (x - y).ult (x - y + prime) then x - y else x - y + prime).toNat = _
  rw [unsignedMin, BitVec.toNat_add, hprime]
  by_cases h : x.toNat < y.toNat
  · have hdiff := BitVec.toNat_sub_of_lt (BitVec.lt_def.mpr h)
    rw [ite_eq_left h, hdiff, show 2 ^ 32 - (y.toNat - x.toNat) + p =
        (x.toNat + p - y.toNat) + 2 ^ 32 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show x.toNat + p - y.toNat < 2 ^ 32 by omega)]
    exact Nat.min_eq_right (by omega)
  · have hdiff := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_not_gt h))
    rw [ite_eq_right h, hdiff, Nat.mod_eq_of_lt (show x.toNat - y.toNat + p < 2 ^ 32 by omega)]
    exact Nat.min_eq_left (by omega)

private theorem signNonnegative (x y : BitVec 32) (hy : y.toNat < 2 ^ 31) :
    (if y.toInt < 0 then -x else if y = 0 then 0 else x).toNat =
      if y.toNat = 0 then 0 else x.toNat := by
  have hint : y.toInt = (y.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
  have hnn : ¬ y.toInt < 0 := by rw [hint]; omega
  rw [ite_eq_right hnn]
  by_cases hz : y.toNat = 0
  · have hy0 : y = 0 := BitVec.eq_of_toNat_eq (by simpa using hz)
    simp [hy0]
  · have hy0 : y ≠ 0 := by
      intro h
      apply hz
      simp [h]
    rw [ite_eq_right hy0, ite_eq_right hz]

theorem neg_lane {p : Nat} {a : Lanes32} (i : Fin 8)
    (hp : p < 2 ^ 31) (ha : (a i).toNat ≤ p) :
    (neg p a i).toNat = if (a i).toNat = 0 then 0 else p - (a i).toNat := by
  let x := a i
  let prime := BitVec.ofNat 32 p
  change x.toNat ≤ p at ha
  have hprime : prime.toNat = p := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hle : x ≤ prime := BitVec.le_def.mpr (by omega)
  change (if x.toInt < 0 then -(prime - x) else if x = 0 then 0 else prime - x).toNat = _
  rw [signNonnegative (prime - x) x (by omega), BitVec.toNat_sub_of_le hle, hprime]

theorem halve_lane {p : Nat} {a : Lanes32} (i : Fin 8)
    (hp : p < 2 ^ 31) (ha : (a i).toNat ≤ p) :
    (halve p a i).toNat =
      (a i).toNat / 2 + (if (a i).toNat % 2 = 0 then 0 else (p + 1) / 2) := by
  let x := a i
  let parity := x &&& (1 : BitVec 32)
  let half := BitVec.ofNat 32 ((p + 1) / 2)
  change x.toNat ≤ p at ha
  have hparity : parity.toNat = x.toNat % 2 := by
    change (x &&& (1 : BitVec 32)).toNat = _
    simp
  have hhalf : half.toNat = (p + 1) / 2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hshift : (x >>> 1).toNat = x.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change ((x >>> 1) +
    (if parity.toInt < 0 then -half else if parity = 0 then 0 else half)).toNat = _
  rw [BitVec.toNat_add, hshift, signNonnegative half parity (by omega), hparity, hhalf]
  exact Nat.mod_eq_of_lt (by split <;> omega)

theorem pair_even (i : Fin 4) :
    (⟨(even i).val / 2, by omega⟩ : Fin 4) = i := by
  apply Fin.ext
  simp [even]

theorem pair_odd (i : Fin 4) :
    (⟨(odd i).val / 2, by omega⟩ : Fin 4) = i := by
  apply Fin.ext
  simp only [odd]
  omega

theorem lowWord (a : Lanes64) (i : Fin 4) :
    (toLanes32 a (even i)).toNat = (a i).toNat % 2 ^ 32 := by
  unfold toLanes32
  rw [pair_even, BitVec.extractLsb'_toNat]
  have h : (even i).val % 2 = 0 := by simp [even]
  rw [h]
  rfl

private theorem highWord (a : Lanes64) (i : Fin 4) :
    (toLanes32 a (odd i)).toNat = (a i).toNat / 2 ^ 32 := by
  unfold toLanes32
  rw [pair_odd, BitVec.extractLsb'_toNat]
  have h : (odd i).val % 2 = 1 := by simp only [odd]; omega
  rw [h, Nat.shiftRight_eq_div_pow]
  have ha := (a i).isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem extendNat (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide)]

theorem wideProduct (a b : Lanes32) (i : Fin 4) :
    (mulEpu32 a b i).toNat = (a (even i)).toNat * (b (even i)).toNat := by
  unfold mulEpu32
  have ha := (a (even i)).isLt
  have hb := (b (even i)).isLt
  have h := Nat.mul_lt_mul_of_lt_of_lt ha hb
  rw [BitVec.toNat_mul_of_lt]
  · rw [extendNat, extendNat]
  · rw [extendNat, extendNat]
    exact h

private theorem evenProductHigh {p mu : Nat} (hp : p < 2 ^ 32) (hm : mu < 2 ^ 32)
    (a b : Lanes32) (i : Fin 4) :
    let t := (a (even i)).toNat * (b (even i)).toNat
    let u := ((t * mu) % 2 ^ 32) * p
    (evenProduct p mu a b (odd i)).toNat =
      (2 ^ 32 - u / 2 ^ 32 + t / 2 ^ 32) % 2 ^ 32 := by
  simp only [evenProduct, subEpi32, BitVec.toNat_sub, highWord, wideProduct, lowWord,
    splat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hm, Nat.mod_mul_mod]

theorem maskEven : ∀ i : Fin 4, (0xaa : BitVec 8).getLsbD (even i).val = false := by
  decide

theorem maskOdd : ∀ i : Fin 4, (0xaa : BitVec 8).getLsbD (odd i).val = true := by
  decide

private theorem unreducedEven (p mu : Nat) (a b : Lanes32) (i : Fin 4) :
    unreduced p mu a b (even i) = evenProduct p mu a b (odd i) := by
  simp only [unreduced, blendEpi32, maskEven, Bool.false_eq_true, ite_false,
    movehdupPs, pair_even]

private theorem unreducedOdd (p mu : Nat) (a b : Lanes32) (i : Fin 4) :
    unreduced p mu a b (odd i) = evenProduct p mu (movehdupPs a) (movehdupPs b) (odd i) := by
  simp only [unreduced, blendEpi32, maskOdd, ite_true]

private theorem unreducedLane {p mu : Nat} (hp : p < 2 ^ 32) (hm : mu < 2 ^ 32)
    (a b : Lanes32) (i : Fin 8) :
    let t := (a i).toNat * (b i).toNat
    let u := (t * mu % 2 ^ 32) * p
    (unreduced p mu a b i).toNat =
      (2 ^ 32 - u / 2 ^ 32 + t / 2 ^ 32) % 2 ^ 32 := by
  let j : Fin 4 := ⟨i.val / 2, by omega⟩
  by_cases h : i.val % 2 = 0
  · have hidx : i = even j := Fin.ext (by simp only [even, j]; omega)
    rw [hidx, unreducedEven]
    exact evenProductHigh hp hm a b j
  · have hidx : i = odd j := Fin.ext (by simp only [odd, j]; omega)
    rw [hidx, unreducedOdd, evenProductHigh hp hm]
    simp only [movehdupPs, pair_even]

theorem mul_lane {p mu : Nat} {a b : Lanes32} (i : Fin 8)
    (hp : p < 2 ^ 31) (hm : mu < 2 ^ 32) (ha : (a i).toNat < p) (hb : (b i).toNat < p) :
    let t := (a i).toNat * (b i).toNat
    let u := (t * mu % 2 ^ 32) * p
    (mul p mu a b i).toNat =
      if t / 2 ^ 32 < u / 2 ^ 32 then t / 2 ^ 32 + p - u / 2 ^ 32
      else t / 2 ^ 32 - u / 2 ^ 32 := by
  let t := (a i).toNat * (b i).toNat
  let u := (t * mu % 2 ^ 32) * p
  have hp32 : p < 2 ^ 32 := by omega
  have ht : t < p * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha (Nat.lt_trans hb hp32)
  have hu : u < p * 2 ^ 32 := by
    rw [Nat.mul_comm p]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by omega)
  have th : t / 2 ^ 32 < p := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using ht)
  have uh : u / 2 ^ 32 < p := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hu)
  have thWord : (BitVec.ofNat 32 (t / 2 ^ 32)).toNat = t / 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have uhWord : (BitVec.ofNat 32 (u / 2 ^ 32)).toNat = u / 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlo : (subEpi32 (splat (t / 2 ^ 32)) (splat (u / 2 ^ 32)) i).toNat =
      (unreduced p mu a b i).toNat := by
    rw [unreducedLane hp32 hm]
    change ((BitVec.ofNat 32 (t / 2 ^ 32)) - (BitVec.ofNat 32 (u / 2 ^ 32))).toNat = _
    rw [BitVec.toNat_sub, thWord, uhWord]
  have hword := BitVec.eq_of_toNat_eq hlo
  have hmul : mul p mu a b i = sub p (splat (t / 2 ^ 32)) (splat (u / 2 ^ 32)) i :=
    congrArg (fun v : BitVec 32 => if v.ult (v + splat p i) then v else v + splat p i)
      hword.symm
  have hr := sub_lane (a := splat (t / 2 ^ 32)) (b := splat (u / 2 ^ 32)) i hp
    (thWord.symm ▸ th.le) (uhWord.symm ▸ uh.le)
  rw [hmul]
  simpa only [splat, thWord, uhWord] using hr

private theorem refHighDifference {p mu a b : Nat} (h : Params p mu)
    (ha : a ∈ V p) (hb : b ∈ V p) :
    let tr := montyTrace p mu a b
    montyRef p mu a b =
      if tr.x / 2 ^ 32 < tr.u / 2 ^ 32 then tr.x / 2 ^ 32 + p - tr.u / 2 ^ 32
      else tr.x / 2 ^ 32 - tr.u / 2 ^ 32 := by
  let tr := montyTrace p mu a b
  have hd := montyTrace_d_eq h ha hb
  have hHi := montyTrace_hi_eq h ha hb
  have hOut := montyTrace_out_eq h ha hb
  have hLow : tr.x % 2 ^ 32 = tr.u % 2 ^ 32 := montyTrace_x_modEq_u h
  change tr.d + tr.u = tr.x + 2 ^ 64 * tr.borrow at hd
  change 2 ^ 32 * tr.hi = tr.d at hHi
  change tr.out + 2 ^ 32 * tr.borrow = tr.hi + tr.corr at hOut
  have hXd := Nat.mod_add_div tr.x (2 ^ 32)
  have hUd := Nat.mod_add_div tr.u (2 ^ 32)
  have hgap : tr.x / 2 ^ 32 + 2 ^ 32 * tr.borrow = tr.hi + tr.u / 2 ^ 32 := by
    simp only [Nat.reducePow] at hd hHi hLow hXd hUd ⊢
    omega
  have hcmp : tr.x < tr.u ↔ tr.x / 2 ^ 32 < tr.u / 2 ^ 32 := by
    simp only [Nat.reducePow] at hLow hXd hUd ⊢
    omega
  have hp : p < 2 ^ 32 := by have hh := h.lt; omega
  have hborrow : tr.borrow = if tr.x < tr.u then 1 else 0 := montyTrace_borrow p mu a b
  have hcorr : tr.corr = if tr.x < tr.u then p else 0 := by
    rw [show tr.corr = (if tr.x < tr.u then p % 2 ^ 32 else 0) from montyTrace_corr p mu a b,
      Nat.mod_eq_of_lt hp]
  change tr.out =
    if tr.x / 2 ^ 32 < tr.u / 2 ^ 32 then tr.x / 2 ^ 32 + p - tr.u / 2 ^ 32
    else tr.x / 2 ^ 32 - tr.u / 2 ^ 32
  by_cases hc : tr.x < tr.u
  · rw [ite_eq_left (hcmp.mp hc)]
    rw [hborrow, ite_eq_left hc] at hgap hOut
    rw [hcorr, ite_eq_left hc] at hOut
    simp only [Nat.reducePow] at hgap hOut ⊢
    omega
  · rw [ite_eq_right (fun hlt => hc (hcmp.mpr hlt))]
    rw [hborrow, ite_eq_right hc] at hgap hOut
    rw [hcorr, ite_eq_right hc] at hOut
    simp only [Nat.reducePow] at hgap hOut ⊢
    omega

theorem mul_matches_scalar {p mu : Nat} {a b : Lanes32} (i : Fin 8)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) (hb : (b i).toNat ∈ V p) :
    IR.eval (mulProg p mu) [(a i).toNat, (b i).toNat] = some [(mul p mu a b i).toNat] := by
  rw [eval_mulProg (a i).isLt (b i).isLt, mul_lane i h.lt h.mu_lt ha hb,
    refHighDifference h ha hb, montyTrace_x_eq h ha hb, montyTrace_u_eq h, montyTrace_t_eq h ha hb]

end StarkFieldGen.Monty.AVX2
