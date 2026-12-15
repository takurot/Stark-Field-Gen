import StarkFieldGen.IR.NEON

namespace StarkFieldGen.Monty.NEON

open IR.NEON

private def splat (n : Nat) : Lanes := vdupq_n_u32 (UInt32.ofNat n)

def add (p : Nat) (a b : Lanes) : Lanes :=
  let t := vaddq_u32 a b
  vminq_u32 t (vsubq_u32 t (splat p))

def sub (p : Nat) (a b : Lanes) : Lanes :=
  let t := vsubq_u32 a b
  vminq_u32 t (vaddq_u32 t (splat p))

def neg (p : Nat) (a : Lanes) : Lanes :=
  vbicq_u32 (vsubq_u32 (splat p) a) (vceqzq_u32 a)

def halve (p : Nat) (a : Lanes) : Lanes :=
  vhaddq_u32 a (vandq_u32 (splat p) (vtstq_u32 a (splat 1)))

def quotientWord (mu : Nat) (a b : Lanes) : Lanes :=
  vmulq_s32 a (vmulq_s32 b (splat mu))

def mul (p mu : Nat) (a b : Lanes) : Lanes :=
  let cHi := vqdmulhq_s32 a b
  let qpHi := vqdmulhq_s32 (quotientWord mu a b) (splat p)
  let d := vhsubq_s32 cHi qpHi
  vmlsq_u32 d (vcltq_s32 cHi qpHi) (splat p)

def square (p mu : Nat) (a : Lanes) : Lanes := mul p mu a a

private theorem unsignedMin (x y : UInt32) : (min x y).toNat = min x.toNat y.toNat := by
  change (if x ≤ y then x else y).toNat = _
  by_cases h : x ≤ y
  · rw [ite_eq_left h, Nat.min_eq_left (UInt32.le_iff_toNat_le.mp h)]
  · have hnat : ¬x.toNat ≤ y.toNat := fun hn => h (UInt32.le_iff_toNat_le.mpr hn)
    rw [ite_eq_right h, Nat.min_eq_right (by omega)]

theorem add_lane {p : Nat} {a b : Lanes} (i : Fin 4)
    (hp : p < 2 ^ 31) (ha : (a i).toNat < p) (hb : (b i).toNat < p) :
    (add p a b i).toNat =
      if (a i).toNat + (b i).toNat < p then (a i).toNat + (b i).toNat
      else (a i).toNat + (b i).toNat - p := by
  let x := a i
  let y := b i
  let prime := UInt32.ofNat p
  change x.toNat < p at ha
  change y.toNat < p at hb
  have hprime : prime.toNat = p := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hsum : (x + y).toNat = x.toNat + y.toNat :=
    by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
  change (min (x + y) (x + y - prime)).toNat = _
  rw [unsignedMin, UInt32.toNat_sub, hsum, hprime]
  by_cases h : x.toNat + y.toNat < p
  · rw [ite_eq_left h, Nat.mod_eq_of_lt (show 2 ^ 32 - p + (x.toNat + y.toNat) < 2 ^ 32 by omega)]
    exact Nat.min_eq_left (by omega)
  · rw [ite_eq_right h, show 2 ^ 32 - p + (x.toNat + y.toNat) =
        (x.toNat + y.toNat - p) + 2 ^ 32 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show x.toNat + y.toNat - p < 2 ^ 32 by omega)]
    exact Nat.min_eq_right (by omega)

theorem sub_lane {p : Nat} {a b : Lanes} (i : Fin 4)
    (hp : p < 2 ^ 31) (ha : (a i).toNat < p) (hb : (b i).toNat < p) :
    (sub p a b i).toNat =
      if (a i).toNat < (b i).toNat then (a i).toNat + p - (b i).toNat
      else (a i).toNat - (b i).toNat := by
  let x := a i
  let y := b i
  let prime := UInt32.ofNat p
  change x.toNat < p at ha
  change y.toNat < p at hb
  have hprime : prime.toNat = p := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  change (min (x - y) (x - y + prime)).toNat = _
  rw [unsignedMin, UInt32.toNat_add, hprime]
  by_cases h : x.toNat < y.toNat
  · have hdiff : (x - y).toNat = 2 ^ 32 - (y.toNat - x.toNat) :=
      BitVec.toNat_sub_of_lt (BitVec.lt_def.mpr h)
    rw [ite_eq_left h, hdiff, show 2 ^ 32 - (y.toNat - x.toNat) + p =
        (x.toNat + p - y.toNat) + 2 ^ 32 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show x.toNat + p - y.toNat < 2 ^ 32 by omega)]
    exact Nat.min_eq_right (by omega)
  · have hdiff := UInt32.toNat_sub_of_le x y (UInt32.le_iff_toNat_le.mpr (Nat.le_of_not_gt h))
    rw [ite_eq_right h, hdiff, Nat.mod_eq_of_lt (show x.toNat - y.toNat + p < 2 ^ 32 by omega)]
    exact Nat.min_eq_left (by omega)


theorem neg_lane {p : Nat} {a : Lanes} (i : Fin 4)
    (hp : p < 2 ^ 31) (ha : (a i).toNat < p) :
    (neg p a i).toNat = if (a i).toNat = 0 then 0 else p - (a i).toNat := by
  let x := a i
  let prime := UInt32.ofNat p
  change x.toNat < p at ha
  have hprime : prime.toNat = p := UInt32.toNat_ofNat_of_lt' (show p < 2 ^ 32 by omega)
  have hle : x ≤ prime := UInt32.le_iff_toNat_le.mpr (by omega)
  change ((prime - x) &&& ~~~(if x == 0 then 0xffffffff else 0)).toNat =
    if x.toNat = 0 then 0 else p - x.toNat
  by_cases hx : x = 0
  · have hnot : ~~~(0xffffffff : UInt32) = 0 := by decide
    simp [hx, hnot]
  · have hnat : x.toNat ≠ 0 := by
      intro h
      exact hx (UInt32.toNat_inj.mp (by simpa using h))
    change ((prime - x) &&& ~~~(if x == 0 then 0xffffffff else 0)).toNat =
      if x.toNat = 0 then 0 else p - x.toNat
    have hmask : (if x == 0 then (0xffffffff : UInt32) else 0) = 0 := by simp [hx]
    rw [hmask, ite_eq_right hnat, UInt32.toNat_and]
    rw [show (~~~(0 : UInt32)).toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show (prime - x).toNat < 2 ^ 32 from (prime - x).toBitVec.isLt),
      UInt32.toNat_sub_of_le prime x hle, hprime]

theorem halve_lane {p : Nat} {a : Lanes} (i : Fin 4)
    (hp : p < 2 ^ 31) (ha : (a i).toNat < p) :
    (halve p a i).toNat = ((a i).toNat + (if (a i).toNat % 2 = 0 then 0 else p)) / 2 := by
  let x := a i
  let prime := UInt32.ofNat p
  change x.toNat < p at ha
  have hprime : prime.toNat = p := UInt32.toNat_ofNat_of_lt' (show p < 2 ^ 32 by omega)
  have hparity : (x &&& (1 : UInt32)).toNat = x.toNat % 2 := by simp
  let toAdd := prime &&& (if (x &&& 1) != 0 then 0xffffffff else 0)
  change (UInt32.ofNat ((x.toNat + toAdd.toNat) / 2)).toNat =
    (x.toNat + (if x.toNat % 2 = 0 then 0 else p)) / 2
  have hfits : (x.toNat + toAdd.toNat) / 2 < 2 ^ 32 := by
    have hx := x.toBitVec.isLt
    have hy := toAdd.toBitVec.isLt
    change x.toNat < 2 ^ 32 at hx
    change toAdd.toNat < 2 ^ 32 at hy
    omega
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hfits]
  by_cases hz : x.toNat % 2 = 0
  · have hbit : x &&& (1 : UInt32) = 0 := UInt32.toNat_inj.mp (by simp [hparity, hz])
    simp [toAdd, hbit, hz]
  · have hbit : x &&& (1 : UInt32) ≠ 0 := by
      intro he
      exact hz (hparity.symm.trans (by simp [he]))
    rw [ite_eq_right hz]
    have hadd : toAdd = prime &&& (0xffffffff : UInt32) := by simp [toAdd, hbit]
    rw [hadd, UInt32.toNat_and, hprime, show (0xffffffff : UInt32).toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem signedFormula (x : UInt32) :
    signed x = if (x.toNat : Int) < (0x80000000 : Int) then (x.toNat : Int)
      else (x.toNat : Int) - (0x100000000 : Int) := rfl

private theorem signedBounds (x : UInt32) : -0x80000000 ≤ signed x ∧ signed x < 0x80000000 := by
  have hx : x.toNat < 0x100000000 := x.toBitVec.isLt
  rw [signedFormula]
  split <;> omega

private theorem signedOfCanonical (x : UInt32) (h : x.toNat < 0x80000000) :
    signed x = (x.toNat : Int) := by
  rw [signedFormula, ite_eq_left (show (x.toNat : Int) < 0x80000000 by omega)]

theorem doublingHighInRange (x y : UInt32) (hy : y.toNat < 0x80000000) :
    let hi := (2 * signed x * signed y) / 0x100000000
    (-0x80000000 ≤ hi ∧ hi ≤ 0x7fffffff) := by
  change -0x80000000 ≤ (2 * signed x * signed y) / 0x100000000 ∧
    (2 * signed x * signed y) / 0x100000000 ≤ 0x7fffffff
  have hy0 : 0 ≤ signed y := by rw [signedOfCanonical y hy]; omega
  have hy1 : signed y < 0x80000000 := (signedBounds y).2
  have hlo : (-0x80000000 : Int) * 0x80000000 ≤ signed x * signed y :=
    Int.le_trans (Int.mul_le_mul_of_nonpos_left (by decide : (-0x80000000 : Int) ≤ 0) (Int.le_of_lt hy1))
      (Int.mul_le_mul_of_nonneg_right (signedBounds x).1 hy0)
  have hhi : signed x * signed y < (0x80000000 : Int) * 0x80000000 :=
    Int.lt_of_le_of_lt
      (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt (signedBounds x).2) hy0)
      (Int.mul_lt_mul_of_pos_left hy1 (by decide))
  rw [Int.mul_assoc]
  omega

theorem doublingHighNoSaturation (a b : Lanes) (i : Fin 4)
    (hb : (b i).toNat < 0x80000000) :
    vqdmulhq_s32 a b i =
      UInt32.ofNat (((2 * signed (a i) * signed (b i)) / 0x100000000) % 0x100000000).toNat := by
  have h := doublingHighInRange (a i) (b i) hb
  simp only [vqdmulhq_s32, Int.max_eq_right h.1, Int.min_eq_right h.2]
  rfl

theorem productHighNoSaturation {p mu : Nat} {a b : Lanes} (i : Fin 4)
    (hp : p < 0x80000000) (hb : (b i).toNat < p) :
    let q := quotientWord mu a b
    vqdmulhq_s32 a b i =
      UInt32.ofNat (((2 * signed (a i) * signed (b i)) / 0x100000000) % 0x100000000).toNat ∧
    vqdmulhq_s32 q (splat p) i =
      UInt32.ofNat (((2 * signed (q i) * signed (splat p i)) / 0x100000000) % 0x100000000).toNat := by
  have hp' : (splat p i).toNat = p := by
    change (UInt32.ofNat p).toNat = p
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hpWord : (splat p i).toNat < 0x80000000 := by rwa [hp']
  exact ⟨doublingHighNoSaturation a b i (Nat.lt_trans hb hp),
    doublingHighNoSaturation (quotientWord mu a b) (splat p) i hpWord⟩

theorem highDifference {c qp d : Int} (h : c - qp = 0x100000000 * d) :
    ((2 * c) / 0x100000000 - (2 * qp) / 0x100000000) / 2 = d ∧
      ((2 * c) / 0x100000000 < (2 * qp) / 0x100000000 ↔ d < 0) := by
  omega

private def word (x : Int) : UInt32 := UInt32.ofNat (x % 0x100000000).toNat

private theorem word_toNat (x : Int) : ((word x).toNat : Int) = x % 0x100000000 := by
  have h0 := Int.emod_nonneg x (by decide : (0x100000000 : Int) ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by decide : (0 : Int) < 0x100000000)
  rw [word, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg h0]

private theorem signed_word {x : Int} (h0 : -0x80000000 ≤ x) (h1 : x < 0x80000000) :
    signed (word x) = x := by
  rw [signedFormula, word_toNat]
  by_cases h : 0 ≤ x
  · rw [Int.emod_eq_of_lt h (by omega), ite_eq_left h1]
  · have hm : x % 0x100000000 = x + 0x100000000 := by omega
    rw [hm, ite_eq_right (by omega)]
    omega

theorem signed_mod (x : UInt32) : signed x % 0x100000000 = (x.toNat : Int) := by
  have hx : x.toNat < 0x100000000 := x.toBitVec.isLt
  rw [signedFormula]
  split <;> omega

theorem quotientWord_lane {mu : Nat} {a b : Lanes} (i : Fin 4) :
    (quotientWord mu a b i).toNat = ((a i).toNat * (b i).toNat * mu) % 2 ^ 32 := by
  change (a i * (b i * UInt32.ofNat mu)).toNat = _
  simp only [UInt32.toNat_mul, UInt32.toNat_ofNat', Nat.mul_mod_mod, Nat.mul_assoc]

private theorem correctedWord {d : Int} {p : Nat} (hp : p < 0x80000000)
    (hlo : -(p : Int) < d) (hhi : d < (p : Int)) :
    ((word d - (if d < 0 then (0xffffffff : UInt32) else 0) * UInt32.ofNat p).toNat : Int) =
      if d < 0 then d + p else d := by
  have hp' : (UInt32.ofNat p).toNat = p := UInt32.toNat_ofNat_of_lt' (show p < 2 ^ 32 by omega)
  by_cases h : d < 0
  · rw [ite_eq_left h, UInt32.toNat_sub, UInt32.toNat_mul, hp']
    change (((2 ^ 32 - ((2 ^ 32 - 1) * p % 2 ^ 32) + (word d).toNat) % 2 ^ 32 : Nat) : Int) = _
    have hprod : (2 ^ 32 - 1) * p % 2 ^ 32 = 2 ^ 32 - p := by omega
    rw [hprod]
    have hw := word_toNat d
    omega
  · have hw := word_toNat d
    simpa [h, Int.emod_eq_of_lt (by omega : 0 ≤ d) (by omega : d < 0x100000000)] using hw

private theorem differenceRange {p c qp d : Int} (hd : c - qp = 0x100000000 * d)
    (hc0 : 0 ≤ c) (hc1 : c < 0x80000000 * p)
    (hqlo : -0x80000000 * p ≤ qp) (hqhi : qp < 0x80000000 * p) :
    -p < d ∧ d < p := by omega

private theorem correctedRange {r p : Nat} {d : Int}
    (h : (r : Int) = (if d < 0 then d + p else d))
    (hhi : d < (p : Int)) : r < p := by
  split at h <;> omega

set_option maxRecDepth 2048 in
theorem mul_lane {p mu : Nat} {a b : Lanes} (i : Fin 4)
    (hp : p < 0x80000000) (ha : (a i).toNat < p) (hb : (b i).toNat < p)
    {d : Int} (hd : (a i).toNat * ((b i).toNat : Int) -
      signed (quotientWord mu a b i) * (p : Int) = 0x100000000 * d) :
    ((mul p mu a b i).toNat : Int) = (if d < 0 then d + p else d) ∧
      (mul p mu a b i).toNat < p := by
  have hpa : (a i).toNat < 0x80000000 := Nat.lt_trans ha hp
  have hpb : (b i).toNat < 0x80000000 := Nat.lt_trans hb hp
  have hpWord : (splat p i).toNat = p :=
    UInt32.toNat_ofNat_of_lt' (show p < 2 ^ 32 by omega)
  have hps : signed (splat p i) = (p : Int) := by
    rw [signedOfCanonical _ (by rwa [hpWord]), hpWord]
  let q := quotientWord mu a b
  let c := ((a i).toNat : Int) * (b i).toNat
  let qp := signed (q i) * (p : Int)
  change c - qp = 0x100000000 * d at hd
  have hc : signed (a i) * signed (b i) = c := by
    rw [signedOfCanonical _ hpa, signedOfCanonical _ hpb]
  have hqp : signed (q i) * signed (splat p i) = qp := by rw [hps]
  have hcRange := doublingHighInRange (a i) (b i) hpb
  have hqpRange := doublingHighInRange (q i) (splat p i) (by rwa [hpWord])
  simp only [Int.mul_assoc, hc, hqp] at hcRange hqpRange
  have hcWord : vqdmulhq_s32 a b i = word ((2 * c) / 0x100000000) := by
    rw [(productHighNoSaturation (mu := mu) i hp hb).1, Int.mul_assoc, hc]
    rfl
  have hqpWord : vqdmulhq_s32 q (splat p) i = word ((2 * qp) / 0x100000000) := by
    rw [(productHighNoSaturation (a := a) i hp hb).2, Int.mul_assoc, hqp]
    rfl
  have hcUpper : 2 * c / 0x100000000 < 0x80000000 := Int.lt_of_le_of_lt hcRange.2 (by decide)
  have hqpUpper : 2 * qp / 0x100000000 < 0x80000000 := Int.lt_of_le_of_lt hqpRange.2 (by decide)
  have hcSigned : signed (vqdmulhq_s32 a b i) = (2 * c) / 0x100000000 := by
    rw [hcWord, signed_word hcRange.1 hcUpper]
  have hqpSigned : signed (vqdmulhq_s32 q (splat p) i) = (2 * qp) / 0x100000000 := by
    rw [hqpWord, signed_word hqpRange.1 hqpUpper]
  have hp0 : (0 : Int) < p := by omega
  have hq := signedBounds (q i)
  have hqlo : (-0x80000000 : Int) * p ≤ qp :=
    Int.mul_le_mul_of_nonneg_right hq.1 (Int.le_of_lt hp0)
  have hqhi : qp < (0x80000000 : Int) * p := Int.mul_lt_mul_of_pos_right hq.2 hp0
  have hc0 : 0 ≤ c := Int.mul_nonneg (by omega) (by omega)
  have hc1 : c < (0x80000000 : Int) * p := by
    exact Int.lt_of_le_of_lt
      (Int.mul_le_mul_of_nonneg_right (show ((a i).toNat : Int) ≤ 0x80000000 by omega) (by omega))
      (Int.mul_lt_mul_of_pos_left (show ((b i).toNat : Int) < p by omega) (by decide))
  have hdiff := highDifference hd
  let cHi := vqdmulhq_s32 a b
  let qpHi := vqdmulhq_s32 q (splat p)
  have hdiffWord : vhsubq_s32 cHi qpHi i = word d := by
    change word ((signed (cHi i) - signed (qpHi i)) / 2) = word d
    rw [hcSigned, hqpSigned, hdiff.1]
  have hmask : vcltq_s32 cHi qpHi i = if d < 0 then 0xffffffff else 0 := by
    change (if decide (signed (cHi i) < signed (qpHi i)) then (0xffffffff : UInt32) else 0) = _
    change signed (cHi i) = 2 * c / 0x100000000 at hcSigned
    change signed (qpHi i) = 2 * qp / 0x100000000 at hqpSigned
    simp only [hcSigned, hqpSigned, hdiff.2, decide_eq_true_eq]
  obtain ⟨hlo, hhi⟩ := differenceRange hd hc0 hc1 hqlo hqhi
  have hresult : ((mul p mu a b i).toNat : Int) = (if d < 0 then d + p else d) := by
    change (((vhsubq_s32 cHi qpHi i) - vcltq_s32 cHi qpHi i * UInt32.ofNat p).toNat : Int) = _
    rw [hdiffWord, hmask]
    exact correctedWord hp hlo hhi
  exact ⟨hresult, correctedRange hresult hhi⟩

end StarkFieldGen.Monty.NEON
