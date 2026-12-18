import StarkFieldGen.Ops.MontyMul

namespace StarkFieldGen.Monty

open IR

def addProg (p : ℕ) : Program where
  inputs := [.u32, .u32]
  body := [
    ⟨.add .w32, [.reg 0, .reg 1]⟩,
    ⟨.ltu .w32, [.reg 2, .imm p]⟩,
    ⟨.sub .w32, [.reg 2, .imm p]⟩,
    ⟨.select .w32, [.reg 3, .reg 2, .reg 4]⟩]
  outputs := [5]

def subProg (p : ℕ) : Program where
  inputs := [.u32, .u32]
  body := [
    ⟨.sub .w32, [.reg 0, .reg 1]⟩,
    ⟨.ltu .w32, [.reg 0, .reg 1]⟩,
    ⟨.select .w32, [.reg 3, .imm p, .imm 0]⟩,
    ⟨.add .w32, [.reg 2, .reg 4]⟩]
  outputs := [5]

def negProg (p : ℕ) : Program where
  inputs := [.u32]
  body := [
    ⟨.ltu .w32, [.imm 0, .reg 0]⟩,
    ⟨.sub .w32, [.imm p, .reg 0]⟩,
    ⟨.select .w32, [.reg 1, .reg 2, .imm 0]⟩]
  outputs := [3]

def halveProg (p : ℕ) : Program where
  inputs := [.u32]
  body := [
    ⟨.shr .w32 1, [.reg 0]⟩,
    ⟨.and .w32, [.reg 0, .imm 1]⟩,
    ⟨.ltu .w32, [.imm 0, .reg 2]⟩,
    ⟨.add .w32, [.reg 1, .imm (p / 2 + 1)]⟩,
    ⟨.select .w32, [.reg 3, .reg 4, .reg 1]⟩]
  outputs := [5]

private def diagonal (prog : Program) : Program where
  inputs := [.u32]
  body := ⟨.add .w32, [.reg 0, .imm 0]⟩ :: prog.body
  outputs := prog.outputs

def doubleProg (p : ℕ) : Program := diagonal (addProg p)

def squareProg (p mu : ℕ) : Program := diagonal (mulProg p mu)

private theorem fitsU32 {a : ℕ} (ha : a < R) : inputsFit [.u32] [a] = true := by
  simp only [inputsFit, Bool.and_true, decide_eq_true_eq]
  exact ha

private theorem fitsU32Pair {a b : ℕ} (ha : a < R) (hb : b < R) :
    inputsFit [.u32, .u32] [a, b] = true := by
  simp only [inputsFit, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨ha, hb⟩

private theorem eval_diagonal {prog : Program} (hInputs : prog.inputs = [.u32, .u32])
    {a : ℕ} (ha : a < R) : eval (diagonal prog) [a] = eval prog [a, a] := by
  rw [eval, show inputsFit (diagonal prog).inputs [a] = true from fitsU32 ha]
  rw [eval, hInputs, fitsU32Pair ha ha]
  simp only [ite_true]
  change (execBody [a, a % R] prog.body >>= fun regs => prog.outputs.mapM (regs[·]?)) = _
  rw [Nat.mod_eq_of_lt ha]

theorem eval_squareProg (p mu : ℕ) {a : ℕ} (ha : a < R) :
    eval (squareProg p mu) [a] = eval (mulProg p mu) [a, a] :=
  eval_diagonal rfl ha

private theorem modulusFits {p mu : ℕ} (h : Params p mu) : p < R := by
  have hp := h.lt
  unfold R
  omega

private theorem valueFits {p mu a : ℕ} (h : Params p mu) (ha : a ∈ V p) : a < R :=
  Nat.lt_trans ha (modulusFits h)

section Correctness

variable {p mu a b : ℕ}

/-- The sum fits in a word. The trial subtraction wraps exactly in the branch that discards it. -/
theorem addProg_exact (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    let s := a + b
    let small := if s < p then 1 else 0
    let reduced := if s < p then s else s - p
    execBody [a, b] (addProg p).body =
      some [a, b, s, small, if s < p then s + R - p else s - p, reduced] := by
  change a < p at ha
  change b < p at hb
  have hp := h.lt
  have hs : a + b < R := by unfold R; omega
  have hbody :
      execBody [a, b] (addProg p).body =
        some [a, b, (a + b) % R, (if (a + b) % R < p then 1 else 0) % 2,
          ((a + b) % R + R - p) % R,
          (if (if (a + b) % R < p then 1 else 0) % 2 = 1 then (a + b) % R
           else ((a + b) % R + R - p) % R) % R] := rfl
  simp only [hbody, Nat.mod_eq_of_lt hs]
  by_cases hsmall : a + b < p
  · have hdiff : a + b + R - p < R := by omega
    simp [hsmall, Nat.mod_eq_of_lt hdiff, Nat.mod_eq_of_lt hs]
  · have hdiff : ((a + b + R - p) % R) = a + b - p := by
      rw [show a + b + R - p = a + b - p + R by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show a + b - p < R by omega)]
    simp [hsmall, hdiff, Nat.mod_eq_of_lt (show a + b - p < R by omega)]

theorem addProg_correct (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    ∃ c, eval (addProg p) [a, b] = some [c] ∧ c ∈ V p ∧
      interp p c = interp p a + interp p b := by
  refine ⟨if a + b < p then a + b else a + b - p, ?_, ?_, ?_⟩
  · rw [eval, show inputsFit (addProg p).inputs [a, b] = true from
      fitsU32Pair (valueFits h ha) (valueFits h hb)]
    simp only [ite_true]
    change (execBody [a, b] (addProg p).body >>= fun regs => [5].mapM (regs[·]?)) = _
    rw [addProg_exact h ha hb]
    rfl
  · change a < p at ha
    change b < p at hb
    change (if a + b < p then a + b else a + b - p) < p
    split <;> omega
  · by_cases hsmall : a + b < p
    · simp [hsmall, interp, add_mul]
    · have hp : p ≤ a + b := by omega
      simp [hsmall, interp, Nat.cast_sub hp, add_mul]

/-- The wrapped difference borrows exactly when the correction by `p` is selected. -/
theorem subProg_exact (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    let borrow := a < b
    let diff := if borrow then a + R - b else a - b
    let correction := if borrow then p else 0
    let reduced := if borrow then a + p - b else a - b
    execBody [a, b] (subProg p).body =
      some [a, b, diff, if borrow then 1 else 0, correction, reduced] := by
  change a < p at ha
  change b < p at hb
  have hp := modulusFits h
  change (some [a, b, (a + R - b) % R, (if a < b then 1 else 0) % 2,
    (if (if a < b then 1 else 0) % 2 = 1 then p else 0) % R,
    ((a + R - b) % R + (if (if a < b then 1 else 0) % 2 = 1 then p else 0) % R) % R]) = _
  by_cases hborrow : a < b
  · have hdiff : a + R - b < R := by omega
    have hcorrect : (a + R - b + p) % R = a + p - b := by
      rw [show a + R - b + p = a + p - b + R by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show a + p - b < R by omega)]
    simp [hborrow, Nat.mod_eq_of_lt hdiff, Nat.mod_eq_of_lt hp, hcorrect]
  · have hdiff : (a + R - b) % R = a - b := by
      rw [show a + R - b = a - b + R by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show a - b < R by omega)]
    simp [hborrow, hdiff, Nat.mod_eq_of_lt (show a - b < R by omega)]

theorem subProg_correct (h : Params p mu) (ha : a ∈ V p) (hb : b ∈ V p) :
    ∃ c, eval (subProg p) [a, b] = some [c] ∧ c ∈ V p ∧
      interp p c = interp p a - interp p b := by
  refine ⟨if a < b then a + p - b else a - b, ?_, ?_, ?_⟩
  · rw [eval, show inputsFit (subProg p).inputs [a, b] = true from
      fitsU32Pair (valueFits h ha) (valueFits h hb)]
    simp only [ite_true]
    change (execBody [a, b] (subProg p).body >>= fun regs => [5].mapM (regs[·]?)) = _
    rw [subProg_exact h ha hb]
    rfl
  · change a < p at ha
    change b < p at hb
    change (if a < b then a + p - b else a - b) < p
    split <;> omega
  · change b < p at hb
    by_cases hborrow : a < b
    · have hle : b ≤ a + p := by omega
      simp [hborrow, interp, Nat.cast_sub hle, sub_mul]
    · have hle : b ≤ a := by omega
      simp [hborrow, interp, Nat.cast_sub hle, sub_mul]

theorem negProg_exact (h : Params p mu) (ha : a ∈ V p) :
    execBody [a] (negProg p).body =
      some [a, if a = 0 then 0 else 1, p - a, if a = 0 then 0 else p - a] := by
  change a < p at ha
  have hp := modulusFits h
  have hdiff : (p + R - a) % R = p - a := by
    rw [show p + R - a = p - a + R by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show p - a < R by omega)]
  change (some [a, (if 0 < a then 1 else 0) % 2, (p + R - a) % R,
    (if (if 0 < a then 1 else 0) % 2 = 1 then (p + R - a) % R else 0) % R]) = _
  by_cases hz : a = 0
  · simp [hz, Nat.mod_eq_of_lt hp]
  · simp [hz, Nat.pos_of_ne_zero hz, hdiff, Nat.mod_eq_of_lt (show p - a < R by omega)]

theorem negProg_correct (h : Params p mu) (ha : a ∈ V p) :
    ∃ c, eval (negProg p) [a] = some [c] ∧ c ∈ V p ∧ interp p c = -interp p a := by
  refine ⟨if a = 0 then 0 else p - a, ?_, ?_, ?_⟩
  · rw [eval, show inputsFit (negProg p).inputs [a] = true from fitsU32 (valueFits h ha)]
    simp only [ite_true]
    change (execBody [a] (negProg p).body >>= fun regs => [3].mapM (regs[·]?)) = _
    rw [negProg_exact h ha]
    rfl
  · change a < p at ha
    change (if a = 0 then 0 else p - a) < p
    split <;> omega
  · change a < p at ha
    by_cases hz : a = 0
    · simp [hz, interp]
    · simp [hz, interp, Nat.cast_sub (Nat.le_of_lt ha)]

theorem doubleProg_correct (h : Params p mu) (ha : a ∈ V p) :
    ∃ c, eval (doubleProg p) [a] = some [c] ∧ c ∈ V p ∧
      interp p c = interp p a + interp p a := by
  rw [doubleProg, eval_diagonal rfl (valueFits h ha)]
  exact addProg_correct h ha ha

theorem squareProg_correct (h : Params p mu) (ha : a ∈ V p) :
    ∃ c, eval (squareProg p mu) [a] = some [c] ∧ c ∈ V p ∧ interp p c = interp p a ^ 2 := by
  rw [squareProg, eval_diagonal rfl (valueFits h ha)]
  exact ⟨montyRef p mu a a, eval_mulProg (valueFits h ha) (valueFits h ha),
    montyRef_mem_V h ha ha, by simpa [pow_two] using interp_montyRef h ha ha⟩

/-- Both the shifted value and the trial correction fit, including on the unchosen branch. -/
theorem halveProg_exact (h : Params p mu) (ha : a ∈ V p) :
    let q := a / 2
    let lo := a % 2
    let corrected := q + (p / 2 + 1)
    execBody [a] (halveProg p).body =
      some [a, q, lo, if lo = 0 then 0 else 1, corrected,
        if lo = 0 then q else corrected] := by
  change a < p at ha
  have hp := modulusFits h
  have hq : a / 2 < R := by omega
  have hlo : a % 2 < R := by omega
  have hcorr : a / 2 + (p / 2 + 1) < R := by omega
  change (some [a, (a >>> 1) % R, (a &&& 1) % R,
    (if 0 < (a &&& 1) % R then 1 else 0) % 2,
    ((a >>> 1) % R + (p / 2 + 1)) % R,
    (if (if 0 < (a &&& 1) % R then 1 else 0) % 2 = 1
      then ((a >>> 1) % R + (p / 2 + 1)) % R else (a >>> 1) % R) % R]) = _
  rw [Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 1 = 2 by decide,
    show (1 : ℕ) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.reducePow, Nat.reduceSub, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hlo,
    Nat.mod_eq_of_lt hcorr]
  by_cases hloZero : a % 2 = 0
  · simp [hloZero, Nat.mod_eq_of_lt hq]
  · simp [hloZero, Nat.pos_of_ne_zero hloZero, Nat.mod_eq_of_lt hcorr]

theorem halveProg_correct (h : Params p mu) (ha : a ∈ V p) :
    ∃ c, eval (halveProg p) [a] = some [c] ∧ c ∈ V p ∧ interp p c * 2 = interp p a := by
  let c := if a % 2 = 0 then a / 2 else a / 2 + (p / 2 + 1)
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [eval, show inputsFit (halveProg p).inputs [a] = true from fitsU32 (valueFits h ha)]
    simp only [ite_true]
    change (execBody [a] (halveProg p).body >>= fun regs => [5].mapM (regs[·]?)) = _
    rw [halveProg_exact h ha]
    rfl
  · change a < p at ha
    have hp := h.odd
    change c < p
    dsimp only [c]
    split <;> omega
  · have hp := h.odd
    have htwice : c * 2 = a + (if a % 2 = 0 then 0 else p) := by
      dsimp only [c]
      split <;> omega
    have hcast := congrArg (Nat.cast : ℕ → ZMod p) htwice
    have hzero : (((if a % 2 = 0 then 0 else p) : ℕ) : ZMod p) = 0 := by split <;> simp
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, hzero, add_zero] at hcast
    simp only [interp, mul_right_comm _ (R : ZMod p)⁻¹, hcast]

theorem halveProg_div (h : Params p mu) (ha : a ∈ V p) :
    ∃ c, eval (halveProg p) [a] = some [c] ∧ c ∈ V p ∧ interp p c = interp p a * (2 : ZMod p)⁻¹ := by
  have hc : Nat.Coprime 2 p := by rw [Nat.Coprime, Nat.gcd_rec, h.odd, Nat.gcd_one_left]
  have h2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).2 hc
  obtain ⟨c, he, hv, ht⟩ := halveProg_correct h ha
  refine ⟨c, he, hv, ?_⟩
  calc
    interp p c = (interp p c * 2) * (2 : ZMod p)⁻¹ := by
      rw [mul_assoc, ZMod.mul_inv_of_unit _ h2, mul_one]
    _ = interp p a * (2 : ZMod p)⁻¹ := by rw [ht]

end Correctness

end StarkFieldGen.Monty
