import StarkFieldGen.Field.BinomialPowers

namespace StarkFieldGen.BabyBear.BinomialPowers

variable {d w : ℕ}

structure PowerState (d : ℕ) where
  base : Words d
  acc : Words d
  exp : ℕ
  deriving DecidableEq

def start (hd : 0 < d) (a : Words d) (exp : ℕ) : PowerState d :=
  ⟨a, single ⟨0, hd⟩ 1, exp⟩

private def PowerState.step (w : ℕ) (s : PowerState d) : PowerState d :=
  ⟨mul w s.base s.base, if s.exp % 2 = 0 then s.acc else mul w s.acc s.base, s.exp / 2⟩

/-- Checkpoints are separated by four ordinary square-and-multiply steps. -/
private def PowerState.advance (w : ℕ) (s : PowerState d) : PowerState d :=
  (((s.step w).step w).step w).step w

noncomputable def PowerState.value (w : ℕ) (s : PowerState d) : BinomialField d w :=
  eval (w := w) s.acc * eval (w := w) s.base ^ s.exp

private theorem step_preserves (hd : 0 < d) (s : PowerState d) :
    (s.step w).value w = s.value w := by
  simp only [PowerState.step, PowerState.value, eval_mul hd, ← pow_two, ← pow_mul]
  by_cases he : s.exp % 2 = 0
  · rw [ite_eq_left he, show 2 * (s.exp / 2) = s.exp by omega]
  · rw [ite_eq_right he, eval_mul hd]
    conv_rhs => rw [show s.exp = 2 * (s.exp / 2) + 1 by omega, pow_succ]
    ac_rfl

private theorem advance_preserves (hd : 0 < d) (s : PowerState d) :
    (s.advance w).value w = s.value w := by
  simp only [PowerState.advance, step_preserves hd]

def check (w : ℕ) (s : PowerState d) : List (PowerState d) → Option (Words d)
  | [] => if s.exp = 0 then some s.acc else none
  | next :: rest => if s.advance w = next then check w next rest else none

private theorem checkedValue (hd : 0 < d) (s : PowerState d) (trace : List (PowerState d))
    {result : Words d} (h : check w s trace = some result) :
    s.value w = eval (w := w) result := by
  induction trace generalizing s with
  | nil =>
    by_cases hz : s.exp = 0
    · have he : s.acc = result := by simpa [check, hz] using h
      simp [PowerState.value, hz, he]
    · simp [check, hz] at h
  | cons next rest step =>
    by_cases hnext : s.advance w = next
    · rw [← advance_preserves hd (w := w) s, hnext]
      exact step next (by simpa [check, hnext] using h)
    · simp [check, hnext] at h

theorem checkedPower (hd : 0 < d) (a : Words d) (exp : ℕ) (trace : List (PowerState d))
    {result : Words d} (h : check w (start hd a exp) trace = some result) :
    eval (w := w) a ^ exp = eval (w := w) result := by
  simpa [start, PowerState.value, eval_single, twoAdicTerm] using
    checkedValue (w := w) hd (start hd a exp) trace h

end StarkFieldGen.BabyBear.BinomialPowers
