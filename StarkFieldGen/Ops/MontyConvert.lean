import StarkFieldGen.Ops.MontyMul

namespace StarkFieldGen.Monty

open IR

def fromInt (p : ℕ) (n : ℤ) : ℕ := ((n % (p : ℤ)).toNat * R) % p

theorem fromInt_correct {p mu : ℕ} (h : Params p mu) (n : ℤ) :
    (n % (p : ℤ)).toNat * R < 2 ^ 64 ∧ fromInt p n ∈ V p ∧
      interp p (fromInt p n) = (n : ZMod p) := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.prime.pos
  have hnonneg := Int.emod_nonneg n hp
  have hlt := Int.emod_lt_of_pos n (show (0 : ℤ) < p by exact_mod_cast h.prime.pos)
  have hr : (n % (p : ℤ)).toNat < p := by omega
  have hbound := Nat.mul_lt_mul_of_pos_right hr (by decide : 0 < R)
  have hpR : p * R ≤ 2 ^ 31 * R := Nat.mul_le_mul_right R h.lt.le
  have hR64 : 2 ^ 31 * R ≤ 2 ^ 64 := by decide
  refine ⟨hbound.trans_le (hpR.trans hR64), Nat.mod_lt _ h.prime.pos, ?_⟩
  have hcast : ((n % (p : ℤ)).toNat : ZMod p) = (n : ZMod p) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg, ZMod.intCast_mod]
  rw [interp, fromInt, ZMod.natCast_mod, Nat.cast_mul, hcast, mul_assoc, R_mul_inv h.odd, mul_one]

inductive QuotientWidth where
  | w8 | w16 | w32 | w64 | w128
  deriving DecidableEq

def QuotientWidth.bits : QuotientWidth → ℕ
  | .w8 => 8
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64
  | .w128 => 128

def fitsInteger (signed : Bool) (width : QuotientWidth) (n : ℤ) : Prop :=
  if signed then -(2 : ℤ) ^ (width.bits - 1) ≤ n ∧ n < (2 : ℤ) ^ (width.bits - 1)
  else 0 ≤ n ∧ n < (2 : ℤ) ^ width.bits

/-- The 0.8.0 small-integer adapters accept their entire input types. The wider adapters
use canonical or centered canonical representatives. Pointer-sized types use their native width. -/
def checkedRange (p : ℕ) (signed : Bool) (width : QuotientWidth) (n : ℤ) : Bool :=
  match width with
  | .w8 | .w16 => true
  | .w32 | .w64 | .w128 =>
    if signed then decide (-(↑(p / 2) : ℤ) ≤ n ∧ n ≤ (↑(p / 2) : ℤ))
    else decide (0 ≤ n ∧ n < (p : ℤ))

/-- The unchecked 128-bit methods narrow to 64 bits. Other widths accept their full domain. -/
def uncheckedRange (signed : Bool) (width : QuotientWidth) (n : ℤ) : Prop :=
  fitsInteger signed (if width = .w128 then .w64 else width) n

def fromChecked (p : ℕ) (signed : Bool) (width : QuotientWidth) (n : ℤ) : Option ℕ :=
  if checkedRange p signed width n then some (fromInt p n) else none

theorem fromChecked_accepts_iff (p : ℕ) (signed : Bool) (width : QuotientWidth) (n : ℤ) :
    (∃ c, fromChecked p signed width n = some c) ↔ checkedRange p signed width n = true := by
  unfold fromChecked
  split <;> simp_all

theorem fromChecked_correct {p mu : ℕ} (h : Params p mu) {signed width n c}
    (hc : fromChecked p signed width n = some c) : c ∈ V p ∧ interp p c = (n : ZMod p) := by
  unfold fromChecked at hc
  split at hc
  · simp only [Option.some.injEq] at hc
    rw [← hc]
    exact (fromInt_correct h n).2
  · contradiction

def fromUnchecked (p : ℕ) {signed : Bool} {width : QuotientWidth} {n : ℤ}
    (_ : uncheckedRange signed width n) : ℕ :=
  fromInt p n

theorem fromUnchecked_correct {p mu : ℕ} (h : Params p mu) {signed width n}
    (hf : uncheckedRange signed width n) :
    fromUnchecked p hf ∈ V p ∧ interp p (fromUnchecked p hf) = (n : ZMod p) :=
  (fromInt_correct h n).2

def canonicalProg (p mu : ℕ) : Program where
  inputs := [.u32]
  body := ⟨.add .w32, [.imm 0, .imm 1]⟩ :: (mulProg p mu).body
  outputs := (mulProg p mu).outputs

theorem canonicalProg_correct {p mu a : ℕ} (h : Params p mu) (ha : a ∈ V p) :
    ∃ c, eval (canonicalProg p mu) [a] = some [c] ∧ c < p ∧ c = (interp p a).val := by
  have h1 : 1 ∈ V p := h.prime.one_lt
  have hp32 := h.lt
  change a < p at ha
  have ha32 : a < 2 ^ 32 := by omega
  have hEval : eval (canonicalProg p mu) [a] = eval (mulProg p mu) [a, 1] := by
    rw [eval, show inputsFit (canonicalProg p mu).inputs [a] = true by
      simp only [canonicalProg, inputsFit, Bool.and_true, decide_eq_true_eq]
      exact ha32]
    rw [eval, show inputsFit (mulProg p mu).inputs [a, 1] = true by
      simp only [mulProg, inputsFit, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨ha32, by decide⟩]
    have hprepend : (⟨.add .w32, [.imm 0, .imm 1]⟩ : Instr).eval [a] = some 1 := by
      rfl
    simp only [ite_true, canonicalProg, execBody, hprepend, List.cons_append, List.nil_append]
    have hbind : (some 1 >>= fun v => execBody [a, v] (mulProg p mu).body) =
        execBody [a, 1] (mulProg p mu).body :=
      Option.bind_some 1 (fun v => execBody [a, v] (mulProg p mu).body)
    rw [hbind]
  let c := montyRef p mu a 1
  have hc : c < p := montyRef_mem_V h ha h1
  refine ⟨c, hEval.trans (eval_mulProg ha32 (by decide)), hc, ?_⟩
  have hi : interp p c = interp p a * interp p 1 := interp_montyRef h ha h1
  have hR : (R : ZMod p)⁻¹ * (R : ZMod p) = 1 := by rw [mul_comm, R_mul_inv h.odd]
  have cancel (x : ℕ) : interp p x * (R : ZMod p) = (x : ZMod p) := by
    rw [interp, mul_assoc, hR, mul_one]
  have hcast : (c : ZMod p) = interp p a := by
    calc
      (c : ZMod p) = interp p c * (R : ZMod p) := (cancel c).symm
      _ = interp p a * (interp p 1 * (R : ZMod p)) := by rw [hi, mul_assoc]
      _ = interp p a := by rw [cancel, Nat.cast_one, mul_one]
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hc] using congrArg ZMod.val hcast

theorem canonical_widths {p mu a : ℕ} (h : Params p mu) (ha : a ∈ V p) :
    ∃ c, eval (canonicalProg p mu) [a] = some [c] ∧
      (UInt32.ofNat c).toNat = (interp p a).val ∧
      (UInt64.ofNat c).toNat = (interp p a).val := by
  obtain ⟨c, he, hlt, hc⟩ := canonicalProg_correct h ha
  have hp := h.lt
  have h32 : c < 2 ^ 32 := by omega
  have h64 : c < 2 ^ 64 := by omega
  exact ⟨c, he, (UInt32.toNat_ofNat_of_lt' h32).trans hc,
    (UInt64.toNat_ofNat_of_lt' h64).trans hc⟩

end StarkFieldGen.Monty
