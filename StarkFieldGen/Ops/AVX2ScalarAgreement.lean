import StarkFieldGen.Ops.AVX2Monty
import StarkFieldGen.Ops.MontyScalar

namespace StarkFieldGen.Monty.AVX2

open IR
open IR.AVX2

private theorem evalOfRegisters {prog : Program} {args regs : List Nat}
    (fits : inputsFit prog.inputs args = true)
    (body : execBody args prog.body = some regs) :
    eval prog args = prog.outputs.mapM (regs[·]?) := by
  rw [eval, fits]
  simp only [ite_true]
  rw [body]
  rfl

private theorem fitOne (a : BitVec 32) : inputsFit [.u32] [a.toNat] = true := by
  simp only [inputsFit, Bool.and_true, decide_eq_true_eq]
  exact a.isLt

private theorem fitTwo (a b : BitVec 32) : inputsFit [.u32, .u32] [a.toNat, b.toNat] = true := by
  simp only [inputsFit, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨a.isLt, b.isLt⟩

theorem add_matches_scalar {p mu : Nat} {a b : Lanes32} (i : Fin 8)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) (hb : (b i).toNat ∈ V p) :
    eval (addProg p) [(a i).toNat, (b i).toNat] = some [(add p a b i).toNat] := by
  rw [evalOfRegisters (prog := addProg p) (fitTwo (a i) (b i)) (addProg_exact h ha hb),
    add_lane i h.lt ha.le hb.le]
  rfl

theorem sub_matches_scalar {p mu : Nat} {a b : Lanes32} (i : Fin 8)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) (hb : (b i).toNat ∈ V p) :
    eval (subProg p) [(a i).toNat, (b i).toNat] = some [(sub p a b i).toNat] := by
  rw [evalOfRegisters (prog := subProg p) (fitTwo (a i) (b i)) (subProg_exact h ha hb),
    sub_lane i h.lt ha.le hb.le]
  rfl

theorem neg_matches_scalar {p mu : Nat} {a : Lanes32} (i : Fin 8)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) :
    eval (negProg p) [(a i).toNat] = some [(neg p a i).toNat] := by
  rw [evalOfRegisters (prog := negProg p) (fitOne (a i)) (negProg_exact h ha), neg_lane i h.lt ha.le]
  rfl

theorem halve_matches_scalar {p mu : Nat} {a : Lanes32} (i : Fin 8)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) :
    eval (halveProg p) [(a i).toNat] = some [(halve p a i).toNat] := by
  rw [evalOfRegisters (prog := halveProg p) (fitOne (a i)) (halveProg_exact h ha), halve_lane i h.lt ha.le]
  have hp := h.odd
  have half : (p + 1) / 2 = p / 2 + 1 := by omega
  rw [half]
  by_cases hlo : (a i).toNat % 2 = 0 <;> simp [halveProg, hlo]

theorem square_matches_scalar {p mu : Nat} {a : Lanes32} (i : Fin 8)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) :
    eval (squareProg p mu) [(a i).toNat] = some [(square p mu a i).toNat] := by
  rw [eval_squareProg p mu (a i).isLt]
  exact mul_matches_scalar i h ha ha

private theorem liftLane {p result : Nat} {value : ZMod p} {evaluated : Option (List Nat)}
    (agree : evaluated = some [result])
    (correct : ∃ c, evaluated = some [c] ∧ c ∈ V p ∧ interp p c = value) :
    result ∈ V p ∧ interp p result = value := by
  obtain ⟨c, hc, hv, hi⟩ := correct
  have heq : result = c := by simpa only [agree, Option.some.injEq, List.cons.injEq,
    and_true] using hc
  simpa only [heq] using And.intro hv hi

theorem add_correct {p mu : Nat} {a b : Lanes32} (i : Fin 8)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) (hb : (b i).toNat ∈ V p) :
    let result := (add p a b i).toNat
    result ∈ V p ∧ interp p result = interp p (a i).toNat + interp p (b i).toNat :=
  liftLane (add_matches_scalar i h ha hb) (addProg_correct h ha hb)

theorem sub_correct {p mu : Nat} {a b : Lanes32} (i : Fin 8)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) (hb : (b i).toNat ∈ V p) :
    let result := (sub p a b i).toNat
    result ∈ V p ∧ interp p result = interp p (a i).toNat - interp p (b i).toNat :=
  liftLane (sub_matches_scalar i h ha hb) (subProg_correct h ha hb)

theorem neg_correct {p mu : Nat} {a : Lanes32} (i : Fin 8)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) :
    let result := (neg p a i).toNat
    result ∈ V p ∧ interp p result = -interp p (a i).toNat :=
  liftLane (neg_matches_scalar i h ha) (negProg_correct h ha)

theorem halve_correct {p mu : Nat} {a : Lanes32} (i : Fin 8)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) :
    let result := (halve p a i).toNat
    result ∈ V p ∧ interp p result = interp p (a i).toNat * (2 : ZMod p)⁻¹ :=
  liftLane (halve_matches_scalar i h ha) (halveProg_div h ha)

theorem mul_correct {p mu : Nat} {a b : Lanes32} (i : Fin 8)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) (hb : (b i).toNat ∈ V p) :
    let result := (mul p mu a b i).toNat
    result ∈ V p ∧ interp p result = interp p (a i).toNat * interp p (b i).toNat :=
  liftLane (mul_matches_scalar i h ha hb)
    ⟨_, eval_mulProg (a i).isLt (b i).isLt, montyRef_mem_V h ha hb, interp_montyRef h ha hb⟩

theorem square_correct {p mu : Nat} {a : Lanes32} (i : Fin 8)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) :
    let result := (square p mu a i).toNat
    result ∈ V p ∧ interp p result = interp p (a i).toNat * interp p (a i).toNat :=
  mul_correct i h ha ha

end StarkFieldGen.Monty.AVX2
