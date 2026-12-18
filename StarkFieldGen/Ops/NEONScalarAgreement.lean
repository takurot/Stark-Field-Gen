import StarkFieldGen.Ops.NEONMonty
import StarkFieldGen.Ops.MontyScalar

namespace StarkFieldGen.Monty.NEON

open IR
open IR.NEON

private theorem evalOfRegisters {prog : Program} {args regs : List Nat}
    (fits : inputsFit prog.inputs args = true)
    (body : execBody args prog.body = some regs) :
    eval prog args = prog.outputs.mapM (regs[·]?) := by
  rw [eval, fits]
  simp only [ite_true]
  rw [body]
  rfl

private theorem fitOne (a : UInt32) : inputsFit [.u32] [a.toNat] = true := by
  simp only [inputsFit, Bool.and_true, decide_eq_true_eq]
  exact a.toBitVec.isLt

private theorem fitTwo (a b : UInt32) : inputsFit [.u32, .u32] [a.toNat, b.toNat] = true := by
  simp only [inputsFit, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨a.toBitVec.isLt, b.toBitVec.isLt⟩

theorem add_matches_scalar {p mu : Nat} {a b : Lanes} (i : Fin 4)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) (hb : (b i).toNat ∈ V p) :
    eval (addProg p) [(a i).toNat, (b i).toNat] = some [(add p a b i).toNat] := by
  rw [evalOfRegisters (prog := addProg p) (fitTwo (a i) (b i)) (addProg_exact h ha hb),
    add_lane i h.lt ha.le hb.le]
  rfl

theorem sub_matches_scalar {p mu : Nat} {a b : Lanes} (i : Fin 4)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) (hb : (b i).toNat ∈ V p) :
    eval (subProg p) [(a i).toNat, (b i).toNat] = some [(sub p a b i).toNat] := by
  rw [evalOfRegisters (prog := subProg p) (fitTwo (a i) (b i)) (subProg_exact h ha hb),
    sub_lane i h.lt ha.le hb.le]
  rfl

theorem neg_matches_scalar {p mu : Nat} {a : Lanes} (i : Fin 4)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) :
    eval (negProg p) [(a i).toNat] = some [(neg p a i).toNat] := by
  rw [evalOfRegisters (prog := negProg p) (fitOne (a i)) (negProg_exact h ha), neg_lane i h.lt ha.le]
  rfl

theorem halve_matches_scalar {p mu : Nat} {a : Lanes} (i : Fin 4)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) :
    eval (halveProg p) [(a i).toNat] = some [(halve p a i).toNat] := by
  rw [evalOfRegisters (prog := halveProg p) (fitOne (a i)) (halveProg_exact h ha), halve_lane i h.lt ha.le]
  have hp := h.odd
  let x := (a i).toNat
  have hvalue :
      (if x % 2 = 0 then x / 2 else x / 2 + (p / 2 + 1)) =
        (x + (if x % 2 = 0 then 0 else p)) / 2 := by
    by_cases hlo : x % 2 = 0 <;> simp only [hlo, ite_true, ite_false] <;> omega
  exact congrArg (fun v => some [v]) hvalue

private theorem alignedDifference {c qp : Int}
    (h : c % 0x100000000 = qp % 0x100000000) :
    c - qp = 0x100000000 * ((c - qp) / 0x100000000) := by omega

private theorem outputAgreement {p c q qs d r out borrow : Int}
    (hd : c - qs * p = 0x100000000 * d)
    (hScalar : 0x100000000 * out + q * p = c + 0x100000000 * p * borrow)
    (hInsn : r = (if d < 0 then d + p else d))
    (hr : 0 ≤ r) (hrp : r < p) (ho : 0 ≤ out) (hop : out < p)
    (hSign : qs = q ∨ qs = q - 0x100000000) (hBorrow : borrow = 0 ∨ borrow = 1) :
    r = out := by
  rcases hBorrow with hbr | hbr <;> rcases hSign with hq | hq <;>
    rw [hbr] at hScalar <;> rw [hq] at hd <;>
    simp only [Int.mul_zero, Int.mul_one, Int.sub_mul] at hScalar hd <;>
    split at hInsn <;> omega

set_option maxRecDepth 2048 in
theorem mul_matches_scalar {p mu : Nat} {a b : Lanes} (i : Fin 4)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) (hb : (b i).toNat ∈ V p) :
    eval (mulProg p mu) [(a i).toNat, (b i).toNat] = some [(mul p mu a b i).toNat] := by
  let x := (a i).toNat
  let y := (b i).toNat
  let q := quotientWord mu a b i
  let tr := montyTrace p mu x y
  have ht : q.toNat = tr.t := (quotientWord_lane i).trans (montyTrace_t_eq h ha hb).symm
  have hmod := montyTrace_x_modEq_u (a := x) (b := y) h
  rw [montyTrace_x_eq h ha hb, montyTrace_u_eq h, ← ht] at hmod
  change (x * y) % 2 ^ 32 = (q.toNat * p) % 2 ^ 32 at hmod
  have hmod' : ((x : Int) * y) % 0x100000000 =
      ((q.toNat : Int) * p) % 0x100000000 := by
    exact_mod_cast hmod
  have hqmod : (signed q * p) % 0x100000000 = ((q.toNat : Int) * p) % 0x100000000 := by
    rw [Int.mul_emod, signed_mod, Int.emod_eq_of_lt (show (0 : Int) ≤ p by omega)
      (show (p : Int) < 0x100000000 from by have := h.lt; omega)]
  have hcongr := hmod'.trans hqmod.symm
  let diff := (x : Int) * y - signed q * p
  let d := diff / 0x100000000
  have hd : diff = 0x100000000 * d := alignedDifference hcongr
  obtain ⟨hout, hMul⟩ := mul_lane i h.lt ha hb hd
  have huidNat := montyTrace_identity h ha hb
  have huid : (0x100000000 : Int) * tr.out + tr.t * (p : Int) =
      (x : Int) * y + 0x100000000 * p * tr.borrow := by exact_mod_cast huidNat
  have hcanonical : tr.out < p := montyRef_mem_V h ha hb
  have hborrow : tr.borrow = 0 ∨ tr.borrow = 1 := by
    rw [montyTrace_borrow]
    split <;> simp
  have hsigned : signed q = (q.toNat : Int) ∨ signed q = (q.toNat : Int) - 0x100000000 := by
    rw [signedFormula]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hresult : ((mul p mu a b i).toNat : Int) = (tr.out : Int) := by
    rw [← ht] at huid
    have hbInt : (tr.borrow : Int) = 0 ∨ (tr.borrow : Int) = 1 := by exact_mod_cast hborrow
    exact outputAgreement hd huid hout (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hMul)
      (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hcanonical) hsigned hbInt
  have hx : x < 2 ^ 32 := (a i).toBitVec.isLt
  have hy : y < 2 ^ 32 := (b i).toBitVec.isLt
  change eval (mulProg p mu) [x, y] = _
  rw [eval_mulProg hx hy, Int.ofNat_inj.mp hresult]
  rfl

theorem square_matches_scalar {p mu : Nat} {a : Lanes} (i : Fin 4)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) :
    eval (squareProg p mu) [(a i).toNat] = some [(square p mu a i).toNat] := by
  have hfit : (a i).toNat < 2 ^ 32 := (a i).toBitVec.isLt
  rw [eval_squareProg p mu hfit]
  exact mul_matches_scalar i h ha ha

private theorem liftLane {p result : Nat} {value : ZMod p} {evaluated : Option (List Nat)}
    (agree : evaluated = some [result])
    (correct : ∃ c, evaluated = some [c] ∧ c ∈ V p ∧ interp p c = value) :
    result ∈ V p ∧ interp p result = value := by
  obtain ⟨c, hc, hv, hi⟩ := correct
  have heq : result = c := by simpa only [agree, Option.some.injEq, List.cons.injEq,
    and_true] using hc
  simpa only [heq] using And.intro hv hi

theorem add_correct {p mu : Nat} {a b : Lanes} (i : Fin 4)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) (hb : (b i).toNat ∈ V p) :
    let result := (add p a b i).toNat
    result ∈ V p ∧ interp p result = interp p (a i).toNat + interp p (b i).toNat :=
  liftLane (add_matches_scalar i h ha hb) (addProg_correct h ha hb)

theorem sub_correct {p mu : Nat} {a b : Lanes} (i : Fin 4)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) (hb : (b i).toNat ∈ V p) :
    let result := (sub p a b i).toNat
    result ∈ V p ∧ interp p result = interp p (a i).toNat - interp p (b i).toNat :=
  liftLane (sub_matches_scalar i h ha hb) (subProg_correct h ha hb)

theorem neg_correct {p mu : Nat} {a : Lanes} (i : Fin 4)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) :
    let result := (neg p a i).toNat
    result ∈ V p ∧ interp p result = -interp p (a i).toNat :=
  liftLane (neg_matches_scalar i h ha) (negProg_correct h ha)

theorem halve_correct {p mu : Nat} {a : Lanes} (i : Fin 4)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) :
    let result := (halve p a i).toNat
    result ∈ V p ∧ interp p result = interp p (a i).toNat * (2 : ZMod p)⁻¹ :=
  liftLane (halve_matches_scalar i h ha) (halveProg_div h ha)

theorem mul_correct {p mu : Nat} {a b : Lanes} (i : Fin 4)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) (hb : (b i).toNat ∈ V p) :
    let result := (mul p mu a b i).toNat
    result ∈ V p ∧ interp p result = interp p (a i).toNat * interp p (b i).toNat :=
  liftLane (mul_matches_scalar i h ha hb)
    ⟨_, eval_mulProg (a i).toBitVec.isLt (b i).toBitVec.isLt, montyRef_mem_V h ha hb, interp_montyRef h ha hb⟩

theorem square_correct {p mu : Nat} {a : Lanes} (i : Fin 4)
    (h : Params p mu) (ha : (a i).toNat ∈ V p) :
    let result := (square p mu a i).toNat
    result ∈ V p ∧ interp p result = interp p (a i).toNat * interp p (a i).toNat :=
  mul_correct i h ha ha

end StarkFieldGen.Monty.NEON
