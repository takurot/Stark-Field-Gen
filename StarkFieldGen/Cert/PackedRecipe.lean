import StarkFieldGen.Ops.AVX2ScalarAgreement
import StarkFieldGen.Ops.NEONScalarAgreement
import StarkFieldGen.Ops.Interleave
import StarkFieldGen.Ops.Mersenne31Packed
import StarkFieldGen.Ops.AVX512Field31
import StarkFieldGen.Ops.GoldilocksAVX2
import StarkFieldGen.Ops.GoldilocksAVX512
import StarkFieldGen.Ops.GoldilocksNEON

namespace StarkFieldGen

open IR Monty

inductive PackedRecipeKind where
  | add | sub | neg | mul | square | halve | interleave
  deriving DecidableEq, Repr

def PackedRecipeKind.name : PackedRecipeKind → String
  | .add => "add"
  | .sub => "sub"
  | .neg => "neg"
  | .mul => "mul"
  | .square => "square"
  | .halve => "halve"
  | .interleave => "interleave"

def PackedRecipeKind.avx2Instructions : PackedRecipeKind → List String
  | .add | .sub => ["add_epi32", "min_epu32", "sub_epi32"]
  | .neg => ["sign_epi32", "sub_epi32"]
  | .mul | .square => ["add_epi32", "blend_epi32_aa", "min_epu32", "movehdup_ps", "mul_epu32", "sub_epi32"]
  | .halve => ["add_epi32", "and_si256", "sign_epi32", "srli_epi32_1"]
  | .interleave => ["blend_epi32_aa", "blend_epi32_f0", "permute2x128_21", "slli_epi64_32",
      "srli_epi64_32_lanes", "unpackhi_epi64", "unpacklo_epi64"]

def PackedRecipeKind.neonInstructions : PackedRecipeKind → List String
  | .add | .sub => ["vaddq_u32", "vdupq_n_u32", "vminq_u32", "vsubq_u32"]
  | .neg => ["vbicq_u32", "vceqzq_u32", "vdupq_n_u32", "vsubq_u32"]
  | .mul | .square => ["vaddq_u32", "vdupq_n_u32", "vhsubq_s32", "vminq_u32", "vmulq_s32", "vqdmulhq_s32"]
  | .halve => ["vandq_u32", "vdupq_n_u32", "vhaddq_u32", "vtstq_u32"]
  | .interleave => ["vtrn1q_u32", "vtrn1q_u64", "vtrn2q_u32", "vtrn2q_u64"]

def PackedRecipeKind.mersenneAvx2Instructions : PackedRecipeKind → List String
  | .mul | .square => ["add_epi32", "and_si256", "blend_epi32_aa", "min_epu32",
      "movehdup_ps", "mul_epu32", "slli_epi64_31", "srli_epi64_31", "sub_epi32"]
  | kind => kind.avx2Instructions

def PackedRecipeKind.mersenneNeonInstructions : PackedRecipeKind → List String
  | .mul | .square => ["vdupq_n_u32", "vminq_u32", "vmlsq_u32",
      "vmulq_s32", "vqdmulhq_s32", "vsubq_u32"]
  | kind => kind.neonInstructions

def PackedRecipeKind.avx512Instructions : PackedRecipeKind → List String
  | .add | .sub => ["add_epi32", "min_epu32", "sub_epi32"]
  | .neg => ["mask_sub_epi32", "test_epi32_mask"]
  | .mul | .square => ["add_epi32", "mask_blend_epi32", "min_epu32", "movehdup_ps", "mul_epu32", "sub_epi32"]
  | .halve => ["mask_add_epi32", "srli_epi32_1", "test_epi32_mask"]
  | .interleave => ["permutex2var_epi32"]

def PackedRecipeKind.mersenneAvx512Instructions : PackedRecipeKind → List String
  | .mul | .square => ["add_epi32", "mask_movehdup_ps", "mask_moveldup_ps", "min_epu32",
      "movehdup_ps", "mul_epu32", "srli_epi32_1", "srli_epi64_31", "sub_epi32"]
  | kind => kind.avx512Instructions

def PackedRecipeKind.goldilocksAvx2Instructions : PackedRecipeKind → List String
  | .add => ["add_epi64", "and_si256", "cmpgt_epi64", "srli_epi64_32", "xor_epi64"]
  | .sub | .neg =>
    ["add_epi64", "and_si256", "cmpgt_epi64", "srli_epi64_32", "sub_epi64", "xor_epi64"]
  | .mul =>
    ["add_epi64", "and_si256", "cmpgt_epi64", "mul_epu32", "mul_wide_epu64_hi",
      "mul_wide_epu64_lo", "slli_epi64_32", "srli_epi64_32", "sub_epi64", "xor_epi64"]
  | .square =>
    ["add_epi64", "and_si256", "cmpgt_epi64", "mul_epu32", "slli_epi64_33",
      "srli_epi64_31", "srli_epi64_32", "srli_epi64_33", "sub_epi64", "xor_epi64"]
  | .halve => ["add_epi64", "and_si256", "cmpgt_epi64", "srli_epi64_1"]
  | .interleave => ["blend_epi32_f0", "permute2x128_21", "unpackhi_epi64", "unpacklo_epi64"]

def PackedRecipeKind.goldilocksNeonInstructions : PackedRecipeKind → List String
  | .add => ["vaddq_u64", "vandq_u64", "vcltq_u64", "vdupq_n_u64"]
  | .sub | .neg => ["vandq_u64", "vcltq_u64", "vdupq_n_u64", "vsubq_u64"]
  | .mul | .square => ["vaddq_u64", "vandq_u64", "vcltq_u64", "vdupq_n_u64",
      "vmovn_u64", "vmull_u32", "vshlq_n_u64_32", "vshrq_n_u64_32", "vsubq_u64"]
  | .halve => ["vaddq_u64", "vandq_u64", "vdupq_n_u64", "vshrq_n_u64_1", "vtstq_u64"]
  | .interleave => ["vtrn1q_words64", "vtrn2q_words64"]

def PackedRecipeKind.goldilocksAvx512Instructions : PackedRecipeKind → List String
  | .add => ["add_epi64", "cmpge_epu64_mask", "cmplt_epu64_mask", "mask_sub_epi64"]
  | .sub | .neg => ["cmpge_epu64_mask", "cmplt_epu64_mask", "mask_sub_epi64", "sub_epi64"]
  | .mul => ["add_epi64", "and_epi64", "cmplt_epu64_mask", "mask_add_epi64",
      "mask_sub_epi64", "movehdup_ps", "mul_epu32", "slli_epi64_32", "srli_epi64_32", "sub_epi64"]
  | .square => ["add_epi64", "cmplt_epu64_mask", "mask_add_epi64", "mask_sub_epi64",
      "movehdup_ps", "mul_epu32", "slli_epi64_33", "srli_epi64_31", "srli_epi64_32", "srli_epi64_33",
      "sub_epi64"]
  | .halve => ["mask_add_epi64", "srli_epi64_1", "test_epi64_mask"]
  | .interleave => ["permutex2var_epi64"]

structure PackedRecipe where
  kind : PackedRecipeKind
  p : ℕ
  mu : ℕ

private def PackedBinary {α : Type} {n : ℕ} (p : ℕ) (toNat : α → ℕ)
    (model : (Fin n → α) → (Fin n → α) → Fin n → α)
    (scalar : Program) (f : ZMod p → ZMod p → ZMod p) : Prop :=
  ∀ a b i, toNat (a i) ∈ V p → toNat (b i) ∈ V p →
    let r := toNat (model a b i)
    eval scalar [toNat (a i), toNat (b i)] = some [r] ∧
      r ∈ V p ∧ interp p r = f (interp p (toNat (a i))) (interp p (toNat (b i)))

private def PackedUnary {α : Type} {n : ℕ} (p : ℕ) (toNat : α → ℕ)
    (model : (Fin n → α) → Fin n → α) (scalar : Program) (f : ZMod p → ZMod p) : Prop :=
  ∀ a i, toNat (a i) ∈ V p →
    let r := toNat (model a i)
    eval scalar [toNat (a i)] = some [r] ∧ r ∈ V p ∧ interp p r = f (interp p (toNat (a i)))

private def PackedInterleave {α : Type} {n : ℕ} [NeZero n]
    (model : (Fin n → α) → (Fin n → α) → ℕ → Option ((Fin n → α) × (Fin n → α))) : Prop :=
  ∀ a b k,
    (Interleave.validBlock n k →
      model a b k = some (Interleave.reference k a b false, Interleave.reference k a b true)) ∧
    (¬Interleave.validBlock n k → model a b k = none)

def PackedRecipe.Avx2Correct (p : ℕ) (kind : PackedRecipeKind) (code : PackedRecipe) : Prop :=
  code.kind = kind ∧ code.p = p ∧
    match kind with
    | .add => PackedBinary p BitVec.toNat (Monty.AVX2.add code.p) (addProg p) (· + ·)
    | .sub => PackedBinary p BitVec.toNat (Monty.AVX2.sub code.p) (subProg p) (· - ·)
    | .neg => PackedUnary p BitVec.toNat (Monty.AVX2.neg code.p) (negProg p) (- ·)
    | .mul => PackedBinary p BitVec.toNat (Monty.AVX2.mul code.p code.mu) (mulProg p code.mu) (· * ·)
    | .square => PackedUnary p BitVec.toNat (Monty.AVX2.square code.p code.mu)
        (squareProg p code.mu) (· ^ (2 : ℕ))
    | .halve => PackedUnary p BitVec.toNat (Monty.AVX2.halve code.p) (halveProg p) (· * (2 : ZMod p)⁻¹)
    | .interleave => PackedInterleave Interleave.avx2

def PackedRecipe.NeonCorrect (p : ℕ) (kind : PackedRecipeKind) (code : PackedRecipe) : Prop :=
  code.kind = kind ∧ code.p = p ∧
    match kind with
    | .add => PackedBinary p UInt32.toNat (Monty.NEON.add code.p) (addProg p) (· + ·)
    | .sub => PackedBinary p UInt32.toNat (Monty.NEON.sub code.p) (subProg p) (· - ·)
    | .neg => PackedUnary p UInt32.toNat (Monty.NEON.neg code.p) (negProg p) (- ·)
    | .mul => PackedBinary p UInt32.toNat (Monty.NEON.mul code.p code.mu) (mulProg p code.mu) (· * ·)
    | .square => PackedUnary p UInt32.toNat (Monty.NEON.square code.p code.mu)
        (squareProg p code.mu) (· ^ (2 : ℕ))
    | .halve => PackedUnary p UInt32.toNat (Monty.NEON.halve code.p) (halveProg p) (· * (2 : ZMod p)⁻¹)
    | .interleave => PackedInterleave Interleave.neon

theorem avx2Recipe_correct {p mu : ℕ} (h : Params p mu) (kind : PackedRecipeKind) :
    PackedRecipe.Avx2Correct p kind ⟨kind, p, mu⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  cases kind with
  | add => exact fun _ _ i ha hb =>
      ⟨Monty.AVX2.add_matches_scalar i h ha hb, Monty.AVX2.add_correct i h ha hb⟩
  | sub => exact fun _ _ i ha hb =>
      ⟨Monty.AVX2.sub_matches_scalar i h ha hb, Monty.AVX2.sub_correct i h ha hb⟩
  | neg => exact fun _ i ha =>
      ⟨Monty.AVX2.neg_matches_scalar i h ha, Monty.AVX2.neg_correct i h ha⟩
  | mul => exact fun _ _ i ha hb =>
      ⟨Monty.AVX2.mul_matches_scalar i h ha hb, Monty.AVX2.mul_correct i h ha hb⟩
  | square =>
    intro a i ha
    refine ⟨Monty.AVX2.square_matches_scalar i h ha, ?_⟩
    simpa only [pow_two] using (Monty.AVX2.square_correct i h ha)
  | halve => exact fun _ i ha =>
      ⟨Monty.AVX2.halve_matches_scalar i h ha, Monty.AVX2.halve_correct i h ha⟩
  | interleave =>
    intro a b k
    refine ⟨Interleave.avx2_correct a b, ?_⟩
    intro invalid
    unfold Interleave.avx2
    split <;> first | rfl | exact (invalid (by unfold Interleave.validBlock; decide)).elim

theorem neonRecipe_correct {p mu : ℕ} (h : Params p mu) (kind : PackedRecipeKind) :
    PackedRecipe.NeonCorrect p kind ⟨kind, p, mu⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  cases kind with
  | add => exact fun _ _ i ha hb =>
      ⟨Monty.NEON.add_matches_scalar i h ha hb, Monty.NEON.add_correct i h ha hb⟩
  | sub => exact fun _ _ i ha hb =>
      ⟨Monty.NEON.sub_matches_scalar i h ha hb, Monty.NEON.sub_correct i h ha hb⟩
  | neg => exact fun _ i ha =>
      ⟨Monty.NEON.neg_matches_scalar i h ha, Monty.NEON.neg_correct i h ha⟩
  | mul => exact fun _ _ i ha hb =>
      ⟨Monty.NEON.mul_matches_scalar i h ha hb, Monty.NEON.mul_correct i h ha hb⟩
  | square =>
    intro a i ha
    refine ⟨Monty.NEON.square_matches_scalar i h ha, ?_⟩
    simpa only [pow_two] using (Monty.NEON.square_correct i h ha)
  | halve => exact fun _ i ha =>
      ⟨Monty.NEON.halve_matches_scalar i h ha, Monty.NEON.halve_correct i h ha⟩
  | interleave =>
    intro a b k
    refine ⟨Interleave.neon_correct a b, ?_⟩
    intro invalid
    unfold Interleave.neon
    split <;> first | rfl | exact (invalid (by unfold Interleave.validBlock; decide)).elim

private def MersenneBinary {α : Type} {n : ℕ} (toNat : α → ℕ)
    (model : (Fin n → α) → (Fin n → α) → Fin n → α) (scalar : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b i, toNat (a i) ∈ Mersenne31.V → toNat (b i) ∈ Mersenne31.V →
    Mersenne31.Equivalent (toNat (model a b i)) (scalar (toNat (a i)) (toNat (b i)))

private def MersenneUnary {α : Type} {n : ℕ} (toNat : α → ℕ)
    (model : (Fin n → α) → Fin n → α) (scalar : ℕ → ℕ) : Prop :=
  ∀ a i, toNat (a i) ∈ Mersenne31.V →
    Mersenne31.Equivalent (toNat (model a i)) (scalar (toNat (a i)))

def mersenneAvx2Correct : PackedRecipeKind → Prop
  | .add => MersenneBinary BitVec.toNat Mersenne31.AVX2.add Mersenne31.add
  | .sub => MersenneBinary BitVec.toNat Mersenne31.AVX2.sub Mersenne31.sub
  | .neg => MersenneUnary BitVec.toNat Mersenne31.AVX2.neg Mersenne31.neg
  | .mul => ∀ a b i, (∀ j, (a j).toNat ∈ Mersenne31.V) → (b i).toNat ∈ Mersenne31.V →
    Mersenne31.Equivalent (Mersenne31.AVX2.mul a b i).toNat
      (Mersenne31.mul (a i).toNat (b i).toNat)
  | .square => ∀ a i, (∀ j, (a j).toNat ∈ Mersenne31.V) →
    Mersenne31.Equivalent (Mersenne31.AVX2.square a i).toNat (Mersenne31.square (a i).toNat)
  | .halve => MersenneUnary BitVec.toNat Mersenne31.AVX2.halve Mersenne31.halve
  | .interleave => PackedInterleave Interleave.avx2

theorem mersenneAvx2_correct : ∀ kind, mersenneAvx2Correct kind
  | .add => Mersenne31.AVX2.add_equivalent
  | .sub => Mersenne31.AVX2.sub_equivalent
  | .neg => Mersenne31.AVX2.neg_equivalent
  | .mul => Mersenne31.AVX2.mul_equivalent
  | .square => Mersenne31.AVX2.square_equivalent
  | .halve => Mersenne31.AVX2.halve_equivalent
  | .interleave => by
    intro a b k
    refine ⟨Interleave.avx2_correct a b, ?_⟩
    intro invalid
    unfold Interleave.avx2
    split <;> first | rfl | exact (invalid (by unfold Interleave.validBlock; decide)).elim

def mersenneNeonCorrect : PackedRecipeKind → Prop
  | .add => MersenneBinary UInt32.toNat Mersenne31.NEON.add Mersenne31.add
  | .sub => MersenneBinary UInt32.toNat Mersenne31.NEON.sub Mersenne31.sub
  | .neg => MersenneUnary UInt32.toNat Mersenne31.NEON.neg Mersenne31.neg
  | .mul => MersenneBinary UInt32.toNat Mersenne31.NEON.mul Mersenne31.mul
  | .square => MersenneUnary UInt32.toNat Mersenne31.NEON.square Mersenne31.square
  | .halve => MersenneUnary UInt32.toNat Mersenne31.NEON.halve Mersenne31.halve
  | .interleave => PackedInterleave Interleave.neon

theorem mersenneNeon_correct : ∀ kind, mersenneNeonCorrect kind
  | .add => Mersenne31.NEON.add_equivalent
  | .sub => Mersenne31.NEON.sub_equivalent
  | .neg => Mersenne31.NEON.neg_equivalent
  | .mul => Mersenne31.NEON.mul_equivalent
  | .square => Mersenne31.NEON.square_equivalent
  | .halve => Mersenne31.NEON.halve_equivalent
  | .interleave => by
    intro a b k
    refine ⟨Interleave.neon_correct a b, ?_⟩
    intro invalid
    unfold Interleave.neon
    split <;> first | rfl | exact (invalid (by unfold Interleave.validBlock; decide)).elim

def PackedRecipe.Avx512Correct (p : ℕ) (kind : PackedRecipeKind) (code : PackedRecipe) : Prop :=
  code.kind = kind ∧ code.p = p ∧
    match kind with
    | .add => PackedBinary p BitVec.toNat (AVX512Field31.add p) (addProg p) (· + ·)
    | .sub => PackedBinary p BitVec.toNat (AVX512Field31.sub p) (subProg p) (· - ·)
    | .neg => PackedUnary p BitVec.toNat (AVX512Field31.neg p) (negProg p) (- ·)
    | .mul => PackedBinary p BitVec.toNat (AVX512Field31.montyMul p code.mu) (mulProg p code.mu) (· * ·)
    | .square => PackedUnary p BitVec.toNat (AVX512Field31.montySquare p code.mu)
        (squareProg p code.mu) (· ^ (2 : ℕ))
    | .halve => PackedUnary p BitVec.toNat (AVX512Field31.halve p) (halveProg p) (· * (2 : ZMod p)⁻¹)
    | .interleave => PackedInterleave AVX512Field31.interleave

theorem avx512Recipe_correct {p mu : ℕ} (h : Params p mu) (kind : PackedRecipeKind) :
    PackedRecipe.Avx512Correct p kind ⟨kind, p, mu⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  cases kind with
  | add =>
    intro a b i ha hb
    rw [AVX512Field31.add_lane]
    exact (avx2Recipe_correct h .add).2.2 (fun _ => a i) (fun _ => b i) 0 ha hb
  | sub =>
    intro a b i ha hb
    rw [AVX512Field31.sub_lane]
    exact (avx2Recipe_correct h .sub).2.2 (fun _ => a i) (fun _ => b i) 0 ha hb
  | neg =>
    intro a i ha
    have hword := (avx2Recipe_correct h .neg).2.2 (fun _ => a i) 0 ha
    rw [Monty.AVX2.neg_lane (a := fun _ => a i) 0 h.lt (le_of_lt ha)] at hword
    rwa [AVX512Field31.neg_lane i h.lt (le_of_lt ha)]
  | mul =>
    intro a b i ha hb
    obtain ⟨upper, j, rfl⟩ := AVX512Field31.everyLane i
    have hw := congrArg (fun lanes : IR.AVX2.Lanes32 => (lanes j).toNat)
      (AVX512Field31.montyMul_half p mu a b upper)
    change (AVX512Field31.montyMul p mu a b (AVX512Field31.join32 upper j)).toNat = _ at hw
    dsimp only
    rw [hw]
    exact (avx2Recipe_correct h .mul).2.2 (AVX512Field31.half32 upper a)
      (AVX512Field31.half32 upper b) j ha hb
  | square =>
    intro a i ha
    obtain ⟨upper, j, rfl⟩ := AVX512Field31.everyLane i
    have hw := congrArg (fun lanes : IR.AVX2.Lanes32 => (lanes j).toNat)
      (AVX512Field31.montyMul_half p mu a a upper)
    change (AVX512Field31.montySquare p mu a (AVX512Field31.join32 upper j)).toNat = _ at hw
    dsimp only
    rw [hw]
    exact (avx2Recipe_correct h .square).2.2 (AVX512Field31.half32 upper a) j ha
  | halve =>
    intro a i ha
    have hword := (avx2Recipe_correct h .halve).2.2 (fun _ => a i) 0 ha
    rw [Monty.AVX2.halve_lane (a := fun _ => a i) 0 h.lt (le_of_lt ha)] at hword
    rwa [AVX512Field31.halve_lane i h.lt (le_of_lt ha)]
  | interleave =>
    exact AVX512Field31.interleave_correct

def mersenneAvx512Correct : PackedRecipeKind → Prop
  | .add => MersenneBinary BitVec.toNat (AVX512Field31.add Mersenne31.p) Mersenne31.add
  | .sub => MersenneBinary BitVec.toNat (AVX512Field31.sub Mersenne31.p) Mersenne31.sub
  | .neg => MersenneUnary BitVec.toNat (AVX512Field31.neg Mersenne31.p) Mersenne31.neg
  | .mul => ∀ a b i, (∀ j, (a j).toNat ∈ Mersenne31.V) → (b i).toNat ∈ Mersenne31.V →
    Mersenne31.Equivalent (AVX512Field31.mersenneMul a b i).toNat
      (Mersenne31.mul (a i).toNat (b i).toNat)
  | .square => ∀ a i, (∀ j, (a j).toNat ∈ Mersenne31.V) →
    Mersenne31.Equivalent (AVX512Field31.mersenneSquare a i).toNat
      (Mersenne31.square (a i).toNat)
  | .halve => MersenneUnary BitVec.toNat (AVX512Field31.halve Mersenne31.p) Mersenne31.halve
  | .interleave => PackedInterleave AVX512Field31.interleave

theorem mersenneAvx512_correct : ∀ kind, mersenneAvx512Correct kind
  | .add => fun a b i ha hb => by
    rw [AVX512Field31.add_lane]
    exact Mersenne31.AVX2.add_equivalent (fun _ => a i) (fun _ => b i) 0 ha hb
  | .sub => fun a b i ha hb => by
    rw [AVX512Field31.sub_lane]
    exact Mersenne31.AVX2.sub_equivalent (fun _ => a i) (fun _ => b i) 0 ha hb
  | .neg => fun a i ha => by
    have hword := Mersenne31.AVX2.neg_equivalent (fun _ => a i) 0 ha
    rw [Mersenne31.AVX2.neg, Monty.AVX2.neg_lane 0 (by decide) (Mersenne31.le_modulus ha)] at hword
    rwa [AVX512Field31.neg_lane i (by decide) (Mersenne31.le_modulus ha)]
  | .mul => fun a b i ha hb => by
    obtain ⟨upper, j, rfl⟩ := AVX512Field31.everyLane i
    change Mersenne31.Equivalent
      (AVX512Field31.half32 upper (AVX512Field31.mersenneMul a b) j).toNat _
    rw [AVX512Field31.mersenneMul_half _ _ _ ha]
    exact Mersenne31.AVX2.mul_equivalent (AVX512Field31.half32 upper a)
      (AVX512Field31.half32 upper b) j (fun k => ha (AVX512Field31.join32 upper k)) hb
  | .square => fun a i ha => by
    obtain ⟨upper, j, rfl⟩ := AVX512Field31.everyLane i
    change Mersenne31.Equivalent
      (AVX512Field31.half32 upper (AVX512Field31.mersenneMul a a) j).toNat _
    rw [AVX512Field31.mersenneMul_half _ _ _ ha]
    exact Mersenne31.AVX2.square_equivalent (AVX512Field31.half32 upper a) j
      (fun k => ha (AVX512Field31.join32 upper k))
  | .halve => fun a i ha => by
    have hword := Mersenne31.AVX2.halve_equivalent (fun _ => a i) 0 ha
    rw [Mersenne31.AVX2.halve, Monty.AVX2.halve_lane 0 (by decide) (Mersenne31.le_modulus ha)] at hword
    rwa [AVX512Field31.halve_lane i (by decide) (Mersenne31.le_modulus ha)]
  | .interleave => AVX512Field31.interleave_correct

private def GoldilocksBinary {n : ℕ} (model : (Fin n → BitVec 64) → (Fin n → BitVec 64) → Fin n → BitVec 64)
    (scalar : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b i, Goldilocks.AVX2.Equivalent (model a b i).toNat (scalar (a i).toNat (b i).toNat)

private def GoldilocksUnary {n : ℕ} (model : (Fin n → BitVec 64) → Fin n → BitVec 64)
    (scalar : ℕ → ℕ) : Prop :=
  ∀ a i, Goldilocks.AVX2.Equivalent (model a i).toNat (scalar (a i).toNat)

def goldilocksAvx2Correct : PackedRecipeKind → Prop
  | .add => GoldilocksBinary Goldilocks.AVX2.addShifted Goldilocks.add
  | .sub => GoldilocksBinary Goldilocks.AVX2.subShifted Goldilocks.sub
  | .neg => GoldilocksUnary Goldilocks.AVX2.negShifted Goldilocks.neg
  | .mul => GoldilocksBinary Goldilocks.AVX2.mulShifted Goldilocks.mul
  | .square => GoldilocksUnary Goldilocks.AVX2.squareShifted Goldilocks.square
  | .halve => GoldilocksUnary Goldilocks.AVX2.halve Goldilocks.halve
  | .interleave => PackedInterleave Goldilocks.AVX2.interleave

theorem goldilocksAvx2_correct : ∀ kind, goldilocksAvx2Correct kind
  | .add => Goldilocks.AVX2.addShifted_equivalent
  | .sub => Goldilocks.AVX2.subShifted_equivalent
  | .neg => Goldilocks.AVX2.negShifted_equivalent
  | .mul => Goldilocks.AVX2.mulShifted_equivalent
  | .square => Goldilocks.AVX2.squareShifted_equivalent
  | .halve => Goldilocks.AVX2.halve_equivalent
  | .interleave => Goldilocks.AVX2.interleave_correct

def goldilocksNeonCorrect : PackedRecipeKind → Prop
  | .add => GoldilocksBinary Goldilocks.NEON.add Goldilocks.add
  | .sub => GoldilocksBinary Goldilocks.NEON.sub Goldilocks.sub
  | .neg => GoldilocksUnary Goldilocks.NEON.neg Goldilocks.neg
  | .mul => GoldilocksBinary Goldilocks.NEON.mul Goldilocks.mul
  | .square => GoldilocksUnary Goldilocks.NEON.square Goldilocks.square
  | .halve => GoldilocksUnary Goldilocks.NEON.halve Goldilocks.halve
  | .interleave => PackedInterleave Goldilocks.NEON.interleave

theorem goldilocksNeon_correct : ∀ kind, goldilocksNeonCorrect kind
  | .add => Goldilocks.NEON.add_equivalent
  | .sub => Goldilocks.NEON.sub_equivalent
  | .neg => Goldilocks.NEON.neg_equivalent
  | .mul => Goldilocks.NEON.mul_equivalent
  | .square => Goldilocks.NEON.square_equivalent
  | .halve => Goldilocks.NEON.halve_equivalent
  | .interleave => Goldilocks.NEON.interleave_correct

def goldilocksAvx512Correct : PackedRecipeKind → Prop
  | .add => GoldilocksBinary Goldilocks.AVX512.addCanonical Goldilocks.add
  | .sub => GoldilocksBinary Goldilocks.AVX512.subCanonical Goldilocks.sub
  | .neg => GoldilocksUnary Goldilocks.AVX512.negCanonical Goldilocks.neg
  | .mul => GoldilocksBinary Goldilocks.AVX512.mulOnce Goldilocks.mul
  | .square => GoldilocksUnary Goldilocks.AVX512.squareOnce Goldilocks.square
  | .halve => GoldilocksUnary Goldilocks.AVX512.halve Goldilocks.halve
  | .interleave => PackedInterleave Goldilocks.AVX512.interleave

theorem goldilocksAvx512_correct : ∀ kind, goldilocksAvx512Correct kind
  | .add => Goldilocks.AVX512.addCanonical_equivalent
  | .sub => Goldilocks.AVX512.subCanonical_equivalent
  | .neg => Goldilocks.AVX512.negCanonical_equivalent
  | .mul => Goldilocks.AVX512.mulOnce_equivalent
  | .square => Goldilocks.AVX512.squareOnce_equivalent
  | .halve => Goldilocks.AVX512.halve_equivalent
  | .interleave => Goldilocks.AVX512.interleave_correct

end StarkFieldGen
