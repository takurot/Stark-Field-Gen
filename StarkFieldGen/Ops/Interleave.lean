import StarkFieldGen.IR.AVX2
import StarkFieldGen.IR.NEON

namespace StarkFieldGen.Interleave

/-- Source input and lane for a block transpose. `true` selects the second input or output. -/
def source (width block : Nat) (second : Bool) (i : Nat) : Bool × Nat :=
  if block = width then (second, i)
  else ((i / block) % 2 = 1, (2 * (i / (2 * block)) + second.toNat) * block + i % block)

def reference {α : Type} {width : Nat} [NeZero width]
    (block : Nat) (a b : Fin width → α) (second : Bool) (i : Fin width) : α :=
  let (fromB, j) := source width block second i.val
  (if fromB then b else a) (Fin.ofNat width j)

def validBlock (width block : Nat) : Prop := 0 < block ∧ block ∣ width

open IR.AVX2 in
/-- AVX2 implementation in p3-field 0.8.0, specialized to the supported block lengths. -/
def avx2 (a b : IR.AVX2.Lanes32) : Nat → Option (IR.AVX2.Lanes32 × IR.AVX2.Lanes32)
  | 1 => some (blendEpi32 0xaa a (slliEpi64By32 b), blendEpi32 0xaa (srliEpi64By32 a) b)
  | 2 => some (unpackloEpi64 a b, unpackhiEpi64 a b)
  | 4 =>
    let t := permute2x128_21 a b
    some (blendEpi32 0xf0 a t, blendEpi32 0xf0 t b)
  | 8 => some (a, b)
  | _ => none

open IR.NEON in
/-- NEON implementation in p3-field 0.8.0, specialized to the supported block lengths. -/
def neon (a b : IR.NEON.Lanes) : Nat → Option (IR.NEON.Lanes × IR.NEON.Lanes)
  | 1 => some (vtrn1q_u32 a b, vtrn2q_u32 a b)
  | 2 => some (vtrn1q_u64 a b, vtrn2q_u64 a b)
  | 4 => some (a, b)
  | _ => none

private theorem avx2Blocks (k : Nat) (h : validBlock 8 k) :
    k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 := by
  have hk := Nat.le_of_dvd (by decide : 0 < 8) h.2
  have finite : ∀ i : Fin 9, 0 < i.val ∧ i.val ∣ 8 →
      i.val = 1 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 8 := by decide
  exact finite ⟨k, by omega⟩ h

private theorem neonBlocks (k : Nat) (h : validBlock 4 k) :
    k = 1 ∨ k = 2 ∨ k = 4 := by
  have hk := Nat.le_of_dvd (by decide : 0 < 4) h.2
  have finite : ∀ i : Fin 5, 0 < i.val ∧ i.val ∣ 4 →
      i.val = 1 ∨ i.val = 2 ∨ i.val = 4 := by decide
  exact finite ⟨k, by omega⟩ h

private theorem eightLanes (i : Fin 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 :=
  (by decide : ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) i

private theorem fourLanes (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i

theorem avx2_source_in_range {block : Nat} (h : validBlock 8 block) (second : Bool) (i : Fin 8) :
    (source 8 block second i.val).2 < 8 := by
  rcases avx2Blocks block h with rfl | rfl | rfl | rfl <;>
    cases second <;> rcases eightLanes i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem neon_source_in_range {block : Nat} (h : validBlock 4 block) (second : Bool) (i : Fin 4) :
    (source 4 block second i.val).2 < 4 := by
  rcases neonBlocks block h with rfl | rfl | rfl <;>
    cases second <;> rcases fourLanes i with rfl | rfl | rfl | rfl <;> decide

theorem avx2_correct (a b : IR.AVX2.Lanes32) {block : Nat} (h : validBlock 8 block) :
    avx2 a b block = some (reference block a b false, reference block a b true) := by
  rcases avx2Blocks block h with rfl | rfl | rfl | rfl <;>
    apply congrArg some <;> apply Prod.ext <;> funext i <;>
    rcases eightLanes i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem neon_correct (a b : IR.NEON.Lanes) {block : Nat} (h : validBlock 4 block) :
    neon a b block = some (reference block a b false, reference block a b true) := by
  rcases neonBlocks block h with rfl | rfl | rfl <;>
    apply congrArg some <;> apply Prod.ext <;> funext i <;>
    rcases fourLanes i with rfl | rfl | rfl | rfl <;> rfl

end StarkFieldGen.Interleave
