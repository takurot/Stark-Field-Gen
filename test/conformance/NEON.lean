import StarkFieldGen.IR.NEON

open StarkFieldGen.IR.NEON

private def words (lanes : Lanes) : String :=
  String.intercalate "," ([0, 1, 2, 3].map (fun i => toString (lanes i).toNat))

private def emit (op a b c : String) (expected : Lanes) : IO Unit :=
  IO.println (String.intercalate "\t" [op, a, b, c, words expected])

private def vectors (a b c : Lanes) : IO Unit := do
  let lhs := words a
  let rhs := words b
  for (op, eval) in [
    ("vaddq_u32", vaddq_u32), ("vsubq_u32", vsubq_u32), ("vminq_u32", vminq_u32),
    ("vmulq_s32", vmulq_s32), ("vqdmulhq_s32", vqdmulhq_s32), ("vhsubq_s32", vhsubq_s32),
    ("vcltq_s32", vcltq_s32), ("vbicq_u32", vbicq_u32), ("vtstq_u32", vtstq_u32),
    ("vandq_u32", vandq_u32), ("vhaddq_u32", vhaddq_u32),
    ("vtrn1q_u32", vtrn1q_u32), ("vtrn2q_u32", vtrn2q_u32),
    ("vtrn1q_u64", vtrn1q_u64), ("vtrn2q_u64", vtrn2q_u64)
  ] do
    emit op lhs rhs "" (eval a b)
  emit "vmlsq_u32" lhs rhs (words c) (vmlsq_u32 a b c)
  emit "vceqzq_u32" lhs "" "" (vceqzq_u32 a)
  emit "vdupq_n_u32" (toString (a 0).toNat) "" "" (vdupq_n_u32 (a 0))

private def boundaries : Array UInt32 :=
  #[0, 1, 0x77ffffff, 0x78000000, 0x78000001, 0x7fffffff, 0x80000000, 0xffffffff]

private def edge (offset : Nat) : Lanes := fun i =>
  boundaries[(offset + i.val) % boundaries.size]!

private def nextWord (x : UInt32) : UInt32 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 17)
  x ^^^ (x <<< 5)

private def nextLanes (seed : UInt32) : Lanes × UInt32 :=
  let a := nextWord seed
  let b := nextWord a
  let c := nextWord b
  let d := nextWord c
  (fun i => (#[a, b, c, d] : Array UInt32)[i.val]!, d)

private def words64 (lanes : Lanes64) : String :=
  String.intercalate "," ([0, 1].map (fun i => toString (lanes i).toNat))

private def vectors64 (a b : Lanes64) : IO Unit := do
  let emit (op rhs : String) (expected : Lanes64) :=
    IO.println (String.intercalate "	" [op, words64 a, rhs, "", words64 expected])
  for (op, run) in [
    ("vaddq_u64", vaddq_u64), ("vsubq_u64", vsubq_u64), ("vandq_u64", vandq_u64),
    ("vcltq_u64", vcltq_u64), ("vtstq_u64", vtstq_u64),
    ("vtrn1q_words64", vtrn1q_words64), ("vtrn2q_words64", vtrn2q_words64)] do
    emit op (words64 b) (run a b)
  emit "vshrq_n_u64_1" "" (vshrq_n_u64 1 a)
  emit "vshrq_n_u64_32" "" (vshrq_n_u64 32 a)
  emit "vshlq_n_u64_32" "" (vshlq_n_u64 32 a)
  emit "vdupq_n_u64" "" (vdupq_n_u64 (a 0))
  emit "vmovn_u64" "" (fun i => (vmovn_u64 a i).zeroExtend 64)
  emit "vmull_u32" (words64 b) (vmull_u32 (vmovn_u64 a) (vmovn_u64 b))

private def edges64 : Array (BitVec 64) :=
  #[0, 1, 0xffffffff, 0x100000000, 0x8000000000000000, 0xffffffff00000000,
    0xffffffff00000001, 0xffffffffffffffff]

private def edge64 (offset : Nat) : Lanes64 :=
  fun i => edges64[(offset + i.val) % edges64.size]!

private def combine (a : Lanes) : Lanes64 := fun i =>
  let low := (a (Fin.ofNat 4 (2 * i.val))).toNat
  let high := (a (Fin.ofNat 4 (2 * i.val + 1))).toNat
  BitVec.ofNat 64 (low + high * 2 ^ 32)

def main : IO Unit := do
  for i in [:boundaries.size] do
    for j in [:boundaries.size] do
      vectors (edge i) (edge j) (edge (3 * i + j))
  for i in [:edges64.size] do
    for j in [:edges64.size] do
      vectors64 (edge64 i) (edge64 j)
  let mut seed := 0xe2a67511
  for _ in [:256] do
    let (a, s) := nextLanes seed
    let (b, s) := nextLanes s
    let (c, s) := nextLanes s
    vectors a b c
    vectors64 (combine a) (combine b)
    seed := s
