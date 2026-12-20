import StarkFieldGen.IR.AVX2
import StarkFieldGen.IR.Semantics

open StarkFieldGen.IR.AVX2

private def csv (v : Lanes32) : String :=
  String.intercalate "," <| List.ofFn fun i => toString (v i).toNat

private def row (op : String) (a : Lanes32) (b : Option Lanes32) (expected : Lanes32) :
    IO Unit :=
  IO.println (String.intercalate "\t" [op, csv a, (b.map csv).getD "", "", csv expected])

private def cases (a b : Lanes32) : IO Unit := do
  row "add_epi32" a (some b) (addEpi32 a b)
  row "sub_epi32" a (some b) (subEpi32 a b)
  row "and_si256" a (some b) (andSi256 a b)
  row "min_epu32" a (some b) (minEpu32 a b)
  row "sign_epi32" a (some b) (signEpi32 a b)
  row "srli_epi32_1" a none (srliEpi32 1 a)
  row "srli_epi64_1" a none (toLanes32 (srliEpi64 1 (toLanes64 a)))
  row "srli_epi64_31" a none (toLanes32 (srliEpi64 31 (toLanes64 a)))
  row "srli_epi64_32" a none (toLanes32 (srliEpi64 32 (toLanes64 a)))
  row "srli_epi64_33" a none (toLanes32 (srliEpi64 33 (toLanes64 a)))
  row "mul_epu32" a (some b) (toLanes32 (mulEpu32 a b))
  row "mul_epi32" a (some b) (toLanes32 (mulEpi32 a b))
  row "movehdup_ps" a none (movehdupPs a)
  row "blend_epi32_aa" a (some b) (blendEpi32 0xaa a b)
  row "blend_epi32_f0" a (some b) (blendEpi32 0xf0 a b)
  row "srli_epi64_32_lanes" a none (srliEpi64By32 a)
  row "slli_epi64_31" a none (toLanes32 (slliEpi64 31 (toLanes64 a)))
  row "slli_epi64_32" a none (slliEpi64By32 a)
  row "slli_epi64_33" a none (toLanes32 (slliEpi64 33 (toLanes64 a)))
  row "unpacklo_epi64" a (some b) (unpackloEpi64 a b)
  row "unpackhi_epi64" a (some b) (unpackhiEpi64 a b)
  row "permute2x128_21" a (some b) (permute2x128_21 a b)

private def cases64 (a b : Lanes64) : IO Unit := do
  let emit op out := row op (toLanes32 a) (some (toLanes32 b)) (toLanes32 out)
  emit "add_epi64" (addEpi64 a b)
  emit "sub_epi64" (subEpi64 a b)
  emit "xor_epi64" (xorEpi64 a b)
  emit "cmpgt_epi64" (cmpgtEpi64 a b)
  emit "cmplt_epu64" (cmpltEpu64 a b)
  emit "carry_epu64" (carryEpu64 a b)
  emit "borrow_epu64" (borrowEpu64 a b)
  let product := mulWideEpu64 a b
  let scalar (op : StarkFieldGen.IR.Op) : Lanes64 := fun i =>
    BitVec.ofNat 64 ((op.apply [(a i).toNat, (b i).toNat]).getD 0)
  let lo := scalar (.mul .w64)
  let hi := scalar .mulHi64
  let carry := scalar .addCarry64
  let borrow := scalar .subBorrow64
  for i in List.finRange 4 do
    unless product.1 i == lo i && product.2 i == hi i &&
        carryEpu64 a b i == -(carry i) && borrowEpu64 a b i == -(borrow i) do
      throw (IO.userError s!"64-bit vector semantics disagree with scalar SimdIR at lane {i.val}")
  emit "mul_wide_epu64_lo" product.1
  emit "mul_wide_epu64_hi" product.2

private def edges64 : Vector (BitVec 64) 5 :=
  #v[0, 1, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff]

private def edges : Vector (BitVec 32) 5 := #v[0, 1, 0x7fffffff, 0x80000000, 0xffffffff]

private def sample (seed : UInt32) : UInt32 :=
  let x := seed ^^^ (seed <<< 13)
  let y := x ^^^ (x >>> 17)
  y ^^^ (y <<< 5)

private def randomLanes (seed : UInt32) : Lanes32 × UInt32 :=
  let words := (List.range 8).foldl (fun (s, words) _ =>
    let next := sample s
    (next, next.toNat :: words)) (seed, [])
  (fun i => BitVec.ofNat 32 (words.2[i.val]?.getD 0), words.1)

def main : IO Unit := do
  for x in [:edges.size] do
    for y in [:edges.size] do
      let a : Lanes32 := fun i => edges.get (Fin.ofNat 5 (x + i.val))
      let b : Lanes32 := fun i => edges.get (Fin.ofNat 5 (y + i.val))
      cases a b
      let a64 : Lanes64 := fun i => edges64.get (Fin.ofNat 5 (x + i.val))
      let b64 : Lanes64 := fun i => edges64.get (Fin.ofNat 5 (y + i.val))
      cases64 a64 b64
  let mut seed : UInt32 := 0x7fa49da1
  for _ in [:256] do
    let (a, next) := randomLanes seed
    let (b, next') := randomLanes next
    cases a b
    cases64 (toLanes64 a) (toLanes64 b)
    seed := next'
