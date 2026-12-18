import StarkFieldGen.IR.AVX2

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
  row "srli_epi64_31" a none (toLanes32 (srliEpi64 31 (toLanes64 a)))
  row "srli_epi64_32" a none (toLanes32 (srliEpi64 32 (toLanes64 a)))
  row "mul_epu32" a (some b) (toLanes32 (mulEpu32 a b))
  row "mul_epi32" a (some b) (toLanes32 (mulEpi32 a b))
  row "movehdup_ps" a none (movehdupPs a)
  row "blend_epi32_aa" a (some b) (blendEpi32 0xaa a b)
  row "blend_epi32_f0" a (some b) (blendEpi32 0xf0 a b)
  row "srli_epi64_32_lanes" a none (srliEpi64By32 a)
  row "slli_epi64_31" a none (toLanes32 (slliEpi64 31 (toLanes64 a)))
  row "slli_epi64_32" a none (slliEpi64By32 a)
  row "unpacklo_epi64" a (some b) (unpackloEpi64 a b)
  row "unpackhi_epi64" a (some b) (unpackhiEpi64 a b)
  row "permute2x128_21" a (some b) (permute2x128_21 a b)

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
  let mut seed : UInt32 := 0x7fa49da1
  for _ in [:256] do
    let (a, next) := randomLanes seed
    let (b, next') := randomLanes next
    cases a b
    seed := next'
