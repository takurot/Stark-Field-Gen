import StarkFieldGen.IR.AVX512

open StarkFieldGen.IR.AVX512

private def csv (v : Lanes32) : String :=
  String.intercalate "," <| List.ofFn fun i => toString (v i).toNat

private def maskWords (n : Nat) : Lanes32 :=
  fun i => if i.val = 0 then BitVec.ofNat 32 n else 0

private def cases (a b c : Lanes32) : IO Unit := do
  let a64 := toLanes64 a
  let b64 := toLanes64 b
  let c64 := toLanes64 c
  let mask := (c 0).toNat % 65536
  let mask32 := BitVec.ofNat 16 mask
  let mask64 := BitVec.ofNat 8 mask
  let emit (op : String) (out : Lanes32) :=
    IO.println (String.intercalate "\t" [op, csv a, csv b, csv c, toString mask, csv out])
  emit "add_epi32" (addEpi32 a b)
  emit "sub_epi32" (subEpi32 a b)
  emit "and_epi32" (andEpi32 a b)
  emit "min_epu32" (minEpu32 a b)
  emit "srli_epi32_1" (srliEpi32 1 a)
  emit "add_epi64" (toLanes32 (addEpi64 a64 b64))
  emit "sub_epi64" (toLanes32 (subEpi64 a64 b64))
  emit "and_epi64" (toLanes32 (andEpi64 a64 b64))
  emit "mullo_epi64" (toLanes32 (mulloEpi64 a64 b64))
  emit "srli_epi64_1" (toLanes32 (srliEpi64 1 a64))
  emit "srli_epi64_31" (toLanes32 (srliEpi64 31 a64))
  emit "srli_epi64_32" (toLanes32 (srliEpi64 32 a64))
  emit "srli_epi64_33" (toLanes32 (srliEpi64 33 a64))
  emit "slli_epi64_31" (toLanes32 (slliEpi64 31 a64))
  emit "slli_epi64_32" (toLanes32 (slliEpi64 32 a64))
  emit "slli_epi64_33" (toLanes32 (slliEpi64 33 a64))
  emit "mul_epu32" (toLanes32 (mulEpu32 a b))
  emit "mul_epi32" (toLanes32 (mulEpi32 a b))
  emit "movehdup_ps" (movehdupPs a)
  emit "mask_movehdup_ps" (maskMoveHighDupPs a mask32 b)
  emit "mask_moveldup_ps" (maskMoveLowDupPs a mask32 b)
  emit "mask_blend_epi32" (maskBlendEpi32 mask32 a b)
  emit "mask_add_epi32" (maskAddEpi32 c mask32 a b)
  emit "mask_sub_epi32" (maskSubEpi32 c mask32 a b)
  emit "mask_add_epi64" (toLanes32 (maskAddEpi64 c64 mask64 a64 b64))
  emit "mask_sub_epi64" (toLanes32 (maskSubEpi64 c64 mask64 a64 b64))
  emit "cmplt_epu32_mask" (maskWords (cmpltEpu32Mask a b).toNat)
  emit "cmplt_epu64_mask" (maskWords (cmpltEpu64Mask a64 b64).toNat)
  emit "cmpge_epu64_mask" (maskWords (cmpgeEpu64Mask a64 b64).toNat)
  emit "test_epi32_mask" (maskWords (testEpi32Mask a b).toNat)
  emit "test_epi64_mask" (maskWords (testEpi64Mask a64 b64).toNat)
  emit "permutex2var_epi32" (permutex2varEpi32 a c b)
  emit "permutex2var_epi64" (toLanes32 (permutex2varEpi64 a64 c64 b64))

private def edges : Vector (BitVec 32) 5 := #v[0, 1, 0x7fffffff, 0x80000000, 0xffffffff]
private def edges64 : Vector (BitVec 64) 5 :=
  #v[0, 1, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff]

private def sample (seed : UInt32) : UInt32 :=
  let x := seed ^^^ (seed <<< 13)
  let y := x ^^^ (x >>> 17)
  y ^^^ (y <<< 5)

private def randomLanes (seed : UInt32) : Lanes32 × UInt32 :=
  let words := (List.range 16).foldl (fun (s, words) _ =>
    let next := sample s
    (next, next.toNat :: words)) (seed, [])
  (fun i => BitVec.ofNat 32 (words.2[i.val]?.getD 0), words.1)

def main : IO Unit := do
  for x in [:5] do
    for y in [:5] do
      let a : Lanes32 := fun i => edges.get (Fin.ofNat 5 (x + i.val))
      let b : Lanes32 := fun i => edges.get (Fin.ofNat 5 (y + i.val))
      cases a b (fun i => BitVec.ofNat 32 (i.val + 8))
      let a64 : Lanes64 := fun i => edges64.get (Fin.ofNat 5 (x + i.val))
      let b64 : Lanes64 := fun i => edges64.get (Fin.ofNat 5 (y + i.val))
      cases (toLanes32 a64) (toLanes32 b64) (fun i => if i.val = 0 then 0xffff else 0)
  let mut seed := 0x88f29351
  for _ in [:256] do
    let (a, next) := randomLanes seed
    let (b, next') := randomLanes next
    let (c, next'') := randomLanes next'
    cases a b c
    seed := next''
