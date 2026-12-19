namespace StarkFieldGen.IR.AVX2

abbrev Lanes32 := Fin 8 → BitVec 32
abbrev Lanes64 := Fin 4 → BitVec 64

def addEpi32 (a b : Lanes32) : Lanes32 := fun i => a i + b i
def subEpi32 (a b : Lanes32) : Lanes32 := fun i => a i - b i
def andSi256 (a b : Lanes32) : Lanes32 := fun i => a i &&& b i
def minEpu32 (a b : Lanes32) : Lanes32 := fun i => if (a i).ult (b i) then a i else b i

def signEpi32 (a b : Lanes32) : Lanes32 := fun i =>
  if (b i).toInt < 0 then -(a i) else if b i = 0 then 0 else a i

def srliEpi32 (count : Nat) (a : Lanes32) : Lanes32 := fun i => a i >>> count
def srliEpi64 (count : Nat) (a : Lanes64) : Lanes64 := fun i => a i >>> count
def slliEpi64 (count : Nat) (a : Lanes64) : Lanes64 := fun i => a i <<< count

def even (i : Fin 4) : Fin 8 := ⟨2 * i.val, by omega⟩
def odd (i : Fin 4) : Fin 8 := ⟨2 * i.val + 1, by omega⟩

def mulEpu32 (a b : Lanes32) : Lanes64 := fun i =>
  (a (even i)).zeroExtend 64 * (b (even i)).zeroExtend 64

def addEpi64 (a b : Lanes64) : Lanes64 := fun i => a i + b i
def subEpi64 (a b : Lanes64) : Lanes64 := fun i => a i - b i
def andEpi64 (a b : Lanes64) : Lanes64 := fun i => a i &&& b i
def andMask32 (a : Lanes64) : Lanes64 := andEpi64 a (fun _ => 0xffffffff)
def xorEpi64 (a b : Lanes64) : Lanes64 := fun i => a i ^^^ b i
def cmpgtEpi64 (a b : Lanes64) : Lanes64 := fun i =>
  if (b i).slt (a i) then -1 else 0

/-- AVX2 compares unsigned words by flipping their sign bits before the signed comparison. -/
def cmpltEpu64 (a b : Lanes64) : Lanes64 :=
  let sign : Lanes64 := fun _ => 0x8000000000000000
  cmpgtEpi64 (xorEpi64 b sign) (xorEpi64 a sign)

def carryEpu64 (a b : Lanes64) : Lanes64 := cmpltEpu64 (addEpi64 a b) a
def borrowEpu64 (a b : Lanes64) : Lanes64 := cmpltEpu64 a b

def mulEpi32 (a b : Lanes32) : Lanes64 := fun i =>
  (a (even i)).signExtend 64 * (b (even i)).signExtend 64

def movehdupPs (a : Lanes32) : Lanes32 := fun i =>
  a (odd ⟨i.val / 2, by omega⟩)

def blendEpi32 (mask : BitVec 8) (a b : Lanes32) : Lanes32 := fun i =>
  if mask.getLsbD i.val then b i else a i

def toLanes32 (a : Lanes64) : Lanes32 := fun i =>
  (a ⟨i.val / 2, by omega⟩).extractLsb' (32 * (i.val % 2)) 32

def toLanes64 (a : Lanes32) : Lanes64 := fun i =>
  ((a (odd i)).zeroExtend 64 <<< (32 : Nat)) ||| (a (even i)).zeroExtend 64

/-- Low and high 64-bit halves of four unsigned products. AVX2 multiplies
the low 32-bit words of each lane, so both cross terms are calculated separately. -/
def mulWideEpu64 (a b : Lanes64) : Lanes64 × Lanes64 :=
  let upperA := srliEpi64 32 a
  let upperB := srliEpi64 32 b
  let ll := mulEpu32 (toLanes32 a) (toLanes32 b)
  let lh := mulEpu32 (toLanes32 a) (toLanes32 upperB)
  let hl := mulEpu32 (toLanes32 upperA) (toLanes32 b)
  let hh := mulEpu32 (toLanes32 upperA) (toLanes32 upperB)
  let middle := addEpi64 (srliEpi64 32 ll) (addEpi64 (andMask32 lh) (andMask32 hl))
  (addEpi64 (andMask32 ll) (slliEpi64 32 middle),
   addEpi64 hh (addEpi64 (srliEpi64 32 lh)
     (addEpi64 (srliEpi64 32 hl) (srliEpi64 32 middle))))

-- Shifts by 32 within each 64-bit word, seen as pairs of 32-bit lanes.
def srliEpi64By32 (a : Lanes32) : Lanes32 := fun i =>
  if i.val % 2 = 0 then a (odd ⟨i.val / 2, by omega⟩) else 0

def slliEpi64By32 (a : Lanes32) : Lanes32 := fun i =>
  if i.val % 2 = 0 then 0 else a (even ⟨i.val / 2, by omega⟩)

def unpackloEpi64 (a b : Lanes32) : Lanes32 := fun i =>
  let j := Fin.ofNat 8 (4 * (i.val / 4) + i.val % 2)
  if i.val % 4 < 2 then a j else b j

def unpackhiEpi64 (a b : Lanes32) : Lanes32 := fun i =>
  let j := Fin.ofNat 8 (4 * (i.val / 4) + 2 + i.val % 2)
  if i.val % 4 < 2 then a j else b j

-- Immediate 0x21 takes the upper half of a and the lower half of b.
def permute2x128_21 (a b : Lanes32) : Lanes32 := fun i =>
  if i.val < 4 then a (Fin.ofNat 8 (i.val + 4)) else b (Fin.ofNat 8 (i.val - 4))

end StarkFieldGen.IR.AVX2
