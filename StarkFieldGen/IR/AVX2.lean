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
