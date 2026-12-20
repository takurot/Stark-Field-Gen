/-!
# AVX-512 lane and mask semantics

Masks use one bit per destination lane. A masked-off arithmetic lane keeps the
corresponding source word. The variable two-input permutation takes its source
and lane from the low five index bits for 32-bit lanes or low four bits for 64-bit lanes.
-/

namespace StarkFieldGen.IR.AVX512

abbrev Lanes32 := Fin 16 → BitVec 32
abbrev Lanes64 := Fin 8 → BitVec 64
abbrev Mask32 := BitVec 16
abbrev Mask64 := BitVec 8

def addEpi32 (a b : Lanes32) : Lanes32 := fun i => a i + b i
def subEpi32 (a b : Lanes32) : Lanes32 := fun i => a i - b i
def andEpi32 (a b : Lanes32) : Lanes32 := fun i => a i &&& b i
def minEpu32 (a b : Lanes32) : Lanes32 := fun i => if (a i).ult (b i) then a i else b i
def srliEpi32 (imm : Nat) (a : Lanes32) : Lanes32 := fun i => a i >>> imm

def addEpi64 (a b : Lanes64) : Lanes64 := fun i => a i + b i
def subEpi64 (a b : Lanes64) : Lanes64 := fun i => a i - b i
def andEpi64 (a b : Lanes64) : Lanes64 := fun i => a i &&& b i
def mulloEpi64 (a b : Lanes64) : Lanes64 := fun i => a i * b i
def srliEpi64 (imm : Nat) (a : Lanes64) : Lanes64 := fun i => a i >>> imm
def slliEpi64 (imm : Nat) (a : Lanes64) : Lanes64 := fun i => a i <<< imm

def even (i : Fin 8) : Fin 16 := ⟨2 * i.val, by omega⟩
def odd (i : Fin 8) : Fin 16 := ⟨2 * i.val + 1, by omega⟩

def toLanes32 (a : Lanes64) : Lanes32 := fun i =>
  (a ⟨i.val / 2, by omega⟩).extractLsb' (32 * (i.val % 2)) 32

def toLanes64 (a : Lanes32) : Lanes64 := fun i => a (odd i) ++ a (even i)

def mulEpu32 (a b : Lanes32) : Lanes64 := fun i =>
  (a (even i)).zeroExtend 64 * (b (even i)).zeroExtend 64

def mulEpi32 (a b : Lanes32) : Lanes64 := fun i =>
  (a (even i)).signExtend 64 * (b (even i)).signExtend 64

def movehdupPs (a : Lanes32) : Lanes32 := fun i =>
  a (odd ⟨i.val / 2, by omega⟩)

def maskBlendEpi32 (k : Mask32) (a b : Lanes32) : Lanes32 :=
  fun i => if k.getLsbD i.val then b i else a i

def maskMoveLowDupPs (src : Lanes32) (k : Mask32) (a : Lanes32) : Lanes32 :=
  maskBlendEpi32 k src (fun i => a (even ⟨i.val / 2, by omega⟩))

def maskMoveHighDupPs (src : Lanes32) (k : Mask32) (a : Lanes32) : Lanes32 :=
  maskBlendEpi32 k src (movehdupPs a)

def maskAddEpi32 (src : Lanes32) (k : Mask32) (a b : Lanes32) : Lanes32 :=
  maskBlendEpi32 k src (addEpi32 a b)

def maskSubEpi32 (src : Lanes32) (k : Mask32) (a b : Lanes32) : Lanes32 :=
  maskBlendEpi32 k src (subEpi32 a b)

def maskAddEpi64 (src : Lanes64) (k : Mask64) (a b : Lanes64) : Lanes64 :=
  fun i => if k.getLsbD i.val then a i + b i else src i

def maskSubEpi64 (src : Lanes64) (k : Mask64) (a b : Lanes64) : Lanes64 :=
  fun i => if k.getLsbD i.val then a i - b i else src i

def maskOfFn {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

def cmpltEpu32Mask (a b : Lanes32) : Mask32 :=
  maskOfFn (fun i => (a i).ult (b i))

def cmpltEpu64Mask (a b : Lanes64) : Mask64 :=
  maskOfFn (fun i => (a i).ult (b i))

def cmpgeEpu64Mask (a b : Lanes64) : Mask64 :=
  maskOfFn (fun i => !(a i).ult (b i))

def testEpi32Mask (a b : Lanes32) : Mask32 :=
  maskOfFn (fun i => (a i &&& b i) != 0)

def testEpi64Mask (a b : Lanes64) : Mask64 :=
  maskOfFn (fun i => (a i &&& b i) != 0)

def permutex2varEpi32 (a index b : Lanes32) : Lanes32 := fun i =>
  let j := (index i).toNat
  (if j.testBit 4 then b else a) (Fin.ofNat 16 j)

def permutex2varEpi64 (a index b : Lanes64) : Lanes64 := fun i =>
  let j := (index i).toNat
  (if j.testBit 3 then b else a) (Fin.ofNat 8 j)

end StarkFieldGen.IR.AVX512
