namespace StarkFieldGen.IR.NEON

abbrev Lanes := Fin 4 → UInt32

def signed (x : UInt32) : Int :=
  let n : Int := x.toNat
  if n < 0x80000000 then n else n - 0x100000000

private def bits (x : Int) : UInt32 :=
  UInt32.ofNat (x % 0x100000000).toNat

private def mask (b : Bool) : UInt32 :=
  if b then 0xffffffff else 0

def vaddq_u32 (a b : Lanes) : Lanes := fun i => a i + b i

def vsubq_u32 (a b : Lanes) : Lanes := fun i => a i - b i

def vminq_u32 (a b : Lanes) : Lanes := fun i => min (a i) (b i)

def vmulq_s32 (a b : Lanes) : Lanes := fun i => a i * b i

def vqdmulhq_s32 (a b : Lanes) : Lanes := fun i =>
  let hi := (2 * signed (a i) * signed (b i)) / 0x100000000
  bits (min 0x7fffffff (max (-0x80000000) hi))

def vhsubq_s32 (a b : Lanes) : Lanes := fun i =>
  bits ((signed (a i) - signed (b i)) / 2)

def vcltq_s32 (a b : Lanes) : Lanes :=
  fun i => mask (decide (signed (a i) < signed (b i)))

def vmlsq_u32 (a b c : Lanes) : Lanes := fun i => a i - b i * c i

def vceqzq_u32 (a : Lanes) : Lanes := fun i => mask (a i == 0)

def vbicq_u32 (a b : Lanes) : Lanes := fun i => a i &&& ~~~(b i)

def vtstq_u32 (a b : Lanes) : Lanes := fun i => mask ((a i &&& b i) != 0)

def vandq_u32 (a b : Lanes) : Lanes := fun i => a i &&& b i

def vhaddq_u32 (a b : Lanes) : Lanes := fun i =>
  UInt32.ofNat (((a i).toNat + (b i).toNat) / 2)

def vdupq_n_u32 (x : UInt32) : Lanes := fun _ => x

def vtrn1q_u32 (a b : Lanes) : Lanes := fun i =>
  if i.val % 2 = 0 then a (Fin.ofNat 4 i.val) else b (Fin.ofNat 4 (i.val - 1))

def vtrn2q_u32 (a b : Lanes) : Lanes := fun i =>
  if i.val % 2 = 0 then a (Fin.ofNat 4 (i.val + 1)) else b i

def vtrn1q_u64 (a b : Lanes) : Lanes := fun i =>
  if i.val < 2 then a i else b (Fin.ofNat 4 (i.val - 2))

def vtrn2q_u64 (a b : Lanes) : Lanes := fun i =>
  if i.val < 2 then a (Fin.ofNat 4 (i.val + 2)) else b i

abbrev NarrowLanes := Fin 2 → BitVec 32
abbrev Lanes64 := Fin 2 → BitVec 64

def vdupq_n_u64 (n : BitVec 64) : Lanes64 := fun _ => n

def vaddq_u64 (a b : Lanes64) : Lanes64 := fun i => a i + b i

def vsubq_u64 (a b : Lanes64) : Lanes64 := fun i => a i - b i

def vandq_u64 (a b : Lanes64) : Lanes64 := fun i => a i &&& b i

def vcltq_u64 (a b : Lanes64) : Lanes64 := fun i => if (a i).ult (b i) then -1 else 0

def vtstq_u64 (a b : Lanes64) : Lanes64 := fun i => if a i &&& b i ≠ 0 then -1 else 0

def vshrq_n_u64 (shift : Nat) (a : Lanes64) : Lanes64 := fun i => a i >>> shift

def vshlq_n_u64 (shift : Nat) (a : Lanes64) : Lanes64 := fun i => a i <<< shift

def vmovn_u64 (a : Lanes64) : NarrowLanes := fun i => (a i).extractLsb' 0 32

def vmull_u32 (a b : NarrowLanes) : Lanes64 :=
  fun i => (a i).zeroExtend 64 * (b i).zeroExtend 64

def vtrn1q_words64 (a b : Lanes64) : Lanes64 := fun i => if i.val = 0 then a 0 else b 0

def vtrn2q_words64 (a b : Lanes64) : Lanes64 := fun i => if i.val = 0 then a 1 else b 1

example : vqdmulhq_s32 (fun _ => 0x80000000) (fun _ => 0x80000000) 0 =
    0x7fffffff := by decide

example : vhsubq_s32 (fun _ => 0) (fun _ => 1) 0 = 0xffffffff := by decide

example : vhaddq_u32 (fun _ => 0xffffffff) (fun _ => 0xffffffff) 0 =
    0xffffffff := by decide

end StarkFieldGen.IR.NEON
