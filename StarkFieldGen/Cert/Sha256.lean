/-!
# SHA-256

FIPS 180-4 SHA-256 over `ByteArray`. The manifest uses it for IR digests and the hash of the
verification inputs. It runs only in the `manifest` executable and never in a proof, so it is
part of the runtime TCB (SPEC §4.2), checked against the NIST example vectors below.
-/

namespace StarkFieldGen.Sha256

private def k : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def h0 : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- Appends `0x80`, zeros up to 56 mod 64 bytes, and the bit length as a big-endian `u64`. -/
private def pad (msg : ByteArray) : ByteArray := Id.run do
  let mut out := msg.push 0x80
  for _ in [0:(119 - msg.size % 64) % 64] do
    out := out.push 0
  for i in [0:8] do
    out := out.push ((msg.size * 8) >>> (8 * (7 - i))).toUInt8
  return out

private def compress (h : Array UInt32) (m : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for t in [0:16] do
    let byte (i : Nat) : UInt32 := m[off + 4 * t + i]!.toUInt32
    w := w.push ((byte 0 <<< 24) ||| (byte 1 <<< 16) ||| (byte 2 <<< 8) ||| byte 3)
  for t in [16:64] do
    let s0 := rotr w[t - 15]! 7 ^^^ rotr w[t - 15]! 18 ^^^ (w[t - 15]! >>> 3)
    let s1 := rotr w[t - 2]! 17 ^^^ rotr w[t - 2]! 19 ^^^ (w[t - 2]! >>> 10)
    w := w.push (w[t - 16]! + s0 + w[t - 7]! + s1)
  let mut (a, b, c, d) := (h[0]!, h[1]!, h[2]!, h[3]!)
  let mut (e, f, g, hh) := (h[4]!, h[5]!, h[6]!, h[7]!)
  for t in [0:64] do
    let t1 := hh + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) +
      k[t]! + w[t]!
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    (hh, g, f, e) := (g, f, e, d + t1)
    (d, c, b, a) := (c, b, a, t1 + t2)
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g,
    h[7]! + hh]

def hash (msg : ByteArray) : ByteArray := Id.run do
  let m := pad msg
  let mut h := h0
  for i in [0:m.size / 64] do
    h := compress h m (64 * i)
  let mut out := ByteArray.emptyWithCapacity 32
  for x in h do
    for j in [0:4] do
      out := out.push (x >>> (8 * (3 - j)).toUInt32).toUInt8
  return out

/-- Lowercase hex of `bytes`, two digits per byte. -/
def toHex (bytes : ByteArray) : String :=
  bytes.foldl (init := "") fun s x =>
    (s.push (Nat.digitChar (x.toNat / 16))).push (Nat.digitChar (x.toNat % 16))

def hexDigest (msg : ByteArray) : String := toHex (hash msg)

private def aRepeat (n : Nat) : ByteArray := (String.ofList (List.replicate n 'a')).toUTF8

#guard hexDigest "".toUTF8 ==
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard hexDigest "abc".toUTF8 ==
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard hexDigest "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard hexDigest ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn" ++
    "hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu").toUTF8 ==
  "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"

/-! Lengths around the padding boundaries, against `shasum -a 256`. -/

#guard hexDigest (aRepeat 55) == "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"
#guard hexDigest (aRepeat 56) == "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"
#guard hexDigest (aRepeat 63) == "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34"
#guard hexDigest (aRepeat 64) == "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"
#guard hexDigest (aRepeat 65) == "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0"
#guard hexDigest (aRepeat 119) == "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb"
#guard hexDigest (aRepeat 120) == "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c"

end StarkFieldGen.Sha256
