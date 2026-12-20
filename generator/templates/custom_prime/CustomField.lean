import StarkFieldGen.Cert.ManifestWriter
import StarkFieldGen.Field.CustomPrime

namespace StarkFieldGen.CustomField

open IR
set_option autoImplicit false

@WITNESS@

def p : Nat := @P@
def mu : Nat := @MU@
def twoAdicity : Nat := @ADICITY@

theorem customRange : 2 ^ 30 < p ∧ p < 2 ^ 31 ∧
    p ≠ 0x78000001 ∧ p ≠ 0x7f000001 ∧ p ≠ 0x7fffffff := by decide

instance primeFact : Fact (Nat.Prime p) := ⟨prime_@P@⟩

theorem params : Monty.Params p mu where
  prime := primeFact.out
  odd := by decide
  lt := customRange.2.1
  mu_lt := by decide
  mu_mul := by decide

theorem generator_order :
    orderOf (Monty.interp p (CustomPrime.encode p generator_@P@)) = p - 1 := by
  rw [CustomPrime.interp_encode params.odd]
  exact CustomPrime.generator_order witness_@P@ (by decide) (by decide)

theorem twoAdicGenerator_order (k : Nat) (hk : k ≤ twoAdicity) :
    orderOf (Monty.interp p (CustomPrime.twoAdicGenerator p generator_@P@ k)) = 2 ^ k := by
  apply CustomPrime.twoAdicGenerator_order witness_@P@ (by decide) (by decide) params.odd
  change 2 ^ k ∣ p - 1
  rw [show p - 1 = 2 ^ twoAdicity * @ODD_PART@ by decide]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hk) _

def constants : Lean.Json := Lean.Json.mkObj [
  ("zero", hexNat (CustomPrime.encode p 0)),
  ("one", hexNat (CustomPrime.encode p 1)),
  ("two", hexNat (CustomPrime.encode p 2)),
  ("negOne", hexNat (CustomPrime.encode p (p - 1))),
  ("generator", hexNat (CustomPrime.encode p generator_@P@)),
  ("twoAdicity", Lean.toJson twoAdicity),
  ("twoAdicGenerators", Lean.toJson ((List.range (twoAdicity + 1)).map
    (hexNat ∘ CustomPrime.twoAdicGenerator p generator_@P@)))]

open Monty

def mulCert : VerifiedOp p .monty .scalar .mul :=
  montyMulCert params (by decide) (by decide)

def addCert : VerifiedOp p .monty .scalar .add where
  params := ⟨mu, params⟩
  prog := addProg p
  spec := ⟨by decide, by decide, fun _ _ ha hb => addProg_correct params ha hb⟩

def subCert : VerifiedOp p .monty .scalar .sub where
  params := ⟨mu, params⟩
  prog := subProg p
  spec := ⟨by decide, by decide, fun _ _ ha hb => subProg_correct params ha hb⟩

def negCert : VerifiedOp p .monty .scalar .neg where
  params := ⟨mu, params⟩
  prog := negProg p
  spec := ⟨by decide, by decide, fun _ ha => negProg_correct params ha⟩

def doubleCert : VerifiedOp p .monty .scalar .double where
  params := ⟨mu, params⟩
  prog := doubleProg p
  spec := ⟨by decide, by decide, fun _ ha => doubleProg_correct params ha⟩

def squareCert : VerifiedOp p .monty .scalar .square where
  params := ⟨mu, params⟩
  prog := squareProg p mu
  spec := ⟨by decide, by decide, fun _ ha => squareProg_correct params ha⟩

def halveCert : VerifiedOp p .monty .scalar .halve where
  params := ⟨mu, params⟩
  prog := halveProg p
  spec := ⟨by decide, by decide, fun _ ha => halveProg_div params ha⟩

def canonicalCert : VerifiedOp p .monty .scalar .asCanonicalU32 where
  params := ⟨mu, params⟩
  prog := canonicalProg p mu
  spec := ⟨by decide, by decide, fun _ ha => canonicalProg_correct params ha⟩

def canonical64Cert := montyScalarCert params .asCanonicalU64
def expCert := montyScalarCert params .expU64
def inverseCert := montyScalarCert params .tryInverse
def fromIntCert := montyScalarCert params .fromInt
def fromCheckedCert := montyScalarCert params .fromChecked
def fromUncheckedCert := montyScalarCert params .fromUnchecked

def avx2AddCert := montyAVX2Cert params .add
def avx2SubCert := montyAVX2Cert params .sub
def avx2NegCert := montyAVX2Cert params .neg
def avx2MulCert := montyAVX2Cert params .mul
def avx2SquareCert := montyAVX2Cert params .square
def avx2HalveCert := montyAVX2Cert params .halve
def avx2InterleaveCert := montyAVX2Cert params .interleave

def avx512AddCert := montyAVX512Cert params .add
def avx512SubCert := montyAVX512Cert params .sub
def avx512NegCert := montyAVX512Cert params .neg
def avx512MulCert := montyAVX512Cert params .mul
def avx512SquareCert := montyAVX512Cert params .square
def avx512HalveCert := montyAVX512Cert params .halve
def avx512InterleaveCert := montyAVX512Cert params .interleave

def neonAddCert := montyNEONCert params .add
def neonSubCert := montyNEONCert params .sub
def neonNegCert := montyNEONCert params .neg
def neonMulCert := montyNEONCert params .mul
def neonSquareCert := montyNEONCert params .square
def neonHalveCert := montyNEONCert params .halve
def neonInterleaveCert := montyNEONCert params .interleave

def certs : List CertEntry := [
  cert% mulCert, cert% addCert, cert% subCert,
  cert% negCert, cert% doubleCert, cert% squareCert,
  cert% halveCert, cert% canonicalCert, cert% canonical64Cert,
  cert% expCert, cert% inverseCert, cert% fromIntCert,
  cert% fromCheckedCert, cert% fromUncheckedCert, cert% avx2AddCert,
  cert% avx2SubCert, cert% avx2NegCert, cert% avx2MulCert,
  cert% avx2SquareCert, cert% avx2HalveCert, cert% avx2InterleaveCert,
  cert% avx512AddCert, cert% avx512SubCert, cert% avx512NegCert,
  cert% avx512MulCert, cert% avx512SquareCert, cert% avx512HalveCert,
  cert% avx512InterleaveCert, cert% neonAddCert, cert% neonSubCert,
  cert% neonNegCert, cert% neonMulCert, cert% neonSquareCert,
  cert% neonHalveCert, cert% neonInterleaveCert]

end StarkFieldGen.CustomField
