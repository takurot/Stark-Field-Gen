import Lean.Elab.Term
import StarkFieldGen.Cert.Spec
import StarkFieldGen.Field.KoalaBear
import StarkFieldGen.Ops.MontyConvert
import StarkFieldGen.Ops.MontyScalar

/-!
# Typed certificates and the certificate registry

A `VerifiedOp p rep backend op` bundles a program with a proof of
`Required p rep backend op prog`, so it can only be built for the statement its indices fix
(SPEC §4.3). It also carries `RepParams rep p`, which constrains `p` and supplies the
constants the manifest records.

`allCerts` lists every certificate the manifest exports. Its entries are built by `cert% c`,
which records the resolved name of the constant `c` next to its value, so the declaration name
in the manifest is the one `axiomcheck` audits.
-/

namespace StarkFieldGen

open IR Monty

structure VerifiedOp (p : ℕ) (rep : Rep) (backend : Backend) (op : OpKind) where
  /-- The manifest records these as the entry's constants. -/
  params : RepParams rep p
  prog : CertifiedCode
  spec : Required p rep backend op prog

/-- A certificate with its indices packed, and the name of the constant that defines it. -/
structure CertEntry where
  declName : Lean.Name
  p : ℕ
  rep : Rep
  backend : Backend
  op : OpKind
  cert : VerifiedOp p rep backend op

open Lean Elab Term Meta in
/-- `cert% c` is the `CertEntry` for the certificate constant `c`. -/
elab "cert% " c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let ty ← inferType (← mkConstWithLevelParams n)
  unless ty.isAppOfArity ``VerifiedOp 4 do
    throwErrorAt c "`{n}` has type{indentExpr ty}\nwhich is not a `VerifiedOp`"
  return mkAppN (Lean.mkConst ``CertEntry.mk) (#[toExpr n] ++ ty.getAppArgs ++ #[Lean.mkConst n])

private def montyMulCert {p mu : ℕ} (params : Monty.Params p mu)
    (typed : wellTyped (mulProg p mu) = true)
    (sig : (mulProg p mu).sig? = some ([.u32, .u32], [.u32])) :
    VerifiedOp p .monty .scalar .mul where
  params := ⟨mu, params⟩
  prog := mulProg p mu
  spec := ⟨typed, sig, fun a b ha hb => by
    obtain ⟨c, hc, hV⟩ := mulProg_mem_V params ha hb
    obtain ⟨c', hc', hI⟩ := mulProg_interp params ha hb
    rw [hc] at hc'
    cases hc'
    exact ⟨c, hc, hV, hI⟩⟩

private def montyScalarCert {p mu : ℕ} (params : Monty.Params p mu) (kind : ScalarRecipeKind) :
    VerifiedOp p .monty .scalar (.scalarRecipe kind) where
  params := ⟨mu, params⟩
  prog := .scalarRecipe ⟨kind, p, mu⟩
  spec := scalarRecipe_correct params kind

private def montyAVX2Cert {p mu : ℕ} (params : Monty.Params p mu) (kind : PackedRecipeKind) :
    VerifiedOp p .monty .avx2 (.packedRecipe kind) where
  params := ⟨mu, params⟩
  prog := .avx2Recipe ⟨kind, p, mu⟩
  spec := avx2Recipe_correct params kind

private def montyAVX512Cert {p mu : ℕ} (params : Monty.Params p mu) (kind : PackedRecipeKind) :
    VerifiedOp p .monty .avx512 (.packedRecipe kind) where
  params := ⟨mu, params⟩
  prog := .avx512Recipe ⟨kind, p, mu⟩
  spec := avx512Recipe_correct params kind

private def montyNEONCert {p mu : ℕ} (params : Monty.Params p mu) (kind : PackedRecipeKind) :
    VerifiedOp p .monty .neon (.packedRecipe kind) where
  params := ⟨mu, params⟩
  prog := .neonRecipe ⟨kind, p, mu⟩
  spec := neonRecipe_correct params kind

namespace BabyBear

theorem mulProg_sig : (mulProg p mu).sig? = some ([.u32, .u32], [.u32]) := by decide

def mulCert : VerifiedOp p .monty .scalar .mul :=
  montyMulCert params mulProg_wellTyped mulProg_sig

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

end BabyBear

namespace KoalaBear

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

end KoalaBear

namespace Mersenne31

private def scalarCert (kind : ScalarKind) : VerifiedOp p .nonCanonical .scalar (.mersenneScalar kind) where
  params := ⟨Or.inl rfl⟩
  prog := .mersenneScalar kind
  spec := ⟨rfl, rfl, kind.correct⟩

def addCert := scalarCert .add
def subCert := scalarCert .sub
def negCert := scalarCert .neg
def doubleCert := scalarCert .double
def mulCert := scalarCert .mul
def squareCert := scalarCert .square
def halveCert := scalarCert .halve
def canonicalCert := scalarCert .asCanonicalU32
def canonical64Cert := scalarCert .asCanonicalU64
def expCert := scalarCert .expU64
def inverseCert := scalarCert .tryInverse
def fromIntCert := scalarCert .fromInt
def fromCheckedCert := scalarCert .fromChecked
def fromUncheckedCert := scalarCert .fromUnchecked

private def avx2Cert (kind : PackedRecipeKind) :
    VerifiedOp p .nonCanonical .avx2 (.mersennePacked kind) where
  params := ⟨Or.inl rfl⟩
  prog := .mersennePacked kind
  spec := ⟨rfl, rfl, mersenneAvx2_correct kind⟩

private def avx512Cert (kind : PackedRecipeKind) :
    VerifiedOp p .nonCanonical .avx512 (.mersennePacked kind) where
  params := ⟨Or.inl rfl⟩
  prog := .mersennePacked kind
  spec := ⟨rfl, rfl, mersenneAvx512_correct kind⟩

def avx2AddCert := avx2Cert .add
def avx2SubCert := avx2Cert .sub
def avx2NegCert := avx2Cert .neg
def avx2MulCert := avx2Cert .mul
def avx2SquareCert := avx2Cert .square
def avx2HalveCert := avx2Cert .halve
def avx2InterleaveCert := avx2Cert .interleave

def avx512AddCert := avx512Cert .add
def avx512SubCert := avx512Cert .sub
def avx512NegCert := avx512Cert .neg
def avx512MulCert := avx512Cert .mul
def avx512SquareCert := avx512Cert .square
def avx512HalveCert := avx512Cert .halve
def avx512InterleaveCert := avx512Cert .interleave

private def neonCert (kind : PackedRecipeKind) :
    VerifiedOp p .nonCanonical .neon (.mersennePacked kind) where
  params := ⟨Or.inl rfl⟩
  prog := .mersennePacked kind
  spec := ⟨rfl, rfl, mersenneNeon_correct kind⟩

def neonAddCert := neonCert .add
def neonSubCert := neonCert .sub
def neonNegCert := neonCert .neg
def neonMulCert := neonCert .mul
def neonSquareCert := neonCert .square
def neonHalveCert := neonCert .halve
def neonInterleaveCert := neonCert .interleave

end Mersenne31

namespace Goldilocks

private def scalarCert (kind : ScalarKind) : VerifiedOp p .nonCanonical .scalar (.goldilocksScalar kind) where
  params := ⟨Or.inr rfl⟩
  prog := .goldilocksScalar kind
  spec := ⟨rfl, rfl, kind.correct⟩

def addCert := scalarCert .add
def subCert := scalarCert .sub
def negCert := scalarCert .neg
def doubleCert := scalarCert .double
def mulCert := scalarCert .mul
def squareCert := scalarCert .square
def halveCert := scalarCert .halve
def canonical64Cert := scalarCert .asCanonicalU64
def expCert := scalarCert .expU64
def inverseCert := scalarCert .tryInverse
def fromIntCert := scalarCert .fromInt
def fromCheckedCert := scalarCert .fromChecked
def fromUncheckedCert := scalarCert .fromUnchecked

private def avx2Cert (kind : PackedRecipeKind) :
    VerifiedOp p .nonCanonical .avx2 (.goldilocksPacked kind) where
  params := ⟨Or.inr rfl⟩
  prog := .goldilocksPacked kind
  spec := ⟨rfl, rfl, goldilocksAvx2_correct kind⟩

def avx2AddCert := avx2Cert .add
def avx2SubCert := avx2Cert .sub
def avx2NegCert := avx2Cert .neg
def avx2MulCert := avx2Cert .mul
def avx2SquareCert := avx2Cert .square
def avx2HalveCert := avx2Cert .halve
def avx2InterleaveCert := avx2Cert .interleave

private def neonCert (kind : PackedRecipeKind) :
    VerifiedOp p .nonCanonical .neon (.goldilocksPacked kind) where
  params := ⟨Or.inr rfl⟩
  prog := .goldilocksPacked kind
  spec := ⟨rfl, rfl, goldilocksNeon_correct kind⟩

def neonAddCert := neonCert .add
def neonSubCert := neonCert .sub
def neonNegCert := neonCert .neg
def neonMulCert := neonCert .mul
def neonSquareCert := neonCert .square
def neonHalveCert := neonCert .halve
def neonInterleaveCert := neonCert .interleave

private def avx512Cert (kind : PackedRecipeKind) :
    VerifiedOp p .nonCanonical .avx512 (.goldilocksPacked kind) where
  params := ⟨Or.inr rfl⟩
  prog := .goldilocksPacked kind
  spec := ⟨rfl, rfl, goldilocksAvx512_correct kind⟩

def avx512AddCert := avx512Cert .add
def avx512SubCert := avx512Cert .sub
def avx512NegCert := avx512Cert .neg
def avx512MulCert := avx512Cert .mul
def avx512SquareCert := avx512Cert .square
def avx512HalveCert := avx512Cert .halve
def avx512InterleaveCert := avx512Cert .interleave

end Goldilocks

def phaseZeroCerts : List CertEntry := [cert% BabyBear.mulCert]

def allCerts : List CertEntry := [
  cert% BabyBear.addCert, cert% BabyBear.subCert, cert% BabyBear.negCert, cert% BabyBear.doubleCert,
  cert% BabyBear.mulCert, cert% BabyBear.squareCert, cert% BabyBear.halveCert,
  cert% BabyBear.canonicalCert, cert% BabyBear.canonical64Cert,
  cert% BabyBear.expCert, cert% BabyBear.inverseCert, cert% BabyBear.fromIntCert,
  cert% BabyBear.fromCheckedCert, cert% BabyBear.fromUncheckedCert,
  cert% BabyBear.avx512AddCert, cert% BabyBear.avx512SubCert,
  cert% BabyBear.avx512NegCert, cert% BabyBear.avx512MulCert,
  cert% BabyBear.avx512SquareCert, cert% BabyBear.avx512HalveCert,
  cert% BabyBear.avx512InterleaveCert,
  cert% BabyBear.avx2AddCert, cert% BabyBear.avx2SubCert,
  cert% BabyBear.avx2NegCert, cert% BabyBear.avx2MulCert,
  cert% BabyBear.avx2SquareCert, cert% BabyBear.avx2HalveCert,
  cert% BabyBear.avx2InterleaveCert, cert% BabyBear.neonAddCert,
  cert% BabyBear.neonSubCert, cert% BabyBear.neonNegCert,
  cert% BabyBear.neonMulCert, cert% BabyBear.neonSquareCert,
  cert% BabyBear.neonHalveCert, cert% BabyBear.neonInterleaveCert,
  cert% KoalaBear.addCert, cert% KoalaBear.subCert, cert% KoalaBear.negCert, cert% KoalaBear.doubleCert,
  cert% KoalaBear.mulCert, cert% KoalaBear.squareCert, cert% KoalaBear.halveCert,
  cert% KoalaBear.canonicalCert, cert% KoalaBear.canonical64Cert,
  cert% KoalaBear.expCert, cert% KoalaBear.inverseCert, cert% KoalaBear.fromIntCert,
  cert% KoalaBear.fromCheckedCert, cert% KoalaBear.fromUncheckedCert,
  cert% KoalaBear.avx512AddCert, cert% KoalaBear.avx512SubCert,
  cert% KoalaBear.avx512NegCert, cert% KoalaBear.avx512MulCert,
  cert% KoalaBear.avx512SquareCert, cert% KoalaBear.avx512HalveCert,
  cert% KoalaBear.avx512InterleaveCert,
  cert% KoalaBear.avx2AddCert, cert% KoalaBear.avx2SubCert,
  cert% KoalaBear.avx2NegCert, cert% KoalaBear.avx2MulCert,
  cert% KoalaBear.avx2SquareCert, cert% KoalaBear.avx2HalveCert,
  cert% KoalaBear.avx2InterleaveCert, cert% KoalaBear.neonAddCert,
  cert% KoalaBear.neonSubCert, cert% KoalaBear.neonNegCert,
  cert% KoalaBear.neonMulCert, cert% KoalaBear.neonSquareCert,
  cert% KoalaBear.neonHalveCert, cert% KoalaBear.neonInterleaveCert,
  cert% Mersenne31.addCert, cert% Mersenne31.subCert, cert% Mersenne31.negCert,
  cert% Mersenne31.doubleCert, cert% Mersenne31.mulCert, cert% Mersenne31.squareCert,
  cert% Mersenne31.halveCert, cert% Mersenne31.canonicalCert, cert% Mersenne31.canonical64Cert,
  cert% Mersenne31.expCert, cert% Mersenne31.inverseCert, cert% Mersenne31.fromIntCert,
  cert% Mersenne31.fromCheckedCert, cert% Mersenne31.fromUncheckedCert,
  cert% Mersenne31.avx512AddCert, cert% Mersenne31.avx512SubCert,
  cert% Mersenne31.avx512NegCert, cert% Mersenne31.avx512MulCert,
  cert% Mersenne31.avx512SquareCert, cert% Mersenne31.avx512HalveCert,
  cert% Mersenne31.avx512InterleaveCert,
  cert% Mersenne31.avx2AddCert, cert% Mersenne31.avx2SubCert,
  cert% Mersenne31.avx2NegCert, cert% Mersenne31.avx2MulCert,
  cert% Mersenne31.avx2SquareCert, cert% Mersenne31.avx2HalveCert,
  cert% Mersenne31.avx2InterleaveCert, cert% Mersenne31.neonAddCert,
  cert% Mersenne31.neonSubCert, cert% Mersenne31.neonNegCert,
  cert% Mersenne31.neonMulCert, cert% Mersenne31.neonSquareCert,
  cert% Mersenne31.neonHalveCert, cert% Mersenne31.neonInterleaveCert,
  cert% Goldilocks.addCert, cert% Goldilocks.subCert, cert% Goldilocks.negCert,
  cert% Goldilocks.doubleCert, cert% Goldilocks.mulCert, cert% Goldilocks.squareCert,
  cert% Goldilocks.halveCert, cert% Goldilocks.canonical64Cert, cert% Goldilocks.expCert,
  cert% Goldilocks.inverseCert, cert% Goldilocks.fromIntCert, cert% Goldilocks.fromCheckedCert,
  cert% Goldilocks.fromUncheckedCert,
  cert% Goldilocks.avx2AddCert, cert% Goldilocks.avx2SubCert, cert% Goldilocks.avx2NegCert,
  cert% Goldilocks.avx2MulCert, cert% Goldilocks.avx2SquareCert, cert% Goldilocks.avx2HalveCert,
  cert% Goldilocks.avx2InterleaveCert,
  cert% Goldilocks.avx512AddCert, cert% Goldilocks.avx512SubCert, cert% Goldilocks.avx512NegCert,
  cert% Goldilocks.avx512MulCert, cert% Goldilocks.avx512SquareCert, cert% Goldilocks.avx512HalveCert,
  cert% Goldilocks.avx512InterleaveCert,
  cert% Goldilocks.neonAddCert, cert% Goldilocks.neonSubCert, cert% Goldilocks.neonNegCert,
  cert% Goldilocks.neonMulCert, cert% Goldilocks.neonSquareCert, cert% Goldilocks.neonHalveCert,
  cert% Goldilocks.neonInterleaveCert]

end StarkFieldGen
