import Lean.Elab.Term
import StarkFieldGen.Cert.Spec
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

namespace BabyBear

theorem mulProg_sig : (mulProg p mu).sig? = some ([.u32, .u32], [.u32]) := by decide

def mulCert : VerifiedOp p .monty .scalar .mul where
  params := ⟨mu, params⟩
  prog := mulProg p mu
  spec := ⟨mulProg_wellTyped, mulProg_sig, fun a b ha hb => by
    obtain ⟨c, hc, hV⟩ := mulProg_mem_V ha hb
    obtain ⟨c', hc', hI⟩ := mulProg_interp ha hb
    rw [hc] at hc'
    cases hc'
    exact ⟨c, hc, hV, hI⟩⟩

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

private def scalarRecipeCert (kind : ScalarRecipeKind) :
    VerifiedOp p .monty .scalar (.scalarRecipe kind) where
  params := ⟨mu, params⟩
  prog := .scalarRecipe ⟨kind, p, mu⟩
  spec := scalarRecipe_correct params kind

def canonical64Cert := scalarRecipeCert .asCanonicalU64
def expCert := scalarRecipeCert .expU64
def inverseCert := scalarRecipeCert .tryInverse
def fromIntCert := scalarRecipeCert .fromInt
def fromCheckedCert := scalarRecipeCert .fromChecked
def fromUncheckedCert := scalarRecipeCert .fromUnchecked

private def avx2Cert (kind : PackedRecipeKind) : VerifiedOp p .monty .avx2 (.packedRecipe kind) where
  params := ⟨mu, params⟩
  prog := .avx2Recipe ⟨kind, p, mu⟩
  spec := avx2Recipe_correct params kind

private def neonCert (kind : PackedRecipeKind) : VerifiedOp p .monty .neon (.packedRecipe kind) where
  params := ⟨mu, params⟩
  prog := .neonRecipe ⟨kind, p, mu⟩
  spec := neonRecipe_correct params kind

def avx2AddCert := avx2Cert .add
def avx2SubCert := avx2Cert .sub
def avx2NegCert := avx2Cert .neg
def avx2MulCert := avx2Cert .mul
def avx2SquareCert := avx2Cert .square
def avx2HalveCert := avx2Cert .halve
def avx2InterleaveCert := avx2Cert .interleave

def neonAddCert := neonCert .add
def neonSubCert := neonCert .sub
def neonNegCert := neonCert .neg
def neonMulCert := neonCert .mul
def neonSquareCert := neonCert .square
def neonHalveCert := neonCert .halve
def neonInterleaveCert := neonCert .interleave

end BabyBear

def phaseZeroCerts : List CertEntry := [cert% BabyBear.mulCert]

def allCerts : List CertEntry := [
  cert% BabyBear.addCert, cert% BabyBear.subCert, cert% BabyBear.negCert, cert% BabyBear.doubleCert,
  cert% BabyBear.mulCert, cert% BabyBear.squareCert, cert% BabyBear.halveCert,
  cert% BabyBear.canonicalCert, cert% BabyBear.canonical64Cert,
  cert% BabyBear.expCert, cert% BabyBear.inverseCert, cert% BabyBear.fromIntCert,
  cert% BabyBear.fromCheckedCert, cert% BabyBear.fromUncheckedCert,
  cert% BabyBear.avx2AddCert, cert% BabyBear.avx2SubCert,
  cert% BabyBear.avx2NegCert, cert% BabyBear.avx2MulCert,
  cert% BabyBear.avx2SquareCert, cert% BabyBear.avx2HalveCert,
  cert% BabyBear.avx2InterleaveCert, cert% BabyBear.neonAddCert,
  cert% BabyBear.neonSubCert, cert% BabyBear.neonNegCert,
  cert% BabyBear.neonMulCert, cert% BabyBear.neonSquareCert,
  cert% BabyBear.neonHalveCert, cert% BabyBear.neonInterleaveCert]

end StarkFieldGen
