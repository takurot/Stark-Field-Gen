import Lean.Elab.Term
import StarkFieldGen.Cert.Spec
import StarkFieldGen.Ops.MontyMul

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
  prog : Program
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

end BabyBear

def allCerts : List CertEntry := [cert% BabyBear.mulCert]

end StarkFieldGen
