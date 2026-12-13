import StarkFieldGen.Cert.VerifiedOp

/-!
Certificates that use only allowed axioms but reach definitions whose compiled code differs from
what the kernel checked: a `partial def`, an `@[implemented_by]` swap, and an `@[extern]`.
-/

namespace AxiomNegatives.Forbidden

open StarkFieldGen IR BabyBear

partial def spin (n : Nat) : Bool := if n = 0 then true else spin (n - 1)

def partialCert : VerifiedOp p .monty .scalar .mul where
  params := mulCert.params
  prog := bif spin 0 then mulProg p mu else mulProg p mu
  spec := by cases spin 0 <;> exact mulCert.spec

def evilProg : Program := { mulProg p mu with outputs := [2] }

/-- The kernel checks `mulProg p mu`, but the manifest would serialize `evilProg`. -/
@[implemented_by evilProg] def shippedProg : Program := mulProg p mu

def implementedByCert : VerifiedOp p .monty .scalar .mul :=
  ⟨mulCert.params, shippedProg, mulCert.spec⟩

@[extern "sfg_axiom_negatives_id"] def externId (n : Nat) : Nat := n

def externCert : VerifiedOp p .monty .scalar .mul :=
  ⟨mulCert.params, mulProg (externId p) mu, mulCert.spec⟩

def certs : List CertEntry := [cert% partialCert, cert% implementedByCert, cert% externCert]

end AxiomNegatives.Forbidden
