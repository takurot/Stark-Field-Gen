import StarkFieldGen.Cert.VerifiedOp

/-!
A certificate proved by a custom axiom, and a theorem that uses another custom axiom but is not
reachable from any certificate, so only the `[decl]` scope can catch it.
-/

namespace AxiomNegatives.CustomAxiom

open StarkFieldGen IR BabyBear

axiom mulSpec : Required p .monty .scalar .mul (mulProg p mu)

def axiomCert : VerifiedOp p .monty .scalar .mul := ⟨mulCert.params, mulProg p mu, mulSpec⟩

def certs : List CertEntry := [cert% axiomCert]

axiom bogus : False

theorem orphan : (0 : Nat) = 1 := bogus.elim

end AxiomNegatives.CustomAxiom
