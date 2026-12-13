import StarkFieldGen.Cert.VerifiedOp

/-! A certificate whose proof reaches `sorry` through a helper lemma. -/

namespace AxiomNegatives.Sorry

open StarkFieldGen IR BabyBear

theorem spec : Required p .monty .scalar .mul (mulProg p mu) := sorry

def sorryCert : VerifiedOp p .monty .scalar .mul := ⟨mulCert.params, mulProg p mu, spec⟩

def certs : List CertEntry := [cert% sorryCert]

end AxiomNegatives.Sorry
