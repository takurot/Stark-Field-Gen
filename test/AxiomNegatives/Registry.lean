import StarkFieldGen.Cert.VerifiedOp

/-! A registry entry built by hand, whose recorded name is not the certificate it holds. -/

namespace AxiomNegatives.Registry

open StarkFieldGen

def certs : List CertEntry :=
  [⟨`StarkFieldGen.BabyBear.otherCert, _, _, _, _, BabyBear.mulCert⟩]

end AxiomNegatives.Registry
