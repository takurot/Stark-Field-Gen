import StarkFieldGen.Cert.VerifiedOp

/-!
A registry whose kernel value is `[cert% BabyBear.mulCert]`, which every certificate check accepts,
but whose compiled value, the list the manifest would iterate, is empty.
-/

namespace AxiomNegatives.RegistrySwap

open StarkFieldGen

def exported : List CertEntry := []

@[implemented_by exported] def certs : List CertEntry := [cert% BabyBear.mulCert]

end AxiomNegatives.RegistrySwap
