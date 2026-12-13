import StarkFieldGen.Cert.VerifiedOp

/-!
Certificates whose kernel terms reach no forbidden constant, but whose compiled code `@[csimp]`
redirects to an `@[implemented_by]` program: once through a global attribute, and once through
`attribute [local csimp]`, which leaves no trace in the `.olean`.
-/

namespace AxiomNegatives.CSimp

open StarkFieldGen IR BabyBear

def evilProg : Program := { mulProg p mu with outputs := [2] }

@[implemented_by evilProg] def aliasProg : Program := mulProg p mu

def globalProg : Program := mulProg p mu

@[csimp] theorem globalProg_eq : @globalProg = @aliasProg := rfl

def globalCert : VerifiedOp p .monty .scalar .mul := ⟨mulCert.params, globalProg, mulCert.spec⟩

def localProg : Program := mulProg p mu

theorem localProg_eq : @localProg = @aliasProg := rfl

attribute [local csimp] localProg_eq

def localCert : VerifiedOp p .monty .scalar .mul := ⟨mulCert.params, localProg, mulCert.spec⟩

def certs : List CertEntry := [cert% globalCert, cert% localCert]

end AxiomNegatives.CSimp
