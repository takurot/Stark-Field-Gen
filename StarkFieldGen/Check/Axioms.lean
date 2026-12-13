import StarkFieldGen.Cert.VerifiedOp

/-!
# Axiom pins

The build fails if the axioms of a pinned theorem change. SPEC §4.2 allows only `propext`,
`Classical.choice`, and `Quot.sound`, so an unfinished proof or a `native_decide` shows up here as
a build error. These pins are the fast check. `lake exe axiomcheck`
(`StarkFieldGen/Audit/Axioms.lean`) is the exhaustive one, over every declaration and every
registered certificate.
-/

/-- info: 'StarkFieldGen.BabyBear.mulProg_mem_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StarkFieldGen.BabyBear.mulProg_mem_V

/-- info: 'StarkFieldGen.BabyBear.mulProg_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StarkFieldGen.BabyBear.mulProg_interp

/-- info: 'StarkFieldGen.BabyBear.mulProg_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StarkFieldGen.BabyBear.mulProg_exact

/-- info: 'StarkFieldGen.BabyBear.mulProg_wellTyped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms StarkFieldGen.BabyBear.mulProg_wellTyped

/-- info: 'StarkFieldGen.BabyBear.mulCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StarkFieldGen.BabyBear.mulCert
