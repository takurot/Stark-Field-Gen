import StarkFieldGen.Cert.VerifiedOp
import StarkFieldGen.Cert.Json
import StarkFieldGen.Cert.Sha256
import StarkFieldGen.Cert.Inputs
import StarkFieldGen.Field.BabyBearExtensionData
import StarkFieldGen.Field.KoalaBearExtensionData
import StarkFieldGen.Field.Mersenne31Extension
import StarkFieldGen.Field.GoldilocksExtensionData

/-!
# `lake exe manifest <outdir>`

Writes `<outdir>/ir/<cert>.json` for every certificate in `allCerts`, then
`<outdir>/manifest.json` (SPEC §4.3; schema in `docs/SIMDIR.md`, "JSON format"). The output
depends only on `allCerts`, the generator revision, and the verification inputs, so repeated
runs write identical bytes. Every check and digest runs before the first write, so a failure
writes nothing. Run it from the repository root.
-/

namespace StarkFieldGen

open Lean (Json)
open IR

def Rep.name : Rep → String
  | .monty => "monty"
  | .nonCanonical => "non_canonical"

def Backend.name : Backend → String
  | .scalar => "scalar"
  | .avx2 => "avx2"
  | .avx512 => "avx512"
  | .neon => "neon"

def OpKind.name : OpKind → String
  | .add => "add"
  | .sub => "sub"
  | .neg => "neg"
  | .double => "double"
  | .mul => "mul"
  | .square => "square"
  | .halve => "halve"
  | .asCanonicalU32 => "as_canonical_u32"
  | .scalarRecipe kind => kind.name
  | .packedRecipe kind => kind.name
  | .mersenneScalar kind => kind.name
  | .goldilocksScalar kind => kind.name
  | .goldilocksPacked kind => kind.name
  | .mersennePacked kind => kind.name

/-- The manifest entry's constants, read from the validated parameters. -/
def RepParams.consts {p : ℕ} : (rep : Rep) → RepParams rep p → List (String × Nat)
  | .monty, ⟨mu, _⟩ => [("mu", mu)]
  | .nonCanonical, _ => []

namespace Manifest

def formatName : String := "sfg-manifest"

def formatVersion : Nat := 1

def generatorRev : IO String := do
  if let some rev ← IO.getEnv "SFG_GENERATOR_REV" then
    unless rev.isEmpty do return rev
  let out ← IO.Process.output { cmd := "git", args := #["rev-parse", "HEAD"] }
  if out.exitCode != 0 then
    throw <| .userError s!"`git rev-parse HEAD` failed and SFG_GENERATOR_REV is unset: {out.stderr}"
  return out.stdout.trimAscii.toString

def irPath (e : CertEntry) : String := s!"ir/{e.declName}.json"

def constJson : String × Nat → Json
  | (name, value) => .mkObj [("name", name), ("value", hexNat value)]

private def packedJson (backend : String) (code : PackedRecipe) (instructions : List String) : String :=
  (Json.mkObj [
    ("format", "sfg-packed-recipe"),
    ("version", Lean.toJson (1 : Nat)),
    ("backend", backend),
    ("kind", code.kind.name),
    ("modulus", hexNat code.p),
    ("mu", hexNat code.mu),
    ("instructions", Lean.toJson instructions)]).compress

private def codeJson (backend : Backend) : CertifiedCode → String
  | .straightLine prog => prog.canonicalJson
  | .mersenneScalar kind =>
    (Json.mkObj [
      ("format", "sfg-mersenne-scalar-recipe"),
      ("version", Lean.toJson (1 : Nat)),
      ("kind", kind.name),
      ("modulus", hexNat Mersenne31.p)]).compress
  | .goldilocksScalar kind =>
    (Json.mkObj [
      ("format", "sfg-goldilocks-scalar-recipe"),
      ("version", Lean.toJson (1 : Nat)),
      ("kind", kind.name),
      ("modulus", hexNat Goldilocks.p)]).compress
  | .scalarRecipe code =>
    (Json.mkObj [
      ("format", "sfg-scalar-recipe"),
      ("version", Lean.toJson (1 : Nat)),
      ("kind", code.kind.name),
      ("modulus", hexNat code.p),
      ("mu", hexNat code.mu)]).compress
  | .mersennePacked kind =>
    let instructions := match backend with
      | .avx2 => kind.mersenneAvx2Instructions
      | .avx512 => kind.mersenneAvx512Instructions
      | _ => kind.mersenneNeonInstructions
    (Json.mkObj [
      ("format", "sfg-packed-recipe"),
      ("version", Lean.toJson (1 : Nat)),
      ("backend", backend.name),
      ("kind", kind.name),
      ("modulus", hexNat Mersenne31.p),
      ("instructions", Lean.toJson instructions)]).compress
  | .goldilocksPacked kind =>
    (Json.mkObj [
      ("format", "sfg-packed-recipe"),
      ("version", Lean.toJson (1 : Nat)),
      ("backend", backend.name),
      ("kind", kind.name),
      ("modulus", hexNat Goldilocks.p),
      ("instructions", Lean.toJson (match backend with
        | .avx512 => kind.goldilocksAvx512Instructions
        | .neon => kind.goldilocksNeonInstructions
        | _ => kind.goldilocksAvx2Instructions))]).compress
  | .avx2Recipe code => packedJson "avx2" code code.kind.avx2Instructions
  | .avx512Recipe code => packedJson "avx512" code code.kind.avx512Instructions
  | .neonRecipe code => packedJson "neon" code code.kind.neonInstructions

def entryJson (e : CertEntry) (irDigest : String) : Json :=
  .mkObj [
    ("op", e.op.name),
    ("rep", e.rep.name),
    ("backend", e.backend.name),
    ("modulus", hexNat e.p),
    ("consts", .arr ((RepParams.consts e.rep e.cert.params).map constJson).toArray),
    ("cert", e.declName.toString),
    ("ir", irPath e),
    ("irDigest", irDigest)]

/-- Entries are keyed by operation, representation, backend, and modulus, so the printer finds
at most one certificate per requested operation. -/
def duplicateKey? (certs : List CertEntry) : Option CertEntry :=
  let key (e : CertEntry) := (e.op.name, e.rep.name, e.backend.name, e.p)
  certs.zipIdx.findSome? fun (e, i) => if (certs.take i).any (key · == key e) then some e else none

#guard (duplicateKey? allCerts).isNone
#guard (duplicateKey? [cert% BabyBear.mulCert, cert% BabyBear.mulCert]).isSome

def babyBearConstants : Lean.Json := Lean.Json.mkObj [
    ("zero", hexNat BabyBear.ZERO),
    ("one", hexNat BabyBear.ONE),
    ("two", hexNat BabyBear.TWO),
    ("negOne", hexNat BabyBear.NEG_ONE),
    ("generator", hexNat BabyBear.GENERATOR),
    ("twoAdicity", Lean.toJson BabyBear.twoAdicity),
    ("twoAdicGenerators", .arr (BabyBear.twoAdicGenerators.map (Lean.Json.str ∘ hexNat)).toArray)]

def koalaBearConstants : Lean.Json := Lean.Json.mkObj [
    ("zero", hexNat KoalaBear.ZERO),
    ("one", hexNat KoalaBear.ONE),
    ("two", hexNat KoalaBear.TWO),
    ("negOne", hexNat KoalaBear.NEG_ONE),
    ("generator", hexNat KoalaBear.GENERATOR),
    ("twoAdicity", Lean.toJson KoalaBear.twoAdicity),
    ("twoAdicGenerators", .arr (KoalaBear.twoAdicGenerators.map (Lean.Json.str ∘ hexNat)).toArray)]

private def extensionJson {p twoAdicity degree w : ℕ} (encode : ℕ → ℕ)
    (data : Binomial.ExtensionData p twoAdicity degree w) : Json :=
  let coefficients (values : List ℕ) : Json :=
    .arr (values.map (Json.str ∘ hexNat ∘ encode)).toArray
  .mkObj [
    ("degree", Lean.toJson degree),
    ("w", hexNat (encode w)),
    ("dthRoot", hexNat (encode data.dthRoot)),
    ("generator", coefficients data.generator.toList),
    ("twoAdicity", Lean.toJson (twoAdicity + data.highTwoAdic.length)),
    ("highTwoAdic", .arr (data.highTwoAdic.map (fun (c, e) =>
      coefficients ((List.range degree).map fun i => if i = e then c else 0))).toArray),
    ("algebraId", s!"p3-power-basis-v1:X^{degree}-{w}")]

def babyBearExtensions : Json :=
  .arr #[extensionJson BabyBear.encode BabyBear.degreeFourData, extensionJson BabyBear.encode BabyBear.degreeFiveData,
    extensionJson BabyBear.encode BabyBear.degreeEightData]

def koalaBearExtensions : Json :=
  .arr #[extensionJson KoalaBear.encode KoalaBear.degreeFourData,
    extensionJson KoalaBear.encode KoalaBear.degreeEightData]

def mersenne31Constants : Json := Json.mkObj [
    ("zero", hexNat Mersenne31.ZERO),
    ("one", hexNat Mersenne31.ONE),
    ("two", hexNat Mersenne31.TWO),
    ("negOne", hexNat Mersenne31.NEG_ONE),
    ("generator", hexNat Mersenne31.GENERATOR)]

def goldilocksConstants : Json := Json.mkObj [
    ("zero", hexNat Goldilocks.ZERO),
    ("one", hexNat Goldilocks.ONE),
    ("two", hexNat Goldilocks.TWO),
    ("negOne", hexNat Goldilocks.NEG_ONE),
    ("generator", hexNat Goldilocks.GENERATOR),
    ("twoAdicity", Lean.toJson Goldilocks.twoAdicity),
    ("twoAdicGenerators", Lean.toJson (Goldilocks.twoAdicGenerators.map hexNat))]

def goldilocksExtensions : Json :=
  .arr #[extensionJson id Goldilocks.degreeTwoData, extensionJson id Goldilocks.degreeFiveData]

def mersenne31Extensions : Json :=
  .arr #[extensionJson id Mersenne31.cubicData]

end Manifest

end StarkFieldGen

open StarkFieldGen StarkFieldGen.Manifest in
def StarkFieldGen.Manifest.run (args : List String)
    (custom : Option (List CertEntry × Lean.Json) := none) : IO UInt32 := do
  let outDir :: config := args | IO.eprintln "usage: lake exe manifest <outdir> [config]"; return 2
  if config.length > 1 then
    IO.eprintln "usage: lake exe manifest <outdir> [config]"
    return 2
  let configBytes ← match config.head? with
    | none => pure ByteArray.empty
    | some path => IO.FS.readBinFile path
  let certs := match custom with
    | some (certs, _) => certs
    | none => if config.isEmpty then phaseZeroCerts else allCerts
  if let some e := duplicateKey? certs then
    IO.eprintln s!"allCerts has two certificates for \
      {e.op.name}/{e.rep.name}/{e.backend.name} mod {IR.hexNat e.p}"
    return 1
  let irFiles := certs.map fun e => (e, (codeJson e.backend e.cert.prog).toUTF8)
  let fields : List (String × Lean.Json) := [
    ("format", formatName),
    ("version", if config.isEmpty then formatVersion else 2),
    ("irFormat", IR.formatName),
    ("irVersion", IR.formatVersion),
    ("generatorRev", ← generatorRev),
    ("inputsFormat", Inputs.format),
    ("inputsDigest", ← Inputs.digest configBytes),
    ("entries", .arr (irFiles.map fun (e, bytes) => entryJson e (Sha256.hexDigest bytes)).toArray)]
  let manifest := Lean.Json.mkObj (match custom with
    | some (_, constants) => fields ++ [("customConstants", constants)]
    | none => if config.isEmpty then fields else fields ++ [("babyBearConstants", babyBearConstants), ("babyBearExtensions", babyBearExtensions),
      ("koalaBearConstants", koalaBearConstants), ("koalaBearExtensions", koalaBearExtensions),
      ("mersenne31Constants", mersenne31Constants),
      ("mersenne31Extensions", mersenne31Extensions), ("goldilocksConstants", goldilocksConstants),
      ("goldilocksExtensions", goldilocksExtensions)])
  let outDir : System.FilePath := outDir
  IO.FS.createDirAll (outDir / "ir")
  for (e, bytes) in irFiles do
    IO.FS.writeBinFile (outDir / irPath e) bytes
  IO.FS.writeBinFile (outDir / "manifest.json") manifest.compress.toUTF8
  IO.println s!"wrote {outDir / "manifest.json"} and {irFiles.length} IR file(s)"
  return 0
