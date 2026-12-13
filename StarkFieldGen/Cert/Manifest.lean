import StarkFieldGen.Cert.VerifiedOp
import StarkFieldGen.Cert.Json
import StarkFieldGen.Cert.Sha256
import StarkFieldGen.Cert.Inputs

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

def Backend.name : Backend → String
  | .scalar => "scalar"

def OpKind.name : OpKind → String
  | .mul => "mul"

/-- The manifest entry's constants, read from the validated parameters. -/
def RepParams.consts {p : ℕ} : (rep : Rep) → RepParams rep p → List (String × Nat)
  | .monty, ⟨mu, _⟩ => [("mu", mu)]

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

end Manifest

end StarkFieldGen

open StarkFieldGen StarkFieldGen.Manifest in
def main (args : List String) : IO UInt32 := do
  let [outDir] := args | IO.eprintln "usage: lake exe manifest <outdir>"; return 2
  if let some e := duplicateKey? allCerts then
    IO.eprintln s!"allCerts has two certificates for \
      {e.op.name}/{e.rep.name}/{e.backend.name} mod {IR.hexNat e.p}"
    return 1
  let irFiles := allCerts.map fun e => (e, e.cert.prog.canonicalJson.toUTF8)
  let manifest := Lean.Json.mkObj [
    ("format", formatName),
    ("version", formatVersion),
    ("irFormat", IR.formatName),
    ("irVersion", IR.formatVersion),
    ("generatorRev", ← generatorRev),
    ("inputsFormat", Inputs.format),
    ("inputsDigest", ← Inputs.digest),
    ("entries", .arr (irFiles.map fun (e, bytes) => entryJson e (Sha256.hexDigest bytes)).toArray)]
  let outDir : System.FilePath := outDir
  IO.FS.createDirAll (outDir / "ir")
  for (e, bytes) in irFiles do
    IO.FS.writeBinFile (outDir / irPath e) bytes
  IO.FS.writeBinFile (outDir / "manifest.json") manifest.compress.toUTF8
  IO.println s!"wrote {outDir / "manifest.json"} and {irFiles.length} IR file(s)"
  return 0
