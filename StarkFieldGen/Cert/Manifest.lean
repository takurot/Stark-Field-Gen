import StarkFieldGen.Cert.VerifiedOp
import StarkFieldGen.Cert.Json
import StarkFieldGen.Cert.Sha256

/-!
# `lake exe manifest <outdir>`

Writes `<outdir>/ir/<cert>.json` for every certificate in `allCerts`, then
`<outdir>/manifest.json` (SPEC §4.3; schema in `docs/SIMDIR.md`, "JSON format"). The output
depends only on `allCerts`, the generator revision, and the verification inputs, so repeated
runs write identical bytes. Run it from the repository root.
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

/-- Phase 0 has no configuration file, so the configuration input is empty. -/
def configBytes : ByteArray := .empty

/-- The files hashed into `inputsDigest`, in sorted path order. -/
def inputFiles : IO (Array System.FilePath) := do
  let sources ← System.FilePath.walkDir "StarkFieldGen"
  let fixed : Array System.FilePath :=
    #["lean-toolchain", "lake-manifest.json", "lakefile.toml", "StarkFieldGen.lean"]
  let paths := fixed ++ sources.filter (·.extension == some "lean")
  return paths.qsort (·.toString < ·.toString)

/-- SHA-256 of `sha256sum`-style lines for the input files, followed by a line for the
configuration labelled `<config>`. -/
def inputsDigest : IO String := do
  let mut lines := ""
  for path in ← inputFiles do
    lines := lines ++ s!"{Sha256.hexDigest (← IO.FS.readBinFile path)}  {path}\n"
  lines := lines ++ s!"{Sha256.hexDigest configBytes}  <config>\n"
  return Sha256.hexDigest lines.toUTF8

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
  let outDir : System.FilePath := outDir
  IO.FS.createDirAll (outDir / "ir")
  let mut entries := #[]
  for e in allCerts do
    let bytes := e.cert.prog.canonicalJson.toUTF8
    IO.FS.writeBinFile (outDir / irPath e) bytes
    entries := entries.push (entryJson e (Sha256.hexDigest bytes))
  let manifest := Lean.Json.mkObj [
    ("format", formatName),
    ("version", formatVersion),
    ("irFormat", IR.formatName),
    ("irVersion", IR.formatVersion),
    ("generatorRev", ← generatorRev),
    ("inputsDigest", ← inputsDigest),
    ("entries", .arr entries)]
  IO.FS.writeBinFile (outDir / "manifest.json") manifest.compress.toUTF8
  IO.println s!"wrote {outDir / "manifest.json"} and {entries.size} IR file(s)"
  return 0
