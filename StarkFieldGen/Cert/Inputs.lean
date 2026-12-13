import StarkFieldGen.Cert.Sha256

/-!
# Verification inputs

The files whose bytes the manifest's `inputsDigest` covers (SPEC §4.3), and the digest. The
recipe is in `docs/SIMDIR.md` ("Manifest"), and the Rust collator recomputes it byte for byte.
`axiomcheck` reads the same file list, so every Lean file hashed into the digest is audited.
-/

namespace StarkFieldGen.Inputs

/-- Version of the `inputsDigest` recipe, recorded in the manifest as `inputsFormat`. -/
def format : Nat := 2

def fixedPaths : Array String :=
  #["lean-toolchain", "lake-manifest.json", "lakefile.toml", "StarkFieldGen.lean"]

/-- The directory whose `.lean` files at any depth are inputs. -/
def sourceRoot : String := "StarkFieldGen"

/-- Phase 0 has no configuration file, so the configuration input is empty. -/
def configBytes : ByteArray := .empty

/-- A symlink is refused rather than followed, so the digest covers exactly the bytes in the
tree. -/
private def symlinkError (path : String) : IO.Error :=
  .userError s!"{path} is a symlink; inputs and their directories must not be symlinks"

/-- Paths of the `.lean` files under `dir` at any depth. -/
partial def leanFiles (dir : String) : IO (Array String) := do
  let mut out := #[]
  for entry in ← System.FilePath.readDir dir do
    let path := s!"{dir}/{entry.fileName}"
    match (← System.FilePath.symlinkMetadata path).type with
    | .symlink => throw (symlinkError path)
    | .dir => out := out ++ (← leanFiles path)
    | _ => if (path : System.FilePath).extension == some "lean" then out := out.push path
  return out

/-- Repository-relative paths of the input files, separated by `/`, in bytewise order. Run from
the repository root. -/
def paths : IO (Array String) := do
  for path in fixedPaths.push sourceRoot do
    if (← System.FilePath.symlinkMetadata path).type == .symlink then throw (symlinkError path)
  return (fixedPaths ++ (← leanFiles sourceRoot)).qsort (· < ·)

/-- Appends the record of one input: the hex SHA-256 of `content`, `label`, and a NUL byte. -/
private def pushRecord (records content : ByteArray) (label : String) : ByteArray :=
  (records ++ (Sha256.hexDigest content).toUTF8 ++ label.toUTF8).push 0

/-- SHA-256 of the records of the input files in path order, then of the configuration. -/
def digest : IO String := do
  let mut records := ByteArray.empty
  for path in ← paths do
    records := pushRecord records (← IO.FS.readBinFile path) path
  return Sha256.hexDigest (pushRecord records configBytes "<config>")

end StarkFieldGen.Inputs
