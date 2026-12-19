import Lean.Data.Json.Printer
import StarkFieldGen.IR.Syntax

/-!
# Canonical JSON for SimdIR programs

The schema is in `docs/SIMDIR.md` ("JSON format"). Each `Op` constructor becomes an object
tagged by `"kind"` with the constructor's parameters as fields, so the JSON mirrors the Lean
syntax one to one. `Json.compress` prints object keys in sorted order (`Json.obj` is a
`TreeMap`) with no whitespace, so equal programs print to equal bytes.
-/

namespace StarkFieldGen.IR

open Lean (Json)

def formatName : String := "simdir"

def formatVersion : Nat := 2

/-- Lowercase hex with a `0x` prefix and no leading zeros. -/
def hexNat (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def Ty.toJson : Ty → Json
  | .bool => "bool"
  | .u32 => "u32"
  | .u64 => "u64"

def Op.toJson : Op → Json
  | .add w => .mkObj [("kind", "add"), ("width", w.bits)]
  | .sub w => .mkObj [("kind", "sub"), ("width", w.bits)]
  | .mul w => .mkObj [("kind", "mul"), ("width", w.bits)]
  | .mulWide => .mkObj [("kind", "mulWide")]
  | .mulHi64 => .mkObj [("kind", "mulHi64")]
  | .addCarry64 => .mkObj [("kind", "addCarry64")]
  | .subBorrow64 => .mkObj [("kind", "subBorrow64")]
  | .and w => .mkObj [("kind", "and"), ("width", w.bits)]
  | .shr w k => .mkObj [("kind", "shr"), ("width", w.bits), ("k", k)]
  | .ltu w => .mkObj [("kind", "ltu"), ("width", w.bits)]
  | .select w => .mkObj [("kind", "select"), ("width", w.bits)]
  | .trunc src dst => .mkObj [("kind", "trunc"), ("src", src.bits), ("dst", dst.bits)]
  | .zext src dst => .mkObj [("kind", "zext"), ("src", src.bits), ("dst", dst.bits)]

def Operand.toJson : Operand → Json
  | .reg i => .mkObj [("reg", i)]
  | .imm v => .mkObj [("imm", hexNat v)]

def Instr.toJson (ins : Instr) : Json :=
  .mkObj [("op", ins.op.toJson), ("args", .arr (ins.args.map Operand.toJson).toArray)]

def Program.toJson (prog : Program) : Json :=
  .mkObj [
    ("format", formatName),
    ("version", formatVersion),
    ("inputs", .arr (prog.inputs.map Ty.toJson).toArray),
    ("body", .arr (prog.body.map Instr.toJson).toArray),
    ("outputs", .arr (prog.outputs.map (fun (i : Nat) => (i : Json))).toArray)]

/-- The bytes that are written to disk and hashed. -/
def Program.canonicalJson (prog : Program) : String := prog.toJson.compress

section Examples

#guard hexNat 0 == "0x0"
#guard hexNat 0x78000001 == "0x78000001"
#guard hexNat 0xFFFFFFFF == "0xffffffff"

#guard Program.canonicalJson
    { inputs := [.u64], body := [⟨.shr .w64 32, [.reg 0]⟩, ⟨.trunc .w64 .w32, [.reg 1]⟩],
      outputs := [2] } ==
  "{\"body\":[{\"args\":[{\"reg\":0}],\"op\":{\"k\":32,\"kind\":\"shr\",\"width\":64}}," ++
    "{\"args\":[{\"reg\":1}],\"op\":{\"dst\":32,\"kind\":\"trunc\",\"src\":64}}]," ++
    "\"format\":\"simdir\",\"inputs\":[\"u64\"],\"outputs\":[2],\"version\":2}"

end Examples

end StarkFieldGen.IR
