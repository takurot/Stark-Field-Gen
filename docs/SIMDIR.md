# SimdIR instruction set

This is the reference for the `SimdIR` instruction set. The Lean definitions are in `StarkFieldGen/IR/Syntax.lean` (syntax), `StarkFieldGen/IR/Semantics.lean` (semantics), and `StarkFieldGen/IR/Check.lean` (type checker). The design rationale is in [design/simdir-p0.md](design/simdir-p0.md).

## Types

| Lean | Rust | Bits | Values |
| --- | --- | --- | --- |
| `Ty.bool` | `bool` | 1 | `0` is `false`, `1` is `true` |
| `Ty.u32` (`Ty.int .w32`) | `u32` | 32 | `0 ≤ v < 2^32` |
| `Ty.u64` (`Ty.int .w64`) | `u64` | 64 | `0 ≤ v < 2^64` |

Lean holds every value as a `Nat`. A well-typed program keeps every register below `2^bits` of its type.

## Programs

A `Program` has input types, a body of instructions, and a list of output registers. Registers are numbered in definition order. The inputs are `r0` to `r(n-1)`, and instruction `j` of the body writes `r(n+j)`. Every instruction writes exactly one register.

An operand is a register `.reg i` or an immediate `.imm v`. The printer writes an immediate as a lowercase hex literal with the type suffix of its operand slot, for example `0x78000001_u32`. A `bool` immediate prints as `true` or `false`.

## Instructions

In the table, `x`, `y`, and `c` are the operand values in order. "Result" is the exact `Nat` that `eval` stores, which is `Op.apply` reduced modulo `2^bits` of the result type. `w` is the width in bits.

| Name | Lean | Operands | Result type | Result | Rust template |
| --- | --- | --- | --- | --- | --- |
| `add32`, `add64` | `.add w` | `uw, uw` | `uw` | `(x + y) mod 2^w` | `x.wrapping_add(y)` |
| `sub32`, `sub64` | `.sub w` | `uw, uw` | `uw` | `(x + 2^w - y) mod 2^w` | `x.wrapping_sub(y)` |
| `mul32`, `mul64` | `.mul w` | `uw, uw` | `uw` | `(x * y) mod 2^w` | `x.wrapping_mul(y)` |
| `mul_wide` | `.mulWide` | `u32, u32` | `u64` | `x * y` | `(x as u64) * (y as u64)` |
| `mul_hi64` | `.mulHi64` | `u64, u64` | `u64` | `(x * y) / 2^64` rounded down | `(((x as u128) * (y as u128)) >> 64) as u64` |
| `add_carry64` | `.addCarry64` | `u64, u64` | `bool` | `1` if `2^64 ≤ x + y` | `x.overflowing_add(y).1` |
| `sub_borrow64` | `.subBorrow64` | `u64, u64` | `bool` | `1` if `x < y` | `x.overflowing_sub(y).1` |
| `and32`, `and64` | `.and w` | `uw, uw` | `uw` | bitwise and of `x` and `y` | `x & y` |
| `shr32 k`, `shr64 k` | `.shr w k` | `uw` | `uw` | `x / 2^k` (rounded down) | `x >> k` |
| `ltu32`, `ltu64` | `.ltu w` | `uw, uw` | `bool` | `1` if `x < y`, else `0` | `x < y` |
| `select32`, `select64` | `.select w` | `bool, uw, uw` | `uw` | `x` if `c = 1`, else `y` | `if c { x } else { y }` |
| `trunc64_32` | `.trunc .w64 .w32` | `u64` | `u32` | `x mod 2^32` | `x as u32` |
| `zext32_64` | `.zext .w32 .w64` | `u32` | `u64` | `x` | `x as u64` |

For `mul_wide`, both operands are below `2^32`, so the product is below `2^64` and the mask does not change it. For `shr`, the shift amount `k` is part of the operation, not an operand.

A 128-bit product is represented by two 64-bit registers. The low register uses
`.mul .w64` and the high register uses `.mulHi64`. Carry and borrow are booleans
in scalar SimdIR. The AVX2 model represents each comparison, carry, or borrow as
an all-ones or zero 64-bit lane mask. It implements unsigned comparison by
flipping the sign bits before a signed comparison and widens multiplication
by combining four unsigned 32-bit partial products per lane.

## Type checker

`wellTyped prog` returns `true` exactly when all of the following hold:

- Each instruction has as many operands as its operation takes.
- Each register operand names an earlier register whose type equals the operand slot type.
- Each immediate is below `2^bits` of its operand slot type.
- Each `shr w k` has `k < w`. Rust panics in debug builds and masks the amount in release builds when `k ≥ w`.
- Each `trunc src dst` has `dst < src`, and each `zext src dst` has `src < dst`.
- Each output names a defined register.

## Syntactic constant-time check

`Program.isConstantTime` classifies the instructions in a SimdIR program. The Lean theorem
`Program.isConstantTime_eq_true` covers every straight-line program, including the certified
field operations represented in this instruction set. At this level, `select` reads both register
values and returns one value. The condition does not change the instruction sequence.

`checkConstantTime` also accepts inspection-only instruction forms. It rejects branches and
memory accesses whose condition or address is a register, and rejects division. The theorem
covers SimdIR syntax. It makes no claim about recipe bodies, Rust lowering, or machine code.

## Evaluation

`eval prog inputs` returns the output values, or `none` in these cases:

- The number of inputs differs from the number of declared input types.
- An input does not fit its declared type.
- An operand names an undefined register or an operation gets the wrong number of operands. A well-typed program never hits this case.

The Rust templates are chosen so that, on a well-typed program with inputs that fit, the printed Rust function returns the same values as `eval`. The printer is outside the proof (SPEC §4.2), so snapshot tests and the differential tests of SPEC §7 check this correspondence.

## JSON format

`lake exe manifest <outdir>` writes one IR file per certificate to `<outdir>/ir/` and an index of them to `<outdir>/manifest.json`. The IR format is `"simdir"`, version `2`. Any change to the schema, or to the bytes printed for an existing program, increments the version.

Both files are printed by `Lean.Json.compress`. The output has no whitespace and no trailing newline, and object keys appear in sorted order (`Lean.Json` stores objects in a `TreeMap`). The bytes on disk are the canonical form, and a digest is the lowercase hex SHA-256 of exactly those bytes. The Lean encoder is `StarkFieldGen/Cert/Json.lean`.

Numbers that can exceed `2^53` are written as strings, because some JSON parsers read numbers as doubles. Such a string is lowercase hex with a `0x` prefix and no leading zeros, for example `"0x78000001"` and `"0x0"`. Register indices, widths, and shift amounts stay plain numbers.

### IR file

| Field | Type | Contents |
| --- | --- | --- |
| `format` | string | `"simdir"` |
| `version` | number | `2` |
| `inputs` | array of types | Input types in register order |
| `body` | array of instructions | Instructions in order. Instruction `j` writes register `len(inputs) + j` |
| `outputs` | array of numbers | Registers returned, in order |

A type is `"bool"`, `"u32"`, or `"u64"`. An instruction is `{"op": <op>, "args": [<operand>, ...]}`. An operand is `{"reg": <index>}` or `{"imm": "<hex>"}`.

An op is an object whose `kind` names the Lean constructor and whose other fields are the constructor's parameters. Widths are bit counts, `32` or `64`.

| Lean | JSON |
| --- | --- |
| `.add w`, `.sub w`, `.mul w`, `.and w` | `{"kind": "add", "width": w}`, and likewise `"sub"`, `"mul"`, `"and"` |
| `.mulWide` | `{"kind": "mulWide"}` |
| `.mulHi64` | `{"kind": "mulHi64"}` |
| `.addCarry64` | `{"kind": "addCarry64"}` |
| `.subBorrow64` | `{"kind": "subBorrow64"}` |
| `.shr w k` | `{"kind": "shr", "width": w, "k": k}` |
| `.ltu w`, `.select w` | `{"kind": "ltu", "width": w}`, `{"kind": "select", "width": w}` |
| `.trunc src dst`, `.zext src dst` | `{"kind": "trunc", "src": src, "dst": dst}`, and likewise `"zext"` |

For example, the instruction `r8: u64 = shr64 r6 32` is `{"args":[{"reg":6}],"op":{"k":32,"kind":"shr","width":64}}`.

### Manifest

| Field | Type | Contents |
| --- | --- | --- |
| `format` | string | `"sfg-manifest"` |
| `version` | number | `1` without a config, `2` with a config |
| `irFormat` | string | Format of the IR files, `"simdir"` |
| `irVersion` | number | Version of the IR files, `2` |
| `generatorRev` | string | `SFG_GENERATOR_REV` if it is set and non-empty, else the output of `git rev-parse HEAD` |
| `inputsFormat` | number | `2`, the version of the `inputsDigest` recipe below |
| `inputsDigest` | string | Hash of the verification inputs, defined below |
| `entries` | array of entries | One entry per certificate in `allCerts`, in registry order |

| Entry field | Type | Contents |
| --- | --- | --- |
| `op` | string | Operation kind, `"mul"` |
| `rep` | string | Representation, `"monty"` |
| `backend` | string | Backend, `"scalar"` |
| `modulus` | string | `p` in hex |
| `consts` | array | Constants of the representation, read from the certificate's validated parameters, each `{"name": <name>, "value": "<hex>"}`. For `monty` this is `mu` |
| `cert` | string | Lean declaration name of the certificate, for example `"StarkFieldGen.BabyBear.mulCert"` |
| `ir` | string | Path of the IR file relative to the manifest, `"ir/<cert>.json"` |
| `irDigest` | string | SHA-256 of the IR file |

No two entries share `op`, `rep`, `backend`, and `modulus`. `manifest` exits with an error rather than write such a manifest.

The verification inputs are `lean-toolchain`, `lake-manifest.json`, `lakefile.toml`, `StarkFieldGen.lean`, every `.lean` file under `StarkFieldGen/` at any depth, and the configuration. Paths are relative to the repository root and separated by `/`. A symlink among the input files, a symlinked `StarkFieldGen/` itself, or a symlinked directory under it is an error rather than followed, so the digest covers exactly the bytes in the tree. `lake exe manifest <outdir> <config>` hashes the exact TOML bytes. With no configuration argument, the configuration is the empty byte string.

`inputsDigest` (recipe version 2) is the lowercase hex SHA-256 of the concatenation of these records:

1. One record per input file, in bytewise order of the paths: the lowercase hex SHA-256 of the file's content (64 characters), then the path, then one NUL byte.
2. One record for the configuration: the lowercase hex SHA-256 of the configuration bytes, then `<config>`, then one NUL byte.

`manifest` computes the digest and runs every check before it writes any file, so a failure writes nothing. The Lean code is `StarkFieldGen/Cert/Inputs.lean`. From the repository root, set `config` to the configuration path or use the empty string for the Phase 0 digest.

```sh
{ for f in $(printf '%s\n' lean-toolchain lake-manifest.json lakefile.toml StarkFieldGen.lean \
      $(find StarkFieldGen -name '*.lean') | LC_ALL=C sort); do
    printf '%s%s\0' "$(sha256sum < "$f" | cut -c1-64)" "$f"
  done
  printf '%s<config>\0' "$(sha256sum < "${config:-/dev/null}" | cut -c1-64)"; } | sha256sum | cut -c1-64
```

### Collation

For `generate --config`, the generator reads the fresh manifest and checks the digest
against the same configuration bytes it passed to Lean. The configured manifest uses schema version 2 and carries
`babyBearConstants` with the Montgomery values `zero`, `one`, `two`, `negOne`, and
`generator` as hex strings. `twoAdicGenerators` contains one hex string per exponent,
from zero through the numeric `twoAdicity`. Configured generation requires this table.

`stark-field-gen print-poc --manifest <dir> --repo <path> --rev <rev> --out <dir>` prints a crate only if the manifest passes these checks (`generator/src/manifest.rs`), and otherwise exits with code 1 and writes nothing:

- `manifest.json` and each IR file are regular files, not symlinks, and `<dir>/ir` is not a symlink. Wherever the schema has an object, an array is refused.
- The format and version fields match the ones above, `generatorRev` equals `--rev`, and `inputsDigest` equals the digest of the inputs in `--repo`.
- Every entry, whether the crate needs it or not, has a known `op`, `rep`, and `backend`, exactly the constants of its representation in order, and an `ir` of exactly `ir/<cert>.json`, where `cert` is non-empty and has no `/`, `\`, or NUL. No two entries share a key.
- Each operation the crate needs has an entry, its IR file has the recorded `irDigest`, is well typed, and has the expected signature.

In Phase 0 the generator trusts the provenance of the manifest it is given. The checks above tie the manifest to the inputs and the revision, but nothing checks that `lake build` and `axiomcheck` passed on those inputs, or that `lake exe manifest` wrote the files. The supported path is `scripts/pipeline.sh`, which builds and audits the proofs in Lean, writes the manifest, and then runs the generator on it. The configured CLI authenticates its local cache before reusing a manifest.
