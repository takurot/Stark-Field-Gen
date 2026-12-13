# SimdIR instruction set

This is the reference for the Phase 0 `SimdIR` instruction set. The Lean definitions are in `StarkFieldGen/IR/Syntax.lean` (syntax), `StarkFieldGen/IR/Semantics.lean` (semantics), and `StarkFieldGen/IR/Check.lean` (type checker). The design rationale is in [design/simdir-p0.md](design/simdir-p0.md).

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
| `and32`, `and64` | `.and w` | `uw, uw` | `uw` | bitwise and of `x` and `y` | `x & y` |
| `shr32 k`, `shr64 k` | `.shr w k` | `uw` | `uw` | `x / 2^k` (rounded down) | `x >> k` |
| `ltu32`, `ltu64` | `.ltu w` | `uw, uw` | `bool` | `1` if `x < y`, else `0` | `x < y` |
| `select32`, `select64` | `.select w` | `bool, uw, uw` | `uw` | `x` if `c = 1`, else `y` | `if c { x } else { y }` |
| `trunc64_32` | `.trunc .w64 .w32` | `u64` | `u32` | `x mod 2^32` | `x as u32` |
| `zext32_64` | `.zext .w32 .w64` | `u32` | `u64` | `x` | `x as u64` |

For `mul_wide`, both operands are below `2^32`, so the product is below `2^64` and the mask does not change it. For `shr`, the shift amount `k` is part of the operation, not an operand.

## Type checker

`wellTyped prog` returns `true` exactly when all of the following hold:

- Each instruction has as many operands as its operation takes.
- Each register operand names an earlier register whose type equals the operand slot type.
- Each immediate is below `2^bits` of its operand slot type.
- Each `shr w k` has `k < w`. Rust panics in debug builds and masks the amount in release builds when `k ≥ w`.
- Each `trunc src dst` has `dst < src`, and each `zext src dst` has `src < dst`.
- Each output names a defined register.

## Evaluation

`eval prog inputs` returns the output values, or `none` in these cases:

- The number of inputs differs from the number of declared input types.
- An input does not fit its declared type.
- An operand names an undefined register or an operation gets the wrong number of operands. A well-typed program never hits this case.

The Rust templates are chosen so that, on a well-typed program with inputs that fit, the printed Rust function returns the same values as `eval`. The printer is outside the proof (SPEC §4.2), so snapshot tests and the differential tests of SPEC §7 check this correspondence.
