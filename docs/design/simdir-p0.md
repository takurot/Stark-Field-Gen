# SimdIR design for Phase 0

Design for PLAN P0-02 to P0-07. Two candidates were sketched (an intrinsically typed IR over `BitVec`, and a first-order IR with a decidable checker over `Nat`). This document records the synthesis.

## Decisions

| Topic | Choice | Reason |
| --- | --- | --- |
| Typing | First-order `Instr` list plus `wellTyped : Program → Bool`. `VerifiedOp` carries `wellTyped prog = true` as a field | Avoids `HList`/`Eq.rec` casts that block `rfl`. Ill-typed programs cannot become certificates |
| Value domain | `Nat`, every op masks its result to the output width | Proofs reduce to linear arithmetic closed by `omega` |
| Ops | One output per instruction. Borrow is a separate `ltu` op, not a two-output `sub_borrow` | Keeps SSA numbering one register per instruction, so the printer is a fixed template per op |
| Constants | `mulProg (p mu : Nat) : Program` writes `p` and `mu` as immediates. Theorems quantify over `p`, `mu` | The serialized IR and its digest pin the constants. Proofs stay parametric (SPEC §1.3) |
| Junk semantics | `eval` returns `none` on arity mismatch. The checker rejects `shr` with `k ≥ bits`, `trunc`/`zext` with equal widths, and immediates that do not fit | Lean and Rust semantics agree on every well-typed program |
| Primality | Lucas (`lucas_primality`) with witness 31 for BabyBear. Not `norm_num` | `norm_num`'s prime extension overflows the kernel stack above 25 bits |
| Serialization | JSON via `Lean.Json`, compressed. Keys are sorted (TreeMap). Immediates are lowercase hex strings | Deterministic bytes, shared schema with the Rust printer |
| Digest | SHA-256 of the compressed JSON bytes, pure Lean, tested against NIST vectors | The Rust side hashes the same bytes without re-serializing |

## PoC program (BabyBear scalar `mul`)

```
r0: u32 = a              r1: u32 = b
r2: u64 = mul_wide r0 r1                 x = a*b
r3: u64 = mul64 r2 #mu                   x*mu (wrapping)
r4: u64 = and64 r3 #0xffffffff           t
r5: u64 = mul64 r4 #p                    u = t*p
r6: u64 = sub64 r2 r5                    d (wrapping)
r7: bool = ltu64 r2 r5                   borrow
r8: u64 = shr64 r6 32
r9: u32 = trunc64_32 r8                  hi
r10: u32 = select32 r7 #p #0             corr
r11: u32 = add32 r9 r10                  out
```

This follows Plonky3's `monty_reduce` line for line.

## Proof route

1. `eval (mulProg p mu) [a, b] = some [montyRef p mu a b]` by `simp only` on the evaluator, then `rfl`.
2. `montyRef` to Nat facts: `x < p·2^32`, `t < 2^32`, `u ≡ x [MOD 2^32]` (from `mu·p ≡ 1`), then `omega` for Theorem 1, the Theorem 3 lemmas, and the key identity `2^32·out + t·p = a·b + (borrow ? 2^32·p : 0)`.
3. Cast the identity to `ZMod p`. `p ↦ 0` gives `R·out = a·b`. `R` is a unit because `p` is odd. Theorem 2 follows.

No `native_decide`, `bv_decide`, or `decide` on large values.

## Modules

| File | Task |
| --- | --- |
| `StarkFieldGen/IR/Syntax.lean`, `IR/Semantics.lean`, `IR/Check.lean`, `docs/SIMDIR.md` | P0-02 |
| `StarkFieldGen/Field/Monty.lean`, `Field/BabyBear.lean` | P0-03 |
| `StarkFieldGen/Ops/MontyMul.lean` | P0-04 |
| `StarkFieldGen/Cert/*.lean`, `Main` for `lake exe manifest` | P0-05 |
| `StarkFieldGen/Audit/Axioms.lean` | P0-06 |
| `generator/src/{ir,print}.rs` | P0-07 |

Imports stay minimal (`Mathlib.Data.ZMod.Basic`, `Mathlib.NumberTheory.LucasPrimality`, `Mathlib.Data.Nat.ModEq`), never `import Mathlib`, to keep memory low on 8 GiB machines.

## Serialization format decision (P0-05)

PLAN P0-05 leaves the choice between JSON and S-expressions to this task. We chose JSON, printed by `Lean.Json.compress`. The schema is in [SIMDIR.md](../SIMDIR.md#json-format).

| Criterion | JSON | S-expression |
| --- | --- | --- |
| Lean printer | `Lean.Json` ships with the toolchain. `compress` prints sorted keys without whitespace, so canonical bytes need no extra code | No printer in core. We would write one and define the canonical spacing and atom quoting ourselves |
| Rust reader (P0-07) | `serde_json` with derived types | A hand-written parser or an extra crate |
| Large integers | Some parsers read numbers as doubles, so immediates and the modulus are hex strings | No precision issue |
| Schema evolution | Named fields, so a new field does not shift positions | Positional, so additions need care |

Further choices:

- Each `Op` constructor is an object tagged by `"kind"` with the constructor's parameters as fields. The JSON mirrors the Lean syntax, and the Rust side can derive the matching enum.
- The IR file holds only the program. The manifest entry holds the modulus, constants, certificate name, and the digest of the IR file's bytes. The printer hashes the bytes it reads and never re-serializes them.
- `Required` contains `wellTyped prog = true` and the checked signature `prog.sig? = some ([.u32, .u32], [.u32])` besides the value statements. Without the signature, a program that appends `zext32_64` to the correct result would satisfy the value statements, because `eval` returns `Nat`s. Theorem 3 (exactness) is not part of `Required`. It stays in separate public lemmas.
- `cert% c` builds a registry entry from the constant `c`, storing `c`'s resolved name next to its value, so the manifest's `cert` field names the constant whose value it exports.
- The manifest executable links the certificates natively, so building it compiles the C code of every imported Mathlib module once (about 1,800 files, cached in `.lake/build`).
