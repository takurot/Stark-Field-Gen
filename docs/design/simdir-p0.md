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
| `StarkFieldGen/Audit/Axioms.lean`, `AxiomCheck.lean` | P0-06 |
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
- `Required` contains `wellTyped prog = true` and the checked signature `prog.sig? = some ([.u32, .u32], [.u32])` besides the value statements. Without the signature, a program that appends `zext32_64` to the correct result would satisfy the value statements, because `eval` returns `Nat`s.
- `VerifiedOp` carries `params : RepParams rep p`, for Montgomery `{mu // Monty.Params p mu}`, rather than a free list of constants. `Params` requires `p` to be an odd prime below `2^31`, so a certificate cannot pick a degenerate modulus such as `0`, for which `V p` is empty and `Required` holds vacuously. The manifest's `consts` are read from `params`, so they are the validated values. `Required` keeps `V p` membership of the inputs as its only hypotheses (SPEC §4.3).
- Theorem 3 (exactness) stays out of `Required`. `Required` is fixed per operation kind, but exactness names intermediate registers and the integer value each must hold, which only make sense for one program. Folding it in would make `Required` describe `mulProg` rather than every Montgomery `mul`. `mulProg_exact` proves it for the program the manifest exports, and `Check/Axioms.lean` pins its axioms.
- `cert% c` builds a registry entry from the constant `c`, storing `c`'s resolved name next to its value, so the manifest's `cert` field names the constant whose value it exports.
- The manifest executable links the certificates natively, so building it compiles the C code of every imported Mathlib module once (about 1,800 files, cached in `.lake/build`).

## Axiom and attribute audit (P0-06)

`lake exe axiomcheck` (`StarkFieldGen/Audit/Axioms.lean`) imports three roots, the library `StarkFieldGen`, the `manifest` root `StarkFieldGen.Cert.Manifest`, and its own module, and reports four kinds of violation. A module is *audited* unless its root is the toolchain (`Init`, `Std`, `Lean`, `Lake`) or a package pinned by `lake-manifest.json`. Those are in the TCB (SPEC §4.2). A new dependency is audited until someone adds it to the trusted list.

| Scope | Checked declarations | Fails on |
| --- | --- | --- |
| `[module]` | Every `.lean` file under `StarkFieldGen/` | A file whose module no root imports |
| `[decl]` | Every declaration of an audited module, theorems and definitions alike | An axiom outside `propext`, `Classical.choice`, `Quot.sound`, including `sorryAx`. A statement `@f = @g` for constants `f` and `g` |
| `[cert]` | Every certificate in `allCerts`, with its transitive dependencies | The same axioms, and any reachable audited constant that is `unsafe`, `partial`, `opaque`, `@[implemented_by]`, or `@[extern]` |
| `[registry]` | `allCerts` and everything it reaches outside the certificates, such as `CertEntry` and the indices | An entry not built by `cert% c` for a constant `c`, and the attributes `[cert]` rejects |

Choices:

- `[decl]` covers all declarations rather than only public theorems. A `sorry` in an unused definition would otherwise pass.
- The `manifest` root is audited because it is the code that turns certificates into IR files, and `[module]` makes sure no project file escapes the roots. It reads the same file list as `inputsDigest` (`StarkFieldGen/Cert/Inputs.lean`), so every Lean file hashed into a manifest is audited. The library target builds every module under `StarkFieldGen/` (`globs` in `lakefile.toml`), so `lake build` produces the `.olean` files the checker imports.
- Two modules defining `main` cannot share one environment, so the checker's `main` is in `AxiomCheck.lean` at the repository root and `StarkFieldGen/Audit/Axioms.lean` can be imported next to the `manifest` root.
- The attribute walk stops at trusted constants. Imports form a DAG, so a trusted constant cannot refer to an audited one. Trusted constants such as `Nat.add` are `@[extern]` and are part of the Lean runtime we already trust.
- The manifest serializes `cert.prog` with compiled code. Every flagged attribute is a way for compiled code to differ from the term the kernel checked. A `partial def` is an `opaque` constant whose code comes from an `_unsafe_rec` definition, so the walk flags `opaque` in general.
- `@[csimp]` makes compiled code call `g` where the kernel term has `f`, given a lemma `@f = @g`. The attribute walk follows kernel terms, so it would never see an `@[implemented_by]` on `g`. Audited modules therefore may not declare `@f = @g`, the only statement `@[csimp]` accepts. The check is on the statement rather than the attribute because `attribute [local csimp]` changes the module's compiled code and leaves no trace in the `.olean`. A `@[csimp]` lemma from a trusted package redirects to trusted code, so it needs no check.
- The manifest iterates the compiled value of `allCerts`, while `[registry]` parses its kernel body. An `@[implemented_by]` on the registry would make the manifest export a list the checker never saw, so the attribute walk also starts at the registry. CI also checks that the BabyBear manifest has exactly one entry, `StarkFieldGen.BabyBear.mulCert` with modulus `0x78000001`.
- Axioms are recomputed from kernel terms with a cache shared across all declarations. The checker does not trust the axiom summaries stored in `.olean` files and does not load environment extensions, which keeps memory low.
- `StarkFieldGen/Check/Axioms.lean` keeps `#guard_msgs` pins on the headline theorems and on `BabyBear.mulCert`, so `lake build` fails early. `axiomcheck` is the exhaustive gate.

`scripts/check-axiom-negatives.sh` runs the checker on the library, which must pass, and on six modules under `test/AxiomNegatives/`, which are not part of the library. Each must fail with the listed violations:

| Module | Contents | Expected report |
| --- | --- | --- |
| `Sorry` | A certificate whose proof reaches `sorry` through a lemma | `[cert]` with `sorryAx` |
| `CustomAxiom` | A certificate proved by a custom axiom, and an unrelated theorem using another custom axiom | `[cert]` for the first axiom, `[decl]` for the second |
| `Forbidden` | Certificates whose programs reach a `partial def`, an `@[implemented_by]` swap, and an `@[extern]` | One `[cert]` line per attribute |
| `Registry` | A hand-built registry entry whose name is not the certificate it holds | `[registry]` |
| `RegistrySwap` | A registry whose kernel value holds `BabyBear.mulCert` and whose `@[implemented_by]` value is empty | `[registry]` for the attribute |
| `CSimp` | Certificates whose programs `@[csimp]` lemmas redirect to an `@[implemented_by]` program, one global and one `local` | `[decl]` for each lemma |
