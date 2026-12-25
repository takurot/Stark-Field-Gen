# Stark-Field-Gen

> Formally verified (Lean 4) SIMD finite-field crate generator for STARK prime fields.

A tool (working name: `stark-field-gen`) that proves, in Lean 4, the arithmetic correctness and overflow freedom of 31-bit / 64-bit STARK prime fields (BabyBear, KoalaBear, Mersenne31, Goldilocks), and generates Rust crates with AVX2 / AVX-512 / NEON support. The generated crates aim to be compatible with `p3-field` from [Plonky3](https://github.com/Plonky3/Plonky3).

## Status

**Phase 1 (MVP) in progress.** The task plan is in [docs/PLAN.md](docs/PLAN.md). The functional specification is in [docs/SPEC.md](docs/SPEC.md) (written in Japanese).

## Goals

- **Verified arithmetic:** Prove in Lean 4 that each operation, such as Montgomery multiplication and special-form reduction, agrees with field arithmetic over `ZMod p`. Also prove that each SIMD lane agrees with the scalar operation.
- **Emit exactly what was proven:** Proofs are stated over a low-level IR defined in Lean (`SimdIR`), and the same IR is mechanically lowered to Rust. A manifest cross-checks proofs against the IR.
- **A small, enumerable TCB:** Only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are allowed. Every trusted component is recorded in `PROVENANCE.json`.
- **Drop-in compatibility:** Implement the traits of a pinned `p3-field` version, with the same value ranges and serialization format as the upstream types.
- **Reproducibility and auditing:** The same inputs produce a byte-for-byte identical crate. `audit` regenerates the crate from a trusted configuration and compares the result.

## Targets

| Field | Prime $p$ | Representation |
| --- | --- | --- |
| BabyBear | $2^{31} - 2^{27} + 1$ | Montgomery |
| KoalaBear | $2^{31} - 2^{24} + 1$ | Montgomery |
| Mersenne31 | $2^{31} - 1$ | Non-canonical |
| Goldilocks | $2^{64} - 2^{32} + 1$ | Non-canonical |

Target backends are `x86_64` (AVX2, AVX-512), `aarch64` (NEON), and a portable scalar implementation.

## BabyBear fallback

Use the proof checkout and its pinned Lean and Rust toolchains. The sample configuration
generates certified scalar BabyBear arithmetic, conversions, and constants.

```sh
cargo run --locked -- verify --config examples/babybear-fallback.toml
cargo run --locked -- generate --config examples/babybear-fallback.toml --out target/babybear-fallback
cargo test --locked --manifest-path target/babybear-fallback/Cargo.toml
```

`verify` runs the proof and axiom checks and prints the checked IR manifest. On Linux and macOS,
`generate` can reuse an authenticated record from the private `~/.stark-field-gen-cache-v1` directory. The cache binds the record to the host, revision, IR format, and proof inputs. A missing or
invalid record triggers verification. It accepts `--allow-unverified` to emit the bundled multiplication IR
with an explicit warning if verification fails. Use `validate-config --config <path>`
to check settings without invoking Lean.

Audit an existing generated crate from a clean checkout at the generator revision
you trust. Pass the original configuration and, for native packing, the same
trusted conformance records used for generation.

```sh
cargo run --locked -- generate --config examples/babybear-fallback.toml --out target/babybear-audit
cargo run --locked -- audit --crate target/babybear-audit \
  --config examples/babybear-fallback.toml --generator-rev "$TRUSTED_GENERATOR_REV"
```

Audit rebuilds the proofs, compares the candidate with the regenerated crate,
and runs locked Cargo tests in an isolated copy of the regenerated crate. A
file mismatch, symbolic or hard link, or special file returns exit status 3.

The generated crate is `no_std` with an MSRV of Rust 1.99. For the RISC-V guest
build, leave the optional `plonky3` feature disabled. That feature requires
`alloc` and needs atomics through `tracing-core`.

```sh
rustup target add --toolchain 1.99.0 riscv32im-unknown-none-elf
rustup run 1.99.0 cargo build --locked --lib --no-default-features --target riscv32im-unknown-none-elf \
  --manifest-path target/babybear-fallback/Cargo.toml
```

The generated fallback uses `packing::BabyBear` as its width-one `Packing`
type. The AVX2 and NEON register conversion methods are available only when
their corresponding `target_feature` and architecture are enabled.

For native packing, request `avx2` or `neon` alongside `fallback` and pass
`--conformance-dir <dir>` with `avx2.json` or `neon.json` from this revision's
successful native CI jobs. The generated alias selects a native packed type when
the build target and all required CPU features match the record. The generated crate includes SIMD arithmetic and interleave for the admitted
native backends.

Set `integrations.plonky3_compat = true` and `integrations.serde = true` in the
generator configuration to enable the Plonky3 0.8.0 traits by default in the
generated crate. The `integrations.bytemuck` and `integrations.rand` settings
enable byte inspection and rejection sampling, respectively. The Plonky3
adapter provides the pinned BabyBear binomial extensions of degrees 4, 5, and 8.

## Audit a generated crate in GitHub Actions

The [audit Action](action.yml) regenerates a crate from a trusted generator
commit and the original configuration. It compares the candidate with the
regenerated crate and runs locked Cargo tests on the regenerated copy.

To audit a vendored crate in another repository, add this workflow under
`.github/workflows/`. Set `crate` and `config` to the paths used in your
repository. The example runs on GitHub-hosted Ubuntu and pins both the Action
and the generator to a commit from this repository.

```yaml
name: Audit generated field crate
on:
  push:
    branches: [main]
  workflow_dispatch:

permissions:
  contents: read

jobs:
  audit:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v7
        with:
          persist-credentials: false
      - uses: takurot/Stark-Field-Gen@a9c362ec706252af98b9a823b6f46fb4bf16d9ce
        id: field-audit
        with:
          crate: vendor/verified-babybear
          config: audit/babybear.toml
          generator-rev: a9c362ec706252af98b9a823b6f46fb4bf16d9ce
```

| Input | Required | Meaning |
| --- | --- | --- |
| `crate` | Yes | Directory containing the candidate crate exactly as generated. |
| `config` | Yes | Original TOML configuration obtained from a trusted source. For a scalar example, see [BabyBear fallback](examples/babybear-fallback.toml). |
| `generator-rev` | Yes | Full lowercase commit SHA of the trusted generator revision used to build the crate. Update it to the revision you intend to trust. |
| `conformance-dir` | For native generation | Directory containing the same trusted backend conformance records used to generate the candidate. |

Relative paths resolve from `GITHUB_WORKSPACE`. Keep the trusted configuration
and conformance records outside the candidate directory. When auditing a
candidate from a PR, source the expected configuration, generator SHA, and
conformance records from a maintainer-controlled revision.

The Action succeeds when the audit exits with code `0`. A candidate mismatch
returns `3` and fails the step. Other nonzero statuses also fail the step.
After the audit command runs, its status is available as
`steps.field-audit.outputs.exit-code`. The
[Audit Action workflow](.github/workflows/audit-action.yml) checks both an
original crate and a modified copy.

## Custom Montgomery fields

Use a prime strictly between 2³⁰ and 2³¹. The generator routes the four preset moduli
to their preset implementations. Start with [the custom configuration](examples/custom-prime.toml)
and choose your modulus, package name, and backends.

```sh
cargo run --locked -- verify --config examples/custom-prime.toml
cargo run --locked -- generate --config examples/custom-prime.toml --out target/custom-prime
```

The generated `packing::CustomPrime` implements the pinned Plonky3 traits, including
`TwoAdicField`. Custom crates provide trait compatibility only. Their tests use a mathematical
reference for field arithmetic, and their provenance records the hashes of the generated Lean
certificate source and manifest driver. To audit the output, pass the same configuration,
generator revision, and any native conformance records used for `generate`.

## Roadmap

| Phase | Scope |
| --- | --- |
| Phase 0 | Proof of concept: BabyBear scalar Montgomery multiplication, from proof to generated Rust |
| Phase 1 | BabyBear + AVX2 / NEON, Plonky3 adapter |
| Phase 2 | KoalaBear, Mersenne31 |
| Phase 3 | Goldilocks, AVX-512 |
| Phase 4 (v1.0) | 31-bit custom primes, audit action for GitHub Actions |

See §9 of [docs/SPEC.md](docs/SPEC.md) for details.

## Development

```sh
lake exe cache get   # download prebuilt Mathlib instead of building it
lake build
cargo test --workspace --locked
scripts/pipeline.sh  # proofs, manifest, generated crate in target/generated/, its tests
```

For the Phase 0 pipeline, `stark-field-gen print-poc` trusts the provenance of the manifest it reads. `scripts/pipeline.sh` is the supported path, because it builds and audits the proofs before it writes the manifest. See "Collation" in [docs/SIMDIR.md](docs/SIMDIR.md).

Toolchains are pinned in `lean-toolchain` (Lean 4 v4.34.1, Mathlib v4.34.1 in `lake-manifest.json`) and `rust-toolchain.toml` (Rust 1.99.0).

## License

Stark-Field-Gen is licensed under the [Apache License, Version 2.0](LICENSE).
