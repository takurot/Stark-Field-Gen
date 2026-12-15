#!/usr/bin/env bash
# Proof to tested crate in one command: build and audit the Lean proofs, write the IR
# manifest, collate and print the crate, then run the crate's tests.
# Usage: scripts/pipeline.sh [outdir]   (relative to the repository root; default: target/generated)
set -euo pipefail

cd "$(dirname "$0")/.."
out="${1:-target/generated}"
# The manifest records SFG_GENERATOR_REV when it is set, else HEAD, so expect the same.
rev="${SFG_GENERATOR_REV:-$(git rev-parse HEAD)}"

lake build
lake exe axiomcheck
lake exe manifest "$out/manifest"
cargo run --locked --quiet -p stark-field-gen -- print-poc \
  --manifest "$out/manifest" --repo . --rev "$rev" --out "$out/verified-babybear"
cargo test --locked --manifest-path "$out/verified-babybear/Cargo.toml"
