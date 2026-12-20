#!/usr/bin/env bash
set -euo pipefail

generator=$1
conformance=$2
out=$3
config=examples/custom-prime.toml
crate="$out/crate"
revision=$(git rev-parse HEAD)

mkdir -p "$out"
"$generator" verify --config "$config" > "$out/verified-manifest.json"
jq -e '
  .customConstants.twoAdicity == 25 and
  all(.entries[]; .modulus == "0x7e000001" and .rep == "monty") and
  ([.entries[] | select(.backend == "scalar").op] | sort) ==
    ["add", "as_canonical_u32", "as_canonical_u64", "double", "exp_u64", "from_checked",
     "from_int", "from_unchecked", "halve", "mul", "neg", "square", "sub", "try_inverse"] and
  ([.entries[] | .backend] | unique) == ["avx2", "avx512", "neon", "scalar"] and
  (.entries as $entries | all(["avx2", "avx512", "neon"][]; . as $backend |
    ([$entries[] | select(.backend == $backend).op] | sort) ==
      ["add", "halve", "interleave", "mul", "neg", "square", "sub"]))
' "$out/verified-manifest.json"

"$generator" generate --config "$config" --conformance-dir "$conformance" --out "$crate"
jq -e --arg revision "$revision" --slurpfile verified "$out/verified-manifest.json" '
  .verification_status == "verified" and .generator_revision == $revision and
  (.lean.custom_certificate_source_sha256 | test("^[0-9a-f]{64}$")) and
  (.lean.custom_manifest_driver_sha256 | test("^[0-9a-f]{64}$")) and
  .ir_manifest == $verified[0] and .compatibility == ["trait"] and .p3_field_version == "0.8.0" and
  ([.packing_conformance[].backend] | sort) == ["avx2", "avx512", "neon"]
' "$crate/PROVENANCE.json"
"$generator" audit --config "$config" --conformance-dir "$conformance" \
    --generator-rev "$revision" --crate "$crate" | tee "$out/audit.log"

consumer="$out/consumer"
mkdir -p "$consumer/src"
cat > "$consumer/Cargo.toml" <<'TOML'
[package]
name = "stark-field-gen-custom-consumer"
version = "0.0.0"
edition = "2021"

[dependencies]
p3-field = "=0.8.0"
verified-custom-prime = { path = "../crate", features = ["plonky3"] }

[workspace]
TOML
cat > "$consumer/src/lib.rs" <<'RUST'
use p3_field::{PackedFieldPow2, PrimeField32, TwoAdicField};
use verified_custom_prime::packing::CustomPrime;

fn require_field<F: PrimeField32 + TwoAdicField>()
where
    F::Packing: PackedFieldPow2,
{
}

pub fn verify_adapter() {
    require_field::<CustomPrime>();
}
RUST
cp "$crate/Cargo.lock" "$consumer/Cargo.lock"
cargo check --manifest-path "$consumer/Cargo.toml" 2>&1 | tee "$out/consumer.log"
