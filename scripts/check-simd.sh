#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 2 ]]; then
    printf 'usage: %s <avx2|avx512|neon> <record.json>\n' "$0" >&2
    exit 2
fi

cd "$(dirname "$0")/.."
backend=$1
record=$2
case "$backend" in
    avx2) module=AVX2; arch=x86_64 ;;
    avx512) module=AVX512; arch=x86_64 ;;
    neon) module=NEON; arch=aarch64 ;;
    *) printf 'unknown SIMD backend: %s\n' "$backend" >&2; exit 2 ;;
esac

rustc_version=$(rustc -vV)
target=$(sed -n 's/^host: //p' <<<"$rustc_version")
if [[ "$target" != "$arch"-* ]]; then
    printf '%s conformance requires a native %s Rust target, got %s\n' "$backend" "$arch" "$target" >&2
    exit 1
fi

out_dir=$(dirname "$record")
mkdir -p "$out_dir"
scratch=$(mktemp -d "$out_dir/.sfg-simd.XXXXXX")
trap 'rm -r "$scratch"' EXIT

model="StarkFieldGen/IR/$module.lean"
vectors="test/conformance/$module.lean"
runner="test/conformance/$backend.rs"
inventory=test/conformance/instructions.tsv
packing=generator/templates/babybear/packing.rs
template="generator/templates/babybear/$backend.rs"
flags=(--edition=2021 -D warnings -C opt-level=2 --target "$target")
revision=$(git rev-parse HEAD)
hash() {
    shasum -a 256 "$1" | cut -d ' ' -f 1
}
runner_hash() {
    shasum -a 256 "$runner" test/conformance/interleave.rs | shasum -a 256 | cut -d ' ' -f 1
}
templates_hash() {
    local -a inputs=("$template" generator/templates/babybear/packed_ops.rs
        "generator/templates/mersenne31/$backend.rs" generator/templates/mersenne31/packing.rs)
    case "$backend" in
        avx512)
            inputs+=(generator/templates/babybear/avx512_common.rs generator/templates/goldilocks/avx512.rs) ;;
        avx2)
            inputs+=(generator/templates/goldilocks/avx2.rs generator/templates/goldilocks/avx2_intrinsics.rs) ;;
        neon)
            inputs+=(generator/templates/goldilocks/neon.rs) ;;
    esac
    inputs+=(generator/templates/goldilocks/packed_square.rs generator/templates/goldilocks/packing.rs)
    shasum -a 256 "${inputs[@]}" | shasum -a 256 | cut -d ' ' -f 1
}
model_sha=$(hash "$model")
runner_sha=$(runner_hash)
vectors_source_sha=$(hash "$vectors")
inventory_sha=$(hash "$inventory")
packing_sha=$(hash "$packing")
templates_sha=$(templates_hash)

lake build "StarkFieldGen.IR.$module" StarkFieldGen.IR.Semantics >&2
lake env lean --run "$vectors" >"$scratch/vectors.tsv"
if [[ ! -s "$scratch/vectors.tsv" ]]; then
    printf 'Lean emitted no %s reference cases\n' "$backend" >&2
    exit 1
fi
LC_ALL=C awk -F '\t' -v backend="$backend" '$1 == backend {print $2}' "$inventory" \
    | LC_ALL=C sort >"$scratch/expected"
cut -f 1 "$scratch/vectors.tsv" | LC_ALL=C sort -u >"$scratch/actual"
if [[ ! -s "$scratch/expected" ]] || ! cmp -s "$scratch/expected" "$scratch/actual"; then
    printf '%s reference cases do not match the instruction inventory\n' "$backend" >&2
    exit 1
fi
features=$(awk -F '\t' -v backend="$backend" '$1 == backend {print $3}' "$inventory" \
    | LC_ALL=C sort -u | jq -Rsc 'split("\n") | map(select(length > 0))')
instructions=$(jq -Rsc 'split("\n") | map(select(length > 0))' <"$scratch/actual")
rustc "${flags[@]}" "$runner" -o "$scratch/runner"
command=("$scratch/runner")
mode=native
cpu=''
sde_version=''
if [[ "$backend" == avx512 ]]; then
    cpu=$(LC_ALL=C lscpu | awk -F ': *' '/^Model name:/ {print $2}')
    test -n "$cpu"
    if ! grep -qw avx512f /proc/cpuinfo || ! grep -qw avx512dq /proc/cpuinfo; then
        : "${SFG_SDE:?AVX-512F/DQ require a capable native CPU or Intel SDE}"
        mode=intel-sde-skx
        sde_version=$("$SFG_SDE" -version 2>&1)
        test -n "$sde_version"
        command=("$SFG_SDE" -skx -- "$scratch/runner")
    fi
fi
cases=$("${command[@]}" <"$scratch/vectors.tsv")
rows=$(wc -l <"$scratch/vectors.tsv")
if [[ ! "$cases" =~ ^[1-9][0-9]*$ ]] || (( cases != rows )); then
    printf 'Rust did not report checking all %s reference cases\n' "$backend" >&2
    exit 1
fi
if [[ "$model_sha" != "$(hash "$model")" || "$runner_sha" != "$(runner_hash)" ||
    "$vectors_source_sha" != "$(hash "$vectors")" || "$revision" != "$(git rev-parse HEAD)" ||
    "$inventory_sha" != "$(hash "$inventory")" ||
    "$packing_sha" != "$(hash "$packing")" || "$templates_sha" != "$(templates_hash)" ]]; then
    printf '%s conformance inputs changed during the run\n' "$backend" >&2
    exit 1
fi

jq -n \
    --arg backend "$backend" --arg target "$target" \
    --argjson features "$features" --argjson instructions "$instructions" \
    --arg mode "$mode" --arg cpu "$cpu" --arg sde_version "$sde_version" \
    --arg inventory "$inventory_sha" --arg packing "$packing_sha" --arg templates "$templates_sha" \
    --arg model "$model_sha" --arg intrinsics "$runner_sha" \
    --arg fixture "$(hash "$scratch/vectors.tsv")" --arg vectors_source "$vectors_source_sha" \
    --arg rustc "$rustc_version" --arg revision "$revision" --argjson cases "$cases" \
    --args '{
        schema_version: 3, backend: $backend, target: $target, cpu_features: $features,
        instructions: $instructions, inventory_sha256: $inventory, packing_sha256: $packing,
        templates_sha256: $templates,
        model_sha256: $model, intrinsics_sha256: $intrinsics, fixture_sha256: $fixture,
        fixture_source_sha256: $vectors_source, cases: $cases, rustc: $rustc,
        rustc_flags: $ARGS.positional, revision: $revision
    } + (if $backend == "avx512" then
        {execution: {mode: $mode, cpu: $cpu, sde_version: $sde_version}}
      else {} end)' -- "${flags[@]}" >"$scratch/record.json"
mv "$scratch/record.json" "$record"
