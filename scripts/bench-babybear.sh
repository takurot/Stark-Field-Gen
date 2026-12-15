#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 || ${RUSTFLAGS:-} != *'-C target-cpu='* ]]; then
    echo 'Usage: RUSTFLAGS="-C target-cpu=..." SFG_BENCH_BACKEND=... scripts/bench-babybear.sh GENERATED_CRATE OUTPUT_DIR' >&2
    exit 2
fi
: "${SFG_BENCH_BACKEND:?set the expected backend}"

script_dir=$(cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$2"
out=$(cd -- "$2" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp "$1"/Cargo.toml "$1"/Cargo.lock "$scratch/"
if [[ -f "$1/build.rs" ]]; then
    cp "$1/build.rs" "$scratch/"
fi
cp -R "$1/src" "$scratch/"
cp "$script_dir/bench-babybear.rs" "$scratch/bench-babybear.rs"
cat >> "$scratch/Cargo.toml" <<'MANIFEST'

[lib]
name = "verified_babybear"

[dev-dependencies.criterion]
version = "=0.8.2"

[[bench]]
name = "babybear"
path = "bench-babybear.rs"
harness = false
MANIFEST

cpu=$(if [[ $(uname -s) == Darwin ]]; then
    sysctl -n machdep.cpu.brand_string
else
    lscpu | awk -F ': *' '/^Model name:/ { print $2; exit }'
fi)
printf '%s\n' "$cpu" "$(rustc --version)" "$RUSTFLAGS" > "$out/environment.txt"
export CARGO_TARGET_DIR="$out/target"
cargo update --workspace --manifest-path "$scratch/Cargo.toml"
cargo bench --locked --jobs 1 --features plonky3 --manifest-path "$scratch/Cargo.toml" \
    --bench babybear | tee "$out/criterion.log"
python3 "$script_dir/report-babybear-bench.py" "$out" | tee "$out/result.md"
