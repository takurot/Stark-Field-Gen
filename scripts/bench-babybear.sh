#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 || ${RUSTFLAGS:-} != *'-C target-cpu='* ]]; then
    echo 'Usage: RUSTFLAGS="-C target-cpu=..." SFG_BENCH_BACKEND=... scripts/bench-babybear.sh GENERATED_CRATE OUTPUT_DIR' >&2
    exit 2
fi
: "${SFG_BENCH_BACKEND:?set the expected backend}"
field=${SFG_BENCH_FIELD:-babybear}
case "$field" in
    babybear|koalabear|mersenne31|goldilocks) ;;
    *) printf 'Unknown benchmark field %s\n' "$field" >&2; exit 2 ;;
esac

script_dir=$(cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$2"
out=$(cd -- "$2" && pwd)
cpu=$(if [[ $(uname -s) == Darwin ]]; then
    sysctl -n machdep.cpu.brand_string
else
    LC_ALL=C lscpu | awk -F ': *' '/^Model name:/ { print $2 }'
fi)
test -n "$cpu"
printf '%s\n' "$cpu" "$(rustc --version)" "$RUSTFLAGS" > "$out/environment.txt"
export CARGO_TARGET_DIR="${SFG_BENCH_BUILD_DIR:-$out/target}"
export CRITERION_HOME="$out/target/criterion"
cargo bench --locked --jobs 1 --features plonky3 --manifest-path "$1/Cargo.toml" \
    --bench "$field" | tee "$out/criterion.log"
python3 "$script_dir/report-babybear-bench.py" "$out" "$field" | tee "$out/result.md"
