"""Compare Criterion medians for two generated Montgomery fields on one host."""

import json
import math
import os
import platform
from pathlib import Path
import re
import subprocess
import sys

OPERATIONS = ("add", "mul", "square", "dot", "ntt")
MINIMUM_RATIO = 0.95
METADATA = re.compile(
    r"^SFG_BENCH_METADATA generated=(\S+) (?:upstream|comparison)=(\S+)"
    r" arithmetic_elements=(\d+) kernel_elements=(\d+) samples=(\d+)"
    r"(?: ntt_elements=(\d+))?$",
    re.MULTILINE,
)


def run(crate, bench, out, flags, expected):
    out.mkdir(parents=True, exist_ok=False)
    env = os.environ | {
        "RUSTFLAGS": flags,
        "CARGO_TARGET_DIR": str(out.parent / "build"),
        "CRITERION_HOME": str(out / "criterion"),
    }
    cmd = [
        "cargo", "bench", "--locked", "--jobs", "1", "--features", "plonky3",
        "--manifest-path", str(crate / "Cargo.toml"), "--bench", bench, "--", "generated",
    ]
    with (out / "criterion.log").open("w") as log:
        with subprocess.Popen(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True) as process:
            for line in process.stdout:
                print(line, end="", flush=True)
                log.write(line)
            status = process.wait()
    if status:
        raise SystemExit(status)
    log = (out / "criterion.log").read_text()
    matches = METADATA.findall(log)
    if len(matches) != 1:
        raise SystemExit(f"Expected one benchmark configuration in {out / 'criterion.log'}")
    backend, comparison, arithmetic, kernel, samples, ntt = matches[0]
    if bench == "custom_prime" and comparison != "generated-preset":
        raise SystemExit("Expected custom-prime benchmark mode")
    ntt_override = re.search(r"^SFG_BENCH_NTT_ELEMENTS (\d+)$", log, re.MULTILINE)
    if ntt_override:
        ntt = ntt_override[1]
    if backend != expected:
        raise SystemExit(f"{bench} selected {backend}, expected {expected}")
    sizes = dict.fromkeys(OPERATIONS[:3], int(arithmetic))
    sizes.update(dot=int(kernel), ntt=int(ntt or kernel))
    sample_count = int(samples)
    if min(sizes.values()) <= 0 or sample_count < 40:
        raise SystemExit(f"Invalid benchmark sizes or sample count: {matches[0]}")
    rates = {}
    for operation, size in sizes.items():
        entry = out / "criterion" / operation / "generated" / "new"
        estimate = json.loads((entry / "estimates.json").read_text())["median"]["point_estimate"]
        times = json.loads((entry / "sample.json").read_text())["times"]
        if not math.isfinite(estimate) or estimate <= 0 or len(times) != sample_count:
            raise SystemExit(f"Invalid median or sample count under {entry}")
        rates[operation] = size * 1e9 / estimate
    return sizes, sample_count, rates


def main():
    custom, koala, out = (Path(arg).resolve() for arg in sys.argv[1:])
    flags = os.environ["RUSTFLAGS"]
    if "-C target-cpu=" not in flags:
        raise SystemExit("RUSTFLAGS must specify -C target-cpu")
    backend = os.environ["SFG_BENCH_BACKEND"]
    width = {"fallback": 1, "avx2": 8, "avx512": 16, "neon": 4}[backend]
    expected = f"{backend}/{width}"
    if platform.system() == "Darwin":
        model = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    else:
        cpu = subprocess.check_output(["lscpu", "--json"], text=True)
        model = next(row["data"] for row in json.loads(cpu)["lscpu"] if row["field"] == "Model name:")
    rustc = subprocess.check_output(["rustc", "--version"], text=True).strip()
    preset_sizes, preset_samples, preset_rates = run(koala, "koalabear", out / "koalabear", flags, expected)
    sizes, samples, custom_rates = run(custom, "custom_prime", out / "custom", flags, expected)
    if sizes != preset_sizes or samples != preset_samples:
        raise SystemExit("Generated crates used different input sizes or sample counts")
    rows = {}
    for operation in OPERATIONS:
        generated = custom_rates[operation]
        comparison = preset_rates[operation]
        rows[operation] = {
            "custom_elements_per_second": generated,
            "koalabear_elements_per_second": comparison,
            "ratio": generated / comparison,
        }
    passed = all(row["ratio"] >= MINIMUM_RATIO for row in rows.values())
    record = {
        "revision": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
        "cpu": model,
        "rustc": rustc,
        "rustflags": flags,
        "custom": expected,
        "comparison": expected,
        "comparison_field": "generated KoalaBear",
        "samples": samples,
        "input_elements": sizes,
        "minimum_ratio": MINIMUM_RATIO,
        "pass": passed,
        "operations": rows,
    }
    if "GITHUB_RUN_ID" in os.environ:
        record["run_id"] = int(os.environ["GITHUB_RUN_ID"])
        record["attempt"] = int(os.environ["GITHUB_RUN_ATTEMPT"])
    (out / "benchmark-evidence.json").write_text(json.dumps(record, indent=2) + "\n")
    lines = [
        "## Custom prime and generated KoalaBear median throughput", "",
        f"- CPU `{model}`, compiler `{rustc}`, flags `{flags}`",
        f"- Custom and KoalaBear backend `{expected}`, samples {samples}", "",
        "| Operation | Elements | Custom elements/s | KoalaBear elements/s | Ratio |",
        "| --- | ---: | ---: | ---: | ---: |",
    ]
    for operation, row in rows.items():
        lines.append(
            f"| {operation} | {sizes[operation]} | {row['custom_elements_per_second']:,.0f}"
            f" | {row['koalabear_elements_per_second']:,.0f} | {row['ratio']:.2%} |"
        )
    lines.extend(("", f"95% threshold: {'PASS' if passed else 'FAIL'}."))
    (out / "result.md").write_text("\n".join(lines) + "\n")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
