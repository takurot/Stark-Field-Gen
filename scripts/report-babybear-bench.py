"""Report the SPEC §8 median-throughput gate for the selected field preset."""
import json
import math
import os
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
field = sys.argv[2] if len(sys.argv) > 2 else "babybear"
field_name = {
    "babybear": "BabyBear",
    "koalabear": "KoalaBear",
    "mersenne31": "Mersenne31",
    "goldilocks": "Goldilocks",
}[field]
kernel_names = "dot" if field == "mersenne31" else "dot and NTT"
operations = ("add", "mul", "square", "dot")
if field != "mersenne31":
    operations += ("ntt",)
cpu, rustc, flags = (out / "environment.txt").read_text().splitlines()
metadata = re.search(
    r"^SFG_BENCH_METADATA generated=(\S+) upstream=(\S+) arithmetic_elements=(\d+) kernel_elements=(\d+) samples=(\d+)$",
    (out / "criterion.log").read_text(),
    re.MULTILINE,
)
if metadata is None:
    raise SystemExit("Missing verified benchmark configuration")
generated, upstream, arithmetic_size, kernel_size, samples = metadata.groups()
decision = os.environ.get("SFG_BENCH_NEON_DECISION", "") == "1"
if decision and (field != "goldilocks" or generated != "neon/2" or upstream != "neon/2"):
    raise SystemExit("The Goldilocks NEON decision requires two actual NEON packings")
print(f"""# {field_name} benchmark

- CPU `{cpu}`
- Compiler `{rustc}`
- RUSTFLAGS `{flags}`
- Input elements per add, mul, and square {arithmetic_size}
- Input elements per {kernel_names} {kernel_size}
- Criterion samples per implementation and operation {samples}
- Generated backend and lane count `{generated}`
- Plonky3 0.8.0 backend and lane count `{upstream}`
- SPEC §8 branch uses upstream {field_name} at the same build settings. The minimum median throughput ratio is 95%.

| Operation | Generated elements/s | Upstream elements/s | Ratio | Verdict |
| --- | ---: | ---: | ---: | --- |""")

success = True
results = {}
for op in operations:
    size = arithmetic_size if op in ("add", "mul", "square") else kernel_size
    medians = []
    for mode in ("generated", "upstream"):
        entry = out / "target" / "criterion" / op / mode / "new" / "estimates.json"
        estimate = json.loads(entry.read_text())["median"]["point_estimate"]
        if not math.isfinite(estimate) or estimate <= 0:
            raise SystemExit(f"Invalid median point estimate in {entry}")
        medians.append(estimate)
    generated_rate, upstream_rate = (int(size) * 1e9 / value for value in medians)
    ratio = generated_rate / upstream_rate
    verdict = "PASS" if ratio >= 0.95 else "FAIL"
    success = success and verdict == "PASS"
    results[op] = {
        "generated_elements_per_second": generated_rate,
        "upstream_elements_per_second": upstream_rate,
        "ratio": ratio,
    }
    print(f"| {op} | {generated_rate:,.0f} | {upstream_rate:,.0f} | {ratio:.2%} | {verdict} |")
record = {
    "field": field,
    "backend": generated,
    "comparison": upstream,
    "cpu": cpu,
    "rustc": rustc,
    "rustflags": flags,
    "arithmetic_elements": int(arithmetic_size),
    "kernel_elements": int(kernel_size),
    "samples": int(samples),
    "minimum_ratio": 0.95,
    "pass": success,
    "operations": results,
}
if revision := os.environ.get("GITHUB_SHA"):
    record["revision"] = revision
    record["attempt"] = int(os.environ["GITHUB_RUN_ATTEMPT"])
    record["run_id"] = int(os.environ["GITHUB_RUN_ID"])
(out / "benchmark-evidence.json").write_text(json.dumps(record, indent=2) + "\n")
if decision:
    record["ship"] = success
    (out / "neon-decision.json").write_text(json.dumps(record, indent=2) + "\n")
    print("\nNEON decision " + ("GO" if success else "NO-GO"))
    sys.exit(0)
sys.exit(0 if success else 1)
