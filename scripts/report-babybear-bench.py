"""Report the SPEC §8 median-throughput gate for the BabyBear preset."""
import json
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
cpu, rustc, flags = (out / "environment.txt").read_text().splitlines()
metadata = re.search(
    r"^SFG_BENCH_METADATA generated=(\S+) upstream=(\S+) arithmetic_elements=(\d+) kernel_elements=(\d+) samples=(\d+)$",
    (out / "criterion.log").read_text(),
    re.MULTILINE,
)
if metadata is None:
    raise SystemExit("Missing verified benchmark configuration")
generated, upstream, arithmetic_size, kernel_size, samples = metadata.groups()
print(f"""# BabyBear benchmark

- CPU `{cpu}`
- Compiler `{rustc}`
- RUSTFLAGS `{flags}`
- Input elements per add, mul, and square {arithmetic_size}
- Input elements per dot and NTT {kernel_size}
- Criterion samples per implementation and operation {samples}
- Generated backend and lane count `{generated}`
- Plonky3 0.8.0 backend and lane count `{upstream}`
- SPEC §8 branch uses upstream BabyBear at the same build settings. The minimum median throughput ratio is 95%.

| Operation | Generated elements/s | Upstream elements/s | Ratio | Verdict |
| --- | ---: | ---: | ---: | --- |""")

success = True
for op in ("add", "mul", "square", "dot", "ntt"):
    size = arithmetic_size if op in ("add", "mul", "square") else kernel_size
    medians = []
    for mode in ("generated", "upstream"):
        entry = out / "target" / "criterion" / op / mode / "new" / "estimates.json"
        medians.append(json.loads(entry.read_text())["median"]["point_estimate"])
    generated_rate, upstream_rate = (int(size) * 1e9 / value for value in medians)
    ratio = generated_rate / upstream_rate
    verdict = "PASS" if ratio >= 0.95 else "FAIL"
    success = success and verdict == "PASS"
    print(f"| {op} | {generated_rate:,.0f} | {upstream_rate:,.0f} | {ratio:.2%} | {verdict} |")
sys.exit(0 if success else 1)
