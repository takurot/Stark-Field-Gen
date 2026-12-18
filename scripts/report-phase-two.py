"""Check complete storage coverage and the latest benchmark result for each build."""
import os
from pathlib import Path
import re
import sys

evidence = Path(sys.argv[1])
fields = {
    "babybear": (2_013_265_921, 5),
    "koalabear": (2_130_706_433, 5),
    "mersenne31": (2_147_483_648, 4),
}

print(f"\nRevision `{os.environ['GITHUB_SHA']}`")
for field, (words, benchmark_operations) in fields.items():
    shards = []
    for path in (evidence / "unary").glob(f"{field}-unary-*.txt"):
        record = re.fullmatch(
            rf"{field} shard (\d+)/(\d+): (\d+) words in \[(\d+)\.\.(\d+)\), elapsed ([0-9.]+) seconds",
            path.read_text().strip(),
        )
        assert record is not None, path
        index, count, size, start, end = map(int, record.groups()[:5])
        assert count == 16 and end - start == size, path
        shards.append((index, start, end, float(record.group(6))))

    assert len(shards) == 16, field
    next_word = 0
    for index, (record_index, start, end, _) in enumerate(sorted(shards), 1):
        assert record_index == index and start == next_word and start < end, field
        next_word = end
    assert next_word == words, field
    print(f"\n## {field}\n")
    print(f"Exhaustive unary check covered {words:,} words")
    print(f"\nShard test times totaled {sum(row[3] for row in shards):.3f} seconds")
    print(f"\nLongest shard ran for {max(row[3] for row in shards):.3f} seconds")

    for backend in ("avx2", "neon", "fallback"):
        attempts = (evidence / "benchmarks").glob(f"{field}-benchmark-{backend}-*")
        latest = max(attempts, key=lambda path: int(path.name.rsplit("-", 1)[1]))
        reports = list(latest.rglob("result.md"))
        assert len(reports) == 1, latest
        report = reports[0].read_text()
        assert report.count("| PASS |") == benchmark_operations and "| FAIL |" not in report, latest
        print(f"\n### {backend}\n")
        print(report.split("\n", 1)[1].strip())
