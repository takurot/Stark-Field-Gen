"""Fail if any shipping field/target lacks matching Phase 3 benchmark evidence."""

import json
import math
import os
from pathlib import Path
import sys

FIELDS = ("babybear", "koalabear", "mersenne31", "goldilocks")
NATIVE_FLAGS = {"avx512f", "avx512dq", "avx512bw", "avx512cd", "avx512vl"}
OPERATIONS = {"add", "mul", "square", "dot"}


def load(path):
    return json.loads(path.read_text())


def verify(record, field, backend, revision, run_id):
    bits = 64 if field == "goldilocks" else 32
    lanes = {"fallback": 1, "neon": 128 // bits, "avx2": 256 // bits, "avx512": 512 // bits}
    assert record["field"] == field and record["backend"] == f"{backend}/{lanes[backend]}", record
    assert record["comparison"] == f"{backend}/{lanes[backend]}", record
    assert record["revision"] == revision and record["run_id"] == run_id, record
    assert isinstance(record["attempt"], int) and record["attempt"] > 0, record
    assert record["cpu"].strip() and record["rustc"].startswith("rustc "), record
    assert "-C target-cpu=" in record["rustflags"], record
    assert record["samples"] >= 40 and record["arithmetic_elements"] > 0 and record["kernel_elements"] > 0, record
    expected = OPERATIONS if field == "mersenne31" else OPERATIONS | {"ntt"}
    assert record["operations"].keys() == expected, record
    assert record["minimum_ratio"] == 0.95 and record["pass"] is True, record
    rates = []
    for name, operation in record["operations"].items():
        ours = operation["generated_elements_per_second"]
        theirs = operation["upstream_elements_per_second"]
        ratio = operation["ratio"]
        assert all(math.isfinite(value) and value > 0 for value in (ours, theirs, ratio)), operation
        assert math.isclose(ratio, ours / theirs) and ratio >= 0.95, operation
        rates.append(f"{name} {ratio:.2%}")
    return ", ".join(sorted(rates))


def latest(paths, revision, run_id):
    candidates = [(path, load(path)) for path in sorted(paths)]
    records = [
        (path, record) for path, record in candidates
        if record.get("run_id") == run_id and record.get("revision") == revision
    ]
    assert records, "Missing evidence for this revision and workflow run"
    return max(records, key=lambda candidate: candidate[1]["attempt"])


def main():
    evidence = Path(sys.argv[1])
    decision = load(Path(sys.argv[2]))
    revision = os.environ["GITHUB_SHA"]
    run_id = int(os.environ["GITHUB_RUN_ID"])
    assert isinstance(decision["ship"], bool), decision
    assert decision["backend"] == decision["comparison"] == "neon/2", decision
    assert decision["minimum_ratio"] == 0.95, decision
    assert decision["operations"].keys() == OPERATIONS | {"ntt"}, decision
    for operation in decision["operations"].values():
        ours = operation["generated_elements_per_second"]
        theirs = operation["upstream_elements_per_second"]
        ratio = operation["ratio"]
        assert all(math.isfinite(value) and value > 0 for value in (ours, theirs, ratio)), operation
        assert math.isclose(ratio, ours / theirs), operation
    assert decision["ship"] == all(
        operation["ratio"] >= decision["minimum_ratio"]
        for operation in decision["operations"].values()
    ), decision
    print(f"## Phase 3 benchmark evidence\n\nRevision `{revision}`\n")
    for field in FIELDS:
        backends = ["fallback", "avx2"]
        if field != "goldilocks" or decision["ship"]:
            backends.append("neon")
        for backend in backends:
            _, record = latest(
                evidence.glob(f"{field}-benchmark-{backend}-*/**/benchmark-evidence.json"),
                revision,
                run_id,
            )
            print(f"- {field} {backend} — {verify(record, field, backend, revision, run_id)}")

    # Actions extracts a single matching artifact directly into the download directory.
    availability_path, availability = latest(
        [*evidence.glob("availability.json"), *evidence.glob("native-avx512-*/availability.json")],
        revision,
        run_id,
    )
    assert availability["native"] is True and availability["architecture"] == "x86_64", availability
    assert NATIVE_FLAGS.issubset(availability["cpu_flags"]) and availability["missing_cpu_flags"] == [], availability
    platform = availability["platform"]
    for field in FIELDS:
        record = load(availability_path.parent / field / "benchmark-evidence.json")
        assert record["attempt"] == availability["attempt"] and record["cpu"] == availability["cpu"], record
        assert record["rustflags"] == "-C target-cpu=x86-64-v4", record
        print(f"- {field} AVX-512 on {platform} — {verify(record, field, 'avx512', revision, run_id)}")


if __name__ == "__main__":
    main()
