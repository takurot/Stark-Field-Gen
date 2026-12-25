# Goldilocks fallback throughput

The fallback dot product ran at about 89% of Plonky3 throughput on the
Xeon 6975P-C and Xeon Platinum 8573C. The Platinum also missed the threshold
on addition. [Issue #95](https://github.com/takurot/Stark-Field-Gen/issues/95)

The baseline generated code checked the stored representative of each product
before adding it to the dot accumulator. Without that check, LLVM can also
fold the second operand load into the elementwise `add` instruction. The new
x86-64 fallback path keeps the two-correction arithmetic and uses compiler
hints on the rare second carry and borrow. The borrow hint applies to scalar
subtraction, which the NTT butterfly uses. Marking the second carry cold
without the borrow hint recovered add and dot throughput on the Platinum,
but NTT remained below 95%. Register allocation and instruction scheduling
also changed, so the comparisons do not isolate the cost of one instruction.

## Reproduce the comparison

The diagnostic workflow copies the baseline `generated-native-goldilocks`
artifact and replaces the two scalar functions in the candidate. It builds
both binaries with Rust 1.99.0 and `-C target-cpu=x86-64`. Each CPU runs
alternating baseline and candidate samples with the same Plonky3 0.8.0
reference, 40 Criterion samples per operation, 4096 elements for the dot
product, and the existing 95% threshold for each of the five operations.
[Baseline artifact](https://github.com/takurot/Stark-Field-Gen/actions/runs/50641156038),
[diagnostic workflow](https://github.com/takurot/Stark-Field-Gen/blob/537b8f3e48e8919c8c4f2d307d671568d57bc4b7/.github/workflows/goldilocks-fallback-diagnostics.yml)

Download the `goldilocks-fallback-*` artifacts for the CPU model, source
hashes, per-run results, and disassemblies. Search each `*.asm.gz` file for
the generated and upstream `criterion::bencher::Bencher::iter` symbols for
closure 3 of `goldilocks::compare`.
[Xeon benchmark evidence](https://github.com/takurot/Stark-Field-Gen/actions/runs/50816547944),
[8573C repeat benchmark](https://github.com/takurot/Stark-Field-Gen/actions/runs/50818107174)

## Throughput by CPU

The table shows median throughput relative to Plonky3 and the observed
range. Each CPU model had three runners. All nine 6975P-C runs and all
thirteen 8573C runs passed all five operations with the candidate. Across
all operations, the lowest candidate ratio was 99.09% on the 6975P-C and
98.66% on the 8573C.

| CPU | Operation | Baseline | Candidate |
| --- | --- | ---: | ---: |
| Xeon 6975P-C | Add | 100.01% [99.74%, 100.27%] | 99.95% [99.82%, 100.11%] |
| Xeon 6975P-C | Dot | 88.89% [88.18%, 89.72%] | 113.99% [113.62%, 114.83%] |
| Xeon 6975P-C | NTT | 107.52% [107.12%, 107.93%] | 99.74% [99.09%, 100.36%] |
| Xeon Platinum 8573C | Add | 86.06% [85.25%, 87.27%] | 99.99% [99.32%, 100.30%] |
| Xeon Platinum 8573C | Dot | 88.95% [88.31%, 89.08%] | 112.46% [110.84%, 116.16%] |
| Xeon Platinum 8573C | NTT | 104.33% [103.69%, 104.70%] | 99.12% [98.78%, 101.36%] |

## Correctness checks

The verification run built the Lean proofs, collated the IR, and generated the
Goldilocks fallback crate. The generated crate passed all 36 x86-64 fallback
tests. Its emitted add and subtract functions match the printer, and its
scalar add and subtract certificate records match the baseline.
[Verification and generated crate evidence](https://github.com/takurot/Stark-Field-Gen/actions/runs/50816925547)

## Earlier experiments

- Removing only the check regressed dot throughput on all four AMD runners. [Comparison](https://github.com/takurot/Stark-Field-Gen/actions/runs/50808012625)
- Keeping both carry corrections in one assembly block passed all ten 6975P-C runs and one of ten 8573C runs. On the latter CPU, median add and dot throughput were 90.84% and 94.27%. [Carry-chain comparison](https://github.com/takurot/Stark-Field-Gen/actions/runs/50810465040)
- Letting LLVM lower the addition with an assembly hint on the second carry passed add and dot on all twelve 6975P-C runs. NTT missed three runs and reached a minimum of 93.71%. [Memory-operand comparison](https://github.com/takurot/Stark-Field-Gen/actions/runs/50813150909)
- Marking the second carry cold passed add and dot on six 8573C runs. NTT was 93.42% to 94.13%. [Cold carry comparison](https://github.com/takurot/Stark-Field-Gen/actions/runs/50814884550)
