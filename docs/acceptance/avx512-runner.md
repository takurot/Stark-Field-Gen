# Native AVX-512 benchmark runner

Set the repository Actions variable `SFG_AVX512_RUNNER` to a dedicated runner
label, such as `sfg-avx512-native`. The label must resolve only to Linux x86-64
runners that expose `avx512f`, `avx512dq`, `avx512bw`, `avx512cd`, and `avx512vl`
on every CPU available to the job. Use isolated, ephemeral runner instances because the
public repository runs this job on pull requests as well as pushes to `main`.

If the variable is unset, the job fails with a configuration error in the job log.
If the label is configured and no runner matches it, GitHub leaves the job queued.
If a runner lacks the required CPU features, the job fails and the
`native-avx512-<attempt>` artifact records the CPU and missing flags.
Phase 3 acceptance reports failed prerequisites before downloading benchmark evidence.

On a qualified runner, the artifact contains availability evidence and one
benchmark report per preset. Phase 3 checks the CPU, run, attempt, revision,
compiler, flags, and 95% throughput threshold. The SIMD conformance job uses
Intel SDE where required by #46.
