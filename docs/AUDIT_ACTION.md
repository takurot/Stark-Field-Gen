# Audit a generated crate in GitHub Actions

Use the audit action on an Ubuntu runner after downloading or unpacking the
candidate crate. Pass the original configuration and the full commit SHA of the
generator you trust. Obtain those inputs from a trusted checkout or workflow.
Use the same trusted conformance records that were used to generate a native crate.

```yaml
- name: Audit the generated crate
  uses: takurot/Stark-Field-Gen@<trusted-action-commit>
  with:
    crate: artifacts/verified-field
    config: trusted/field_spec.toml
    generator-rev: <trusted-generator-commit>
```

Paths may be absolute or relative to `GITHUB_WORKSPACE`. For native crates, pass
the path to the trusted records with `conformance-dir`.

The action fetches the generator commit into a fresh directory under
`RUNNER_TEMP`, sets up Lean, and builds the generator with its pinned Rust
toolchain and lockfile. It runs `audit` from that checkout. Only the regenerated
copy runs tests. The candidate directory supplies the bytes to compare.

The action fails when `audit` returns a nonzero exit code. The `exit-code`
output contains the audit command's status when it ran. A status of `3` identifies
a mismatch. The [sample workflow](../.github/workflows/audit-action.yml) verifies
both a matching crate and a modified crate.
