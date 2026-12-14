---
name: lean4-compiled-code-trust-audit
description: Use when building or reviewing the axiom/attribute checker (StarkFieldGen/Audit/Axioms.lean, AxiomCheck.lean), the certificate registry, or any "proved in Lean, then compiled and exported" path. Lists the ways compiled code can diverge from the kernel term without showing up in #print axioms.
---

# Lean 4 compiled-code trust audit pitfalls

**Context:** `lake exe manifest` runs Lean values (certificates, `allCerts`) as compiled code and exports their IR. The kernel proof only covers the kernel term, so the checker must also guarantee that compiled code equals that term.

## Problem
An axiom whitelist only sees what the kernel sees. Compiled code can diverge silently:
1. `@[implemented_by]`, `@[extern]`, `partial` and `opaque` anywhere in the dependency closure swap the code that runs. This includes the registry itself, not only each certificate. A fixture showed `certs.length` is 1 in the kernel (`rfl`) but 0 when compiled.
2. `attribute [local csimp] foo_eq` rewrites compiled code but leaves nothing in the .olean, so an attribute check misses it.
3. Lean 4.34 structural recursion generates `_unsafe_rec` helpers. A naive "is partial" detector reports false positives on them.
4. Two modules that both define `main` cannot be loaded into one environment.

## Solution
- Walk the forbidden-attribute closure from every root that runs. That means each certificate and the registry (`allCerts`), plus the entry type and the indices.
- Detect csimp by the statement, not the attribute. Reject any audited declaration whose type is `@f = @g` for two constants. That is the only form `@[csimp]` accepts.
- Detect `partial` with the opaque/implemented_by test, not by name, so `_unsafe_rec` helpers are not flagged.
- The checker's `main` lives in the root `AxiomCheck.lean`. It imports `StarkFieldGen`, `StarkFieldGen.Cert.Manifest` and `StarkFieldGen.Audit.Axioms`, and library modules must not define `main`.
- Fail when a `.lean` file under `StarkFieldGen/` is not imported by any audited root. `globs = ["StarkFieldGen.*"]` in lakefile.toml makes every module build.
- Every new trap gets a negative fixture in `test/AxiomNegatives/`, registered in `scripts/check-axiom-negatives.sh`. Before adding the check, confirm the fixture passes without it, which shows the gap is real.

## When to Use
When changing the audit, adding a certificate kind or registry, adding an exe, or reviewing a PR that touches `Cert/` or `Audit/`.
