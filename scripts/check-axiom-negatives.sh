#!/usr/bin/env bash
# `axiomcheck` must pass on the library and fail on each case under test/AxiomNegatives with the
# listed violations. Cases build one at a time so that only one Lean process is in memory.
set -euo pipefail
cd "$(dirname "$0")/.."

# axiomcheck imports the roots from their .olean files, so they must be current.
lake build
lake exe axiomcheck

failures=0

expect_failure() {
  local module=$1
  shift
  lake build "$module"
  local out status=0
  out=$(lake exe axiomcheck "$module" "$module.certs" 2>&1) || status=$?
  printf '%s\n' "$out"
  if [ "$status" -ne 1 ]; then
    echo "error: axiomcheck $module exited with $status, expected 1"
    failures=$((failures + 1))
  fi
  local line
  for line in "$@"; do
    if ! grep -qF -- "$line" <<<"$out"; then
      echo "error: axiomcheck $module did not report: $line"
      failures=$((failures + 1))
    fi
  done
}

expect_failure AxiomNegatives.Sorry \
  '[cert] AxiomNegatives.Sorry.sorryCert: depends on axiom `sorryAx`'

expect_failure AxiomNegatives.CustomAxiom \
  '[cert] AxiomNegatives.CustomAxiom.axiomCert: depends on axiom `AxiomNegatives.CustomAxiom.mulSpec`' \
  '[decl] AxiomNegatives.CustomAxiom.orphan: depends on axiom `AxiomNegatives.CustomAxiom.bogus`'

expect_failure AxiomNegatives.Forbidden \
  '[cert] AxiomNegatives.Forbidden.partialCert: reaches `AxiomNegatives.Forbidden.spin`, which is partial' \
  '[cert] AxiomNegatives.Forbidden.implementedByCert: reaches `AxiomNegatives.Forbidden.shippedProg`, which is @[implemented_by]' \
  '[cert] AxiomNegatives.Forbidden.externCert: reaches `AxiomNegatives.Forbidden.externId`, which is @[extern]'

expect_failure AxiomNegatives.Registry \
  '[registry] AxiomNegatives.Registry.certs: the entry for `StarkFieldGen.BabyBear.mulCert` records another name'

expect_failure AxiomNegatives.RegistrySwap \
  '[registry] AxiomNegatives.RegistrySwap.certs: is @[implemented_by]'

expect_failure AxiomNegatives.CSimp \
  '[decl] AxiomNegatives.CSimp.globalProg_eq: states `@AxiomNegatives.CSimp.globalProg = @AxiomNegatives.CSimp.aliasProg`, which `@[csimp]` can use to redirect compiled code' \
  '[decl] AxiomNegatives.CSimp.localProg_eq: states `@AxiomNegatives.CSimp.localProg = @AxiomNegatives.CSimp.aliasProg`, which `@[csimp]` can use to redirect compiled code'

if [ "$failures" -ne 0 ]; then
  echo "$failures axiom negative check(s) failed"
  exit 1
fi
echo "axiomcheck rejected every negative case"
