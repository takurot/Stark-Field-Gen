#!/usr/bin/env bash
set -euo pipefail

if grep -qw avx512f /proc/cpuinfo && grep -qw avx512dq /proc/cpuinfo; then
  exit 0
fi
archive="$RUNNER_TEMP/sde-10.17.0.tar.xz"
# Intel's published Linux archive and SHA-512 for version 10.17.0.
curl --fail --location --retry 3 --output "$archive" \
  https://downloadmirror.intel.com/934942/sde-external-10.17.0-2026-12-02-lin.tar.xz
printf '%s  %s\n' \
  9c6d0d012648cb50eadb63d9fcb5813ae0d5dd253ac86201618e88742dfe5a30d6d184c8255243cb8a2047d6c36c772f40aa6fca5676c2858c30ef6b667cda43 \
  "$archive" | sha512sum --check
mkdir -p "$RUNNER_TEMP/sde"
tar -xJf "$archive" -C "$RUNNER_TEMP/sde" --strip-components=1
echo "SFG_SDE=$RUNNER_TEMP/sde/sde64" >> "$GITHUB_ENV"
