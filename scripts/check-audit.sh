#!/usr/bin/env bash
set -euo pipefail

generator=$(realpath "$1")
config=$(realpath "$2")
conformance=$(realpath "$3")
revision=$(git rev-parse HEAD)
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT

generate() {
    "$generator" generate --config "$config" --conformance-dir "$conformance" --out "$1"
}
audit() {
    "$generator" audit --config "$config" --generator-rev "$revision" \
        --conformance-dir "$conformance" --crate "$1"
}
check_mismatch() {
    local code=0
    audit "$1" || code=$?
    if [[ "$code" != 3 ]]; then
        echo "Expected audit exit code 3, got $code in $1" >&2
        exit 1
    fi
}

generate "$root/first"
mkdir -p "$root/foreign/.cargo" "$root/foreign/temp"
generate "$root/foreign/second"
diff -r "$root/first" "$root/foreign/second"

# Neither the caller's Cargo overrides nor the candidate's parent configuration
# may be used when the regenerated copy is tested.
cat > "$root/wrapper" <<WRAPPER
#!/bin/sh
touch "$root/invoked"
exit 91
WRAPPER
chmod +x "$root/wrapper"
printf '[build]\nrustc-wrapper = "%s"\n' "$root/wrapper" > "$root/foreign/.cargo/config.toml"
RUSTUP_TOOLCHAIN=sfg-untrusted-toolchain RUSTC_WRAPPER="$root/wrapper" TMPDIR="$root/foreign/temp" audit "$root/foreign/second"
test ! -e "$root/invoked"
diff -r "$root/first" "$root/foreign/second"

cp -R "$root/first" "$root/modified"
printf ' ' >> "$root/modified/PROVENANCE.json"
check_mismatch "$root/modified"

cp -R "$root/first" "$root/added"
touch "$root/added/extra.txt"
check_mismatch "$root/added"

cp -R "$root/first" "$root/build-script"
printf 'fn main() { panic!("unexpected build script"); }\n' > "$root/build-script/build.rs"
check_mismatch "$root/build-script"

cp -R "$root/first" "$root/deleted"
rm "$root/deleted/README.md"
check_mismatch "$root/deleted"

cp -R "$root/first" "$root/symlink"
rm "$root/symlink/README.md"
ln -s "$root/first/README.md" "$root/symlink/README.md"
check_mismatch "$root/symlink"
ln -s "$root/first" "$root/root-link"
check_mismatch "$root/root-link/"

cp -R "$root/first" "$root/hardlink"
rm "$root/hardlink/README.md"
ln "$root/first/README.md" "$root/hardlink/README.md"
check_mismatch "$root/hardlink"
rm "$root/hardlink/README.md"

cp -R "$root/first" "$root/special"
rm "$root/special/README.md"
mkfifo "$root/special/README.md"
check_mismatch "$root/special"
test ! -e "$root/invoked"
