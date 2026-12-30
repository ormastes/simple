#!/bin/sh
set -eu
compiler=${SIMPLE_BIN:-bin/simple}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
SIMPLE_NO_STUB_FALLBACK=1 SIMPLE_MCDC_MODE=off "$compiler" native-build \
    --source test/fixtures/media/mov/native --source src/lib --entry-closure \
    --entry test/fixtures/media/mov/native/main.spl --output "$out/probe" >"$out/build.log" 2>&1 || {
    tail -n 20 "$out/build.log" >&2
    exit 1
}
"$out/probe"
