#!/bin/sh
set -eu
compiler=${SIMPLE_BIN:-bin/simple}
cc=${CC:-cc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
"$cc" -O2 -fPIC -ffunction-sections -fdata-sections -DSIMPLE_CORE_HAS_OPENSSL=1 \
    -c src/runtime/runtime_https_openssl_core.c -o "$out/tls.o"
ssl=$(realpath "$("$cc" -print-file-name=libssl.so.3)")
crypto=$(realpath "$("$cc" -print-file-name=libcrypto.so.3)")
fixture=test/fixtures/media/hls/native_adaptive
SIMPLE_LINK_OBJECTS="$out/tls.o:$ssl:$crypto" SIMPLE_NO_STUB_FALLBACK=1 SIMPLE_MCDC_MODE=off \
    "$compiler" native-build --source "$fixture" --source src/lib --entry-closure \
        --entry "$fixture/main.spl" --output "$out/client" >"$out/build.log" 2>&1 || {
    tail -n 20 "$out/build.log" >&2
    exit 1
}
python3 "$fixture/origin.py" "$out/client"
