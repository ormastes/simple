#!/bin/sh
# Opt-in Linux hardware fixture. The normal bitmap provider stays driver-lazy.
set -eu
repo=$(git rev-parse --show-toplevel)
archive=${1:?absolute path to CUDA-enabled libsimple_runtime.a}
expected=${2:?expected SHA-256 of archive}
out=${3:?fresh absolute output directory}
case "$archive" in /*) ;; *) echo "absolute archive required" >&2; exit 2;; esac
case "$out" in /*) ;; *) exit 2;; esac
mkdir "$out"
digest=$(sha256sum "$archive" | cut -d' ' -f1)
[ "$digest" = "$expected" ] || { echo 'archive digest mismatch' >&2; exit 2; }
printf '%s  %s\n' "$digest" "$archive" > "$out/archive.sha256"
git -C "$repo" rev-parse HEAD > "$out/check_revision.txt"
cc=${CC:-clang}
check="$repo/tools/check/cuda-detached"
rt="$repo/src/runtime"
"$cc" -std=c11 -O1 -Wall -Wextra -Werror -pthread -fPIC -shared -I"$rt" \
    "$rt/providers/cuda/bitmap_provider_v1.c" -Wl,-z,defs,-Bsymbolic-functions \
    -Wl,--version-script,"$check/exports.map" -Wl,-u,simple_cuda_processing_context_stack_v1 \
    -Wl,-u,rt_cuda_module_load_data "$archive" -lcuda -ldl -lm -o "$out/provider.so"
readelf -d "$out/provider.so" > "$out/dependencies.txt"
if grep -Eq "NEEDED.*libsimple_runtime\.so" "$out/dependencies.txt"; then echo "unexpected shared Simple runtime" >&2; exit 1; fi
nm -D --defined-only "$out/provider.so" > "$out/symbols.txt"
awk '$1 ~ /^(simple_|rt_cuda_)/ { sub(/;$/, "", $1); print $1 }' "$check/exports.map" | sort > "$out/expected"
awk '{print $3}' "$out/symbols.txt" | sort > "$out/actual"
cmp "$out/expected" "$out/actual"
for unit in runtime_native runtime_dynload; do
    "$cc" -std=c11 -O1 -ffunction-sections -fdata-sections -DSIMPLE_RUNTIME_DYNLOAD_OWNER=1 \
        -I"$rt" -I"$rt/platform" -c "$rt/$unit.c" -o "$out/$unit.o"
done
"$cc" -std=c11 -O1 -Wl,--gc-sections -I"$rt" "$check/probe.c" \
    "$out/runtime_native.o" "$out/runtime_dynload.o" -lm -ldl -pthread -o "$out/probe"
SIMPLE_CUDA_PROVIDER_PATH="$out/provider.so" \
  SIMPLE_CUDA_PROVIDER_SHA256="$(sha256sum "$out/provider.so" | cut -d' ' -f1)" \
  timeout 30 "$out/probe" > "$out/lifecycle.log"
cat "$out/lifecycle.log"
