#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
cd "$root"
out=$(mktemp -d "${TMPDIR:-/tmp}/simple-vulkan-unknown-abi.XXXXXX")
printf '%s\n' "$out"
rustc --edition=2021 --crate-type=cdylib --cfg 'feature="vulkan"' \
    --cfg simple_hosted_vulkan_unknown_fixture \
    src/compiler_rust/runtime/tests/vulkan_async_session_injected.rs \
    -o "$out/unknown-fixture.so" > "$out/provider-build.log" 2>&1
# Use the loader's own extension list so an ABI addition cannot silently
# outgrow the test image and its manually typed smoke calls.
export LC_ALL=C
sed -n '/^static const char \*const simple_vulkan_async_v1\[\]/,/^};/p' src/runtime/runtime_dynload.c \
    | tr '"' '\n' | awk '/^rt_vulkan_async_session_/' | sort > "$out/expected-async-symbols.txt"
nm -D --defined-only "$out/unknown-fixture.so" \
    | awk '$NF ~ /^rt_vulkan_async_session_/ {print $NF}' | sort > "$out/actual-async-symbols.txt"
test -s "$out/expected-async-symbols.txt"
cmp "$out/expected-async-symbols.txt" "$out/actual-async-symbols.txt"
sed -n '/^static const char \*const simple_vulkan_required\[\]/,/^};/p' src/runtime/runtime_dynload.c \
    | tr '"' '\n' | awk '/^rt_vulkan_|^rt_vk_/' | sort > "$out/required-core-symbols.txt"
nm -D --defined-only "$out/unknown-fixture.so" | awk '{print $NF}' | sort > "$out/cdylib-symbols.txt"
comm -23 "$out/required-core-symbols.txt" "$out/cdylib-symbols.txt" > "$out/missing-core-symbols.txt"
"${CC:-clang}" -std=gnu11 -Werror -I src/runtime test/01_unit/runtime/vulkan_hosted_unknown_abi.c \
    -ldl -o "$out/check" > "$out/host-build.log" 2>&1
env -u LD_LIBRARY_PATH -u LD_PRELOAD "$out/check" "$out/unknown-fixture.so" > "$out/run.log" 2>&1
cat "$out/run.log"
sha256sum "$out/unknown-fixture.so" "$out/check" "$out/run.log"
