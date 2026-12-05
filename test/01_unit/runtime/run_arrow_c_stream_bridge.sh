#!/bin/sh
set -eu

root=$(CDPATH='' cd -- "$(dirname -- "$0")/../../.." && pwd)
output=$(mktemp -d)
trap 'rm -rf "$output"' EXIT

"${CC:-cc}" -std=c11 -Wall -Wextra -Werror -pedantic \
    -fno-omit-frame-pointer -fsanitize=address,undefined \
    "$root/src/runtime/providers/arrow/c_stream_bridge.c" \
    "$root/test/01_unit/runtime/arrow_c_stream_bridge.c" \
    -o "$output/check-arrow-c"
"$output/check-arrow-c" "$@"
