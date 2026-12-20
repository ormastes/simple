#!/usr/bin/env bash
# Offline packing for the qualified 5x3x1 operation. No generated CuTe host
# loader, runtime Python, or device initialization is used here.
set -euo pipefail

runtime_linkage=shared
if [[ ${1:-} == --static-runtime ]]; then
    runtime_linkage=static
    shift
fi
if [[ $# -ne 4 ]]; then
    printf 'Usage: %s [--static-runtime] CUDA_ROOT PLAIN_CUBIN RELU_CUBIN NEW_OUTPUT_DIR\n' "$0" >&2
    exit 2
fi
cuda=$(realpath "$1")
plain=$(realpath "$2")
relu=$(realpath "$3")
output=$(realpath -m "$4")
here=$(cd "$(dirname "$0")" && pwd)
abi="$here/../cutlass_aot"
nvcc="$cuda/bin/nvcc"
inspect="$cuda/bin/cuobjdump"
sdk="$cuda/targets/sbsa-linux"
test "$(uname -m)" = aarch64
[[ $("$nvcc" --version) == *V13.0.88* ]]
test ! -e "$output" && test ! -L "$output"
stage=$(mktemp -d "$(dirname "$output")/.cute-fixed-aot.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
export CUDA_VISIBLE_DEVICES=''

plain_entry=kernel_cutlass_row_tile_plain_kernel_tensorptrf16gmemo51_tensorptrf16gmemo31_tensorptrf32gmemo5331_0
relu_entry=kernel_cutlass_row_tile_kernel_tensorptrf16gmemo51_tensorptrf16gmemo31_tensorptrf32gmemo5331_0
printf '#define SIMPLE_CUTE_PLAIN_ENTRY %s\n#define SIMPLE_CUTE_RELU_ENTRY %s\n' "$plain_entry" "$relu_entry" > "$stage/cute_kernel_symbols.h"

pack() {
    local mode=$1 image=$2 entry=$3 digest=$4
    test "$(sha256sum "$image" | cut -d ' ' -f 1)" = "$digest"
    test "$("$inspect" --dump-elf-symbols "$image" | awk '$3 == "STO_ENTRY" {print $4}')" = "$entry"
    "$nvcc" -std=c++17 -gencode arch=compute_121a,code=sm_121a --frandom-seed="cute-$mode-registration-v1" \
        -Xcompiler=-fPIC,-fvisibility=hidden "-DSIMPLE_CUTE_KERNEL_ENTRY=$entry" \
        -c "$here/register_cubin.cu" -o "$stage/$mode-registration.o"
    "$cuda/bin/fatbinary" --create "$stage/$mode.fatbin" --image3 "kind=elf,sm=121a,file=$image"
    objcopy --strip-debug --update-section ".nv_fatbin=$stage/$mode.fatbin" \
        "$stage/$mode-registration.o" "$stage/$mode.o"
}
pack plain "$plain" "$plain_entry" 0f7580b02e3aac1961607affe7ebc22b9d589f6145cd62777a918dc26bc9f591
pack relu "$relu" "$relu_entry" 06eb364d82a44299dd1fbcf3c2a1a7e8c05af7330694dffe5465f255963342b8

g++ -std=c++17 -Wall -Wextra -Werror -fPIC -fvisibility=hidden -isystem "$sdk/include" -I"$stage" \
    -c "$here/simple_cute_aot_v1.cpp" -o "$stage/wrapper.o"
runtime_flags=(-L"$sdk/lib" -lcudart)
if [[ $runtime_linkage == static ]]; then
    # The CUDA driver is still external. Contain CUDART's symbols inside
    # this one addon alongside the toolkit's generated registration.
    runtime_flags=("$sdk/lib/libcudart_static.a" -Wl,--exclude-libs,libcudart_static.a -pthread -ldl -lrt)
fi
g++ -shared -Wl,--no-undefined -Wl,--version-script="$abi/sffi_relu_symbols.map" \
    "$stage/wrapper.o" "$stage/plain.o" "$stage/relu.o" "${runtime_flags[@]}" -L"$sdk/lib/stubs" -lcuda \
    -o "$stage/libsimple_cute_aot.so"
if [[ $runtime_linkage == static ]]; then
    readelf -d "$stage/libsimple_cute_aot.so" > "$stage/dynamic.txt"
    if grep -Eq '\(NEEDED\).*libcudart\.' "$stage/dynamic.txt"; then
        printf 'Static runtime addon unexpectedly needs shared libcudart.\n' >&2
        exit 1
    fi
fi

# Extraction proves that no scaffold or replacement GPU program enters the DSO.
mkdir "$stage/extracted"
(
    cd "$stage/extracted"
    "$inspect" --extract-elf all ../libsimple_cute_aot.so
    shopt -s nullglob
    images=(*.sm_121a.cubin)
    test "${#images[@]}" -eq 2
    plain_count=0
    relu_count=0
    for image in "${images[@]}"; do
        entry=$("$inspect" --dump-elf-symbols "$image" | awk '$3 == "STO_ENTRY" { print $4 }')
        case "$entry" in
            "$plain_entry") cmp "$image" "$plain"; plain_count=$((plain_count+1)) ;;
            "$relu_entry") cmp "$image" "$relu"; relu_count=$((relu_count+1)) ;;
            *) exit 1 ;;
        esac
        "$inspect" --dump-sass "$image" > "$image.sass"
        grep -q 'FMUL' "$image.sass"
        grep -q 'FADD' "$image.sass"
        if grep -q 'FFMA' "$image.sass"; then exit 1; fi
    done
    test "$plain_count" -eq 1 && test "$relu_count" -eq 1
)
rm -- "$stage/"*.o "$stage/"*.fatbin
(
    cd "$stage"
    sha256sum libsimple_cute_aot.so extracted/*.cubin > artifacts.sha256
)
mv -T -n -- "$stage" "$output"
test ! -e "$stage"
cat "$output/artifacts.sha256"
