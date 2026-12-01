#!/bin/sh
# Fixture-only signer. The generated public key is the only test trust root.
set -eu
umask 077
export LC_ALL=C
if [ "$#" -ne 7 ]; then
    echo "usage: $0 IMAGE VERIFIED_IMAGE_SHA256 SOURCE_MANIFEST BUILD_INPUTS COMPILER REPORT NEW_OUTPUT_DIRECTORY" >&2
    exit 2
fi
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
image=$(realpath "$1")
image_sha=$2
sources=$(realpath "$3")
inputs=$(realpath "$4")
compiler=$(realpath "$5")
report=$(realpath "$6")
hash() { sha256sum "$1" | cut -d ' ' -f1; }

[ "${#image_sha}" -eq 64 ]
case "$image_sha" in *[!0-9a-f]*) exit 2 ;; esac
prepared_abi_sha=164604779c4890b52afbbf755218e8e7b39346ed1152bf235cf482c0eca74008
capture_abi_sha=ee7640bb0fe12c138b43f0fcb8acaa113b0ce47ebbd1ec10c7e924cece8fef6a
[ "$(hash "$image")" = "$image_sha" ]
[ "$(hash "$fixture/abi.tsv")" = "$capture_abi_sha" ]
grep -Fx "    sha256: \"$image_sha\"" "$report" >/dev/null
abi_sha=$(sed -n 's/^    abi_registry_sha256: "\([0-9a-f]*\)"$/\1/p' "$report")
case "$abi_sha" in
    # Historical six-export packages are kept only to generate regression controls.
    "$prepared_abi_sha") complete_count=6; capture=0 ;;
    "$capture_abi_sha") complete_count=7; capture=1 ;;
    *) exit 1 ;;
esac
grep -Fx '    prepared_executor: true' "$report" >/dev/null
mkdir "$7"
cd "$7"
cp "$image" libsimple_cublas_tile_aot.so
cp "$report" report.sdn
if [ "$capture" -eq 1 ]; then
    cp "$fixture/abi.tsv" abi.tsv
else
    sed '1d' "$fixture/abi.tsv" > abi.tsv
fi
[ "$(hash abi.tsv)" = "$abi_sha" ]
[ "$(hash libsimple_cublas_tile_aot.so)" = "$image_sha" ]
printf '%s\n' "$PWD/libsimple_cublas_tile_aot.so" > image.path

readelf -h libsimple_cublas_tile_aot.so > elf-header.txt
grep -Eq 'Class: +ELF64' elf-header.txt
grep -Eq 'Type: +DYN ' elf-header.txt
grep -Eq 'Machine: +AArch64' elf-header.txt
readelf --wide --dyn-syms libsimple_cublas_tile_aot.so > image.symbols
awk '$4 == "FUNC" && $5 == "GLOBAL" && $7 != "UND" {
    if ($8 !~ /@@SIMPLE_TILE_AOT_1\.0$/) exit 1
    sub(/@@SIMPLE_TILE_AOT_1\.0$/, "", $8)
    print $8
}' image.symbols > exported.names
sort exported.names > exported.sorted
cut -d: -f1 abi.tsv > expected.names
cmp exported.sorted expected.names

trap 'if [ -f fixture.pem ]; then unlink fixture.pem; fi' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
openssl genpkey -algorithm ED25519 -out fixture.pem
openssl pkey -in fixture.pem -pubout -outform DER -out deployer.der
tail -c 32 deployer.der > deployer.pub
[ "$(wc -c < deployer.der)" -eq 44 ]
[ "$(wc -c < deployer.pub)" -eq 32 ]

set -- complete missing-prepare missing-retire
if [ "$capture" -eq 1 ]; then
    set -- "$@" missing-begin-capture
fi
for envelope do
    count=$((complete_count - 1))
    case "$envelope" in
        complete) absent=; count=$complete_count ;;
        missing-prepare) absent=rt_tile_aot_executor_prepare_v1 ;;
        missing-retire) absent=rt_tile_aot_executor_retire_v1 ;;
        missing-begin-capture) absent=rt_tile_aot_executor_begin_capture_v1 ;;
    esac
    {
        printf 'schema\tsimple.sffi-evidence.v2\n'
        printf 'provider_id\ttest.tile-aot.cublas\ntarget\tlinux-aarch64-cuda-sm121\n'
        printf 'signer_key_id\ttile-relu-fixture\n'
        printf 'artifact_sha256\t%s\n' "$image_sha"
        printf 'canonical_source_tree_sha256\t%s\n' "$(hash "$sources")"
        printf 'exact_build_input_sha256\t%s\n' "$(hash "$inputs")"
        printf 'compiler_artifact_sha256\t%s\n' "$(hash "$compiler")"
        printf 'abi_registry_sha256\t%s\n' "$abi_sha"
        printf 'verification_report_sha256\t%s\n' "$(hash report.sdn)"
        printf 'symbol_count\t%s\n' "$count"
        while IFS= read -r prototype; do
            name=${prototype%%:*}
            [ "$name" != "$absent" ] || continue
            digest=$(printf '%s' "$prototype" | sha256sum | cut -d ' ' -f1)
            printf 'symbol\t%s\t%s\n' "$name" "$digest"
        done < abi.tsv
    } > "$envelope.tsv"
    openssl pkeyutl -sign -rawin -inkey fixture.pem -in "$envelope.tsv" -out "$envelope.sig"
    openssl pkeyutl -verify -rawin -pubin -inkey deployer.der -keyform DER \
        -in "$envelope.tsv" -sigfile "$envelope.sig"
done
unlink fixture.pem
sha256sum libsimple_cublas_tile_aot.so image.path abi.tsv report.sdn deployer.der deployer.pub > signed-inputs.sha256
for envelope do
    sha256sum "$envelope.tsv" "$envelope.sig" >> signed-inputs.sha256
done
