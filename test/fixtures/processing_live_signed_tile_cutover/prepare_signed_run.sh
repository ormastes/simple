#!/bin/sh
# Trust only ephemeral fixture roots. Preparation measures the host executable
# and signs its reports after the independently signed CUDA Tile child files exist.
set -eu
umask 077
replace_cuda=0
tilelang=0
cute=0
while [ "$#" -gt 0 ]; do
    case "$1" in
        --replace-cuda) replace_cuda=1 ;;
        --tilelang) tilelang=1 ;;
        --cute) cute=1 ;;
        *) break ;;
    esac
    shift
done
if [ "$#" -ne 5 ] || [ "$((tilelang + cute))" -gt 1 ]; then
    echo "usage: $0 [--replace-cuda] [--tilelang|--cute] ELF FROZEN_HOST_SOURCE_MANIFEST HOST_BUILD_INPUTS HOST_PRODUCER TILE_SIGNED_INPUT_DIR" >&2
    exit 2
fi
elf=$(realpath "$1")
sources=$(realpath "$2")
inputs=$(realpath "$3")
producer=$(realpath "$4")
child=$(realpath "$5")
base=$(dirname "$sources")
runner=$(realpath "$0")
fixture_dir=test/fixtures/processing_live_signed_tile_cutover
(
    cd "$base" || exit 1
    sha256sum --check --quiet "$sources" || exit 1
    for file in "$fixture_dir/main.spl" "$fixture_dir/prepare_signed_run.sh"; do
        grep -Fx "$(sha256sum "$file")" "$sources" >/dev/null || exit 1
    done
    cmp -s "$runner" "$fixture_dir/prepare_signed_run.sh"
) || { echo "live cutover source or signer mismatch" >&2; exit 1; }

run=$(mktemp -d "$base/signed-live-tile.XXXXXXXX")
cd "$run"
printf 'Run receipt directory: %s\n' "$run"
LC_ALL=C readelf -h "$elf" > elf-header.txt
grep -Eq 'Class: +ELF64' elf-header.txt
grep -Eq 'Machine: +AArch64' elf-header.txt
hash() { sha256sum "$1" | cut -d ' ' -f1; }
for file in image.path complete.tsv complete.sig missing.tsv missing.sig deployer.der deployer.pub abi.tsv report.sdn; do
    test -f "$child/$file" && test ! -L "$child/$file"
    cp "$child/$file" "$file"
done
cuda_image=$(cat image.path)
test -f "$cuda_image" && test ! -L "$cuda_image"
cuda_sha=$(hash "$cuda_image")
child_provider=test.tile-aot.cutlass
child_target=linux-aarch64-cuda-sm121
if [ "$tilelang" -eq 1 ]; then
    child_provider=test.tile-aot.tilelang
elif [ "$cute" -eq 1 ]; then
    child_provider=test.tile-aot.cute
    child_target=linux-aarch64-cuda-sm121a
    test "$(hash abi.tsv)" = 69e0662562ba2db9081f9ecf9d357fc833bd1394f3fa53bad02787d9a784da2f
    grep -Fx 'exact_extents: true' report.sdn >/dev/null
    grep -Fx 'max_extents: [5, 3, 1]' report.sdn >/dev/null
    grep -Fx 'schedule: [1, 128, 1]' report.sdn >/dev/null
fi
for row in complete missing; do
    grep -Fx "$(printf 'provider_id\t%s' "$child_provider")" "$row.tsv" >/dev/null
    grep -Fx "$(printf 'target\t%s' "$child_target")" "$row.tsv" >/dev/null
    grep -Fx "$(printf 'abi_registry_sha256\t%s' "$(hash abi.tsv)")" "$row.tsv" >/dev/null
    grep -Fx "$(printf 'verification_report_sha256\t%s' "$(hash report.sdn)")" "$row.tsv" >/dev/null
    grep -Fx "$(printf 'artifact_sha256\t%s' "$cuda_sha")" "$row.tsv" >/dev/null
    openssl pkeyutl -verify -pubin -keyform DER -inkey deployer.der -rawin -in "$row.tsv" -sigfile "$row.sig"
done
python3 - <<'PY'
from pathlib import Path

der = Path("deployer.der").read_bytes()
assert len(der) == 44 and der[:12] == bytes.fromhex("302a300506032b6570032100")
assert der[12:] == Path("deployer.pub").read_bytes()
complete = Path("complete.tsv").read_text().splitlines()
missing = Path("missing.tsv").read_text().splitlines()
absent = "symbol\trt_tile_aot_gemm_relu_submit_v1\t"
assert sum(row.startswith(absent) for row in complete) == 1
assert complete.count("symbol_count\t4") == 1
expected = [
    "symbol_count\t3" if row == "symbol_count\t4" else row
    for row in complete if not row.startswith(absent)
]
assert missing == expected
PY

grep -Fx 'extern fn rt_file_hash_sha256(path: text) -> text?' "$base/src/lib/nogc_sync_mut/io/file_ops.spl" > abi.registry
image=$(hash "$elf")
abi=$(hash abi.registry)
set -- describe
if [ "$replace_cuda" -eq 1 ]; then
    set -- "$@" replace-cuda
fi
if [ "$tilelang" -eq 1 ]; then
    set -- "$@" tilelang
elif [ "$cute" -eq 1 ]; then
    set -- "$@" cute
fi
"$elf" "$@" > describe.log
if [ "$replace_cuda" -eq 1 ] && cmp -s cuda.report cuda-replacement.report; then
    echo "expected distinct measured CUDA descriptors" >&2
    exit 1
fi
if cmp -s first.report final.report; then
    echo "expected distinct measured CPU descriptors" >&2
    exit 1
fi

trap 'if [ -f fixture-host.pem ]; then unlink fixture-host.pem; fi' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
openssl genpkey -algorithm ED25519 -out fixture-host.pem
openssl pkey -in fixture-host.pem -pubout -outform DER -out host-deployer.der
python3 - <<'PY'
from pathlib import Path

host = Path("host-deployer.der").read_bytes()
assert len(host) == 44 and host[:12] == bytes.fromhex("302a300506032b6570032100")
assert host[12:] != Path("deployer.pub").read_bytes()
Path("host-deployer.pub").write_bytes(host[12:])
PY
set -- first cuda final
if [ "$replace_cuda" -eq 1 ]; then
    set -- first cuda cuda-replacement final
fi
for row do
    case "$row" in
        cuda|cuda-replacement) provider=simple.processing.cuda-signed-tile.v1 ;;
        *) provider=simple.processing.cpu-reference.v1 ;;
    esac
    grep -Fx "$(printf 'provider_id\t%s' "$provider")" "$row.report" >/dev/null
    grep -Fx "$(printf 'artifact_sha256\t%s' "$image")" "$row.report" >/dev/null
    grep -Fx "$(printf 'abi_registry_sha256\t%s' "$abi")" "$row.report" >/dev/null
    grep -Fx "$(printf 'target\taarch64-linux-gnu')" "$row.report" >/dev/null
    printf 'schema\tsimple.sffi-evidence.v2\nprovider_id\t%s\ntarget\taarch64-linux-gnu\nsigner_key_id\texternal-live-tile-host-fixture\nartifact_sha256\t%s\ncanonical_source_tree_sha256\t%s\nexact_build_input_sha256\t%s\ncompiler_artifact_sha256\t%s\nabi_registry_sha256\t%s\nverification_report_sha256\t%s\nsymbol_count\t1\nsymbol\trt_file_hash_sha256\t%s\n' \
        "$provider" "$image" "$(hash "$sources")" "$(hash "$inputs")" "$(hash "$producer")" \
        "$abi" "$(hash "$row.report")" "$abi" > "$row.tsv"
    openssl pkeyutl -sign -rawin -inkey fixture-host.pem -in "$row.tsv" -out "$row.sig"
    openssl pkeyutl -verify -pubin -keyform DER -inkey host-deployer.der -rawin -in "$row.tsv" -sigfile "$row.sig"
done
unlink fixture-host.pem
sha256sum first.tsv first.sig cuda.tsv cuda.sig final.tsv final.sig host-deployer.pub \
    complete.tsv complete.sig missing.tsv missing.sig deployer.pub abi.registry abi.tsv report.sdn \
    first.report cuda.report final.report "$elf" "$cuda_image" > signed-inputs.sha256
if [ "$replace_cuda" -eq 1 ]; then
    sha256sum cuda-replacement.tsv cuda-replacement.sig cuda-replacement.report >> signed-inputs.sha256
fi
printf 'Prepared signed host and CUDA inputs in %s\n' "$run"
