#!/bin/bash
set -euo pipefail
[[ $# == 4 && "$1" == --device-and-lock && "$2" == /* && "$3" == /* && "$4" == /* ]]
elf=$2
receipt=$3
icd=$4
test -x "$elf"
test ! -e "$receipt"
test -f "$icd"
exec 8>/tmp/simple-processing-device-qualification.lock
flock -n 8
mkdir "$receipt"
nvidia-smi --query-compute-apps=pid,process_name --format=csv,noheader,nounits > "$receipt/compute-before.csv"
test ! -s "$receipt/compute-before.csv"
sha256sum "$elf" "$icd" > "$receipt/inputs.sha256"
for operation in row two-slot; do
    for phase in none record submit; do
        out="$receipt/$operation-$phase.log"
        args=("--$operation")
        outcome=device-completed
        if [[ "$phase" != none ]]; then
            args+=(--expect-unknown)
            outcome=unknown-retained
        fi
        status=0
        env -u LD_PRELOAD -u LD_AUDIT -u VK_ICD_FILENAMES -u VK_ADD_DRIVER_FILES \
            -u VK_LOADER_DRIVERS_SELECT -u VK_LOADER_DRIVERS_DISABLE -u VK_INSTANCE_LAYERS \
            -u VK_LOADER_LAYERS_ENABLE CUDA_VISIBLE_DEVICES='' VK_DRIVER_FILES="$icd" \
            SIMPLE_TEST_VULKAN_POST_ACQUIRE_FAULT="$phase" timeout -k 3s 30s "$elf" "${args[@]}" \
            > "$out" 2>&1 || status=$?
        printf '%s\t%s\t%s\n' "$operation" "$phase" "$status" >> "$receipt/cases.tsv"
        test "$status" -eq 0
        grep -Fx "VULKAN_TILE_QUARANTINE operation=$operation outcome=$outcome generation=1 recovered=true" "$out"
        token=$(sed -n 's/^VULKAN_TILE_FAULT acquired token=\([1-9][0-9]*\)$/\1/p' "$out")
        [[ "$token" =~ ^[1-9][0-9]*$ ]]
        if [[ "$phase" == none ]]; then
            grep -Fx "VULKAN_TILE_FAULT forwarded_submit token=$token" "$out" >/dev/null
            if grep -Eq '^VULKAN_TILE_FAULT (injected|recovery) ' "$out"; then exit 4; fi
        else
            grep -Fx "VULKAN_TILE_FAULT injected phase=$phase token=$token" "$out" >/dev/null
            grep -Fx "VULKAN_TILE_FAULT recovery token=$token status=1" "$out" >/dev/null
            if grep -Fq 'VULKAN_TILE_FAULT forwarded_submit ' "$out"; then exit 5; fi
        fi
    done
done
nvidia-smi --query-compute-apps=pid,process_name --format=csv,noheader,nounits > "$receipt/compute-after.csv"
