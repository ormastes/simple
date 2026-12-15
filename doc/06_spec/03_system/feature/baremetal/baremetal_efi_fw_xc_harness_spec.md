# Baremetal EFI Boot Harness & fw_xc Integration Contract

**Source Spec:** [baremetal_efi_fw_xc_harness_spec.spl](../../../../test/03_system/feature/baremetal/baremetal_efi_fw_xc_harness_spec.spl)  
**Requirements:** `REQ-QMP-003`  
**Status:** Complete (`0 stubs`)

## Overview

Verifies `scripts/check/check-baremetal-efi-boot.shs` passes its 9-fixture
`pe_patch_machine` selftest, gates `lld-link` strictly on `--linker lld`,
supports custom `BM_EXPECT` serial transcripts for `fw_xc`, and locates OVMF
firmware images cleanly.

## Scenarios

1. **`pe_patch_machine` Selftest:** Executes `check-baremetal-efi-boot.shs --selftest` and verifies `exit_code == 0` with `PASS -- pe_patch_machine selftest (9 fixtures)`.
2. **Harness Contract:** Verifies conditional `lld-link` tool requirement, `BM_EXPECT` transcript matching, OVMF fallback paths, and `rt_mmio_write8` declaration in `fw_xc/main.spl`.
