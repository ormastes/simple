# QEMU Multi-Platform Thor Execution Receipts — Test Manual

**Spec:** [`test/03_system/os/qemu/qemu_multiplatform_thor_receipts_spec.spl`](../../../test/03_system/os/qemu/qemu_multiplatform_thor_receipts_spec.spl)
**Receipts:** [`doc/09_report/evidence/qemu_rel100_20261215/thor_execution_receipts.sdn`](../../../doc/09_report/evidence/qemu_rel100_20261215/thor_execution_receipts.sdn)
**Requirements:** `REQ-QMP-003`, `REQ-QMP-004`, `NFR-QMP-002`, `NFR-QMP-004`

## Scenario Walkthrough

1. Verify `thor_execution_receipts.sdn` is present and records schema `simple.release.qemu_simpleos_multiplatform.thor_receipts/v1`, host triple `aarch64-unknown-linux-gnu`, emulation mode `qemu-tcg-non-native`, explicit `stage3-llvm` vs `P1-seed-interpreter` provenance, and host capability gaps (`ovmf_ia32_x32`, `qemu_img_and_iso`).
2. Verify both passing firmware boots (`efi_x64_fwxc` via OVMF `x86_64`, `efi_a64_fwxc` via AAVMF `aarch64`), passing Stage-3 native context probes (`s3_ctx_probe`, `s3_ctx_adj_probe`), and honest non-green receipts (`efi_x64_hello` `FAIL`, `nvme_rv32_all` / `nvme_rv64_all` `TIMEOUT`, `freebsd_preflight` `BLOCKED_ENV`) are preserved verbatim.

## Expected Run

```sh
SIMPLE_LIB=src bin/local/simple test test/03_system/os/qemu/qemu_multiplatform_thor_receipts_spec.spl --mode=interpreter
```
