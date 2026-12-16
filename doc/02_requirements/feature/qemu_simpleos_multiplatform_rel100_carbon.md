# Feature Requirements — QEMU, SimpleOS, RV64/RV32, BSD & Multi-Platform Resolution (`release/1.0.0`)

**Date:** 2026-12-15 (KST)  
**Source Plan:** [qemu_simpleos_riscv_bsd_multiplatform_plan_2026-12-15.md](../../03_plan/release/1.0.0/qemu_simpleos_riscv_bsd_multiplatform_plan_2026-12-15.md)

| REQ ID | Work Package | Normative Requirement | Target Wave |
|---|---|---|---|
| **REQ-QMP-001** | M0 Inventory & Carbon Replan | Preserve all 96 cohort records (`40` bugs + `56` TODOs), document `QMP-C1..C12` empirical findings on `thor`, and validate machine-readable SDN inventory integrity via executable SPipe spec. | `QMP-W0` |
| **REQ-QMP-002** | ARM64 EL0 PID-Keyed Handoff | Replace single-slot ARM64 EL0 globals and `# ponytail:` deferral with a PID-keyed handoff table and 128-byte stack-nested EL1 resume frame across `crt0.S`, `baremetal_stubs.c`, `user_entry.spl`, `arm64_fs_exec_spawn.spl`, and `fs_exec_entry.spl`. | `QMP-W1` |
| **REQ-QMP-003** | Freestanding `rt_mmio_write8` & EFI Harness | Export `rt_mmio_write8` (routing `addr == 0` to UART/`bm_putc`) across all 6 `freestanding/crt0_*.S` files and support `BM_EXPECT`, conditional `lld-link`, and OVMF discovery fallback in `check-baremetal-efi-boot.shs`. | `QMP-W1` |
| **REQ-QMP-004** | RV64 Legacy Policy Symbol Restore | Define `rv64_legacy_fs_exec_disabled_v1()` in `riscv64_authenticated_media_policy.spl` and reconcile `smoke_entry.spl` so `sosix_qemu_remaining_owners_spec.spl` and RV64 closure checks align without dropping authenticated execution markers. | `QMP-W1` |
| **REQ-QMP-005** | x86-64 / AArch64 Real-Firmware Boot | Execute `check-baremetal-efi-boot.shs` under real `qemu-system-x86_64` + OVMF and `qemu-system-aarch64` + AAVMF (plus `fw_xc` EFI payload) with disposable VARS and explicit `tcg` labels. | `QMP-W2` |
| **REQ-QMP-006** | A9 Boot Layout AAVMF Verification (`todo:1190`) | Verify internal linker Lane A9 specs and execute the AAVMF real-firmware boot clause (`qemu-aarch64-or-a9-board`) while keeping physical-board bug requirements distinct. | `QMP-W2` |
| **REQ-QMP-007** | RV32 & RV64 Firmware Build + QEMU Boot | Execute `fw_rv32/{build,boot}.shs` + `check-nvme-rv32-minimal-live.shs` and `check-nvme-rv64-cross-assembler.shs` + `fw_rv64/{build,boot}.shs` with self-hosted `bin/simple`, recording build time and real QEMU serial PASS markers. | `QMP-W2` |
| **REQ-QMP-008** | BSD/Linux Portability, Stage-3 Probes, GC & `todo:1464` | Execute `check-bootstrap-portability.shs`, `linux_phase23_llvm23_*`, ARM64 Stage-3 LLVM tuple probes, COFF/Mach-O GC specs, and `todo:1464` selftest + criteria 3 & 4 without substituting P1 seed for Stage-2/4. | `QMP-W2` |
| **REQ-QMP-009** | Verified Hold Enforcement (`U3` Rule 4) | Hold unimplemented verification TODOs (`1164/1166/1167/1171/1172/1182/1183/1186/1191/1203`) and ADR-005-gated `char_condition_type_check_staged_2026-11-03` with documented blockers instead of speculative feature changes. | `QMP-W1`..`W3` |
| **REQ-QMP-010** | Full Tracking v2 Reconciliation | Populate `confidence=reviewed`, canonical `component_id`, `work_kind`, `scope_selectors`, `acceptance`, `acceptance_receipts`, and `blockers` for all 96 records; sync `rv32_exec_core` to `verification_pending`; release stale `2026-11-03` claim. | `QMP-W3` |
| **REQ-QMP-011** | Honest Terminal Closures Only | Close only bugs/TODOs whose full original acceptance passed on eligible artifacts (`check-bug-close-evidence.shs` + `check-open-bug-todos.shs` + `.csm` `xxh3` reseal green). | `QMP-W3` |
| **REQ-QMP-012** | Final Checkpoint & Merge | Publish exact 96-record status accounting, TCG/native timing separation, off-host resume commands, and `/verify` green status; merge all wave PRs into `release/1.0.0`. | `QMP-W4` |
