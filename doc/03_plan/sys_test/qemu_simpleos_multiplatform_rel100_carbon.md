# System Test Plan — QEMU, SimpleOS, RV64/RV32, BSD & Multi-Platform Resolution (`release/1.0.0`)

**Date:** 2026-12-15 (KST)  
**Carbon Replan:** [qemu_simpleos_riscv_bsd_multiplatform_carbon_review_replan_2026-12-15.md](../release/1.0.0/qemu_simpleos_riscv_bsd_multiplatform_carbon_review_replan_2026-12-15.md)

| Scenario ID | Scope | Positive & Negative Verification Contract | Primary Spec / Check Path(s) |
|---|---|---|---|
| **QMP-SYS-01** | W0 Inventory & Governance | Verify all 13 planning/research/req/arch/design/SDN artifacts, 96 unique IDs in inventory SDN, `0` `_spec.spl` in `doc/06_spec/`, and `0` `*_v2.spl` in `src/os/`. | `test/03_system/os/qemu/qemu_simpleos_multiplatform_inventory_spec.spl` |
| **QMP-SYS-02** | ARM64 EL0 Handoff (`#1312`) | Bring `arm64_user_exit_return_contract_spec.spl` to 13/13 PASS and verify `clang`/`llvm-nm` ELF symbols (`arm64_enter_user_virtual`, `arm64_user_exit_resume`, PID-keyed stubs) + no deferral comments. | `test/01_unit/os/kernel/arch/{arm64_user_exit_return_contract,arm64_el0_pid_handoff_isolation_regression}_spec.spl` |
| **QMP-SYS-03** | Freestanding `crt0` & EFI Harness | Assemble all 6 `freestanding/crt0_*.S`, confirm `bm_putc` + `rt_mmio_write8` defined symbols, pass `--selftest`, and verify `fw_xc` OVMF/AAVMF boot contract. | `test/03_system/feature/baremetal/baremetal_efi_fw_xc_harness_spec.spl`, `test/01_unit/os/port/freestanding_crt0_mmio_symbol_sweep_spec.spl` |
| **QMP-SYS-04** | RV64 Policy & SOSIX Matrix | Pass 4/4 `sosix_qemu_remaining_owners_spec.spl` and both RV64 closure/exec gate scripts (`check-rv64-inline-asm-operand-transport.shs` + `check-rv64-real-fs-exec-wiring.shs`). | `test/03_system/os/qemu/sosix_qemu_remaining_owners_spec.spl`, `test/01_unit/os/kernel/loader/rv64_authenticated_media_gate_regression_spec.spl` |
| **QMP-SYS-05** | Live `thor` QEMU & Multi-Platform Receipts | Record empirical exit/digest/RSS receipts for OVMF x64, AAVMF arm64 (`todo:1190`), `fw_rv32`/`fw_rv64` live QEMU, portability/LLVM23/Stage-3/GC/`todo:1464`, plus explicit `ENVIRONMENT_BLOCKED` entries. | `test/03_system/os/qemu/qemu_multiplatform_thor_receipts_spec.spl` |
| **QMP-SYS-06** | Tracking v2 & Seal Gates | Pass all 8 tracking/seal checks (`bug-db-shard`, `check-bug-close-evidence`, `check-bug-status-consistency`, `check-bug-db-table-shape`, `check-tracking-db-unique-ids`, `check-todo-db-ids`, `check-open-bug-todos`, `check-sdn-crc32-sealed`). | `scripts/check/*` + `reseal-sdn-crc32.shs` |
