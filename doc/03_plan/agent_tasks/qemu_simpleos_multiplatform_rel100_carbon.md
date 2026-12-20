# Agent Task Breakdown — QEMU, SimpleOS, RV64/RV32, BSD & Multi-Platform Resolution (`release/1.0.0`)

**Date:** 2026-12-15 (KST)  
**Target Branch:** `release/1.0.0` (`0c3f0bba993f420374df6da4b365abd121a4f8f3`)  
**Sidecar Lanes:** Three read-only research subagents audited (1) the 8 open bugs & 14 target TODOs, (2) the 31 `verification_pending` bugs & `scripts/check/` runners, and (3) Tracking v2 schemas, seals & 43 dependency records. Execution runs sequentially in one isolated worktree (`/home/yoon/dev/simple-wt-qemu-rel100`) to avoid colliding with concurrent worktrees (`simple-wt-p3-*`, `simple-wt-rv64-*`, `.claude/worktrees/*`).  
**Merge Owner:** Primary execution agent (`work/qemu-rel100-w<N>-*-20261215` -> `release/1.0.0`).  
**Final Reviewer:** Exact-head `gh pr diff` review + `Code Idiom & Structural Ratchet Gates` + repo seal/version/two-spec audits before `gh pr merge --admin --merge`.

## Frozen Shared Interfaces

- `examples/09_embedded/simple_os/arch/arm64/boot/crt0.S`: `arm64_enter_user_virtual`, `arm64_user_exit_resume`, `.Llower_el_user_exit`
- `examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c`: `rt_arm64_record_user_handoff_for_pid`, `rt_arm64_probe_recorded_user_handoff_for_pid`, `rt_arm64_enter_recorded_user_live_for_pid`
- `src/os/kernel/arch/arm64/user_entry.spl`: `record_arm64_user_handoff_for_pid`, `probe_recorded_arm64_user_handoff_for_pid`, `enter_recorded_arm64_user_handoff_for_pid`
- `src/lib/nogc_async_mut_noalloc/baremetal/freestanding/crt0_<arch>.S`: `rt_mmio_write8`
- `src/os/kernel/loader/riscv64_authenticated_media_policy.spl`: `rv64_legacy_fs_exec_disabled_v1`
- `doc/03_plan/release/1.0.0/qemu_simpleos_riscv_bsd_multiplatform_inventory_2026-12-15.sdn`: `simple.release.qemu_simpleos_multiplatform.inventory/v1`

## Wave Schedule

| Wave | Branch | Scope | Exit Gate |
|---|---|---|---|
| `QMP-W0` | `work/qemu-rel100-w0-carbon-plan-20261215` | Saved Plan + Carbon Replan + SPipe Docs + 96-Record SDN Inventory + Inventory Spec | Inventory spec PASS, PR #1 merged |
| `QMP-W1` | `work/qemu-rel100-w1-open-bug-fixes-20261215` | Minimal fixes + reproducer/prevention specs for ARM64 EL0 handoff, freestanding `crt0` + EFI harness, RV64 policy symbol | 6 specs PASS + `check-fix-has-two-specs.shs` PASS, PR #2 merged |
| `QMP-W2` | `work/qemu-rel100-w2-qemu-matrix-verification-20261215` | Real QEMU (`x86_64` OVMF, `aarch64` AAVMF/`todo:1190`, `fw_rv32`, `fw_rv64`) & multi-platform checks + receipt SDN & spec | Receipts spec PASS, PR #3 merged |
| `QMP-W3` | `work/qemu-rel100-w3-tracking-v2-reconcile-20261215` | Tracking v2 classification, selectors, acceptance, receipts, blockers & closures for all 96 records + `.csm` reseal | All 8 tracking/seal checks PASS, PR #4 merged |
| `QMP-W4` | `work/qemu-rel100-w4-final-verification-report-20261215` | Updated inventory/replan + final checkpoint report + `/verify` suite | `/verify` PASS, PR #5 merged, main synced |
