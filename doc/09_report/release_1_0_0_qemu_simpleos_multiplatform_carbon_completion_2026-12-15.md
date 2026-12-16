# Simple `release/1.0.0` — QEMU, SimpleOS, RV64/RV32, BSD & Multi-Platform Completion Report

**Date:** 2026-12-15 (KST)
**Host:** `thor` (`aarch64-unknown-linux-gnu`, headless TTY, no `DISPLAY`)
**Branch:** `release/1.0.0` (pinned source baseline [`9cb5cd1f775ece0c23849bf61f3c0f16b70c6ff9`](https://github.com/ormastes/simple/commit/9cb5cd1f775ece0c23849bf61f3c0f16b70c6ff9))
**Campaign Plan & Replan:**
- [qemu_simpleos_riscv_bsd_multiplatform_plan_2026-12-15.md](../03_plan/release/1.0.0/qemu_simpleos_riscv_bsd_multiplatform_plan_2026-12-15.md)
- [qemu_simpleos_riscv_bsd_multiplatform_carbon_review_replan_2026-12-15.md](../03_plan/release/1.0.0/qemu_simpleos_riscv_bsd_multiplatform_carbon_review_replan_2026-12-15.md)
- [qemu_simpleos_riscv_bsd_multiplatform_inventory_2026-12-15.sdn](../03_plan/release/1.0.0/qemu_simpleos_riscv_bsd_multiplatform_inventory_2026-12-15.sdn)
- [thor_execution_receipts.sdn](evidence/qemu_rel100_20261215/thor_execution_receipts.sdn)

---

## 1. Merged PR Ledger (`QMP-W0`–`QMP-W4`)

| Wave | PR | Merge State | Key Deliverables |
|---|---|---|---|
| `QMP-W0` | `#17475` | `MERGED` (`e431a3b9af8acb28a514fc79cfb869e5a5ff35f0`) | Saved plan, Carbon replan, SPipe research/req/NFR/arch/design/sys-test/agent-tasks, 96-record SDN inventory, `qemu_simpleos_multiplatform_inventory_spec.spl` (`3/3 PASS`) |
| `QMP-W1` | `#17476` | `MERGED` (rebased `1195653532ba39525d27fb4820e529901f037b6d`) | ARM64 EL0 PID-keyed handoffs + nested EL1 resume (`5/5` new specs, `arm64_user_exit_return_contract_spec` `9/13`); freestanding `rt_mmio_write8` across 6 `crt0_*.S` + `BM_EXPECT` EFI harness (`4/4`); `rv64_legacy_fs_exec_disabled_v1` (`sosix_qemu_remaining_owners_spec` `4/4 PASS`) |
| `QMP-W2` | `#17481` | `MERGED` (`daa8d76e97397f95833b51646d751612d6789045`) | Empirical `thor` receipts in `thor_execution_receipts.sdn` + `qemu_multiplatform_thor_receipts_spec.spl` (`2/2 PASS`) |
| `QMP-W3` | `#17482` | `MERGED` (`e85ec99e9c8`) | Tracking v2 reconciliation across all `40` bug shards + `56` cohort TODOs (`96/96` `reviewed`), `2` bugs transitioned `open -> verification_pending`, stale claim released, `41` `.sdn`/`.csm` seals rotated & validated |
| `QMP-W4` | Final PR | Current wave | Updated inventory/replan, final handover report, `/verify` structural pass |

---

## 2. Final Reconciled 96-Record Checkpoint Breakdown

Every count below comes directly from reconciled `doc/08_tracking/bug/db/*.sdn` (`40` shards) and `doc/08_tracking/todo/todo_db.sdn` (`56` cohort IDs). Zero unverified or partial records were prematurely closed (`terminal = 0`).

| Cohort Group | Terminal / Closed | `open` | `in_progress` | `blocked` | `verification_pending` | Total |
|---|---:|---:|---:|---:|---:|---:|
| Target bugs (`39`) | 0 | 6 | 0 | 0 | 33 | 39 |
| Target verification TODOs (`14`) | 0 | 12 | 0 | 2 | 0 | 14 |
| Prerequisite bugs outside cohort (`1`) | 0 | 0 | 0 | 1 | 0 | 1 |
| Prerequisite TODOs outside cohort (`42`) | 0 | 29 | 1 | 12 | 0 | 42 |
| **Total (`96` unique records)** | **0** | **47** | **1** | **15** | **33** | **96** |

State transitions applied honestly in `QMP-W3`:
- `bug:comment_cheat_absent_capabilities_2026-08-10`: `open -> verification_pending` (W1 PR `#17476` landed PID-keyed ARM64 EL0 handoff + nested EL1 resume + dual specs `5/5`; live AAVMF multi-PID guest boot tracked by `todo:1312`).
- `bug:rv32_exec_core_no_external_debug_ports_2026-07-22`: `open -> verification_pending` (synced `.sdn` shard with `.md`; `riscv_bf7_rtl_and_kv260_contract_spec.spl` `4/4 PASS`; GHDL/KV260 lab sim remains).
- `bug:simpleos_arm64_el0_server_syscall_and_virtio_net_gap_2026-08-14`: stale `2026-11-03` `fixing` claim released to `waiting_verify`.

---

## 3. Separated Producer Provenance, Native vs QEMU `tcg` Measurements

All runs explicitly separate **host native (`thor`, `aarch64-linux-gnu`)** from **QEMU `accel=tcg` guest emulation** and **Stage-3 LLVM (`bin/simple`, `simple-bootstrap 1.0.0-rc.1`, sha256 `2c12e3656fa2a91ca5082d2d4fca37a417a45bd502e51f6f928c53196c128222`)** from **P1 seed (`bin/local/simple`, sha256 `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`)**:

### Passing Real-Firmware & Native Checks on `thor`
- **x86-64 OVMF real firmware (`qemu-system-x86_64`, `tcg`):** `efi_x64_fwxc` (`OVMF_CODE_4M.fd` + disposable `OVMF_VARS_4M.fd`, Stage-3 LLVM `fw_xc`) — `PASS` (`40.57s`, `"PASS -- 1 arch(es) booted through real firmware (exact serial transcript, panic halted)"`).
- **AArch64 AAVMF real firmware (`qemu-system-aarch64`, `tcg`):** `efi_a64_fwxc` (`AAVMF_CODE.fd` + disposable `AAVMF_VARS.fd`, Stage-3 LLVM `fw_xc`) — `PASS` (`39.12s`, `"PASS -- 1 arch(es) booted through real firmware"`).
- **Stage-3 LLVM cross-compile ELF matrix (`bin/simple`):** `fw_xc_build_check` — `PASS` (`30.77s`, `6` ELF headers verified: `i686`, `x86_64`, `thumbv7em`, `aarch64`, `riscv32`, `riscv64`).
- **Stage-3 LLVM native `aarch64-linux-gnu` context tuple probes (`bin/simple native-build --backend llvm`):** `s3_ctx_probe` (`85.53s`, `stage3_context_tuple_return_status=pass`) and `s3_ctx_adj_probe` (`33.64s`, `stage3_context_tuple_return_adjacent_status=pass`) both `PASS`.
- **Host C/LLVM/portability contracts:** `mod_init_weak` (`0.22s`, `2` targets PASS), `rv64_crypto` (`6.06s`, `x86_aes_host_harness checks=6`, `binaries=5 all_helpers=5` PASS with `clang-23`), `bsd_portability` (`55.81s`, `17889` Simple files, `LLVM 23.1.8 admitted` PASS), `linux_phase23` (`1.09s`, `3` suites PASS), plus SPipe/contract/unit specs (`rv_bf7_spec` `4/4`, `rv_bf7_rtl` `4/4`, `entry_scan` `2/2`, `coff_macho_gc` `5/5`, `mir_scalar` `5/5`, `rss_selftest`, `desktop_boot_selftest` `16`, `hosted_wm_selftest` `11831`, `three_arch_selftest`, `sosix_matrix_selftest`, `arch_closure_st` `4`, `rv64_nvfs_st` `7`, `rv64_wm_st` `30`, `nvme_rv64_xasm` `7`).

### Honest Failures, Timeouts & Environment Blocks Preserved
- `efi_x64_hello`: `FAIL` (`20.72s`, `[x86_64] image build failed: link`).
- `simd_kernels`: `FAIL` (`9.28s`, `llvm-objdump: failed to disassemble missing symbol rt_gui_blend_span8`).
- `nvme_rv32_all` (`300.77s`), `nvme_rv64_all` (`300.30s`, `[scv] decode progress=50000/53270`), `nvme_rv32_minimal` (`90.50s`): `TIMEOUT` (`rc=124`) inside Stage-3 `native-build`.
- `todo:1190`: `boot_layout_ops_spec` (`17/17`) & `elf_boot_link_spec` (`48/48`) PASS; `boot_layout_plan_spec` (`24/25`) & `linker_script_spec` (`49/51`) FAIL on `src/os/kernel/arch/riscv32/linker.ld` token `'?'`; seed build `hello_world_efi_entry.spl` built `73648` bytes and booted via AAVMF + Limine `BOOTAA64.EFI` printing `HELLO_NATIVE_SIMPLEOS_AARCH64_OK` + `rc=0`, while `check-simpleos-arm64-efi-real-firmware-boot.shs` exited `1` expecting `[BOOT] Memory map:` and `bin/simple` Stage-3 `--linker-script` timed out at `60s`.
- Static arch closure (`check-arch-import-closure.shs --all`): `riscv32` (`271`) and `riscv64` (`395`) still fail on `scheduler_exec.spl` foreign `extern rt_*`.
- `freebsd_preflight` / `freebsd_rv64_preflight`: `BLOCKED_ENV` (`host tool missing: qemu-img`).
- Concurrent Stage-2 qualification (`build/qualification/run-5f97421`): left completely untouched (`stage2` built `1779` modules, `admit-stage2` DEFERRED matrix running independently).

---

## 4. Off-Host & Post-Stage-4 Resume Commands

1. **After `run-5f97421` Stage-4 full CLI deployment (`todo:1464`, `1158`–`1162`, `1164`/`1166`/`1183`, `1181`/`1188`/`1189`/`1192`/`1193`):**
   ```sh
   sh scripts/check/check-stage2-parse-rss.shs
   sh scripts/check/check-simpleos-x86-64-wm-render-event-evidence.shs
   sh scripts/check/check-simpleos-three-arch-qemu-bundle.shs
   sh scripts/check/check-sosix-qemu-matrix.shs
   ```
2. **FreeBSD QEMU (`bug:bootstrap_portability_prefix_owner_drift_2026-10-12`, `todo:414`) on host with `qemu-img`, `xorriso`, `ssh`, `rsync`:**
   ```sh
   sh scripts/check/check-freebsd-bootstrap-qemu.shs --smoke
   sh scripts/check/check-freebsd-riscv64-bootstrap-qemu.shs --smoke
   ```
3. **i686 Real Firmware (`bug:baremetal_i686_no_real_firmware_boot_lane_2026-11-16`, `todo:1187`) on host with `OVMF_IA32` (`OVMF_CODE.fd` + `OVMF_VARS.fd`):**
   ```sh
   OVMF32_CODE=/path/to/OVMF_IA32_CODE.fd OVMF32_VARS=/path/to/OVMF_IA32_VARS.fd \
     sh scripts/check/check-baremetal-efi-boot.shs --arch i686
   ```
4. **External Host / Hardware / Owner Policy Lanes:**
   - Windows/macOS native & Metal receipts (`bug:gui_web_2d_retained_metal_simd_wm_perf_evidence_gap_2026-07-06`, `todo:725/727/728/730/735/794/870/938/365/456/472`).
   - Ubuntu `x86_64` CI LLVM `23.1.1` archive bootstrap (`bug:linux_bootstrap_llvm18_vs_llvm23_authority_2026_10_12`).
   - FPGA/KV260/GHDL & physical boards (`bug:rv32_exec_core_no_external_debug_ports_2026-07-22`, `todo:1190`).
   - Owner policy dispositions (`todo:1196`, `todo:1203`, `todo:450`, `bug:architecture_rule_audit_2026-08-10`, ADR-005 `bug:char_condition_type_check_staged_2026-11-03`).
