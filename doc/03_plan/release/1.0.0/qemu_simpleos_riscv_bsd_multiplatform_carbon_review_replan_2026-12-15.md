# Carbon Review & Replan — QEMU, SimpleOS, RV64/RV32, BSD & Multi-Platform Resolution (`release/1.0.0`)

**Date:** 2026-12-15 (KST)  
**Pinned Source Plan Commit:** `9cb5cd1f775ece0c23849bf61f3c0f16b70c6ff9`  
**Synchronized Rebase Baseline:** `origin/release/1.0.0` @ `0c3f0bba993f420374df6da4b365abd121a4f8f3`  
**Source Decision Plan:** [qemu_simpleos_riscv_bsd_multiplatform_plan_2026-12-15.md](qemu_simpleos_riscv_bsd_multiplatform_plan_2026-12-15.md)  
**Carbon Architecture:** [qemu_simpleos_multiplatform_rel100_carbon.md](../../../04_architecture/os/qemu_simpleos_multiplatform_rel100_carbon.md)  
**Carbon Detail & TUI Design:** [Detail Design](../../../05_design/os/qemu_simpleos_multiplatform_rel100_carbon_2026-12-15.md) · [TUI Design](../../../05_design/os/qemu_simpleos_multiplatform_rel100_carbon_tui.md)  
**System Test Plan & Agent Tasks:** [System Test Plan](../../sys_test/qemu_simpleos_multiplatform_rel100_carbon.md) · [Agent Tasks](../../agent_tasks/qemu_simpleos_multiplatform_rel100_carbon.md)  
**Machine-Readable 96-Record Inventory:** [qemu_simpleos_riscv_bsd_multiplatform_inventory_2026-12-15.sdn](qemu_simpleos_riscv_bsd_multiplatform_inventory_2026-12-15.sdn)  
**Master Plan Linkage:** [unresolved_todo_bug_resolution_plan_2026-12-11.md](unresolved_todo_bug_resolution_plan_2026-12-11.md) · [plan9_unclassified_records_classify_route_resolve_2026-12-15.md](plan9_unclassified_records_classify_route_resolve_2026-12-15.md)

---

## 1. Rebased Baseline, Cohort Partition & Empirical `thor` Host Capabilities

Between the pinned `9cb5cd1f775ece` snapshot and live `origin/release/1.0.0 @ 0c3f0bba993f`, all **96** cohort records (**40** bugs + **56** TODOs) are confirmed present at their exact initial statuses:

| Bucket | Open bugs | Verification-pending bugs | Open/blocked verification TODOs | Prerequisites outside cohort | Total |
|---|---:|---:|---:|---:|---:|
| Count at pin (`9cb5cd1f` -> `0c3f0bba`) | 8 | 31 | 14 | 43 | 96 |

### Empirical Host Inventory on `thor` (`aarch64-unknown-linux-gnu`)

| Capability | Verified Location / State on `thor` | Governance & Honesty Constraint |
|---|---|---|
| **QEMU 8.2.2 Emulators** | `/home/yoon/.local/simpleos-tools/bin/qemu-system-{x86_64,i386,aarch64,arm,riscv64,riscv32}` | Off default `$PATH`. Only ARM64 can use KVM (`/dev/kvm`); x86-64/i386/RV64/RV32/ARM32 run under `accel=tcg` (never extrapolate native perf). |
| **UEFI & OpenSBI Firmware** | x86-64 OVMF: `/home/yoon/.local/simpleos-tools/root/usr/share/OVMF/OVMF_{CODE,VARS}_4M.fd`; AArch64 AAVMF: `/usr/share/AAVMF/AAVMF_{CODE,VARS}.fd`; RV64/RV32 OpenSBI `fw_{jump,dynamic}.bin` + U-Boot RV64 S-mode | Always copy `OVMF_VARS_4M.fd` / `AAVMF_VARS.fd` per run and use isolated disk overlays. **`OVMF32` (IA32 UEFI) is absent.** |
| **Compilers & Cross-Tools** | Pure-Simple Stage-3 LLVM CLI `bin/simple` (`-> simple-runtime`, `simple-bootstrap 1.0.0-rc.1`, `sha256: ffd2e4361888`); LLVM-23 (`/usr/lib/llvm-23/bin/{clang,ld.lld,lld-link,llc,llvm-objcopy,llvm-nm,llvm-readelf}`); `simpleos-tools/bin/{clang-18,ld.lld-18}`; P1 seed runner `bin/local/simple`; `/usr/sbin/mkfs.vfat`; `vendor/limine/BOOT{X64,AA64}.EFI` | `bin/simple` is admitted by `require-self-hosted.shs` (`compile`/`native-build` LLVM-only), rejected by `qemu_compiler_select_v1` / Cranelift / Stage-4 full CLI gates. Never credit `bin/local/simple` (`P1-seed-interpreter`) as Stage-3/4 or target guest proof. |
| **Absent Host Packages & Hardware** | `OVMF32`, `mcopy`/`mtools`, `/usr/lib/grub/x86_64-efi`, `qemu-img`, `xorriso`/`genisoimage`, `mkimage`, `sshpass`, `expect`, `ghdl`, `cargo`/`rustup`, `podman`, GUI `DISPLAY`, Stage-4 full CLI (`test`/`run`/`os`), Windows/macOS hosts, physical boards | Absent prerequisites remain `ENVIRONMENT_BLOCKED` / nonterminal until an eligible host provides original evidence. |

---

## 2. Zero-Duplication Ownership, `U0`–`U5` Classify-First Rubric & Carbon Guardrails

1. **`U0` Identity & Claim Discipline:** Preserve active claims (`todo:725/727/728/730/735/794`) without duplicate claims; release strictly stale >24h non-active bug claims (e.g., `2026-11-03` on `simpleos_arm64_el0_server_syscall_and_virtio_net_gap_2026-08-14`).
2. **`U1` Root Component & Family Purity:** Assign canonical `18`-family `component_id` and `16`-value `work_kind` orthogonal to tracker kind; eliminate `docs`/`unknown` misclassifications on CI/OS/toolchain/driver records.
3. **`U2` Honest Applicability & Selectors:** Never map `unknown` to `common`. Require `>= 1` `<kind>_scope_selectors` row for all `platform_specific`, `multi_platform`, `configuration_specific`, and `environment_specific` rows, and require non-empty `review_ref` + `root_owner_ref` for `reviewed` `common` rows.
4. **`U3` Work-Kind Boundary (No Feature Creep on Verification TODOs):** Verification TODOs execute existing acceptance gates or stay explicitly held on verified source/decision blockers (`todo:1164/1166/1167/1171/1172/1182/1183/1186/1191/1203`).
5. **`U4` / `U5` Closure & Carbon Structural Ratchets:**
   - **ABI v1 & Zero `*_v2.spl` Rule:** `0` `*_v2.spl` files under `src/os/` (`duplicate_owner_spec.spl`); single-owner port I/O (`check-port-io-single-owner.shs`).
   - **Fix Two-Spec Ratchet:** Any `fix(` commit editing `.spl` source must carry distinct reproducer + prevention `*_spec.spl` files (`check-fix-has-two-specs.shs`, `check-bug-close-evidence.shs`).
   - **SPipe Manual & Seal Integrity:** `0` `*_spec.spl` files under `doc/06_spec/`; reseal modified `todo_db.sdn` and `doc/08_tracking/bug/db/*.sdn` (`xxh3`) immediately after rebase via `reseal-sdn-crc32.shs`.
   - **Protected Scripts & Public API Packs:** Never modify protected `scripts/os/simpleos-native-build.shs` or alter `pub` symbols in `carbon_lib_packs.sdn` without version bump verification.

---

## 3. Twelve Empirical Carbon Findings & Mandatory Corrections (`QMP-C1`–`QMP-C12`)

| ID | Empirical Finding at `0c3f0bba993f` | Mandatory Carbon Correction |
|---|---|---|
| **QMP-C1** | LLVM-23 (`/usr/lib/llvm-23/bin`) and QEMU 8.2.2 + OVMF/AAVMF/OpenSBI (`/home/yoon/.local/simpleos-tools/bin`) are installed on `thor` outside default `$PATH`, and `bin/simple` satisfies `require-self-hosted.shs`. | Run `check-baremetal-efi-boot.shs` (`x86_64`, `aarch64`), `fw_rv32/{build,boot}.shs` + `check-nvme-rv32-minimal-live.shs`, `fw_rv64/{build,boot}.shs`, and `check-nvme-fw-xc-elf.shs` with explicit toolchain `PATH`. |
| **QMP-C2** | `bug:rv32_exec_core_no_external_debug_ports_2026-07-22` already has all 3 RTL debug gaps (`dbg_reg_*`/`dbg_pc`, `clk_en_i`/`halt_i`/`halted_o`, `dbg_imem_*`) landed in `examples/09_embedded/fpga_riscv/rtl/rv32_exec_core.vhd`, but its `.sdn` shard lagged at `open`. | Sync `.sdn` shard status `open` -> `verification_pending` with explicit `ghdl`/KV260 blocker rather than editing completed RTL. |
| **QMP-C3** | `bug:comment_cheat_absent_capabilities_2026-08-10` (`todo:1312`) still has single-slot globals + missing stack-nested EL1 resume frame in `crt0.S`, `baremetal_stubs.c`, and `user_entry.spl`, failing 9/13 in `arm64_user_exit_return_contract_spec.spl`. | Implement the 128-byte stack-nested EL1 resume frame and PID-keyed handoff table across `crt0.S`, `baremetal_stubs.c`, `user_entry.spl`, `arm64_fs_exec_spawn.spl`, and `fs_exec_entry.spl` with `0` `*_v2.spl` + dual specs. |
| **QMP-C4** | `bug:char_condition_type_check_staged_2026-11-03` (`cc_default_mode()` flip) is explicitly gated by ADR-005 on Windows, macOS, and Linux each having an admitted self-hosted binary; macOS is still un-admitted. | Keep held at `open` under ADR-005 gate rather than flipping default `"warn"` -> `"error"` prematurely. |
| **QMP-C5** | `bug:baremetal_i686_no_real_firmware_boot_lane_2026-11-16` (`todo:1187`) exposes 3 harness/crt0 defects (`rt_mmio_write8` missing in `freestanding/crt0_*.S` including `addr == 0` UART routing for `fw_xc`, hardcoded `EXPECT`, unconditional `lld-link` check) while `OVMF32` is absent on `thor`. | Export `rt_mmio_write8` across all 6 `crt0_<arch>.S` files, make `check-baremetal-efi-boot.shs` support `BM_EXPECT` + conditional `lld-link` + OVMF fallback path, verify `x86_64`/`aarch64`, and retain `i686` gate on `OVMF32`. |
| **QMP-C6** | `bug:sosix_qemu_matrix_remaining_owners_2026-08-14` suffers a transplant regression where `smoke_entry.spl` calls undefined `rv64_legacy_fs_exec_disabled_v1()`, failing `sosix_qemu_remaining_owners_spec.spl` (3/4). | Define `rv64_legacy_fs_exec_disabled_v1()` in `riscv64_authenticated_media_policy.spl` and reconcile `smoke_entry.spl` while keeping the 6-arch matrix umbrella `open` on Stage-4/cross-OS hosts. |
| **QMP-C7** | Source audit of held verification TODOs (`1191`, `1186`, `1203`, `1167`, `1171`, `1172`, `1182`) and x86-64 IPC/TLS TODOs (`1164`, `1166`, `1183`) shows unimplemented target paths (syscall 21 dest-buf, freestanding VFS port, baremetal entropy/`DBD_TLS_OWNER_VERIFIED=false`, missing CLI/adapter/zeroization). | Enforce Shared Rule 4: hold with exact verified source/harness blockers and reviewed Tracking v2 classifications; zero unauthorized TODO feature implementation. |
| **QMP-C8** | `todo:1190` (`A9`) targets internal linker Lane A9 (`elf_boot_link.spl`), NOT Cortex-A9; `scripts/os/build-simpleos-aarch64-efi-esp.shs` has built-in C `build_fat32_esp.c` removing any `mcopy` blocker. | Execute Rung 4 (`limine_entry.spl` internally linked + `qemu-system-aarch64` + `AAVMF_CODE.fd`), keeping paired bug `boot_layout_a9_board_blocked_2026-09-19` non-closed for physical board evidence. |
| **QMP-C9** | Scripts split on compiler admission (`require-self-hosted.shs` admits `bin/simple` LLVM Stage-3; `qemu_compiler_select_v1`, Cranelift desktop gates, and `check-rv32-boot-layout-branch-coverage.shs` require receipts/Stage-4 full CLI). | Respect every admission script verbatim without bypassing or substituting `bin/local/simple`. |
| **QMP-C10** | x86-64 desktop/WM scripts (`check-simpleos-wm-fullscreen-evidence.shs`) require `/usr/lib/grub/x86_64-efi` (`grub-efi-amd64-bin`) and Cranelift Stage-2+, whereas `check-baremetal-efi-boot.shs --arch x86_64` boots OVMF x64 directly via PE/EFI `BOOTX64.EFI`. | Prove OVMF x64 real-firmware PE boot via `check-baremetal-efi-boot.shs` and retain honest `ENVIRONMENT_BLOCKED` on GRUB-EFI/Cranelift WM desktop gates. |
| **QMP-C11** | All 96 records lack `confidence=reviewed` Tracking v2 classifications (`18` bugs + `6` TODOs omit `*_classification`; several dependency rows mislabeled `docs`/`unknown`). | Classify all 96 records (`U0`–`U5`), populate selectors/acceptance/receipts/blockers, enforce `check-open-bug-todos.shs`, and `.csm` `xxh3` reseal after rebase. |
| **QMP-C12** | Cross-OS (`Windows`, `macOS`, `FreeBSD` VM), hardware (`KV260`/`RV32`/`physical UEFI`), and Stage-4 release-runner (`todo:1464` full RSS) gates require external hosts or unbuilt artifacts on `thor`. | Record truthful Linux/QEMU/unit partial receipts on `thor`; close only full-green `thor` gates (`#13` RV32 / `#16` RV64 / `todo:1190` subject to Wave W2 empirical exit `0`). |

---

## 4. Five-Wave Execution Schedule (`QMP-W0`–`QMP-W4`) & 96-Record Routing Summary

| Wave | Branch (`work/qemu-rel100-w...`) | Deliverables & Scope | Exit Gate |
|---|---|---|---|
| **QMP-W0** | `w0-carbon-plan-20261215` | Saved Plan, Carbon Review & Replan, SPipe Research/Req/NFR/Arch/Design/SysTest/AgentTasks, 96-record SDN Inventory, Inventory Spec + Manual | `qemu_simpleos_multiplatform_inventory_spec.spl` PASS, `0` `_spec.spl` in `doc/06_spec`, PR #1 merged |
| **QMP-W1** | `w1-open-bug-fixes-20261215` | Fixes + dual specs/manuals for `comment_cheat_absent_capabilities_2026-08-10`, `baremetal_i686_no_real_firmware_boot_lane_2026-11-16` (`crt0_*.S` + harness), and `sosix_qemu_matrix_remaining_owners_2026-08-14` (RV64 policy/smoke) | All 6 specs PASS, `check-fix-has-two-specs.shs` PASS, PR #2 merged |
| **QMP-W2** | `w2-qemu-matrix-verification-20261215` | Execute Order #2 & #3 checks (`check-baremetal-efi-boot` x64/arm64, `todo:1190` AAVMF Rung 4, `fw_rv32`/`fw_rv64` live QEMU, `check-bootstrap-portability`, `linux_phase23`, Stage-3 LLVM probes, linker GC, `todo:1464` selftest/criteria 3-4) + `thor_execution_receipts.sdn` + spec | `qemu_multiplatform_thor_receipts_spec.spl` PASS, PR #3 merged |
| **QMP-W3** | `w3-tracking-v2-reconcile-20261215` | Full Tracking v2 `reviewed` classification, selectors, acceptance, receipts, blockers across all 40 bug shards + 56 TODOs; stale claim release; `rv32_exec_core` shard sync -> `verification_pending`; honest closure of full-green `thor` gates; `.csm` reseal | All 8 tracking/seal checks PASS (`check-open-bug-todos`, `bug-db-shard`, `check-bug-close-evidence`, `check-sdn-crc32-sealed`, etc.), PR #4 merged |
| **QMP-W4** | `w4-final-verification-report-20261215` | Update SDN inventory & Carbon replan with wave PR outcomes, write `doc/09_report/release_1_0_0_qemu_simpleos_multiplatform_carbon_completion_2026-12-15.md`, run full `/verify` suite | `/verify` PASS, PR #5 merged, main checkout fast-forwarded & worktree cleaned |

All 96 individual record routings, `applicability`, `component_id`, `work_kind`, `root_owner_ref`, and `thor_bucket` entries are codified normatively in [qemu_simpleos_riscv_bsd_multiplatform_inventory_2026-12-15.sdn](qemu_simpleos_riscv_bsd_multiplatform_inventory_2026-12-15.sdn).

---

## 5. Wave Execution Ledger & Reconciled Outcomes (2026-12-15)

| Wave | PR | Status on `release/1.0.0` | Verified Outcome Summary |
|---|---|---|---|
| **QMP-W0** | `#17475` | `MERGED` (`e431a3b9af8a`) | Saved plan, Carbon replan, SPipe research/requirements/architecture/design/sys-test/agent-tasks, 96-record SDN inventory, `qemu_simpleos_multiplatform_inventory_spec.spl` (`3/3 PASS`), `0` `_spec.spl` under `doc/06_spec`. |
| **QMP-W1** | `#17476` | `MERGED` (rebased `1195653532ba`) | Minimal root fixes + dual specs: ARM64 EL0 PID-keyed handoffs + nested EL1 resume (`arm64_el0_pid_handoff_{reproducer,isolation_regression}_spec` `5/5 PASS`, `arm64_user_exit_return_contract_spec` `4/13 -> 9/13`); `rt_mmio_write8` across 6 `crt0_*.S` + `BM_EXPECT` EFI harness (`4/4 PASS`); `rv64_legacy_fs_exec_disabled_v1` restored (`sosix_qemu_remaining_owners_spec` `3/4 -> 4/4 PASS`). |
| **QMP-W2** | `#17481` | `MERGED` (`daa8d76e9739`) | Recorded 34 empirical `thor` receipts in `doc/09_report/evidence/qemu_rel100_20261215/thor_execution_receipts.sdn` (`qemu_multiplatform_thor_receipts_spec.spl` `2/2 PASS`): real firmware boots via OVMF `x86_64` (`efi_x64_fwxc`, `40.57s`) & AAVMF `aarch64` (`efi_a64_fwxc`, `39.12s`), Stage-3 LLVM native probes (`s3_ctx_probe` `85.53s`, `s3_ctx_adj_probe` `33.64s`), `check-nvme-fw-xc-build.shs` (`6/6`), `rv_bf7_spec` (`4/4`), `rv64_crypto` (`5/5`), `rv_bf7_rtl` (`4/4`), `bsd_portability` (`17889` files), `linux_phase23` (`3/3`), `mir_scalar` (`5/5`), alongside honest `FAIL`/`TIMEOUT`/`BLOCKED_ENV` rows (`efi_x64_hello`, `simd_kernels`, `nvme_rv32_all`/`nvme_rv64_all`, `todo:1190` `riscv32/linker.ld` `'?'`, `freebsd_preflight` missing `qemu-img`). |
| **QMP-W3** | `#17482` | `MERGED` (`e85ec99e9c8`) | Tracking v2 reconciliation across all 40 bug shards + 56 cohort TODOs (`96/96` `confidence=reviewed`, normalized `*_scope_selectors`, empirical `*_acceptance`/`*_acceptance_receipts`, explicit `*_blockers`), stale `fixing` claim released on `simpleos_arm64_el0_server_syscall_and_virtio_net_gap_2026-08-14`, `comment_cheat_absent_capabilities_2026-08-10` & `rv32_exec_core_no_external_debug_ports_2026-07-22` moved `open -> verification_pending`, all `41` `.sdn`/`.csm` seals rotated and validated (`2877` shards, `2891` `.sdn` seals, `1211` TODO IDs). |
| **QMP-W4** | Final PR | `IN_PROGRESS` | Final completion handover report ([release_1_0_0_qemu_simpleos_multiplatform_carbon_completion_2026-12-15.md](../../../09_report/release_1_0_0_qemu_simpleos_multiplatform_carbon_completion_2026-12-15.md)), updated inventory/replan, `/verify` gate pass, fast-forward & worktree cleanup. |
