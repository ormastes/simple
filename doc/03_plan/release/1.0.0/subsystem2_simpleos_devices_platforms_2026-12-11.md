# Subsystem plan 2 — SimpleOS, devices and platforms

Baseline: `release/1.0.0 @ cf41d5b72472b1a2e698b95a3adaa146b6d1dc05`, 2026-12-11 14:05 KST.
Refreshed: `release/1.0.0 @ 15adcb8142f` (PR #16019), 2026-12-11 14:50 KST — 23 PR merges after the baseline; all 59 records re-read from the trackers at this tip (see §5).

Scope: open P3 TODOs and open P2/P3 bugs. The six subsystem work packages partition 314 eligible records from the 315 open records in those priorities. TODO #893 is explicitly owned and excluded. Previously assigned, in-progress, blocked, fixing and verification-pending work stays in its existing workflow. This subsystem view is for coordination with the five primary assignment plans (`plan2_p0_p1_release_priority_parallel_2026-12-11.md`, `plan3_special_environment_bootstrap_2026-12-11.md`, `plan4_common_bootstrap_linux_plan_2026-12-11.md`); claim each tracker ID with its existing owner only once. No builds or tests were performed for the planning snapshot or the refresh.

## 1. Allocation

| Subsystem | TODO P3 | Bug P2 | Bug P3 | Total |
|---|---:|---:|---:|---:|
| 1. Language, compiler and JIT | 18 | 33 | 29 | 80 |
| 2. SimpleOS, devices and platforms | 5 | 11 | 43 | 59 |
| 3. Testing, evidence and maintenance | 5 | 9 | 25 | 39 |
| 4. Bootstrap, build and linker | 32 | 4 | 28 | 64 |
| 5. GUI, browser, GPU and multimedia | 12 | 5 | 21 | 38 |
| 6. Libraries, applications and runtime | 9 | 11 | 14 | 34 |
| Total | 81 | 73 | 160 | 314 |

## 2. Implementation and verification

Assigned records: 59. Prioritize P2 bugs before P3 work within each runnable batch.

### Work packages
- Separate target support, OS integration and hardware actually required by each record. Confirm available Linux ARM64/x86-64, Windows, macOS, FreeBSD, RVV/QEMU and board capabilities.
- Group SimpleOS/SOSIX integration by target, runtime/ABI, process and filesystem behavior, device and desktop acceptance. Preserve existing platform abstractions and evidence.
- Run common source checks using existing qualified artifacts. When a native target rebuild is required, coordinate the minimum matching stage through the bootstrap owners.
- Record real device/host receipts where mandated; keep unavailable hardware in its original blocked workflow. Cross-platform work shares implementation and separate target acceptance.

### Parallel lanes (2026-12-11 refresh)

Execution host for this pass: Linux **aarch64** (`bin/simple -> release/aarch64-unknown-linux-gnu/simple-runtime`, `simple-bootstrap 1.0.0-rc.1`), not the x86-64 default of §3. Windows, macOS, x86-64-only QEMU/OVMF and physical-board acceptance cannot be produced here; such rows get source-level work only and keep their status.

| Lane | Scope | Records | P2 | Disjoint owned paths |
|---|---|---:|---:|---|
| **W** | Windows/macOS host tooling | 7 | 5 | `scripts/check/**` bug-shard owner check, ctx capture, caret workbench, LLVM activation, host path/runtime gating |
| **T** | SimpleOS toolchain, hardening, WM, exec | 10 | 6 | `src/app/compile/native.spl`, `src/os/**` toolchain/WM/`fs_exec`, SOSIX QEMU matrix scripts |
| **I** | SOSIX IPC, VFS, syscall, services | 13 | 0 | `src/os/sosix/**`, VFS/FAT32, syscall mount table, pid1, launch grammar |
| **A** | SimpleOS admission, evidence, security | 14 | 0 | artifact/evidence admission, loader token, initramfs digest, TLS auth, capability manifests, virtio BAR, NVMe authority |
| **H** | Baremetal, RISC-V, boards, hardware-blocked | 15 | 0 | baremetal/riscv/starfive sources and gates, board-blocked rows (triage only) |

Lane rules:
- One isolated worktree and one `work/<topic>` branch per lane, cut from `origin/release/1.0.0`; land through a PR onto `release/1.0.0`.
- Lanes change source, specs and gates only. Tracker rows (`bug_db.sdn`, `bug/db/*.sdn`, `todo_db.sdn`) and their `.csm` seals have a single writer — the coordinating session — which applies claims and status changes from the lane reports in one tracker PR, so lanes never conflict on a seal.
- A record is closed only on its original acceptance criteria. A row that needs a host this pass does not have stays `open` with a dated note.
- `optional_scalar_unwrap_returns_box_address_baremetal_2026-08-31` carries an existing `waiting_verify` claim (session `4aff610a`, lane `dbfs-l6`): it stays with that owner and is excluded from lane H.

## 3. Execution dependencies

Use Linux x86-64 as the default common host. Preserve the five-plan routing policy for Rust/Phase 1, P0/P1, special environment, common bootstrap and common remaining. Reuse the current admitted artifacts and request only the minimum rebuild stage necessary. The dependency flags of the planning snapshot (environment / rebuild / referenced phase) are text-derived hints; a historical build reference does not establish a current blocker. Confirm the original record and ownership before taking work. The bug grouping uses identifier-based first-match categories from the preceding analysis; the TODO grouping uses task IDs and source paths.

Snapshot hints retained from the baseline: environment signal `yes` on `fs_exec_ring3_fork_unreachable_spawnwait_2026-08-06`, `simpleos_in_guest_toolchain_execution`, `simpleos_ssp_codegen_feature_lag_2026-06-28`, `simpleos_toolchain_deployment_desktop_boot_blockers_2026-08-14` (rebuild, phase 4), `simpleos_wm_lane_not_board_runnable_2026-08-08`, `sosix_qemu_matrix_remaining_owners_2026-08-14` (rebuild, phase 4), `baremetal_i686_no_real_firmware_boot_lane_2026-11-16`, `rv32_exec_core_no_external_debug_ports_2026-07-22` (rebuild), `simpleos_physical_board_bringup_hardware_blocked_2026-08-11`, `simpleos_riscv64_nvfs_root_board_blocked_2026-10-03`, `simpleos_vulkan_board_gap_venus_is_qemu_only`, `windows_path_duality_native_vs_shell_tmp_2026-09-18`; rebuild signal only on `simpleos_native_performance_campaign_runtime_admission_blocked_2026-08-20` (phases 3, 4) and TODO `171` (phase 4).

## 4. Acceptance and reporting

Retain the baseline commit, owner, spec and actual result, host/target, compiler artifact identity, and performance receipts when required. Validate original acceptance criteria and neighboring tests. If a row becomes fixing, blocked, in progress or verification pending, remove it from the next open-work refresh. Reconcile newly opened rows and cross-linked TODO/bug records with the canonical trackers. Security-sensitive reports should be handled through the project's defensive review and approved tests.

## 5. Complete work register

Status, last update and claim are read from the trackers at `15adcb8142f`. Source: `shard` = `doc/08_tracking/bug/db/<id>.sdn`, `bug_db` = `doc/08_tracking/bug/bug_db.sdn`, `todo_db` = `doc/08_tracking/todo/todo_db.sdn`. Result of the refresh: 59 of 59 still `open` and valid; 1 carries an active claim; none was closed or re-prioritized by the 23 merges since the baseline.

| Tracker | ID | Priority | Status | Updated | Claim | Source | Lane |
|---|---|---|---|---|---|---|---|
| Bug | `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout` | P2 | open | 2026-12-07 | — | shard | W |
| Bug | `caret_workbench_e2e_seam2_send_text_fails_windows_2026_11_10` | P2 | open | 2026-12-07 | — | shard | W |
| Bug | `fs_exec_ring3_fork_unreachable_spawnwait_2026-08-06` | P2 | open | 2026-12-09 | — | shard | T |
| Bug | `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30` | P2 | open | 2026-12-07 | — | shard | W |
| Bug | `simpleos_in_guest_toolchain_execution` | P2 | open | 2026-12-08 | — | shard | T |
| Bug | `simpleos_ssp_codegen_feature_lag_2026-06-28` | P2 | open | 2026-12-09 | — | shard | T |
| Bug | `simpleos_toolchain_deployment_desktop_boot_blockers_2026-08-14` | P2 | open | 2026-12-08 | — | shard | T |
| Bug | `simpleos_wm_lane_not_board_runnable_2026-08-08` | P2 | open | 2026-12-08 | — | shard | T |
| Bug | `sosix_qemu_matrix_remaining_owners_2026-08-14` | P2 | open | 2026-12-08 | — | shard | T |
| Bug | `windows_bug_shard_owner_check_perf_2026_12_07` | P2 | open | 2026-12-08 | — | shard | W |
| Bug | `windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22` | P2 | open | 2026-12-07 | — | shard | W |
| Bug | `baremetal_i686_no_real_firmware_boot_lane_2026-11-16` | P3 | open | 2026-12-08 | — | shard | H |
| Bug | `baremetal_image_perf_probe_no_verdict_2026-08-12` | P3 | open | 2026-09-21 | — | bug_db | H |
| Bug | `boot_layout_a9_board_blocked_2026-09-19` | P3 | open | 2026-09-21 | — | bug_db | H |
| Bug | `direct_abi_syscall_enforcement_coverage_2026-08-11` | P3 | open | 2026-09-21 | — | bug_db | I |
| Bug | `ipc_wire_canonical_recv_abi_never_landed_2026-09-06` | P3 | open | 2026-09-21 | — | bug_db | I |
| Bug | `kernel_launch_grammar_no_stream_slot_2026-08-25` | P3 | open | 2026-09-21 | — | bug_db | I |
| Bug | `linux_riscv32_hosted_unsupported_2026-11-20` | P3 | open | 2026-12-08 | — | shard | H |
| Bug | `optional_scalar_unwrap_returns_box_address_baremetal_2026-08-31` | P3 | open | 2026-12-09 | waiting_verify/4aff610a/dbfs-l6 | shard | H |
| Bug | `pid1_target_service_manager_missing_2026-08-11` | P3 | open | 2026-09-21 | — | bug_db | I |
| Bug | `posix_gated_runtime_symbols_invisible_on_windows_2026-08-31` | P3 | open | 2026-09-21 | — | bug_db | W |
| Bug | `riscv_fpga_port_bugs` | P3 | open | 2026-11-05 | — | bug_db | H |
| Bug | `riscv_gen2_qualification_receipt_authority_2026-08-12` | P3 | open | 2026-11-05 | — | bug_db | H |
| Bug | `rv32_exec_core_no_external_debug_ports_2026-07-22` | P3 | open | 2026-11-05 | — | bug_db | H |
| Bug | `simpleos_artifact_manifest_signer_safe_io_zeroization_blockers_2026-08-24` | P3 | open | 2026-09-21 | — | bug_db | A |
| Bug | `simpleos_checksum_target_artifact_admission_gap_2026-08-20` | P3 | open | 2026-09-21 | — | bug_db | A |
| Bug | `simpleos_cpu_interrupt_quiescence_arch_adapter_blocker_2026-08-24` | P3 | open | 2026-09-21 | — | bug_db | A |
| Bug | `simpleos_dbd_dbfs_tls_auth_gap_2026-08-20` | P3 | open | 2026-09-21 | — | bug_db | A |
| Bug | `simpleos_evidence_cryptographic_admission_gap_2026-08-20` | P3 | open | 2026-09-21 | — | bug_db | A |
| Bug | `simpleos_fat32_transactional_mount_owner_blocked_2026-08-24` | P3 | open | 2026-09-21 | — | bug_db | I |
| Bug | `simpleos_http_ssh_capability_manifest_unwired_2026-08-21` | P3 | open | 2026-09-21 | — | bug_db | A |
| Bug | `simpleos_initramfs_role_digest_validation_gap_2026-08-20` | P3 | open | 2026-09-21 | — | bug_db | A |
| Bug | `simpleos_loader_owned_image_token_gap_2026-08-20` | P3 | open | 2026-09-21 | — | bug_db | A |
| Bug | `simpleos_native_performance_campaign_runtime_admission_blocked_2026-08-20` | P3 | open | 2026-09-21 | — | bug_db | T |
| Bug | `simpleos_physical_board_bringup_hardware_blocked_2026-08-11` | P3 | open | 2026-08-17 | — | bug_db | H |
| Bug | `simpleos_privileged_load_consumer_gap_2026-08-20` | P3 | open | 2026-09-21 | — | bug_db | A |
| Bug | `simpleos_process_tool_target_artifact_admission_gap_2026-08-20` | P3 | open | 2026-09-21 | — | bug_db | A |
| Bug | `simpleos_riscv64_nvfs_root_board_blocked_2026-10-03` | P3 | open | 2026-11-05 | — | bug_db | H |
| Bug | `simpleos_server_exit_cleanup_integration_blocker_2026-08-24` | P3 | open | 2026-09-21 | — | bug_db | I |
| Bug | `simpleos_sftp_vfs_live_path_unavailable_2026-08-21` | P3 | open | 2026-09-21 | — | bug_db | I |
| Bug | `simpleos_syscall_mount_table_bypass_2026-08-24` | P3 | open | 2026-09-21 | — | bug_db | I |
| Bug | `simpleos_target_native_image_continuity_2026-08-20` | P3 | open | 2026-09-21 | — | bug_db | A |
| Bug | `simpleos_target_struct_receiver_valid_missing_2026-08-11` | P3 | open | 2026-09-21 | — | bug_db | H |
| Bug | `simpleos_text_tool_target_artifact_admission_gap_2026-08-20` | P3 | open | 2026-09-21 | — | bug_db | A |
| Bug | `simpleos_vulkan_board_gap_venus_is_qemu_only` | P3 | open | 2026-08-17 | — | bug_db | H |
| Bug | `simpleos_wm_4k_footprint_exceeds_heap_window_2026-07-14` | P3 | open | 2026-09-21 | — | bug_db | T |
| Bug | `simpleos_wm_render_lanes_blocked_on_pure_simple_bin_2026-08-19` | P3 | open | 2026-09-21 | — | bug_db | T |
| Bug | `sosix_owned_ipc_v1_continuation_and_cross_arch_reachability_2026-08-11` | P3 | open | 2026-09-21 | — | bug_db | I |
| Bug | `sosix_vfs_ipc_receive_abi_mismatch_2026-08-11` | P3 | open | 2026-09-21 | — | bug_db | I |
| Bug | `starfive_dtb_policy_rv64_object_link_2026-08-20` | P3 | open | 2026-11-05 | — | bug_db | H |
| Bug | `starfive_tigard_shifted_tap_ids_2026-08-20` | P3 | open | 2026-11-05 | — | bug_db | H |
| Bug | `vfs_l5_fat32core_open_faults_on_new_file_write_2026-08-31` | P3 | open | 2026-09-21 | — | bug_db | I |
| Bug | `virtio_map_bar_capability_authority_2026-08-02` | P3 | open | 2026-09-21 | — | bug_db | A |
| Bug | `windows_path_duality_native_vs_shell_tmp_2026-09-18` | P3 | open | 2026-12-08 | — | shard | W |
| TODO | `171` | P3 | open | 2026-12-08 | — | todo_db | H |
| TODO | `192` | P3 | open | 2026-12-08 | — | todo_db | I |
| TODO | `333` | P3 | open | 2026-12-08 | — | todo_db | A |
| TODO | `970` | P3 | open | 2026-12-08 | — | todo_db | I |
| TODO | `991` | P3 | open | 2026-12-08 | — | todo_db | T |

## 6. Sources

`doc/08_tracking/todo/todo_db.sdn` · `doc/08_tracking/bug/bug_db.sdn` · `doc/08_tracking/bug/db/*.sdn`, at the baseline and the refresh commit above.

## 7. Pass 1 result (2026-12-11, Linux aarch64)

Landed on `release/1.0.0`: #16028 (lane W), #16029 (lane A), #16031 (lane I), #16032 (lane T), #16033 (lane H). All spec runs used the Rust seed interpreter — the deployed `bin/simple` on this host is the bootstrap CLI (`compile` / `native-build` only) — so none of this is self-hosted-runner evidence, and no kernel image, QEMU real-firmware boot or board run was produced.

Moved to `fix-implemented-verification-pending` (claim `waiting_verify`, session `claude-rel100-ss2-20261211`) — drop from the next open-work refresh:

| ID | Landed | Still required |
|---|---|---|
| `simpleos_initramfs_role_digest_validation_gap_2026-08-20` | #16029 restored `_initramfs_pack/archive.spl` (still re-exported); role gate spec 1/4 → 4/4 | target-native role digest evidence on a non-seed runner |
| `starfive_dtb_policy_rv64_object_link_2026-08-20` | #16033 restored the `NO_ENTRY` guard; RV64 policy object links, 0 undefined symbols | compiler admission and a StarFive board run |
| `vfs_l5_fat32core_open_faults_on_new_file_write_2026-08-31` | already fixed in source; `fat32_file_io_spec` 16/16 | re-run of the OVMF gate (last transcript 2026-09-01) |

Partial, still `open` (source-level step landed, acceptance needs another host):

| ID | Landed |
|---|---|
| `windows_bug_shard_owner_check_perf_2026_12_07` | #16028 `bug-db-shard.shs` awk-portable (mawk reported every shard `stale-seal`); 1330 shards in 2.8 s on Linux; Windows wall time unmeasured |
| `caret_workbench_e2e_seam2_send_text_fails_windows_2026_11_10` | #16028 seam 2 asserts on the send error text; needs a Windows run to read the reason |
| `simpleos_process_tool_target_artifact_admission_gap_2026-08-20` | #16029 strict PID parse in `ps_tool.spl` (was a trap on a nonexistent `parse_u64`); contract spec 4/4 |
| `simpleos_loader_owned_image_token_gap_2026-08-20` | #16029 spec field repair only; `executable_admission_pipeline_spec` still 3/6 |
| `simpleos_ssp_codegen_feature_lag_2026-06-28` | #16032 `check-simpleos-ssp-linkage.shs` no longer needs `/usr/bin/time`; Cranelift SSP and the QEMU preset spec remain |
| `fs_exec_ring3_fork_unreachable_spawnwait_2026-08-06` | #16032 fixtures use the host `e_machine`; both specs 2/2; ring-3 UEFI boot pending |
| `sosix_qemu_matrix_remaining_owners_2026-08-14` | #16032 stale needle and owner label fixed; owners spec 2/4; rv64 gate still fails at `missing fail-closed boot receipt` |
| TODO `991` | #16032 item 2 (remote input before first present) done; item 1 needs a dual-lane `rt_*`, item 3 an owner decision on the key space |
| `simpleos_target_struct_receiver_valid_missing_2026-08-11` | #16033 both pinning gates repaired (selfcheck committed, linker path); firmware-booted smoke pending |
| `ipc_wire_canonical_recv_abi_never_landed_2026-09-06`, `sosix_vfs_ipc_receive_abi_mismatch_2026-08-11`, `sosix_owned_ipc_v1_continuation_and_cross_arch_reachability_2026-08-11` | #16031 documentation and one encoder-equivalence spec case only; a range check on syscalls 132/133 was written and reverted before merge because its fixed 2^47 limit would refuse valid aarch64 EL0 buffers |

Unchanged (`open`, triaged, no source change): the other 39 records. Host- or hardware-blocked on this pass: all remaining lane W, T and A rows, the lane I rows other than TODO `970` (feature work, not attempted), and the lane H board/QEMU/FPGA rows. Not attempted: `posix_gated_runtime_symbols_invisible_on_windows_2026-08-31`. `riscv_fpga_port_bugs` lists zero filed bugs and is a close candidate for its owner; `linux_riscv32_hosted_unsupported_2026-11-20` is a deliberate fail-closed and needs a scope decision.

Open findings for owners (not fixed):
- `examples/09_embedded/simple_os/arch/riscv64/smoke_entry.spl` calls `rv64_legacy_fs_exec_disabled_v1()`, which is defined nowhere, and two gate sets require contradictory receipts (`RV64_LEGACY_FSEXEC_DISABLED…` vs `FS_PROGRAM_END rc=37`).
- Syscall 20's tagged copied-service path reads `arg2` through `rt_copy_user_byte` with no range validation.
- `rt_struct_receiver_valid` returns 0 for structs allocated after the 4096-entry table fills.
- `kill_tool.spl:69`, `nice_tool.spl:28`, `netcat_tool.spl:44,95` call the same nonexistent `parse_u64()` fixed in `ps_tool.spl`.
- `bug-db-shard.shs check` reports 19 offenders filed 2026-12-11: 3 shards without a seal and 16 whose file stem ends `2026-12-11` while the row id ends `2026_12_11`.
- `check-no-direct-rt.shs --roots src` is red on the release tip (6384 against baseline 6290), independent of these PRs.

## 8. Pass 2 result (2026-12-11, Linux aarch64)

Second parallel pass on the host-verifiable leftovers of §7. Landed on `release/1.0.0`: #16051, #16054, #16058, #16060, #16074 (lanes) and #16048 (tracker shard hygiene). Same evidence limit as §7: Rust seed interpreter only, no kernel build or boot. This clone has no pre-push hook installed, so no local push gate ran for any PR of either pass; the required CI check was still queued when they were merged.

Moved to `fix-implemented-verification-pending` (claim `waiting_verify`, session `claude-rel100-ss2-20261211`):

| ID | Landed | Still required |
|---|---|---|
| `simpleos_loader_owned_image_token_gap_2026-08-20` | #16054 RamFS arms for `MountTable.write`/`pwrite` in `mount_driver_dispatch.spl`, two stale fixtures repaired; `executable_admission_pipeline_spec` 3/6 → 6/6 | execution authority on a booted target |
| `simpleos_privileged_load_consumer_gap_2026-08-20` | #16054 handle fixture gained provenance fields; `executable_load_consumer_spec` 5/9 → 9/9 | load consumer exercised on a booted target |

Further steps, still `open`:

| ID | Landed |
|---|---|
| `virtio_map_bar_capability_authority_2026-08-02` | #16058 generic dispatcher routes syscalls 88/89 fail-closed on the exact BDF/BAR `DeviceBarMap` capability; dispatch spec 5/5. Remaining: x86_64 ring-3 C table arm (still -38) and live map/unmap evidence |
| `simpleos_dbd_dbfs_tls_auth_gap_2026-08-20` | #16058 `server_accept_spec` executed 0 of 37 (import of a nonexistent module); now 37/37 |
| `simpleos_process_tool_target_artifact_admission_gap_2026-08-20` | #16060 `kill`/`nice`/`netcat`/`ps` share `os.tools.strict_decimal`; contract spec 5/7 → 7/7, netcat listen spec 3/4 → 4/4 |
| `posix_gated_runtime_symbols_invisible_on_windows_2026-08-31` | #16060 static `--target` tier in `extern-backing-census.shs` and the unbacked-extern ratchet, Windows baseline 11 symbols; step 2 (`nm` on a Windows link artifact) needs a Windows host; tier not yet wired into `must_check_gates.sdn` |
| `sosix_qemu_matrix_remaining_owners_2026-08-14` | #16051 shared-owners gate repaired (runtime probe, case count 7, fixture fields, v2 manifest); owners spec 3/4; rv64 case waits on the `smoke_entry.spl` receipt decision |
| `ipc_wire_canonical_recv_abi_never_landed_2026-09-06` | #16074 owned-syscall spec 11/13 → 13/13; `_vmm_check_pte_flags` fails closed on a zero page-table root |
| `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30` | #16074 note only: on Linux aarch64 the failure is a deterministic `--threads 1` worker-pool refusal after ~11 min interpreted, not a wall kill |

Decisions needed from owners before more work is possible:
- TODO `970`: loan model (per-agent loans or one loan table in `machine_authority_v1.spl`), the capacity owner, the per-incarnation agent bound, and when epoch close refuses. The tracking doc has no acceptance criteria and the cited `DESIGN.md` is not in the tree.
- rv64 `smoke_entry.spl`: the `RV64_LEGACY_FSEXEC_DISABLED reason=missing-loader-authority-token` receipt was added in `b81cd5afd72` and dropped by transplant `88aac2ffe28`; `qemu_systest_contract.spl:151` and the streamed-FAT loader contract still require it, other gates require `FS_PROGRAM_END rc=37`.
- Native test runner: it always passes `--threads 1` (`native_compile_contract.spl:135`) and native-build refuses a 1-worker pool (`file_worker_pool_refusal.spl:500`); both defaults are pinned by specs.

New findings (not fixed): seed interpreter reads a top-level enum `as u64` cast as 0 (`src/compiler_rust/compiler/src/interpreter/expr/casting.rs:172-187`), five such casts remain in `server_data_namespace_contract_spec.spl`; `netcat_byte_text_spec.spl` is 0/1 on base; `.claude/rules/vcs.md` still says the unbacked-extern ratchet selftest has 4 fixtures (now 5).

Resolved from §7's findings: the `parse_u64` calls in `kill`/`nice`/`netcat` tools (#16060) and the 19 `bug-db-shard.shs` offenders (#16048, check now PASS).

After both passes: 5 records verification-pending, 1 excluded (other owner), 53 open — of which 17 had a source-level step land and the rest need a Windows, macOS, x86-64 firmware, QEMU or board host, or one of the decisions above.

## 9. Other-host work registered as TODOs (2026-12-11)

None of the 53 bugs of this subsystem that need another host had a TODO row, so each got one in `doc/08_tracking/todo/todo_db.sdn`: TODO `1151`–`1203`, in the order of the list below, priority inherited from the bug (11 P2, 42 P3), `issue` = the bug id, description prefixed `[host: <what is needed>]`. A session on the matching host claims the TODO with `scripts/check/todo-claim.shs` and the bug with `bug-claim.shs`. `optional_scalar_unwrap_returns_box_address_baremetal_2026-08-31` (other owner) got none; TODOs `171`, `192`, `333`, `970`, `991` already existed.

| Host needed | TODO ids | Count |
|---|---|---:|
| Windows | 1151–1156 | 6 |
| macOS | 1157 | 1 |
| QEMU real-firmware boot (x86-64 OVMF, multi-arch, i386, generic) and cross toolchain | 1158–1190 | 33 |
| Self-hosted full-CLI binary | 1191–1193 | 3 |
| Boards, FPGA, probes, rv32 sysroot, RISC-V owner lane | 1194–1203 | 10 |

## 10. Pass 3 and handover (2026-12-11)

Pass 3 landed #16114, #16115, #16116 and QEMU lane PR #16120; no record changed status. Current state, owner decisions, QEMU recipe and next steps: `subsystem2_handover_2026-12-11.md`.
