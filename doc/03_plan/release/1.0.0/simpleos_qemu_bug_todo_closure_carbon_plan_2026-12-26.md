# Carbon Parallel SimpleOS & QEMU Bug/TODO Closure Plan (2026-12-26)

- **Branch:** `release/1.0.0`
- **Baseline SHA:** `27e0917df35` (`27e0917df35a394ac24c3b3c81d0fdcadff2881a`)
- **Upstream `ormastes/simple-os` mirror SHA:** `5aaacf443f4` (`5aaacf443f4b6a46dd2c4fb6007dede173f720c9`)
- **Host:** `thor` (`linux_aarch64`, 14 CPUs, 122 GiB RAM)
- **Prior plans superseded/extended:** `qemu_simpleos_only_carbon_closure_plan_2026-12-19.md`
- **Follow-on replan (2026-12-27):** [carbon_remaining_bug_todo_closure_replan_2026-12-27.md](carbon_remaining_bug_todo_closure_replan_2026-12-27.md) (Waves 12–14: drain remaining 58 open essential P1s including 18 Rust-seed P1s, rebuild fresh `file -> obj` self-hosted compiler, and close verifiable `fixed`/`verification_pending` bugs & TODOs)

## Host Capability Matrix (`thor`)

| Capability | Status | Path / Details |
|---|---|---|
| Simple CLI / Test Runner | Available | `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple` |
| QEMU 8.2.2 (6 arches) | Available | `/home/yoon/.local/simpleos-tools/bin/qemu-system-{x86_64,i386,aarch64,arm,riscv64,riscv32}` |
| Cross Clang/LLD/LLVM-18 | Available | `/home/yoon/.local/simpleos-tools/bin/{clang,ld.lld,lld,llvm-objcopy,llvm-objdump,llvm-readelf,llvm-nm,llvm-ar}` |
| Host GCC / Clang-23 / ISO tools | Available | `/usr/lib/llvm-23/bin/clang`, `/usr/bin/aarch64-linux-gnu-gcc`, `/usr/bin/grub-mkrescue`, `/usr/sbin/mkfs.vfat` |
| OVMF (x86_64 UEFI) | Available | `/home/yoon/.local/simpleos-tools/root/usr/share/qemu/OVMF.fd`, `OVMF/OVMF_CODE_4M.fd` |
| AAVMF (ARM64 UEFI) | Available | `/usr/share/AAVMF/AAVMF_CODE.fd` |
| OpenSBI (RISC-V64) | Available | `/home/yoon/.local/simpleos-tools/root/usr/share/qemu/opensbi-riscv64-generic-fw_dynamic.bin` |
| SeaBIOS | Available | `/home/yoon/.local/simpleos-tools/root/usr/share/seabios` |
| Physical boards (KV260, StarFive VF2, UP2, Cosmos+, Arduino UNO Q) | Unavailable | Hardware-only items stay honestly `blocked` with explicit hardware blockers |

## Live Inventory Snapshot (Final Post-Campaign vs. Baseline)

| Tracker | Baseline | Final (`release/1.0.0`) | Delta |
|---|---|---|---|
| **In-scope Bugs (`131`)** | `53 open`, `78 verification_pending`, `0 blocked`, `0 closed` | **`0 open`**, **`79 closed` + `1 fixed`**, **`33 verification_pending`**, **`18 blocked`** | `-53 open`, `+79 closed`, `+1 fixed`, `-45 VP`, `+18 blocked` |
| **In-scope TODOs (`34`)** | `28 open`, `3 verification_pending`, `3 blocked`, `0 closed` | **`0 open`**, **`2 closed`**, **`4 verification_pending`**, **`28 blocked`** | `-28 open`, `+2 closed`, `+1 VP`, `+25 blocked` |

> Note: `closed` bugs include `17` already fixed upstream in `ormastes/simple-os` and verified/closed locally with CU-015 + Tracking v2 §9 evidence; `1` bug (`simpleos_x86_64_self_hosted_kernel_link_refused_2026-12-23`, P1) transitioned `verification_pending` -> `fixed` in Wave 6 PR `#21297` after live pure-Simple Stage-4 `rc.85` `native-build --backend llvm` + QEMU x86_64 OVMF/Limine boot (`QEMU_EXIT=7`, `PROBE PASS option match`); `2` TODOs (`1402`, `1215`) closed (`1402` after O6 PR `#21167`; `1215` after W9-F self-hosted `rc.87` OpenSBI 2/2 PASS).

## Execution Waves & Parallel Lanes (Final Ledger)

| Wave | Phase | Lane | PR | Scope | Status |
|---|---|---|---|---|---|
| 0 | Plan | `C0` | `#21161` | Baseline sync, upstream mirror, Carbon plan PR | done |
| 1 | Open-Drain | `O1-boot-arm-x86` | `#21179` | `examples/09_embedded/simple_os/arch/**` open bugs (8/8: 7 closed, 1 VP) | done |
| 1 | Open-Drain | `O2-kernel-mm-sched-ipc` | `#21170` | `src/os/kernel/**` memory/sched/loader/IPC/syscall/IDT open bugs (14/14: 5 closed, 2 VP, 7 blocked) | done |
| 1 | Open-Drain | `O3-drivers-fs-services` | `#21171` | `src/os/drivers/**`, `src/os/kernel/fs/**`, `src/os/services/**`, `src/os/smf/**` open bugs (9/9: 6 closed, 0 VP, 3 blocked) | done |
| 1 | Open-Drain | `O4-apps-crypto-wm-lib` | `#21183` | `src/os/apps/**`, `src/os/tls13/**`, `src/os/port/**`, `src/lib/**`, compositor spec open bugs (8/8: 4 closed, 1 VP, 3 blocked) | done |
| 1 | Open-Drain | `O5-compiler-specs-toolchain` | `#21178` | `src/compiler/**`, `src/app/**`, `test/**` open bugs (7/7: 3 closed, 0 VP, 4 blocked; fixed `sffi_fd_close` collision) | done |
| 1 | Open-Drain | `O6-qemu-ci-fw-fpga` | `#21167` | `scripts/**`, `examples/09_embedded/fpga_riscv/**`, CI/doc open bugs (7/7: 1 closed, 5 VP, 1 blocked; `test_fw.spl` 1336/1336 PASS) | done |
| 2 | Open-Drain | `W2-todo-sync` | final W5 PR | Folded into single-writer `todo_db.sdn` consolidation in Wave 5 | done |
| 3 | VP-Close | `V1-boot-x86` | `#21192` | x86_64/x86_32 boot/runtime/desktop/network VP bugs (10/10: 9 closed, 1 VP) | done |
| 3 | VP-Close | `V2-boot-arm-riscv` | `#21197` | ARM64/ARM32/RISC-V64/StarFive boot/runtime VP bugs (11/11: 10 closed, 1 VP; live QEMU ARM32 23/23, ARM64 37/37, RV64 OpenSBI 35/35) | done |
| 3 | VP-Close | `V3-kernel-sec-ipc-mm` | `#21200` | Kernel/security/IPC/VMM/scheduler/loader VP bugs (21/21: 15 closed, 6 VP) | done |
| 3 | VP-Close | `V4a-drivers-fs-nvme` | `#21190` | Drivers/FS/NVMe VP bugs (9/9: 5 closed, 4 VP) | done |
| 3 | VP-Close | `V4b-apps-tls-compositor` | `#21196` | Apps/TLS/SSHD/compositor/userlib VP bugs (8/8: 6 closed, 1 already closed, 1 VP) | done |
| 3 | VP-Close | `V5-compiler-linker-ci` | `#21208` | Compiler/backend/linker/CLI/CI/lib/HW VP bugs (22/22: 3 closed, 2 blocked HW, 17 VP) | done |
| 3 | VP-Close | `V6-qemu-todo-verify` | final W5 PR | Live QEMU & host verification of 27 TODOs on `thor` (`/tmp/sq-receipts/V6-qemu-todo-verify.json`) | done |
| 4 | Residual | `W4-quickwins` | `#21201` | Added 8 remaining weak `rt_jit_*` stubs (`todo:585`, 22/22 PASS); verified `todo:1190` live (245s PASS), `todo:1444`, `todo:1260`, `syscall_shim_fd_owner_spec` 7/7 PASS | done |
| 5 | Closeout | `W5-final-sync` | `#21210` | Closed `simpleos_ended_jobs_and_orphans_leave_things_behind_2026-12-25`, annotated `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24`, consolidated all 34 TODOs (`0 open`), updated this ledger | done |
| 6 | Stage-4 Sweep | `W6-A-stage4` | `#21301` | Provisioned pure-Simple Stage-4 `rc.85` + `tools-rc.84.2` in `/tmp/sq2-rc-bin`; re-verified 10 VP bugs + 6 TODO probes (`starfive_check` `OK` 44.8s, multi-file `simple check` `OK` 40.4s, `todo:1246` 6/6 PASS, `todo:1397` OK) | done |
| 6 | Kernel Fixes | `W6-B-kernel` | `#21297` | **Fixed P1 `simpleos_x86_64_self_hosted_kernel_link_refused_2026-12-23`** (ownership-safe `rt_string_free` + `rt_value_to_string` copy, ASan+UBSan PASS, Stage-4 `rc.85` `native-build --backend llvm` EXIT=0, QEMU x86_64 OVMF/Limine `QEMU_EXIT=7` `PROBE PASS option match`); added `syscall_records_probe_entry.spl` (PR `#341` already at `fcf254b4512`); annotated open-flag honesty Stage-4 results | done |
| 6 | TODOs & Specs | `W6-C-todos` | `#21296` | Wired all 11 missing `REQ/NFR-EVS` IDs for `todo:1471` (`0 missing / 31 declared`); verified `todo:1244` regression spec 4/4 PASS on Stage-4 `rc.85` and recorded owner-decision/CI blockers; probed `host_compositor_entry_spec` and `blk_property_runner_syntax` | done |
| 6 | Sync | `W6-Sync` | `#21304` | Appended Wave 6 receipts & updated blockers in `todo_db.sdn`; updated live bug/TODO totals and Wave 6 PR ledger | done |
| 7 | Driver & RC | `W7-A-driver-rc` | `#21344` | Admitted `test/helpers/`/`tests/helpers/` imports for test entries in `driver_entry_closure_core.spl` (`_g_requested_entry_is_test_tree`); patched `deploy-gh-rc-local.shs` `validate_tar_safety` to allow safe non-escaping internal relative symlinks outside `bin/` (real `rc.85` `.spk` passes + 7 new selftests); `simple check src/compiler` PASS, source spec 2/2 PASS; `rc.85` rebuild still needed to pick up driver fix | done |
| 7 | Syscall Heap | `W7-B-syscall-heap` | `#21341` | Converted 3 unguarded `!= nil` Option unwraps in `src/os/kernel/ipc/capability.spl` to `if val`; added `capability_inplace_update_prevention_spec.spl` (4/4 PASS on Stage-4 `rc.85`); held `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` at `verification_pending` (`PRECLOSED_ALIAS_PROVIDER_NOT_ADMITTED` on `x86_64_fs_exec_spawn.spl`) | done |
| 7 | NVMe OVMF | `W7-C-nvme-ovmf` | `#21339` | Made `SIMPLE_BACKEND` configurable (`${SIMPLE_BACKEND:-cranelift}`) in `build-simpleos-x86-64-desktop-engine2d-kernel.shs`; added `nvme_dma_heap_layout_prevention_spec.spl` (2/3 PASS, Stage-4 interp `Result.Ok(...)` unresolved method); held `simpleos_x86_64_nvme_start_depends_on_heap_layout_2026-12-23` at `verification_pending` (`PRECLOSED_ALIAS_PROVIDER_NOT_ADMITTED` on `x86_64_fs_exec_spawn.spl`) | done |
| 7 | Ring-3 Token | `W7-D-ring3-token` | `#21343` | Added exec-token acquire/install/take/release + caller-owned token preservation in `_x86_64_fs_exec_enter_ring3`; kept all 4 referenced build scripts and repaired all 4 `fs_exec_*_ring3_entry.spl` entries; repro (3/3) & prevention (4/4) & `aot_scripts_require_fresh_seed_spec` (3/3) PASS; transitioned `simpleos_x86_64_ring3_loader_installs_no_exit_token_2026-12-24` `blocked` -> `verification_pending` (`PRECLOSED_ALIAS_PROVIDER_NOT_ADMITTED` on `user_entry_bridge.spl`) | done |
| 7 | Sync | `W7-Sync` | `#21347` | Live-recounted 131 bugs (`0 open`, `75 closed`, `1 fixed`, `36 VP`, `19 blocked`) & 34 TODOs (`0 open`, `1 closed`, `5 VP`, `28 blocked`); updated Wave 7 PR ledger and Stage-4 `PRECLOSED_ALIAS_PROVIDER_NOT_ADMITTED` blocker summary | done |
| 8 | Preclosed Alias | `W8-A-preclosed` | `#21423` | Confirmed `PRECLOSED_ALIAS_PROVIDER_NOT_ADMITTED` did not reproduce on Stage-4 `rc.87` (all 4 x86_64 probe runs cleared `load_sources` 858/858 and 844/844 and reached `phase=mir`); fixed cache warming before `transient_scope_begin()` in `driver_preclosed_source_aliases.spl` and target/cfg invalidation in `driver_entry_closure_core.spl` (`_g_entry_scan_guard_context`); added 4 prevention specs (4/4 PASS on seed); bumped `compiler_driver` `1.113.0` -> `1.114.0` | done |
| 8 | x86_32 Link | `W8-B-x8632-link` | `#21412` | Added `rt_value_int_wide`, `rt_array_repeat`, `rt_strlen` to `examples/09_embedded/simple_os/arch/x86_32/boot/baremetal_stubs.c`; built 9.1 MiB ELF32 (0 undefined symbols); clean `qemu-system-i386` boot (`TEST PASSED`, `[BOOT] x86_32 boot complete`, `isa-debug-exit` 0); `syscall_raw_x86_cfg_spec` 1/1 & `x86_32_boot_runtime_symbols_spec` 2/2 PASS on `rc.87 --no-db`; **closed `simpleos_x86_32_userlib_syscall_missing_2026-12-24`** (`VP` -> `closed`) | done |
| 8 | RC.87 Sweep | `W8-C-rc87-sweep` | `#21413` | Re-verified 7 fixed-in-source VP bugs on Stage-4 `rc.87 --no-db` (`keepalive --selftest` 5 controls PASS, `rt_tls13_aes128_gcm_decrypt_stub_test.shs` 8 groups PASS, `aes128-gcm-sffi-authority.shs` PASS, `seed_byte_len_scope` fixture PASS); held all 7 honestly at `verification_pending` (`RC=124` 120s HIR interpreter timeouts with `[hir-cache] disabled reason=no-compiler-scope`, plus concrete open blockers including `-1` vs `-9` conflict) | done |
| 8 | Page-Table & Fork | `W8-D-pagetable-fork` | `#21410` | Implemented non-`x86_64` frame reclaim in `destroy_unpublished_user_address_space` (`@cfg(arm64)`, `@cfg(riscv64)` Sv39 walker, `@cfg(arm32/riscv32/x86)`); wired `pmm_init(boot_info)` + `task_id.id==0` guard in `examples/09_embedded/simple_os/arch/riscv64/entry.spl`; tightened `scheduler_no_page_table_spec.spl` (10/10 PASS), `user_address_space_reclaim_spec.spl` (5/5 PASS), `scheduler_spec.spl` (72/72 PASS) on seed, `scheduler_physical_root_gate_spec.spl` (11/11 PASS) on `rc.87 --no-db`; **closed `simpleos_user_task_without_page_table_can_fork_2026-12-24`** (`blocked` -> `closed`) | done |
| 8 | Sync | `W8-Sync` | `#21426` | Live-recounted 131 bugs (`0 open`, `77 closed`, `1 fixed`, `35 VP`, `18 blocked`) & 34 TODOs (`0 open`, `1 closed`, `5 VP`, `28 blocked`); updated Wave 8 PR ledger and remaining blocker summary | done |
| 9 | x64 Probes | `W9-A-x64-probes` | `#21470` | Both `user_range_probe_entry.spl` (588 mods, 361/588 HIR cached across chunks) and `syscall_records_probe_entry.spl` (601 mods, 34/601 HIR) cleared Phase 1 & Phase 2 on `rc.87`; `capability_inplace_update_prevention_spec` 4/4, `x86_64_fs_exec_ring3_exec_token_repro_spec` 3/3, `prevention_spec` 4/4 PASS on `rc.87 --no-db`; held both VP | done |
| 9 | OVMF NVMe & SFNT | `W9-B-ovmf-nvme-sfnt` | `#21453` | Fixed `Result.Ok`/`Result.Err` -> `Ok`/`Err` in `src/os/drivers/nvme/_NvmeDriver/dma_allocation.spl` (`dma_answer_cell_spec` 6/6 & `nvme_dma_heap_layout_prevention_spec` 4/4 PASS on `rc.87 --no-db`); engine2d kernel parsed 1331/1331 and stalled in `surface_freeze` at 615s; `sfnt_fvar_option_match_spec` 4/4 & `bf9_sfnt_option_match_boundary_spec` 2/2 PASS; WM fullscreen gate hit `explicit-env-admission-rejected`; held both VP | done |
| 9 | Fault, Tuple, Keepalive | `W9-C-fault-tuple-shim` | `#21460` | LLVM `x86_64-unknown-none` tuple-spill QEMU `TUPLE_SPILL_PASS` (`EXIT_RC=0`); fixed `x86_64_fault_entry_test.shs` (`vectors` relocatable dump, 4/4 modes + both fault specs 1/1 PASS on `rc.87 --no-db`); `keepalive --selftest` 5/5 & `syscall_shim_keepalive_spec` 2/2 PASS; 613-mod native-build cleared parse+HIR and hit `E-OPTION-UNGUARDED-ASSIGN` at `syscall_spm.spl:326,354`; held 3 VP | done |
| 9 | RV32, FAT32, DMA | `W9-D-rv32-fat32-dma` | `#21452` | Replaced 5 `% depth` sites causing `__umoddi3`/`__moddi3` in RV32 NVMe firmware (`fw_rv32/build.shs` 186s PASS, `qemu-system-riscv32` `boot.shs` `ALL RV32 NVME FW CHECKS PASS`); `dma_clear_cache_clean_spec` 2/2 & `dma_alloc_contract_spec` 2/2 PASS on `rc.87 --no-db`; FAT32 spec hit `unresolved method call: sector_size` at `fat32_core.spl:233:20`; held 3 VP | done |
| 9 | Open & Access Mode | `W9-E-open-access` | `#21449` | Resolved `-1` vs `-9` (`EBADF`) in `src/os/kernel/ipc/syscall_admit.spl` + `syscall_admit_spec.spl:108,111`; `syscall_file_open_flag_honesty_spec` 10/10, `syscall_admit_spec` 20/20, `check-syscall-admission.shs` PASS; **closed `simpleos_open_ignores_truncate_2026-12-25` (P2) & `simpleos_descriptor_ignores_access_mode_2026-12-25` (P1)** | done |
| 9 | VP TODO Verify | `W9-F-vp-todos` | `W9-Sync` | Verified all 5 VP TODOs on `rc.87` (`/tmp/sq-receipts/W9-F-vp-todos.json`): **`todo:1215` ready to close** (2/2 self-hosted `simple_test_runner --no-db` + 4 fixtures/8 OpenSBI v1.4 markers PASS); `1246`, `1367`, `585`, `1397` held honestly at VP | done |
| 9 | Sync | `W9-Sync` | `work/rel100-sq9-sync-20261227` | Applied W9-F receipts & closed `todo:1215` in `todo_db.sdn` (resealed single sidecar); live-recounted 131 bugs (`0 open`, `79 closed`, `1 fixed`, `33 VP`, `18 blocked`) & 34 TODOs (`0 open`, `2 closed`, `4 VP`, `28 blocked`); updated Wave 9 PR ledger | done |

## Remaining External Blockers (Summary)

### Held `verification_pending` Bugs (`33`) & TODOs (`4`: `585`, `1246`, `1367`, `1397`)
- **Admitted Stage-3/Stage-4 pure-Simple compiler & bootstrap receipts absent on `thor`** (`bin/local/simple` is Rust seed v1.0.0-rc.1 without `--features llvm`): `llvm_import_path_mangling_os_prefix_mismatch`, `native_tuple_spill_clobber_across_call`, `self_hosted_simpleos_target_native_build_crash`, `simpleos_ci_stage2_matrix_refused_whole_program`, `simpleos_stage3_native_ast_mode_cache_segfault`, `simpleos_toolchain_deployment_desktop_boot_blockers`, `sosix_qemu_matrix_remaining_owners`, `sosix_stage2_blocked_by_runtime_wide_int_merge`, `starfive_check_deployed_simple_segv`, `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init`, `nvme_gen_spec_exceeds_runner_budget_after_rescoring`, `todo:585` (22/22 C stubs ready), `todo:1215` (RV64 OpenSBI 2/2 live PASS on seed), `todo:1246`, `todo:1367`, `todo:1397`.
- **Off-`thor` X11/Xvfb/Vulkan ICD/QMP/SSH/board evidence**: `hosted_wm_glyph_oracle_uncalibratable`, `hosted_wm_runtime_dso_unadmitted_security_evidence`, `simpleos_direct_lfb_blend_span_qemu_gate`, `simpleos_qemu_wm_retained_perf_capture`, `simpleos_wm_lane_not_board_runnable`, `simpleos_x64_ssh_live_banner_exchange_timeout`, `vulkan_icd_virtio_and_gpu_probe_report_no_real_device_enumeration`, `wm_glass_qemu_evidence_contract_p1`, `freestanding_text_local_recompare_flips_material_admission`, `sfnt_fvar_option_match_nil_baremetal`, `simpleos_simple_web_decode_string_fault_storm`, `nvme_rv32_firmware_build_timeout`.
- **Wave 7/8 Stage-4 `rc.85` -> `rc.87` status (updated 2026-12-27):** `W8-A` (`#21423`) verified that `PRECLOSED_ALIAS_PROVIDER_NOT_ADMITTED` did **not** reproduce on Stage-4 `rc.87` (which includes `557854ad7a8` binding `SIMPLE_NATIVE_BUILD_TARGET` in `run_native_build_worker`); all 4 `syscall_records_probe_entry.spl` and `user_range_probe_entry.spl` runs cleared `load_sources` (`858/858` and `844/844`) and reached `phase=mir` (hitting 180s timeout). `W8-A` also fixed in-process scratch-scope cache warming and target/cfg cache invalidation (`compiler_driver` `1.114.0`). Follow-up: `_pai_ambient_v1()` in `src/compiler/80.driver/driver_preclosed_alias_index_v1.spl` still omits `cfg_guard_context_identity_v1()` when sharing a queue directory across targets. Additionally, `rc.87` interpreter runs disable HIR cache (`[hir-cache] disabled reason=no-compiler-scope`) causing 120s timeouts on `W8-C` unit specs, and `rc.87` predates `7e4a07ede65` (`test/helpers/`), `e9609bbd4b4` (`is_simpleos_x86_32_link`), and `#21423` (`compiler_driver` `1.114.0`).
- **Upstream/source follow-up fixes remaining (post-Wave 9)**: `simpleos_x86_64_system_call_uses_kernel_heap_for_good` (`W9-A`: `capability_inplace_update_prevention_spec` 4/4 PASS on `rc.87`, `syscall_records_probe_entry.spl` 34/601 HIR), `simpleos_x86_64_ring3_loader_installs_no_exit_token` (`W9-A`: repro 3/3 + prevention 4/4 PASS on `rc.87`, `user_range_probe_entry.spl` 361/588 HIR cached; needs no-caller-token boot), `simpleos_fat32_dir_entry_layout_collision` (`W9-D`: `fat32_core.spl:233:20` `unresolved method call: sector_size`), `simpleos_x86_64_nvme_start_depends_on_heap_layout` (`W9-B`: `Ok`/`Err` fixed, both specs 6/6 & 4/4 PASS on `rc.87`; engine2d stalled in `surface_freeze` at 615s), `nvme_rv32_firmware_build_timeout` (`W9-D`: `__umoddi3`/`__moddi3` fixed, `fw_rv32` 186s + QEMU RV32 PASS; needs `SIMPLE_MANAGED_RUNTIME_AUTHORITY_PATH` & worktree `bin/simple`+`rg`), `native_tuple_spill_clobber_across_call` (`W9-C`: LLVM QEMU `TUPLE_SPILL_PASS`; Cranelift baremetal blocked by `BUILD-MODE-E-CAPABILITY`/`.got` overlap), `simpleos_x86_64_fault_of_unwaited_program_stops_kernel` (`W9-C`: all 4 modes + both specs PASS; `rt_x86_ring3_exit(139)` halts without continuation frame), `shim_init_keepalive_function_ptr_cast_breaks_interpreter` (`W9-C`: 613-mod build hit `E-OPTION-UNGUARDED-ASSIGN` at `syscall_spm.spl:326,354`), `simpleos_dma_clear_stays_in_cache_arm64_riscv` (`W9-D`: 2/2 & 2/2 PASS on `rc.87`; `mmio_hardware.spl` + board proof), `sfnt_fvar_option_match_nil_baremetal` (`W9-B`: 4/4 & 2/2 PASS on `rc.87`; WM gate needs `*/stage2-admitted/simple` + `admission.env`), `starfive_clock_runs_at_wrong_rate` (physical JH7110 timing), `simpleos_x86_64_mmap_call_maps_into_kernel_table`, `aes_gcm_encrypt_length_unchecked_and_rewound_hardening`.
- **Note on Wave 10 pivot:** With all 131 in-scope SimpleOS/QEMU bugs drained of `open` (`0 open`, `79 closed`, `1 fixed`, `33 VP`, `18 blocked`) and `12` `thor`-verifiable VP bugs + `5` VP TODOs executed on `rc.87` (`+2` bugs & `+1` TODO closed in Wave 9), next campaign waves target repo-wide **essential `open` P1/SDK bugs** (1 open SDK + 107 P1 compiler + 18 P1 toolchain/CLI + 2 P1 runtime).

### `blocked` Bugs (`18`) & TODOs (`28`)
- **Missing physical hardware** (`KV260`, `StarFive VF2/JH7110`, `UP Squared`, `Cosmos+/OpenSSD`, `Arduino UNO Q`): bugs `kv260_rv32_fabric_uart_not_routed_golden_is_sim`, `rv32_exec_core_no_external_debug_ports`, `starfive_dtb_policy_rv64_object_link`, `up_squared_kernel_has_no_clock`; TODOs `184`, `185`, `1194`, `1197`, `1198`.
- **Missing `qemu-img` / FreeBSD QEMU `--full` / cross-platform lanes**: TODOs `319`, `735`, `794`, `961`.
- **Missing compiler/kernel/runtime features & remaining migrations**: bugs `arm64_mount_table_shows_old_data`, `bound_u8_copy_unpacked_on_freestanding_and_wasm`, `host_compositor_entry_spec_eleven_failures`, `native_module_initializers_sorted_by_name`, `refused_spawn_ignored_by_remaining_callers`, `secrets_outside_the_reserved_tree`, `simpleos_in_kernel_vfs_over_ipc_gets_efault`, `simpleos_riscv64_user_mode_parts_missing`, `simpleos_ssp_codegen_feature_lag`, `simpleos_x86_64_fork_shares_page_tables_uncounted`, `simpleos_x86_64_hardware_interrupts_not_delivered`, `smf_object_image_library_not_loadable_by_dynsmf`, `theme_snapshot_catalog_review_hard_stop`, `unit_spec_hangs_42_excluded`; TODOs `187`, `188`, `191`, `302`, `895`, `1159`, `1160`, `1162`, `1190`, `1243`, `1244`, `1260`, `1276`, `1339`, `1363`, `1444`, `1458`, `1467`, `1471`.

## Mandatory Rules & Closure Gates

- **Disjoint worktrees:** Every parallel lane runs in `/home/yoon/dev/simple-wt-sq-<lane>` on `work/rel100-sq-<lane>-20261226`.
- **Single-writer DB rules:** Workers NEVER edit `doc/08_tracking/bug/bug_db.sdn` (frozen) or `doc/08_tracking/todo/todo_db.sdn` (coordinator writes from `/tmp/sq-receipts/<lane>.json`).
- **Frozen source trailers:** Commits editing `src/os/**` require `Allow-Frozen-Legacy-Update: simple-os`; commits editing `examples/09_embedded/simple_os/**` require `Allow-Frozen-Legacy-Update: simple-os-examples`.
- **CU-015 + Tracking v2 §9 closure:** Every `closed` bug requires `close_evidence reproducer=<path1>_spec.spl prevention=<path2>_spec.spl` (two distinct existing passing `_spec.spl` files) OR verified `bug_disposition=superseded` with 40-hex `ormastes/simple-os` blob URL, canonical `component_id` (18 families), `confidence=reviewed` (plus `root_owner_ref` & `review_ref` for `common`), `bug_acceptance`, valid passing `bug_acceptance_receipts` (zero `fail`), `bug_closure`, matching `.md` `Status: CLOSED (2026-12-26)`, and single resealed `.xxh3_*.csm` sidecar.
- **Pre-merge checks:** `bug-db-shard.shs check`, `check-bug-status-consistency.shs`, `check-bug-records-not-truncated.shs`, `check-sdn-crc32-sealed.shs`, `check-bug-close-evidence.shs origin/release/1.0.0..HEAD`, `check-frozen-migrated-sources.shs --range origin/release/1.0.0..HEAD`, `direct-env-runtime-guard.shs --working`, plus `check-todo-db-ids.shs`, `check-tracking-db-unique-ids.shs`, `check-open-bug-todos.shs`, `check-todo-seal-sidecar-count.shs` on TODO PRs.
- **Concurrent PR avoidance:** External open PRs `#21156` (loader/filesystem servers pipeline) and `#21159` (PS2 interrupt queue) were noted at wave start; avoid colliding on their edited files.

## Open Bugs (53)

| ID | Sev | Upstream | MD | Component | File |
|---|---|---|---|---|---|
| `arm64_mount_table_shows_old_data_2026-12-24` | P2 | open | no | `-` | `src/os/services/vfs/arm_fs_exec_vfs.spl` |
| `arm64_user_stack_frames_never_given_back_2026-12-26` | P2 | - | no | `-` | `examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c` |
| `bound_u8_copy_unpacked_on_freestanding_and_wasm_2026-12-25` | P1 | - | yes | `compiler.mir` | `src/compiler/50.mir/mir_lowering_stmts.spl` |
| `direct_spawn_stages_only_x86_64_elf_2026-12-24` | P2 | - | no | `-` | `src/os/kernel/loader/process_image.spl` |
| `fat32_kernel_leaves_fsinfo_free_count_2026-12-25` | P3 | closed | no | `-` | `src/os/kernel/fs/fat32.spl` |
| `host_compositor_entry_spec_eleven_failures_2026-12-24` | P2 | - | no | `-` | `test/01_unit/os/compositor/host_compositor_entry_spec.spl` |
| `hosted_syscall_specs_stop_at_missing_externs_2026-12-24` | P3 | - | no | `-` | `test/01_unit/os/kernel/ipc/syscall_exec_spec.spl` |
| `hosted_wm_glyph_oracle_uncalibratable_2026-08-01` | P2 | - | yes | `infrastructure.ci` | `scripts/check/check-linux-hosted-wm-live-window-evidence.shs` |
| `native_module_initializers_sorted_by_name_2026-12-23` | P1 | - | no | `-` | `src/compiler/70.backend/backend/simpleos_native_guards.spl` |
| `nvme_notify_wait_without_limit_2026-12-24` | P2 | open | no | `-` | `src/os/drivers/nvme/nvme_queue_notify.spl` |
| `nvme_one_start_number_for_all_controllers_2026-12-24` | P2 | open | no | `-` | `src/os/drivers/nvme/nvme_queue.spl` |
| `nvme_unstopped_controller_keeps_bus_mastering_2026-12-24` | P2 | open | no | `-` | `src/os/drivers/nvme/_NvmeDriver/driver_operations.spl` |
| `refused_spawn_ignored_by_remaining_callers_2026-12-22` | P3 | - | yes | `runtime` | `src/os/port/build_tools/simple_make.spl` |
| `rv32_exec_core_no_external_debug_ports_2026-07-22` | P3 | - | yes | `platform.fpga` | `examples/09_embedded/fpga_riscv/rtl/rv32_exec_core.vhd` |
| `secrets_outside_the_reserved_tree_2026-12-24` | P2 | open | no | `-` | `src/os/kernel/types/capability_types.spl` |
| `simpleos_arm64_image_load_leaves_old_bytes_2026-12-24` | P1 | closed | no | `-` | `examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c` |
| `simpleos_dispatchers_miss_calls_the_libc_makes_2026-12-24` | P3 | - | no | `-` | `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` |
| `simpleos_dma_clear_stays_in_cache_arm64_riscv_2026-12-24` | P2 | open | no | `-` | `src/os/kernel/memory/memory_dma_syscall_owner.spl` |
| `simpleos_enum_variants_without_payload_use_heap_2026-12-25` | P2 | - | no | `-` | `examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c` |
| `simpleos_file_calls_need_right_to_every_file_2026-12-25` | P3 | open | no | `-` | `src/os/kernel/ipc/syscall.spl` |
| `simpleos_green_carrier_probe_has_no_page_table_2026-12-24` | P3 | open | no | `-` | `examples/09_embedded/simple_os/arch/x86_64/green_carrier_probe_entry.spl` |
| `simpleos_hal_specs_crash_on_hosted_seed_2026-12-24` | P3 | - | no | `-` | `test/01_unit/os/kernel/arch/x86_64_hal_spec.spl` |
| `simpleos_in_kernel_vfs_over_ipc_gets_efault_2026-12-24` | P2 | open | no | `-` | `src/os/kernel/ipc/syscall_ipc.spl` |
| `simpleos_qemu_wm_retained_perf_capture_2026-12-24` | P2 | - | yes | `app_lib.ui` | `test/03_system/ui/simpleos_qemu_wm_quality_perf_spec.spl` |
| `simpleos_riscv64_user_mode_parts_missing_2026-12-24` | P2 | open | no | `-` | `src/os/kernel/arch/riscv64/boot.spl` |
| `simpleos_segment_mapper_leaks_frame_when_map_fails_2026-12-24` | P3 | - | no | `-` | `src/os/kernel/loader/segment_mapper.spl` |
| `simpleos_shared_objects_of_ended_program_stay_2026-12-25` | P2 | open | no | `-` | `src/os/kernel/ipc/shared_dataset.spl` |
| `simpleos_ssp_codegen_feature_lag_2026-06-28` | P2 | - | yes | `toolchain.cli` | `src/app/compile/native.spl` |
| `simpleos_terminal_answers_are_fixed_text_2026-12-24` | P3 | open | no | `-` | `src/os/apps/terminal/terminal.spl` |
| `simpleos_tls_server_sends_no_alerts_2026-12-24` | P3 | open | no | `-` | `src/os/tls13/server.spl` |
| `simpleos_toolchain_deployment_desktop_boot_blockers_2026-08-14` | P2 | - | yes | `compiler.mir` | `scripts/os/simpleos-native-build.shs` |
| `simpleos_user_task_without_page_table_can_fork_2026-12-24` | P2 | - | no | `-` | `src/os/kernel/scheduler/scheduler_exec.spl` |
| `simpleos_wm_lane_not_board_runnable_2026-08-08` | P2 | - | yes | `infrastructure.ci` | `scripts/check/check-simpleos-x86-64-wm-render-event-evidence.shs` |
| `simpleos_x86_32_text_join_compare_length_not_linked_2026-12-25` | P2 | - | no | `simpleos` | `examples/09_embedded/simple_os/arch/x86_32/boot/baremetal_stubs.c` |
| `simpleos_x86_32_userlib_syscall_missing_2026-12-24` | P2 | - | no | `simpleos` | `src/os/userlib/syscall_raw.spl` |
| `simpleos_x86_64_boot_runtime_lacks_array_calls_2026-12-25` | P2 | - | no | `simpleos.kernel` | `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` |
| `simpleos_x86_64_fault_of_unwaited_program_stops_kernel_2026-12-24` | P2 | - | no | `-` | `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` |
| `simpleos_x86_64_fork_shares_page_tables_uncounted_2026-12-24` | P2 | open | no | `-` | `src/os/kernel/memory/vmm_address_space.spl` |
| `simpleos_x86_64_hardware_interrupts_not_delivered_2026-12-24` | P2 | - | no | `-` | `src/os/kernel/interrupts/idt.spl` |
| `simpleos_x86_64_ring3_loader_installs_no_exit_token_2026-12-24` | P3 | - | no | `-` | `src/os/kernel/loader/x86_64_fs_exec_ring3.spl` |
| `simpleos_x86_64_server_rollback_task_not_collected_2026-12-24` | P3 | open | no | `-` | `src/os/kernel/loader/x86_64_server_scheduler_bridge.spl` |
| `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` | P1 | open | no | `-` | `src/os/kernel/abi/syscall_shim_state.spl` |
| `smf_dynlib_patches_aarch64_code_with_x86_relocations_2026-12-25` | P2 | - | no | `os.smf` | `src/os/smf/smf_dynlib.spl` |
| `smf_object_image_library_not_loadable_by_dynsmf_2026-12-24` | P2 | - | yes | `os.smf` | `src/os/smf/smf_dynlib.spl` |
| `smux_request_question_mark_passes_decode_error_2026-12-25` | P2 | - | no | `-` | `src/os/apps/smux/runtime_control_request_v1.spl` |
| `sosix_qemu_matrix_remaining_owners_2026-08-14` | P2 | - | yes | `infrastructure.ci` | `scripts/check/check-sosix-qemu-matrix.shs` |
| `specs_question_dot_on_result_2026-12-23` | P3 | - | yes | `-` | `test/02_integration/os/hosted/browser_profile_store_spec.spl` |
| `squashed_snapshot_e274cd33719_gutted_81_files_2026-09-07` | P3 | - | yes | `infrastructure` | `doc/08_tracking/bug/squashed_snapshot_e274cd33719_gutted_81_files_2026-09-07.md` |
| `starfive_nvme_storage_spec_identify_live_case_red_2026-12-26` | P3 | - | no | `os.drivers` | `test/03_system/os/starfive/starfive_visionfive2_simpleos_spec.spl` |
| `theme_snapshot_catalog_review_hard_stop_2026-07-27` | P3 | - | yes | `app_lib.ui` | `src/lib/common/ui/theme_package_wire.spl` |
| `unit_spec_hangs_42_excluded_2026-08-27` | P3 | - | yes | `testing.test_runner` | `doc/08_tracking/bug/unit_spec_hangs_42_excluded_2026-08-27.md` |
| `up_squared_kernel_has_no_clock_2026-12-24` | P2 | open | no | `-` | `src/os/kernel/arch/x86_64/up_squared/nvme_storage.spl` |
| `x86_64_scheduler_specs_take_arm64_branches_on_arm64_host_2026-12-25` | P3 | - | no | `testing` | `test/01_unit/os/kernel/scheduler/scheduler_spec.spl` |

## Verification-Pending Bugs (78)

| ID | Sev | Upstream | MD | Component | File |
|---|---|---|---|---|---|
| `aes_gcm_encrypt_length_unchecked_and_rewound_hardening_2026-11-13` | P2 | - | yes | `core_lib.crypto` | `doc/08_tracking/bug/aes_gcm_encrypt_length_unchecked_and_rewound_hardening_2026-11-13.md` |
| `arm32_u64_list_read_decodes_plain_index_2026-12-26` | P2 | - | no | `-` | `src/os/kernel/arch/arm32/runtime_array_shims.spl` |
| `arm64_u32_list_write_refuses_negative_index_2026-12-26` | P2 | - | no | `-` | `examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c` |
| `backend_tool_failures_drop_exit_code_2026-12-23` | P3 | - | yes | `compiler.backend` | `src/compiler/70.backend/backend/baremetal_native_link.spl` |
| `boot_web_server_serves_hidden_files_2026-12-26` | P1 | closed | no | `-` | `src/os/kernel/boot/http_baremetal.spl` |
| `desktop_hides_missing_disk_2026-12-24` | P1 | verification_pending | no | `-` | `examples/09_embedded/simple_os/arch/x86_64/gui_entry_desktop.spl` |
| `freestanding_text_local_recompare_flips_material_admission_2026-08-10` | P2 | - | yes | `-` | `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core.spl` |
| `hosted_wm_runtime_dso_unadmitted_security_evidence_2026-07-29` | P2 | - | yes | `infrastructure.ci` | `scripts/check/check-linux-hosted-wm-live-window-evidence.shs` |
| `kv260_rv32_fabric_uart_not_routed_golden_is_sim_2026-07-25` | P2 | - | yes | `platform.riscv64` | `scripts/fpga/soak_rv32_board.shs` |
| `llvm_import_path_mangling_os_prefix_mismatch_2026-06-15` | P1 | - | yes | `toolchain.bootstrap_seed` | `src/compiler_rust/compiler/src/pipeline/native_project/imports.rs` |
| `native_tuple_spill_clobber_across_call_2026-07-19` | P2 | - | yes | `compiler.backend` | `src/lib/nogc_sync_mut/sffi/spl_fonts.spl` |
| `nvme_admin_answer_status_ignored_2026-12-24` | P1 | verification_pending | no | `-` | `src/os/drivers/nvme/_NvmeDriver/driver_operations.spl` |
| `nvme_dead_controller_is_asked_again_2026-12-25` | P1 | - | no | `-` | `src/os/drivers/nvme/_NvmeDriver/driver_operations.spl` |
| `nvme_dma_answer_read_from_list_object_2026-12-25` | P2 | - | no | `-` | `src/os/drivers/dma/dma_answer_cell.spl` |
| `nvme_gen_spec_exceeds_runner_budget_after_rescoring_2026-09-01` | P3 | - | yes | `testing.test_runner` | `doc/08_tracking/bug/nvme_gen_spec_exceeds_runner_budget_after_rescoring_2026-09-01.md` |
| `nvme_rv32_firmware_build_timeout_2026-07-05` | P2 | - | yes | `infrastructure.ci` | `scripts/check/check-nvme-rv32-minimal-live.shs` |
| `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28` | P1 | - | yes | `toolchain.bootstrap_seed` | `src/os/kernel/loader/byte_utils.spl` |
| `self_hosted_simpleos_target_native_build_crash_2026-07-11` | P1 | - | yes | `toolchain.cli` | `src/app/cli/native_build_main.spl` |
| `service_state_visible_in_desktop_view_2026-12-26` | P2 | closed | no | `-` | `src/os/kernel/types/capability_types.spl` |
| `sfnt_fvar_option_match_nil_baremetal_2026-08-04` | P2 | - | yes | `core_lib` | `src/lib/common/encoding/sfnt.spl` |
| `shim_init_keepalive_function_ptr_cast_breaks_interpreter_2026-08-06` | P2 | - | yes | `simpleos.kernel` | `src/os/kernel/abi/syscall_shim.spl` |
| `simpleos_arm64_code_at_counts_bytes_2026-12-24` | P2 | verification_pending | no | `-` | `examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c` |
| `simpleos_arm64_user_range_check_always_refuses_2026-12-23` | P2 | closed | no | `-` | `src/os/kernel/memory/user_copy.spl` |
| `simpleos_arm_array_bounds_checks_2026-12-24` | P1 | verification_pending | no | `-` | `examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c` |
| `simpleos_arm_riscv_kernel_builds_accept_failed_boot_source_2026-12-24` | P3 | - | no | `infrastructure.ci` | `scripts/os/build-simpleos-aarch64-components-kernel.shs` |
| `simpleos_ci_stage2_matrix_refused_whole_program_2026-12-22` | P1 | - | yes | `-` | `scripts/bootstrap/phase-c-backend-commands.shs` |
| `simpleos_descriptor_ignores_access_mode_2026-12-25` | P1 | closed | no | `-` | `src/os/kernel/ipc/syscall_file.spl` |
| `simpleos_direct_lfb_blend_span_qemu_gate_2026-08-12` | P2 | - | yes | `infrastructure.ci` | `scripts/check/check-simpleos-x86-64-wm-qemu-readiness.shs` |
| `simpleos_ended_jobs_and_orphans_leave_things_behind_2026-12-25` | P1 | - | no | `-` | `src/os/kernel/scheduler/_Scheduler/scheduler_priority_exec.spl` |
| `simpleos_fat32_dir_entry_layout_collision_2026-12-24` | P1 | - | no | `-` | `src/os/services/fat32/shared_fat32_driver.spl` |
| `simpleos_limine_framebuffer_check_missing_and_truncates_pitch_2026-12-25` | P2 | - | no | `-` | `src/os/kernel/boot/ports.spl` |
| `simpleos_mmap_and_brk_calls_do_not_keep_the_area_list_2026-12-25` | P2 | closed | no | `-` | `src/os/kernel/memory/vmm_vma.spl` |
| `simpleos_one_program_can_take_every_open_file_2026-12-24` | P2 | closed | no | `-` | `src/os/kernel/fd_table.spl` |
| `simpleos_open_ignores_truncate_2026-12-25` | P2 | closed | no | `-` | `src/os/kernel/ipc/syscall_file.spl` |
| `simpleos_open_needs_right_to_every_file_2026-12-25` | P2 | closed | no | `-` | `src/os/kernel/ipc/syscall.spl` |
| `simpleos_program_reads_uncleared_frames_2026-12-24` | P1 | closed | no | `-` | `src/os/kernel/loader/segment_mapper.spl` |
| `simpleos_ps2_key_lost_while_pointer_moves_2026-12-25` | P1 | - | no | `-` | `src/os/compositor/compositor.spl` |
| `simpleos_refuse_oversize_program_2026-12-24` | P1 | - | no | `-` | `examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c` |
| `simpleos_release_desktop_calls_stubs_that_answer_zero_2026-12-24` | P2 | - | no | `-` | `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` |
| `simpleos_riscv64_boot_files_lack_four_more_functions_2026-12-24` | P2 | verification_pending | no | `-` | `examples/09_embedded/simple_os/arch/riscv64/boot/baremetal_stubs.c` |
| `simpleos_riscv64_boot_files_lack_functions_2026-12-24` | P2 | closed | no | `-` | `examples/09_embedded/simple_os/arch/riscv64/boot/baremetal_stubs.c` |
| `simpleos_riscv64_boot_files_lack_text_functions_2026-12-24` | P1 | verification_pending | no | `-` | `examples/09_embedded/simple_os/arch/riscv64/boot/rv64_llvm_text.inc.h` |
| `simpleos_server_program_does_not_build_2026-12-24` | P1 | open | no | `-` | `src/os/tls13/server_types.spl` |
| `simpleos_sftp_create_modes_writable_by_all_2026-12-25` | P1 | - | no | `-` | `src/os/apps/sshd/ssh_sftp_namespace_v3.spl` |
| `simpleos_shared_objects_give_creator_no_right_2026-12-25` | P2 | closed | no | `-` | `src/os/kernel/ipc/syscall.spl` |
| `simpleos_signal_senders_disagree_on_unknown_signals_2026-12-24` | P2 | closed | no | `-` | `src/os/posix/signal_compat.spl` |
| `simpleos_simple_web_decode_string_fault_storm_2026-07-12` | P2 | - | yes | `app_lib.ui` | `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer.spl` |
| `simpleos_simplebox_len_unsigned_div_2026-12-24` | P1 | - | no | `-` | `src/os/tools/simplebox/simplebox_fs_applets.spl` |
| `simpleos_slice_copy_arch_2026-12-25` | P1 | - | no | `-` | `src/os/kernel/arch/arm64/text_runtime_shims.spl` |
| `simpleos_sshd_wipe_secrets_and_revoke_abort_2026-12-25` | P2 | - | no | `-` | `src/os/apps/sshd/ssh_cipher_live.spl` |
| `simpleos_stage3_native_ast_mode_cache_segfault_2026-08-20` | P3 | - | yes | `compiler.driver` | `doc/08_tracking/bug/simpleos_stage3_native_ast_mode_cache_segfault_2026-08-20.md` |
| `simpleos_sys_secret_broad_grants_2026-12-25` | P1 | - | no | `-` | `src/os/kernel/types/capability_types.spl` |
| `simpleos_text_reads_large_index_2026-12-24` | P1 | verification_pending | no | `-` | `examples/09_embedded/simple_os/arch/x86_64/boot/primitives.c` |
| `simpleos_tls_key_bytes_on_serial_log_2026-12-25` | P2 | verification_pending | no | `-` | `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` |
| `simpleos_tls_session_hands_over_zeros_2026-12-24` | P1 | closed | no | `-` | `src/os/tls13/application_record_session_v1.spl` |
| `simpleos_userlib_call_addresses_2026-12-25` | P2 | - | no | `-` | `src/os/userlib/call_memory.spl` |
| `simpleos_x64_ssh_live_banner_exchange_timeout_2026-06-29` | P2 | - | yes | `testing` | `test/03_system/os/ssh_live_login_in_qemu_spec.spl` |
| `simpleos_x86_32_wm_host_seam_runtime_missing_2026-12-23` | P2 | - | no | `-` | `examples/09_embedded/simple_os/arch/x86_32/wm_host_seam_entry.spl` |
| `simpleos_x86_64_any_program_can_end_any_other_2026-12-25` | P1 | - | no | `-` | `src/os/kernel/ipc/syscall_proc_ext.spl` |
| `simpleos_x86_64_block_copies_2026-12-25` | P2 | - | no | `-` | `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` |
| `simpleos_x86_64_ended_program_keeps_pages_and_devices_2026-12-25` | P1 | - | no | `-` | `src/os/kernel/scheduler/scheduler_task_mgmt.spl` |
| `simpleos_x86_64_exec_empties_memory_record_2026-12-25` | P2 | - | no | `-` | `src/os/kernel/ipc/syscall_process.spl` |
| `simpleos_x86_64_link_leaves_out_boot_files_2026-12-24` | P1 | - | no | `-` | `src/compiler/70.backend/backend/simpleos_native_linkers.spl` |
| `simpleos_x86_64_mmap_call_maps_into_kernel_table_2026-12-24` | P1 | verification_pending | no | `-` | `src/os/kernel/ipc/syscall_memory.spl` |
| `simpleos_x86_64_nvme_start_depends_on_heap_layout_2026-12-23` | P1 | - | no | `-` | `src/os/drivers/nvme/_NvmeDriver/dma_allocation.spl` |
| `simpleos_x86_64_packed_byte_arrays_read_as_words_2026-12-24` | P1 | - | no | `-` | `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` |
| `simpleos_x86_64_self_hosted_kernel_link_refused_2026-12-23` | P1 | - | no | `-` | `src/compiler/70.backend/backend/simpleos_native_linkers.spl` |
| `simpleos_x86_64_server_start_missing_methods_2026-12-24` | P1 | closed | no | `-` | `src/os/kernel/loader/x86_64_server_scheduler_bridge.spl` |
| `sosix_stage2_blocked_by_runtime_wide_int_merge_2026-08-11` | P3 | - | yes | `runtime.memory` | `doc/08_tracking/bug/sosix_stage2_blocked_by_runtime_wide_int_merge_2026-08-11.md` |
| `starfive_check_deployed_simple_segv_2026-08-15` | P1 | - | yes | `compiler.driver` | `src/lib/nogc_async_mut/fs_driver/ramfs.spl` |
| `starfive_clock_runs_at_wrong_rate_2026-12-24` | P2 | verification_pending | no | `-` | `src/os/kernel/arch/riscv64/boot/freestanding_runtime.c` |
| `starfive_dtb_policy_rv64_object_link_2026-08-20` | P3 | - | yes | `compiler.backend` | `doc/08_tracking/bug/starfive_dtb_policy_rv64_object_link_2026-08-20.md` |
| `syscall_spm_imports_four_names_that_vmm_does_not_export_2026-12-24` | P2 | - | no | `os.kernel` | `src/os/kernel/ipc/syscall_spm.spl` |
| `vulkan_icd_virtio_and_gpu_probe_report_no_real_device_enumeration_2026-08-11` | P2 | - | yes | `platform` | `src/lib/nogc_async_mut/gpu/vulkan_icd_virtio.spl` |
| `web_server_key_visible_in_desktop_view_2026-12-26` | P2 | closed | no | `-` | `src/os/kernel/types/capability_types.spl` |
| `wm_glass_qemu_evidence_contract_p1_2026-07-27` | P2 | - | yes | `infrastructure.ci` | `scripts/check/check-simpleos-wm-fullscreen-evidence.shs` |
| `x86_64_boot_network_checks_frame_lengths_2026-12-26` | P1 | verification_pending | no | `-` | `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` |
| `x86_64_c_boot_drivers_unordered_device_memory_2026-12-24` | P2 | - | no | `-` | `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` |

## In-Scope TODOs (34)

| ID | Status | Priority | Issue | Component | Description |
|---|---|---|---|---|---|
| `184` | blocked | P2 | `-` | `platform` | POSTPONED until an Arduino UNO Q and debug access are available: run supplementary QRB2210 AArch64 and STM32U585 build/UART checks without c |
| `185` | blocked | P0 | `-` | `platform` | POSTPONED until identified Cosmos+ hardware and lab fixtures are available: execute and retain BT-001 through BT-006. The 2026-07-29 host au |
| `1197` | blocked | P3 | `rv32_exec_core_no_external_debug_ports_2026-07-22` | `platform` | [host: ghdl-openocd-kv260] verify external debug ports of the RV32 exec core with GHDL, OpenOCD and a KV260 |
| `187` | open | P3 | `-` | `runtime.abi_sffi` | SOSIX runtime unification — blocked rows (resume conditions) |
| `188` | open | P3 | `-` | `app_lib.ui` | (sosix F1) land the GPU G1 proxy storage slice on a host with a real GPU and a deployed pure-Simple binary; resume via doc/03_plan/agent_tas |
| `191` | open | P3 | `-` | `testing.test_runner` | (sosix startup-ab) re-run check-startup-size-performance-audit.shs on a host where its Simple probe rows do not exit 127, and diff against d |
| `302` | open | P2 | `-` | `app_lib.ui` | BLOCKED ON BOOTSTRAP. The freestanding `ud2` / |
| `319` | open | P1 | `-` | `toolchain.cli` | After Linux bootstrap succeeds, run canonical FreeBSD QEMU --full and verify the admitted Phase-2 compiler, interpreter, and loader binaries |
| `585` | open | P2 | `-` | `jit.cranelift` | BLOCKED: rt_jit_* exists only in the Rust seed. The pure-Simple binary needs the same externs plus a non-JIT fallback for W^X baremetal targ |
| `735` | open | P2 | `-` | `compiler.backend` | Cross-compile and execute the release performance matrix on supported macOS FreeBSD Windows Linux ARM RISC-V and 32-bit SimpleOS and board t |
| `794` | open | P2 | `-` | `runtime` | (cross-platform-release-matrix) Qualify Linux, Windows MSVC/GNU, macOS, BSD, SimpleOS, and baremetal/noalloc watchdog/process capabilities a |
| `895` | open | P2 | `sffi_authority_census_ambient_call_gap_2026-08-24` | `compiler.driver` | SFFI authority census: drive sffi_hir_call_rows over the whole resolved tree (CLI/driver entry) and make interpreter, JIT, native, dynload a |
| `961` | open | P1 | `-` | `platform.freebsd` | Qualify FreeBSD QEMU release maintenance matrix |
| `1159` | open | P2 | `simpleos_ssp_codegen_feature_lag_2026-06-28` | `compiler.backend` | [host: qemu-x86_64-ovmf] run pie_ssp_relro_preset_spec in a QEMU guest and land Cranelift SSP codegen; linkage script no longer needs /usr/b |
| `1160` | open | P2 | `simpleos_toolchain_deployment_desktop_boot_blockers_2026-08-14` | `simpleos` | [host: qemu-x86_64-ovmf] produce Stage 4 and QEMU desktop boot receipts; gate currently reports blocked:simple-bin-not-set |
| `1162` | open | P2 | `sosix_qemu_matrix_remaining_owners_2026-08-14` | `platform.sosix` | [host: qemu-x86_64-ovmf] run the SOSIX QEMU matrix rows (24 blocked) on a QEMU-capable host; shared-owners gate repaired (PR #16051), rv64 c |
| `1190` | open | P3 | `boot_layout_a9_board_blocked_2026-09-19` | `linker` | [host: qemu-aarch64-or-a9-board] verify the A9 boot layout with qemu-system-aarch64 (AAVMF present) or the board |
| `1194` | open | P2 | `simpleos_wm_lane_not_board_runnable_2026-08-08` | `simpleos.gui` | [host: board] run the WM lane on a physical board with a built kernel ELF (kv260 vacuous-exit defect already fixed) |
| `1198` | open | P3 | `starfive_dtb_policy_rv64_object_link_2026-08-20` | `compiler.backend` | [host: starfive-board] prove compiler admission of the RV64 policy object and a StarFive board run (verification-pending; PR #16033) |
| `1215` | open | P2 | `stage2_interpreter_rt_process_run_unbound_2026-12-12` | `simpleos` | Run both RV64 OpenSBI guest boot SPipe cases with the self-hosted runner and record compiler revision and two passing cases covering four se |
| `1243` | open | P2 | `simpleos_toolchain_deployment_desktop_boot_blockers_2026-08-14` | `simpleos` | BG5+-External: qualify SimpleOS baremetal guest toolchain deployment and QEMU x86_64 desktop boot (R1-R6 guest blockers) |
| `1244` | open | P2 | `-` | `compiler.mir` | Integer division and modulo by zero are unchecked on non-hosted MIR lowering. Split from todo 1099 (hosted scope verified natively 2026-12-1 |
| `1260` | open | P3 | `lib_specs_import_133_modules_that_do_not_exist_2026-08-04` | `core_lib` | Resolve 9 missing import sets including CUDA layout proof fields and safe file-backed block creation and restore the Postgres worker config  |
| `1276` | open | P3 | `ora_batch_aa_pre_existing_red_specs_2026-08-26` | `app_lib.ui` | Verify production host and SimpleOS WM rendering with physical resize and scale events, Unicode glyph output and correlated capture evidence |
| `1339` | open | P2 | `hosted_wm_glyph_oracle_uncalibratable_2026-08-01` | `infrastructure.ci` | On Linux X11 with Xvfb, xdotool, ImageMagick, clang and a self-hosted builder, capture the live hosted WM glyph region. Derive the oracle ha |
| `1363` | open | P2 | `nil_return_non_optional_deferred_2026-10-31` | `compiler.semantic` | Verify SSpec profile, architecture and compiler version fallbacks on the deployed CLI. Verify SSpec absent and empty environment conditions  |
| `1402` | open | P3 | `squashed_snapshot_e274cd33719_gutted_81_files_2026-09-07` | `simpleos` | Resolve the three compositor snapshot decisions and reproduce NVMe firmware test_fw.spl failures on the bare-metal target. Reconcile against |
| `1444` | open | P3 | `verification_layer_orphans_and_dangling_refs_2026-08-02` | `infrastructure.ci` | Resolve the 30 findings by owner in doc/10_metrics/tracking/dangling_reference_census.md and verify pkg inspect on SimpleOS, legacy socket a |
| `1458` | open | P2 | `fn_self_mutation_migration_2026-12-14` | `compiler.semantic` | fn-self ruling 2026-12-14: migrate the 97 plain-fn struct self stores in src/lib (50) and src/os (47) to me methods or copy-and-return (W-FN |
| `1467` | open | P2 | `specs_assert_against_nonexistent_product_paths_2026-08-10` | `infrastructure.ci` | Resolve the remaining integration path audit findings. Verify launcher deployment and Rust and RISC-V artifacts with their producers. Run co |
| `1471` | open | P2 | `specs_assert_against_nonexistent_product_paths_2026-08-10` | `infrastructure.ci` | Complete the Evidence Showcase traceability chain for 21 feature and 10 nonfunctional requirements. Verify still captures and the live QEMU  |
| `1246` | verification_pending | P2 | `specs_assert_against_nonexistent_product_paths_2026-08-10` | `simpleos.kernel` | Boot the x86 register wrappers under QEMU. Exercise x86_64 page-table switching and invalidation and verify the x86_32 unavailable path agai |
| `1367` | verification_pending | P3 | `optional_scalar_unwrap_returns_box_address_baremetal_2026-08-31` | `compiler.backend` | Correct baremetal Cranelift optional scalar unwrap so the result is the payload rather than a box address. Exercise present and absent PCI t |
| `1397` | verification_pending | P3 | `simpleos_stage3_native_ast_mode_cache_segfault_2026-08-20` | `compiler.driver` | Replay Stage 3 native AST parsing of multiple files in one invocation. Compare parser state with isolated parses and record exit status and  |

## Wave 13–14 Addendum (2026-12-27, `C14-Sync`)
- See [carbon_remaining_bug_todo_closure_replan_2026-12-27.md](carbon_remaining_bug_todo_closure_replan_2026-12-27.md) for the full Wave 13–14 execution ledger.
- Merged PRs: `#21621` (DictLit fix), `#21628` (`C14-Seed`, 46 closed), `#21683` (`C14-C`, 3 held SimpleOS P1 notes; `simpleos_x86_64_self_hosted_kernel_link_refused_2026-12-23` closed upstream in `#21670`), `#21687` (`C14-A`, 1 closed + 3 Phase 3a receipts), `#21695` (`C14-B`, 28 closed P1s), and `C14-Sync` (TODO `585` `verification_pending -> open`, 4 `C14-D` receipts, live tallies).
- Post-Wave-14 live tally (`4,647` shards, `UNPARSED=0`): `3,437 closed`, `539 verification_pending` (`VP_P01=212`), `366 open` (`OPEN_P01=21`), `273 fixed` (`FIXED_P01=67`), `26 blocked`, `5 in_progress`, `1 verification`.
- TODO DB (`1,344` rows): `886 closed`, `224 open`, `136 blocked`, `98 verification_pending`.
- Firmware verified present on `thor` for Wave 15 (QEMU RISC-V, ARM, x86): OVMF (`/home/yoon/.local/simpleos-tools/root/usr/share/OVMF/`), AAVMF (`/usr/share/AAVMF/`), and OpenSBI RV64/RV32 (`/home/yoon/.local/simpleos-tools/root/usr/lib/riscv{64,32}-linux-gnu/opensbi/generic/`).
