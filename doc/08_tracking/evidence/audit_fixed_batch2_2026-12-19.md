# Audit Evidence: Fixed Bug Backlog Batch 2 (2026-12-19)

- **Baseline:** `origin/release/1.0.0` at `c04b473d0ac42a120a3283b35ea53332f3989a4e`
- **Branch:** `work/audit-fixed-batch2-20261219`
- **Host / Binary:** `linux_x86_64`, `/home/yoon/dev/simple/bin/local/simple`
  - **Kind:** Rust bootstrap seed (`rust_seed`, `stage=seed`, 2026-12-16)
  - **SHA-256:** `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`
  - **Seed revision marker (`simple.seed-rev`):** `bf7bb44ac1572386619f0bd2ca4f089bcc3d3c9d`
- **Execution settings:** Sequential `SIMPLE_LIB=src timeout 180 /home/yoon/dev/simple/bin/local/simple test <spec> --threads=2 --mode=interpreter`, checking `free -m` available `>= 25000 MiB` before every run (observed `41361–52719 MiB` available across all runs).

## Summary

All **9** `status=fixed` bugs in the merged Bug DB (`2 P1`, `5 P2`, `2 P3`) were audited against source fixes, commit lineage, Tracking v2 §9 closure policy (`src/lib/common/database/tracking_policy_v2.spl` & `tracking_taxonomy.spl`), and live test execution:

- **`closed`:** **9** (`2 P1`, `5 P2`, `2 P3`)
- **`open`:** **0**
- **`verification_pending`:** **0**
- **Remaining `fixed` in merged Bug DB:** **0**

### Test & Tracking v2 Hygiene Improvements Applied During Audit

1. **Strengthened `test/01_unit/scripts/tree_size_push_tmproot_zero_spill_repro_spec.spl` (`2/2` -> `3/3` PASS):**
   - Replaced the inline copy-pasted `choose_tmproot()` shell stub with direct extraction of `choose_tmproot()` from `scripts/check/check-tree-size-push.shs`.
   - Added deterministic negative/fallback coverage verifying `choose_tmproot()` falls back to `TMPDIR` when `/dev/shm` free space is `< 64 MiB` (`1024 KiB`) or `df` reports non-numeric capacity (`bogus`).
2. **Repaired Tracking v2 §10 taxonomy & selector hygiene:**
   - `seed_native_inline_if_else_or_chain_false_2026-11-27.sdn`: repaired non-canonical `work_kind` `bugfix` -> `implementation` (matching the 16 canonical `TrackingWorkKind` values in `src/lib/common/database/tracking_taxonomy.spl`) and pointed `review_ref` to `doc/08_tracking/bug/seed_native_inline_if_else_or_chain_false_2026-11-27.md`.
   - `linux_group_observation_nullable_receipt_2026_11_14.sdn`, `pure_hosted_llvm_typed_nullary_closure_requires_c_pool_abi_2026-12-13.sdn`, and `smf_native_codegen_data_rel_ro_subsection_2026_11_09.sdn`: explicitly declared `unit_spec` selector groups in `bug_scope_selectors` alongside `primary` native/SMF selector groups and recorded fresh `linux_x86_64` interpreter receipts.

## Executed Test Evidence on `linux_x86_64`

### Simple Specs (`rust_seed`, `--threads=2 --mode=interpreter`, `timeout 180`, sequential)

| Spec | Bug ID | Verdict | Counts | Exit |
|------|--------|---------|--------|------|
| `test/01_unit/compiler/native/simd_capabilities_spec.spl` | `BUG-SIMD-SVE-PARSE-I32-20261017` | OK | 12/12 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/30.types/simd_capabilities_extern_backing_spec.spl` | `BUG-SIMD-SVE-PARSE-I32-20261017` | OK | 6/6 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/scripts/compiled_check_tree_rss_ceiling_repro_spec.spl` | `executable_checker_failed_only_retry_peak_rss_2026-08-02` | OK | 1/1 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/scripts/compiled_check_tree_default_ceiling_prevention_spec.spl` | `executable_checker_failed_only_retry_peak_rss_2026-08-02` | OK | 2/2 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/mir/jit_struct_array_field_copy_reclaim_repro_spec.spl` | `jit_rt_array_copy_results_never_freed_2026-12-16` | OK | 4/4 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/mir/jit_struct_array_field_copy_reclaim_prevention_spec.spl` | `jit_rt_array_copy_results_never_freed_2026-12-16` | OK | 3/3 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/lib/nogc_sync_mut/io/linux_process_collection_nullable_v2_spec.spl` | `linux_group_observation_nullable_receipt_2026_11_14` | OK | 7/7 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/lib/nogc_sync_mut/io/linux_process_observation_broker_recovery_prevention_spec.spl` | `linux_group_observation_nullable_receipt_2026_11_14` | OK | 3/3 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/app/cli/worker_hir_owner_linux_group_retire_repro_spec.spl` | `profile_hir_workers_darwin_only_linux_lacks_process_group_retire_2026-11-12` | OK | 3/3 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/app/cli/worker_hir_owner_v1_spec.spl` | `profile_hir_workers_darwin_only_linux_lacks_process_group_retire_2026-11-12` | OK | 16/16 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/50.mir/pure_hosted_llvm_typed_nullary_closure_simple_core_spec.spl` | `pure_hosted_llvm_typed_nullary_closure_requires_c_pool_abi_2026-12-13` | OK | 4/4 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/50.mir/typed_nullary_closure_pool_abi_prevention_spec.spl` | `pure_hosted_llvm_typed_nullary_closure_requires_c_pool_abi_2026-12-13` | OK | 4/4 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/50.mir/inline_if_else_logical_chain_spec.spl` | `seed_native_inline_if_else_or_chain_false_2026-11-27` | OK | 6/6 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/app/cli/shard_worker_reap_spec.spl` | `seed_native_inline_if_else_or_chain_false_2026-11-27` | OK | 31/31 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/driver/smf_elf_relocated_data_section_spec.spl` | `smf_native_codegen_data_rel_ro_subsection_2026_11_09` | OK | 9/9 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/driver/smf_group_object_aarch64_relro_prevention_spec.spl` | `smf_native_codegen_data_rel_ro_subsection_2026_11_09` | OK | 3/3 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/driver/smf_group_object_section_naming_spec.spl` | `smf_native_codegen_data_rel_ro_subsection_2026_11_09` | OK | 5/5 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/driver/smf_group_object_aarch64_fails_closed_spec.spl` | `smf_native_codegen_data_rel_ro_subsection_2026_11_09` | OK | 3/3 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/scripts/tree_size_push_tmproot_zero_spill_repro_spec.spl` (strengthened) | `tree_size_guard_hangs_on_btrfs_metadata_exhaustion_2026-08-11` | OK | 3/3 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/scripts/tree_size_push_tmproot_zero_spill_prevention_spec.spl` | `tree_size_guard_hangs_on_btrfs_metadata_exhaustion_2026-08-11` | OK | 2/2 passed, 0 failed, 0 skipped | 0 |

### Native C / Shell Gate Verification

| Command | Outcome | Details | Exit |
|---------|---------|---------|------|
| `sh scripts/check/check-process-v4-group-admission.shs` | PASS | 13 checks passed (incl. `runtime_process_group_retire_linux_selfcheck` 36 checks + fault-wrapped 94 checks + 27 `cgroup.events` fixtures) | 0 |

## Per-Bug Transition & §9 Closure Audit

| Bug ID | Sev | Table | Transition | Fix & §9 Closure Basis |
|--------|-----|-------|------------|------------------------|
| `BUG-SIMD-SVE-PARSE-I32-20261017` | P2 | `bugs` | `fixed -> closed` | `simd_capabilities.spl` uses `rt_sve_read_vl_bytes()` backed in both C & Rust runtimes (zero `parse_i32` calls). `platform_specific` (`linux` + `aarch64`) verified on `thor` SVE2 silicon (`814796648e6`, ancestor; `12/12` + `6/6` PASS + `sve_rdvl_vector_length` `vl bytes=16`) and re-verified `12/12` + `6/6` PASS on `linux_x86_64`. |
| `executable_checker_failed_only_retry_peak_rss_2026-08-02` | P3 | `bugs_active` | `fixed -> closed` | `compiled-check-tree.py` enforces 8 GiB default process-tree RSS ceiling + conditional `SIMPLE_CHECK_TIME_BIN` (`b8ce6a90500`). Verified on `linux-aarch64` (`814796648e6`) and `linux_x86_64` (`c04b473d0ac`, `1/1` + `2/2` PASS). |
| `jit_rt_array_copy_results_never_freed_2026-12-16` | P2 | `bugs` | `fixed -> closed` | `array_move.rs` `is_planned_scalar_snapshot` (`is_place(&f.kind)`) + `replaced_snapshots` + `lower_to_mir_jit` (`c07c76e0eea`, PR `#18354`). Verified on `linux_aarch64` `seed_jit` (`61fe331f50d9` & `814796648e6`: Cargo JIT `6/6`, `17/17`, `6/6` + `REBUILT_SEED` SSpecs `4/4` + `3/3`) and `4/4` + `3/3` PASS on `linux_x86_64` interpreter. |
| `linux_group_observation_nullable_receipt_2026_11_14` | P2 | `bugs` | `fixed -> closed` | `linux_process_owner.spl` `[i64]?` nullable externs + `linux_process_observation_decode_v2`. Verified via native Stage-2 `[i64]?` LLVM probe (`814796648e6`), C `-Wl,--wrap=rt_array_new` OOM selfcheck, and `7/7` + `3/3` PASS on both `linux-aarch64` and `linux_x86_64`. |
| `profile_hir_workers_darwin_only_linux_lacks_process_group_retire_2026-11-12` | P1 | `bugs_active` | `fixed -> closed` | Linux `/proc` pgid retirement (`owned_linux_group_live`, `POV4_CAP_PROCESS_GROUP_RETIRE`) in `runtime_process_owned.c` + compiler fallback in `check-process-v4-group-admission.shs` (`b8ce6a90500`). Verified via 13/13 C gate checks, Stage-2 `--threads=2` native-build (`814796648e6`), and `3/3` + `16/16` PASS on `linux-aarch64` and `linux_x86_64`. |
| `pure_hosted_llvm_typed_nullary_closure_requires_c_pool_abi_2026-12-13` | P2 | `bugs_active` | `fixed -> closed` | `switch_operators_calls.spl` `non_c_pool_runtime` routing (`99a38e6fe58`, PR `#18188`). Verified via Stage-2 pure LLVM native `simple-core` & `core-c-bootstrap` link/run (`exit=42`, zero `rt_pool_native_i64_0_abi_v1`, `814796648e6`) and `4/4` + `4/4` PASS on `linux-aarch64` and `linux_x86_64`. |
| `seed_native_inline_if_else_or_chain_false_2026-11-27` | P1 | `bugs_active` | `fixed -> closed` | Rust seed `I8` C-`bool` import ABI (`f63e2e35906d` + `d4f41864e4a`) + `@workaround` retired in `shard_worker_reap_v1.spl` (`b8ce6a90500`). Repaired `work_kind` (`bugfix` -> `implementation`). Verified on `windows-x86_64` (`16f1570a234`), `linux-aarch64` (`814796648e6`), and `linux_x86_64` (`6/6` + `31/31` PASS). |
| `smf_native_codegen_data_rel_ro_subsection_2026_11_09` | P2 | `bugs_active` | `fixed -> closed` | `smf_elf_parser.spl` fail-closed + `.data.rel.ro*` Code-buffer promotion (`2608c30eb62`, `6ce144080f9`) + `smf_group_object_adapter.spl` AArch64 ELF/relocation support (`1574162d80f`). Verified via Stage-2 SMF compile (`814796648e6`, 8498 B) and `9/9` + `3/3` + `5/5` + `3/3` PASS on `linux-aarch64` and `linux_x86_64`. |
| `tree_size_guard_hangs_on_btrfs_metadata_exhaustion_2026-08-11` | P3 | `bugs_active` | `fixed -> closed` | `check-tree-size-push.shs` `/dev/shm` tmpfs `choose_tmproot()` + single-pass zero-spill streaming `inspect_commit()`. Strengthened `tree_size_push_tmproot_zero_spill_repro_spec.spl` (`3/3` PASS) + `tree_size_push_tmproot_zero_spill_prevention_spec.spl` (`2/2` PASS) verified on `linux_x86_64` alongside `linux-aarch64` (`814796648e6`). |
