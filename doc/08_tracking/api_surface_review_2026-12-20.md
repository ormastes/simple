# API Surface Review — Row 1282 — 2026-12-20 (lane ar-f)

- **Base:** `origin/release/1.0.0` @ `b1769f08e31`
- **Guard:** `scripts/check/check-api-arch-guard.shs` (AC-8, perf-umbrella)
- **Method:** regenerated the guard snapshot with its own awk extractor, diffed per module against `doc/08_tracking/api_surface/baseline.sdn`, then cross-referenced every added symbol against `test/`, `doc/06_spec/`, `doc/02_requirements/`, `examples/` (single-pass word-boundary scan, 53,415 files) and `src/` for caller evidence.
- **Guard verdict at this base:** `api_arch_guard_ok=false`, RED on added symbols only; `api_arch_guard_arch=GREEN`; **0 removed symbols**.

## Release contract applied

From `doc/08_tracking/api_surface/README.md` (AC-8) and `doc/08_tracking/api_surface/extreme_public_api_flip_readiness_2026-12-06.md` (G4 exit gate):
1. No public symbol may be **silently** added, removed, or renamed; any delta requires a deliberate, reviewed API change before `--update-baseline`.
2. Baseline hygiene: 0 malformed entries, 0 docstring false positives, 0 per-module duplicates, no `_`-prefixed internal names (G1 Batch 1 privatized these).
3. Arch-doc SHA-256 parity must hold.
4. Guard must exit 0 (`api_arch_guard_ok=true`) for the baseline change to be accepted.

## Census reconciliation

| Source | Count |
|---|---:|
| Row 1282 title (filed earlier) | 110 additions |
| 2026-12-18 note (main @ 232c5fccb91) | 175 added lines |
| **This census (release/1.0.0 @ b1769f08e31)** | **192 added symbol occurrences, 190 unique names, 21 modules** |
| — of which `BugFixClaim` counted twice (exported from both `database/bug.spl` and `database/__init__.spl`) | 2 occurrences |
| — of which zero test/spec/requirement references | 52 |
| — of which at least one test/spec/requirement reference | 140 |

The title count (110) and the 12-18 count (175) are both stale; the live release-branch census is 192/190 and grew through ordinary feature commits (e.g. `298222f0cb2` NVFS v2 encryption, `ad9fee5bfa3` tracking DB v2, `4f608c3986e` riscv gen2 receipt contract). The guard is RED by design until each addition is reviewed — this document is that review.

## Verdict summary

| Verdict | Occurrences |
|---|---:|
| Contract-compliant | 140 |
| Needs owner decision | 52 |
| Violates contract | 0 |

Contract compliance checks that passed for **all** additions: additive-only (0 removals, 0 renames); 0 `_`-prefixed internal names; 0 malformed/glob entries; 0 docstring false positives; arch-doc hashes GREEN.

---

## Contract-compliant (140)

Additive public symbol with at least one referencing unit/system spec, generated manual, requirement, or example — deliberate-change evidence exists.

### `src/app/cli/native_build_hir_warmup_outcome.spl` (5)

- `NATIVE_BUILD_ROUTE_REFUSED_EXIT` — covered by `test/01_unit/app/cli/native_build_hir_warmup_outcome_spec.spl`
- `NATIVE_BUILD_SERIAL_HIR_SECS_PER_MODULE_DEFAULT` — covered by `test/01_unit/app/cli/native_build_hir_warmup_outcome_spec.spl`
- `native_build_route_marker_v1` — covered by `test/01_unit/app/cli/native_build_hir_warmup_outcome_spec.spl`
- `native_build_serial_hir_estimate_s_v1` — covered by `test/01_unit/app/cli/native_build_hir_warmup_outcome_spec.spl`
- `native_build_serial_hir_route_verdict_v1` — covered by `test/01_unit/app/cli/native_build_hir_warmup_outcome_spec.spl`
### `src/app/cli/native_build_main.spl` (13)

- `native_build_path_parent_v1` — covered by `test/01_unit/app/cli/native_build_cache_scope_dir_spec.spl`
- `native_build_peak_inputs_filtered_for_labels_v1` — covered by `test/01_unit/app/cli/shard_pss_and_loader_mmap_shared_regression_spec.spl`
- `native_build_peak_inputs_for_labels_v1` — covered by `test/01_unit/app/cli/shard_peak_persistence_spec.spl`
- `native_build_peak_producer_from_v1` — covered by `test/01_unit/app/cli/native_build_peak_producer_identity_spec.spl`
- `native_build_peak_producer_key_v1` — covered by `test/01_unit/app/cli/native_build_peak_producer_identity_spec.spl`
- `native_build_peak_record_admissible_v1` — covered by `test/01_unit/app/cli/shard_pss_and_loader_mmap_shared_regression_spec.spl`
- `native_build_peak_record_path_v1` — covered by `test/01_unit/app/cli/native_build_peak_producer_identity_spec.spl`
- `native_build_peak_record_read_v1` — covered by `test/01_unit/app/cli/shard_peak_persistence_spec.spl`
- `native_build_peak_record_write_v1` — covered by `test/01_unit/app/cli/shard_peak_persistence_spec.spl`
- `native_build_proc_status_peak_kib_v1` — covered by `test/01_unit/app/cli/shard_peak_persistence_spec.spl`
- `native_build_recorded_worker_peaks_for_labels_v1` — covered by `test/01_unit/app/cli/shard_peak_persistence_spec.spl`
- `native_build_recorded_worker_peaks_for_root_v1` — covered by `test/01_unit/app/cli/shard_peak_persistence_spec.spl`
- `parse_shard_retry_allowed_v1` — covered by `test/01_unit/app/cli/shard_peak_persistence_spec.spl`
### `src/app/cli/native_build_warm_receipt.spl` (4)

- `NativeBuildWarmEarlyReturnV1` — covered by `test/03_system/compiler/build_perf/scv_incremental_admission_spec.spl`
- `native_build_warm_artifact_restore_revalidated_v1` — covered by `doc/06_spec/03_system/compiler/build_perf/scv_incremental_admission_spec.md`
- `native_build_warm_receipt_cache_reset_v1` — covered by `test/01_unit/compiler/backend/windows_warm_runtime_fastpath_spec.spl`
- `native_build_warm_try_early_restore_v1` — covered by `doc/06_spec/03_system/compiler/build_perf/scv_incremental_admission_spec.md`
### `src/app/cli/native_file_worker_direct_unit_v1.spl` (12)

- `NATIVE_FILE_WORKER_DIRECT_UNIT_ENV_V1` — covered by `test/01_unit/compiler/driver/file_worker_direct_unit_pool_regression_spec.spl`
- `NATIVE_FILE_WORKER_DIRTY_UNITS_ENV_V1` — covered by `test/01_unit/compiler/driver/file_worker_direct_unit_pool_regression_spec.spl`
- `NativeFileUnitDirectInvokerV1` — covered by `test/01_unit/compiler/driver/file_worker_direct_unit_pool_regression_spec.spl`
- `native_file_unit_direct_args_v1` — covered by `test/01_unit/compiler/driver/file_worker_direct_unit_pool_regression_spec.spl`
- `native_file_unit_direct_effective_units_v1` — covered by `test/01_unit/compiler/driver/file_worker_direct_unit_pool_regression_spec.spl`
- `native_file_unit_direct_ledger_drained_v1` — covered by `test/01_unit/compiler/driver/file_worker_direct_unit_pool_regression_spec.spl`
- `native_file_unit_direct_mode_v1` — covered by `test/01_unit/compiler/driver/file_worker_direct_unit_pool_regression_spec.spl`
- `native_file_unit_direct_publish_drained_v1` — covered by `test/01_unit/compiler/driver/file_worker_direct_unit_pool_regression_spec.spl`
- `native_file_unit_direct_should_run_inproc_for_closure_v1` — covered by `test/01_unit/compiler/driver/file_worker_direct_unit_pool_regression_spec.spl`
- `native_file_unit_direct_should_run_inproc_v1` — covered by `test/01_unit/compiler/driver/file_worker_direct_unit_pool_regression_spec.spl`
- `native_file_unit_direct_single_round_closure_v1` — covered by `test/01_unit/compiler/driver/file_worker_direct_unit_pool_regression_spec.spl`
- `native_file_unit_owner_round_v1` — covered by `test/01_unit/compiler/driver/file_worker_direct_unit_pool_regression_spec.spl`
### `src/app/cli/native_file_worker_shm_ledger_v1.spl` (9)

- `native_file_worker_active_mir_queue_get_v1` — covered by `test/01_unit/compiler/driver/xray_and_ledger_cleanup_repro_spec.spl`
- `native_file_worker_active_mir_queue_set_v1` — covered by `test/01_unit/compiler/driver/file_worker_shm_leak_regression_spec.spl`
- `native_file_worker_cleanup_active_mir_queue_v1` — covered by `test/01_unit/compiler/driver/file_worker_shm_leak_regression_spec.spl`
- `native_file_worker_cleanup_queues_v1` — covered by `test/01_unit/compiler/driver/file_worker_shm_leak_regression_spec.spl`
- `native_file_worker_resolve_ir_shm_dir_v1` — covered by `test/01_unit/compiler/driver/file_worker_tldr_shm_ledger_cleanup_spec.spl`
- `native_file_worker_seal_tldr_slab_v1` — covered by `test/01_unit/compiler/driver/file_worker_shm_leak_regression_spec.spl`
- `native_file_worker_shm_env_begin_v1` — covered by `test/01_unit/compiler/driver/file_worker_shm_leak_regression_spec.spl`
- `native_file_worker_shm_env_end_v1` — covered by `test/01_unit/compiler/driver/file_worker_shm_leak_regression_spec.spl`
- `native_file_worker_write_overlap_receipt_v1` — covered by `test/01_unit/compiler/driver/file_worker_shm_leak_regression_spec.spl`
### `src/app/cli/optional_tool_dispatch_v1.spl` (1)

- `optional_tool_forward_args_v1` — covered by `test/01_unit/app/tooling/command_dispatch_spec.spl`
### `src/app/cli/orchestrator_entry_v1.spl` (2)

- `cli_orchestrator_entry_v1` — covered by `test/01_unit/app/buildrunner/pack_generation_pin_v1_spec.spl`
- `orchestrator_pin_pack_generation_v1` — covered by `test/01_unit/app/buildrunner/pack_generation_pin_v1_spec.spl`
### `src/app/cli/riscv_gen2_qualification_receipt_contract.spl` (8)

- `RISCV_GEN2_QUALIFICATION_SCHEMA` — covered by `doc/06_spec/01_unit/app/riscv_gen2_qualification_receipt_spec.md`
- `RiscvGen2QualificationManifest` — covered by `test/01_unit/app/riscv_gen2_qualification_receipt_spec.spl`
- `g2_json_escape` — covered by `test/01_unit/app/riscv_gen2_qualification_receipt_spec.spl`
- `riscv_gen2_file_sha256_hex` — covered by `test/01_unit/app/riscv_gen2_qualification_receipt_spec.spl`
- `riscv_gen2_owned_file_manifest_matches` — covered by `doc/06_spec/01_unit/app/riscv_gen2_qualification_receipt_spec.md`
- `riscv_gen2_parse_qualification_manifest` — covered by `doc/06_spec/01_unit/app/riscv_gen2_qualification_receipt_spec.md`
- `riscv_gen2_qualification_product_manifest_matches` — covered by `doc/06_spec/01_unit/app/riscv_gen2_qualification_receipt_spec.md`
- `riscv_gen2_render_qualification_receipt` — covered by `doc/06_spec/01_unit/app/riscv_gen2_qualification_receipt_spec.md`
### `src/app/cli/sffi_census_entry.spl` (2)

- `parse_sffi_census_cli_options` — covered by `test/01_unit/compiler/tools/sffi_resolved_contract_census_spec.spl`
- `sffi_census_extract_args` — covered by `test/01_unit/compiler/tools/sffi_resolved_contract_census_spec.spl`
### `src/app/cli/shard_ledger_queue_v1.spl` (1)

- `shard_ledger_queue_dir_with_fallback_v1` — covered by `test/01_unit/app/cli/sealed_hir_cache_ledger_fallback_repro_spec.spl`
### `src/lib/nogc_sync_mut/database/__init__.spl` (2)

- `bug_fix_claim_columns` — covered by `test/01_unit/lib/nogc_sync_mut/database/work_claims_spec.spl`
- `todo_work_claim_columns` — covered by `test/01_unit/lib/nogc_sync_mut/database/work_claims_spec.spl`
### `src/lib/nogc_sync_mut/database/bug.spl` (2)

- `TrackingClassification` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `bug_fix_claim_columns` — covered by `test/01_unit/lib/nogc_sync_mut/database/work_claims_spec.spl`
### `src/lib/nogc_sync_mut/database/feature_request_rows.spl` (1)

- `feature_request_content` — covered by `test/01_unit/lib/database/feature_request_rows_spec.spl`
### `src/lib/nogc_sync_mut/database/tracking_classification.spl` (15)

- `BUG_CLASSIFICATION_TABLE` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `FEATURE_CLASSIFICATION_TABLE` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `TASK_CLASSIFICATION_TABLE` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `TODO_CLASSIFICATION_TABLE` — covered by `doc/06_spec/03_system/app/tracking/feature/tracking_database_v2_spec.md`
- `batch_write_side_tables_preserving_bytes` — covered by `doc/02_requirements/feature/tracking_database.md`
- `classification_to_row` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `default_unknown_effort_candidate` — covered by `doc/02_requirements/feature/tracking_database.md`
- `effective_classification_in_db` — covered by `doc/06_spec/03_system/app/tracking/feature/tracking_database_v2_spec.md`
- `project_bug_v2_candidate` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `project_feature_v2_candidate` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `project_task_v2_candidate` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `project_todo_v2_candidate` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `upsert_classification_in_sdn` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `upsert_side_classification_preserving_bytes` — covered by `doc/02_requirements/feature/tracking_database.md`
- `validate_classification_table` — covered by `doc/02_requirements/feature/tracking_database.md`
### `src/lib/nogc_sync_mut/database/tracking_v2_tables.spl` (14)

- `append_effort_in_sdn` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `append_receipt_in_sdn` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `blocker_to_row` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `read_acceptance_in_db` — covered by `doc/06_spec/03_system/app/tracking/feature/tracking_database_v2_spec.md`
- `read_affected_components_in_db` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `read_disposition_in_db` — covered by `doc/06_spec/03_system/app/tracking/feature/tracking_database_v2_spec.md`
- `read_latest_estimates_in_db` — covered by `doc/06_spec/03_system/app/tracking/feature/tracking_database_v2_spec.md`
- `read_receipts_in_db` — covered by `doc/06_spec/03_system/app/tracking/feature/tracking_database_v2_spec.md`
- `read_selectors_in_db` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `upsert_acceptance_in_sdn` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `upsert_affected_components_in_sdn` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `upsert_disposition_in_sdn` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `upsert_selectors_in_sdn` — covered by `test/01_unit/lib/database/tracking_classification_spec.spl`
- `validate_v2_aux_tables` — covered by `doc/02_requirements/feature/tracking_database.md`
### `src/os/services/nvfs/core/checkpoint.spl` (1)

- `CheckpointEntry` — covered by `test/02_integration/storage/dbfs/dbfs_engine_checkpoint_spec.spl`
### `src/os/services/nvfs/core/compression.spl` (1)

- `compress_extent` — covered by `test/01_unit/lib/fs_driver/nvfs_compression_spec.spl`
### `src/os/services/nvfs/core/dedup.spl` (2)

- `dedup_hash_of` — covered by `test/01_unit/os/services/nvfs/core/dedup_test.spl`
- `dedup_insert_or_bump` — covered by `test/01_unit/os/services/nvfs/core/dedup_test.spl`
### `src/os/services/nvfs/core/encryption_v2.spl` (42)

- `NvfsAllocatorResult` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsEntropy32` — covered by `doc/06_spec/01_unit/os/nvfs/nvfs_encryption_v2_spec.md`
- `NvfsEntropyResult` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsKeyResult` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsMigrationCopyResult` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsMigrationCutoverResult` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsMigrationJournalV2` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsMigrationResult` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsMigrationStateV2` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsNonceAllocatorV2` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsReserveResult` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsRotateResult` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsSealStateResult` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsStoreResult` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsStoreStateV2` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsUnwrappedMasterResult` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `NvfsWrappedMasterResult` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_accept_entropy` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_allocator_new` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_allocator_register_writer` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_allocator_reserve` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_dek_key_id` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_derive_dek` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_derive_master_key` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_derive_wrapping_key` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_entropy_is_valid` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_migration_begin` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_migration_copy_block` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_migration_cutover` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_migration_new` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_migration_old_key_readable` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_migration_state_name` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_migration_verify` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_open_record` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_production_writes_admitted` — covered by `doc/06_spec/01_unit/os/nvfs/nvfs_encryption_v2_spec.md`
- `nvfs_v2_rotate_generation` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_seal_record` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_store_mark_snapshot_restore` — covered by `doc/06_spec/01_unit/os/nvfs/nvfs_encryption_v2_spec.md`
- `nvfs_v2_store_new` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_store_register_writer` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_unwrap_master_key` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
- `nvfs_v2_wrap_master_key` — covered by `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`
### `src/os/services/nvfs/core/reflink.spl` (2)

- `reflink_bump` — covered by `test/01_unit/os/services/nvfs/reflink_test.spl`
- `reflink_get` — covered by `test/01_unit/os/services/nvfs/reflink_test.spl`
### `src/os/services/nvfs/core/scrub.spl` (1)

- `ScrubOptions` — covered by `test/01_unit/os/services/nvfs/driver/nvfs_extensions_wired_spec.spl`

---

## Needs owner decision (52)

Additive, live production callers exist in `src/`, but **zero** references in `test/`, `doc/06_spec/`, `doc/02_requirements/`, or `examples/`. Exported public surface without verification evidence. Owner should either confirm the export is intended public API, narrow it to module-private, or add spec coverage — per addition.

### `src/app/cli/native_build_hir_warmup_outcome.spl` (2)

- `NATIVE_BUILD_ROW_BUDGET_ENV` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/native_build_hir_warmup_outcome.spl`)
- `NATIVE_BUILD_SERIAL_HIR_SECS_PER_MODULE_ENV` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/native_build_hir_warmup_outcome.spl`)
### `src/app/cli/native_file_worker_direct_unit_v1.spl` (1)

- `native_file_unit_direct_execute_inproc_v1` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/app/cli/native_file_worker_direct_unit_v1.spl`)
### `src/app/cli/native_file_worker_shm_ledger_v1.spl` (5)

- `NativeFileWorkerShmEnvGuardV1` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/app/cli/native_file_worker_shm_ledger_v1.spl`)
- `native_file_worker_overlap_receipt_sdn_v1` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/app/cli/native_file_worker_shm_ledger_v1.spl`)
- `native_file_worker_parent_dir_v1` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/app/cli/native_file_worker_shm_ledger_v1.spl`)
- `native_file_worker_receipt_object_count_v1` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/app/cli/native_file_worker_shm_ledger_v1.spl`)
- `native_file_worker_resolve_unit_source_path_v1` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/app/cli/native_file_worker_shm_ledger_v1.spl`)
### `src/app/cli/riscv_gen2_qualification_receipt_contract.spl` (12)

- `RISCV_GEN2_BRANCH_COVERAGE_THRESHOLD_BP` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/riscv_gen2_qualification_receipt_contract.spl`)
- `RISCV_GEN2_QUALIFICATION_EXCLUSIONS` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/riscv_gen2_qualification_receipt_contract.spl`)
- `RISCV_GEN2_QUALIFICATION_PRODUCT` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/riscv_gen2_qualification_receipt_contract.spl`)
- `RISCV_GEN2_QUALIFICATION_ROOT` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/riscv_gen2_qualification_receipt_contract.spl`)
- `RiscvGen2QualificationArtifacts` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/riscv_gen2_qualification_receipt_contract.spl`)
- `RiscvGen2QualificationRow` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/riscv_gen2_qualification_receipt_contract.spl`)
- `g2_absolute` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/riscv_gen2_qualification_receipt_contract.spl`)
- `g2_hex64` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/riscv_gen2_qualification_receipt_contract.spl`)
- `g2_safe_relative_path` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/riscv_gen2_qualification_receipt_contract.spl`)
- `g2_safe_run_id` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/riscv_gen2_qualification_receipt_contract.spl`)
- `g2_uint` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/riscv_gen2_qualification_receipt_contract.spl`)
- `riscv_gen2_sha256_matches` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/riscv_gen2_qualification_receipt_contract.spl`)
### `src/app/cli/sffi_census_entry.spl` (3)

- `SffiCensusCliOptions` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/app/cli/sffi_census_entry.spl`)
- `print_sffi_census_usage` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/app/cli/sffi_census_entry.spl`)
- `run_sffi_census_cli` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/cli/security_entry.spl`)
### `src/app/cli/shard_ledger_queue_v1.spl` (1)

- `shard_ledger_temp_root_v1` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/app/cli/shard_ledger_queue_v1.spl`)
### `src/lib/nogc_sync_mut/database/__init__.spl` (2)

- `BugFixClaim` — no test/spec/requirement reference; 4 src caller file(s) (e.g. `src/lib/nogc_async_mut/database/__init__.spl`)
- `TodoWorkClaim` — no test/spec/requirement reference; 4 src caller file(s) (e.g. `src/lib/nogc_async_mut/database/__init__.spl`)
### `src/lib/nogc_sync_mut/database/bug.spl` (1)

- `BugFixClaim` — no test/spec/requirement reference; 4 src caller file(s) (e.g. `src/lib/nogc_async_mut/database/__init__.spl`)
### `src/lib/nogc_sync_mut/database/feature_request_rows.spl` (1)

- `add_feature_request_with_classification` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/tracking/main.spl`)
### `src/lib/nogc_sync_mut/database/tracking_classification.spl` (3)

- `classification_from_row` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/lib/nogc_sync_mut/database/tracking_classification.spl`)
- `classification_id_column` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/lib/nogc_sync_mut/database/tracking_classification.spl`)
- `classification_table_name` — no test/spec/requirement reference; 3 src caller file(s) (e.g. `src/app/tracking/cli_migration.spl`)
### `src/lib/nogc_sync_mut/database/tracking_v2_tables.spl` (14)

- `acceptance_from_row` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/lib/nogc_sync_mut/database/tracking_v2_tables.spl`)
- `acceptance_to_row` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/lib/nogc_sync_mut/database/tracking_v2_tables.spl`)
- `disposition_from_row` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/lib/nogc_sync_mut/database/tracking_v2_tables.spl`)
- `disposition_to_row` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/tracking/cli_verify_close.spl`)
- `effort_from_row` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/lib/nogc_sync_mut/database/tracking_v2_tables.spl`)
- `effort_to_row` — no test/spec/requirement reference; 3 src caller file(s) (e.g. `src/app/tracking/cli_migration.spl`)
- `receipt_from_row` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/lib/nogc_sync_mut/database/tracking_v2_tables.spl`)
- `receipt_to_row` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/app/tracking/cli_verify_close.spl`)
- `selector_from_row` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/lib/nogc_sync_mut/database/tracking_v2_tables.spl`)
- `selector_to_row` — no test/spec/requirement reference; 3 src caller file(s) (e.g. `src/app/tracking/cli_migration.spl`)
- `v2_id_col` — no test/spec/requirement reference; 6 src caller file(s) (e.g. `src/app/tracking/cli_common.spl`)
- `v2_prefix` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/lib/nogc_sync_mut/database/tracking_v2_tables.spl`)
- `v2_side_table_names` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/lib/nogc_sync_mut/database/tracking_v2_tables.spl`)
- `v2_table_name` — no test/spec/requirement reference; 6 src caller file(s) (e.g. `src/app/tracking/cli_common.spl`)
### `src/os/services/nvfs/core/checkpoint.spl` (1)

- `checkpoint_append` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/os/services/nvfs/core/checkpoint.spl`)
### `src/os/services/nvfs/core/encryption_v2.spl` (4)

- `NvfsMigratedBlockV2` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/os/services/nvfs/core/encryption_v2.spl`)
- `NvfsWriterFloorV2` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/os/services/nvfs/core/encryption_v2.spl`)
- `NvfsWriterSlotV2` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/os/services/nvfs/core/encryption_v2.spl`)
- `nvfs_v2_allocator_rotate_generation` — no test/spec/requirement reference; 1 src caller file(s) (e.g. `src/os/services/nvfs/core/encryption_v2.spl`)
### `src/os/services/nvfs/core/scrub.spl` (2)

- `ScrubReport` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/os/services/nvfs/core/scrub.spl`)
- `scrub_all` — no test/spec/requirement reference; 2 src caller file(s) (e.g. `src/os/services/nvfs/core/scrub.spl`)

---

## Violates contract (0)

None. Every addition is additive-only and passes the hygiene checks listed above. Removals, renames, malformed baselines entries, docstring artifacts, and arch-doc hash drift would each be a violation; none observed.

## Recommendation

- **Do not run `--update-baseline` yet.** The guard must stay RED until the 52 "needs owner decision" symbols get an owner ruling (each is a one-line decision: intended public API, privatize, or cover with a spec).
- The 140 contract-compliant additions are accepted-by-evidence; once the 52 are ruled on, a single reviewed `--update-baseline` can land.
- Count hygiene: update the row-1282 title count from 110 to the live census (192 occurrences / 190 unique) when the row is next edited, so the title stops misleading reviewers.
- Note the baseline previously captured **zero** symbols for all six `src/os/services/nvfs*` and `src/os/kernel/net` roots; the NVFS v2 work makes `src/os/services/nvfs/core` a first-time public-surface family under AC-8 (59 symbols). That is a scope growth worth an explicit owner ack, separate from the per-symbol rulings.

