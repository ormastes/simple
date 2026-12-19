# Audit: `fix-implemented-verification-pending` Bug Backlog (2026-12-19)

- **Branch:** `work/audit-fix-impl-vp-20261219`
- **Base SHA:** `26d2efb5a691805325b8759326124786de19f5c7` (`origin/release/1.0.0`)
- **Host:** Linux `x86_64` (`linux_x86_64`)
- **Binary used for Simple specs:** `/home/yoon/dev/simple/bin/local/simple`
  - **Kind:** Rust bootstrap seed (`rust_seed`, `stage=seed`)
  - **Build commit:** `380c1296513a66266a61d2ea6f57e28aea4a4a12`
  - **SHA-256:** `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`
  - **Invocation:** `timeout 180 /home/yoon/dev/simple/bin/simple test <spec> --threads=2 --mode=interpreter` (sequential, `free -m` available >= 40 GiB throughout)
- **Other runtimes:** `python3 -m unittest`, `sh scripts/setup/host-env.shs --selftest`, `node --test` (Node `v22.14.0`)

## Summary

All **20** bugs in `bugs` / `bugs_active` with non-canonical status `fix-implemented-verification-pending` (7 P1, 10 P2, 3 P3) were audited and transitioned:

- **`closed`:** 3 (`scv_fast_import_non_ascii_path_collapse_2026-12-19`, `scv_pack_object_hash_over_lossy_text_non_ascii_2026-12-18`, `coverage_unary_not_probe_spec_needs_collector_lane_2026-10-30`)
- **`open`:** 2 (`selfhosted_standalone_smf_compile_rejects_spec_syntax_2026-12-16`, `receiver_copy_write_warning_gaps_2026-12-15`) — both carry existing `fail` receipts on self-hosted `STAGE2_TIP` (`linux_aarch64`, `c1f6d40415a5`)
- **`verification_pending`:** 15 — fix commits verified in-tree, awaiting Windows/MSVC/Stage-2/Stage-3/Stage-4 rebuild, hosted Phase Ladder CI, or missing second local spec / non-timeout run

Resulting `fix-implemented-verification-pending` count in merged view: **0**.

## Executed Test Evidence

### Simple specs (`rust_seed`, `--threads=2 --mode=interpreter`, `timeout 180`)

| Spec | Outcome | Counts | Exit |
|------|---------|--------|------|
| `test/01_unit/lib/scv/fast_import_utf8_roundtrip_spec.spl` | OK | 1/1 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/lib/scv/pack_non_ascii_verify_spec.spl` | OK | 1/1 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/lib/scv/fast_import_byte_text_spec.spl` | OK | 1/1 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/lib/scv/fast_import_format_byte_text_spec.spl` | OK | 1/1 passed, 0 failed, 0 skipped | 0 |
| `test/02_integration/app/scv_fast_import_safety_spec.spl` | TIMEOUT (180s) | no verdict (seed subprocess overhead) | 124 |
| `test/01_unit/app/standalone_smf_expect_syntax_repro_spec.spl` | OK | 3/3 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/app/standalone_smf_expect_syntax_prevention_spec.spl` | OK | 1/1 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/app/test_runner_spipe_expect_helper_spec.spl` | OK | 2/2 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/hir/receiver_copy_write_warning_gaps_repro_spec.spl` | OK | 4/4 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/hir/receiver_copy_write_warning_gaps_prevention_spec.spl` | OK | 2/2 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/app/test_runner_new/collector_directive_spec.spl` | OK | 8/8 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler_core/interpreter/coverage_unary_not_probe_spec.spl` | OK | 3/3 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/app/test_runner_new/child_result_mapping_spec.spl` | OK | 42/42 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/backend/runtime_c_source_manifest_skew_spec.spl` | OK | 6/6 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/lib/scv/compile_source_inventory_decode_once_spec.spl` | OK | 4/4 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/hir/hir_reexport_truncated_miss_negcache_spec.spl` | OK | 6/6 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/driver/codegen_pool_strict_gnu_clang_spec.spl` | OK | 7/7 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/hir/private_fn_glob_import_visibility_spec.spl` | OK | 4/4 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/hir/private_fn_import_cross_module_visibility_spec.spl` | OK | 18/18 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/compiler/10.frontend/private_fn_import_visibility_enforcement_spec.spl` | OK | 5/5 passed, 0 failed, 0 skipped | 0 |
| `test/01_unit/app/compiler_entrypoint/inventory_cold_checkpoint_spec.spl` | OK | 4/4 passed, 0 failed, 0 skipped | 0 |

Note: `coverage_unary_not_probe_spec.spl` was run with `SIMPLE_COVERAGE` unset, exercising `# @coverage_collector` in the current source tree's `src/app/test_runner_new/test_runner_single.spl` and asserting `coverage_enabled() == true` and receipt `90001, 101,`.

### Non-Simple unit tests

| Command | Outcome | Counts | Exit |
|---------|---------|--------|------|
| `sh scripts/setup/host-env.shs --selftest` | OK | 12 passed, 0 failed | 0 |
| `python3 -m unittest scripts/check/tests/test_retain_windows_msvc_bootstrap.py` | OK | 32 passed, 1 skipped, 0 failed | 0 |
| `node --test examples/05_stdlib/spipe/test/unit/{authority_publication_journal_first_use_test,authority_publication_journal_test,knowledge_compiler_commit_publisher_test}.js` | OK | 18 passed, 0 failed, 0 skipped | 0 |

## Per-Bug Transitions

| Bug ID | Sev | Transition | Evidence / Reason |
|--------|-----|------------|-------------------|
| `compiler_cli_native_build_worker_spab_decode_rss_2026-12-17` | P1 | `-> verification_pending` | Fixes `e9bb6164d2f`/`af28f5d62fe` in-tree; requires Stage 2 native-build worker RSS measurement |
| `msvc_multidrive_retention_loses_stage2_evidence_2026_11_30` | P1 | `-> verification_pending` | Python unittest 32 pass / 1 skip on Linux; blocked on native Windows cross-drive CI (`todo:1245`) |
| `per_file_worker_rss_runaway_stage2_producer_2026-12-17` | P1 | `-> verification_pending` | Fix `eec57c04044` (PR #17952) in-tree; requires rebuilt Stage 2 producer RSS verification |
| `phase_ladder_linux_runner_lost_unseen_log_block_2026-12-16` | P1 | `-> verification_pending` | Fix `077e1708a0a` in `.github/workflows/phase-ladder-rung.yml`; requires hosted `linux-x86_64` Phase Ladder rung |
| `scv_fast_import_non_ascii_path_collapse_2026-12-19` | P1 | `-> closed` | Fix `6245e0dbc3a` (PR #18440) in-tree; `fast_import_utf8_roundtrip_spec.spl` 1/1 + `pack_non_ascii_verify_spec.spl` 1/1 PASS |
| `scv_pack_object_hash_over_lossy_text_non_ascii_2026-12-18` | P1 | `-> closed` | Fixes `3f854ceb8a7`/`6245e0dbc3a` in-tree; `pack_non_ascii_verify_spec.spl` 1/1 + `fast_import_utf8_roundtrip_spec.spl` 1/1 PASS |
| `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16` | P1 | `-> verification_pending` | `platform_specific` Windows; blocked on `blk_win32_pov4_stage2_rebuild` |
| `bootstrap_older_compiler_runtime_source_list_skew_2026-12-15` | P2 | `-> verification_pending` | Fix `b930779c4df` in-tree; `runtime_c_source_manifest_skew_spec.spl` 6/6 PASS on Linux; blocked on Windows Stage 3 rebuild replay |
| `host_config_stage3_file_workers_zero_refused_2026-12-17` | P2 | `-> verification_pending` | Config fix (`stage3_file_workers: 1`) in-tree; `host-env.shs --selftest` 12/12 PASS; blocked on live Windows Stage 3 bootstrap |
| `interp_private_names_selfhost_check_2026-11-09` | P2 | `-> verification_pending` | Fix PR #17719 in-tree; 3 visibility specs PASS on Linux `rust_seed` (4/4, 18/18, 5/5); log 6 requires qualified Stage 4 binary |
| `scv_cold_init_redone_after_killed_run_2026-12-16` | P2 | `-> verification_pending` | Fixes PR #17789/#17808/`61f9787b60d` in-tree; `inventory_cold_checkpoint_spec.spl` 4/4 PASS; missing 2nd spec & live killed-run replay |
| `scv_fast_import_optional_data_lf_ends_commit_2026-12-19` | P2 | `-> verification_pending` | Fix `b1d41339f0a` (PR #18468) in-tree; `scv_fast_import_safety_spec.spl` timed out at 180s (rc=124) on `rust_seed` |
| `selfhosted_standalone_smf_compile_rejects_spec_syntax_2026-12-16` | P2 | `-> open` | Linux `rust_seed` specs pass (3/3, 1/1, 2/2), but active `fail` receipt on `STAGE2_TIP` (`c1f6d40415a5`) at `spipe_expect_strip_policy.spl:160:22` |
| `stage2_hir_unresolved_reexport_chase_130s_per_module_2026-12-16` | P2 | `-> verification_pending` | Fixes PR #17721/#17739 in-tree; `hir_reexport_truncated_miss_negcache_spec.spl` 6/6 PASS; requires Stage 2 native verification |
| `stage2_matrix_compiler_cli_build_exceeds_campaign_serial_nm_codegen_2026-12-14` | P2 | `-> verification_pending` | Fixes `4e8fd8db25d`/`ec7f05d5e0a` in-tree; `codegen_pool_strict_gnu_clang_spec.spl` 7/7 PASS; blocked on Stage 2 matrix `concurrency>1` |
| `test_runner_child_exit1_no_diagnostic_rc71_2026-12-16` | P2 | `-> verification_pending` | Fixes `cd964a12f2f`/`b15abf3cea3` in-tree; `child_result_mapping_spec.spl` 42/42 PASS; blocked on rebuilt Windows `simple_test_runner.exe` |
| `windows_p4_scv_admission_compiler_import_rss_2026_11_30` | P2 | `-> verification_pending` | Fix `ae6b78f3` (PR #17787) in-tree; `compile_source_inventory_decode_once_spec.spl` 4/4 PASS; blocked on Windows P4 Stage 4 re-measure |
| `coverage_unary_not_probe_spec_needs_collector_lane_2026-10-30` | P3 | `-> closed` | Fix `d69e70d0900834a5a85fbf3012c0e64dfdc03426` in-tree; `collector_directive_spec.spl` 8/8 + `coverage_unary_not_probe_spec.spl` 3/3 (with `SIMPLE_COVERAGE` unset) PASS |
| `receiver_copy_write_warning_gaps_2026-12-15` | P3 | `-> open` | Linux `rust_seed` specs pass (4/4, 2/2), but active `fail` receipt on `STAGE2_TIP` (`c1f6d40415a5`) in repro Example 2 |
| `spkc_p3_authority_publication_atomic_journal_nonadmission_2026-08-26` | P3 | `-> verification_pending` | Fix `5213d49c8c302108db3417d9892080486a63872a` (PR #17921) in-tree; 18/18 Node.js tests PASS; no `*_spec.spl` pair and `stage=stage3` pending |
