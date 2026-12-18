# Carbon Parallel Plan — Windows x86/x86_64 Bug Closure (`release/1.0.0`)

**Date:** 2026-12-18 (KST)
**Synchronized Baseline:** `origin/release/1.0.0` (post-PR `#18214` & `#18217`)
**Remote Sync Status:** PR `#18217` (`release/1.0.0` → `main`, `cf1e8a192ae`) merged cleanly.

---

## 1. Live Windows x86/x86_64 Bug DB Scope (`doc/08_tracking/bug/db/*.sdn`)

| Category | Status | P1 | P2 | P3 | Total |
|---|---|---:|---:|---:|---:|
| Open / Active | `open` | 1 | 2 | 3 | **6** |
| | `deferred` | 0 | 1 | 1 | **2** |
| | `blocked` | 0 | 0 | 1 | **1** |
| **Subtotal — Open / Deferred / Blocked** | | **1** | **3** | **5** | **9** |
| Need Verify | `verification_pending` | 9 | 13 | 4 | **26** |
| | `fix-implemented-verification-pending` | 9 | 5 | 1 | **15** |
| **Subtotal — Need Verify** | | **18** | **18** | **5** | **41** |
| **Total Windows-Only in `bug_db` shards** | | **19** | **21** | **10** | **50** |

Additional tracked items outside the 50 strict Windows-only shard rows:
- 1 unregistered Markdown bug: `doc/08_tracking/bug/2026-11-28_evpoll_spec_windows_no_events.md` (WSAPoll backend pending across C/Rust lanes).
- 3 multi-platform `verification_pending` shards carrying explicit Windows x86_64 selectors: `nativeall_process_capture_tuple_provider_missing_2026_11_06`, `webgpu_js_wasm_simple_spec_timeout_regression_2026-12-17`, `compatibility_aliases_retained_unreachable_targets_2026-07-19`.

---

## 2. Disjoint Parallel Carbon Lanes (Zero Overlap)

### Track A — Active Pre-Carbon Blocker & Audit Lanes (4 Agents)
1. **Naked Asm HIR Fixer** (`work/rel100-naked-asm-hir-20261218`): root-cause & fix HIR `unresolved name: crt_second_address` / `crt_third_address` after `@naked` + `asm { ... }` blocks in `test/04_smoke/native_llvm_crt_common_intrinsics.spl`.
2. **Hydration Closure Trimmer** (`work/rel100-hydration-closure-20261218`): trim the ~820-module transitive import closure on `test/03_system/feature/features/ui_ssr_hydration/ui_ssr_hydration_spec.spl`.
3. **Windows Open Bugs Fixer** (`work/rel100-win-open-bugs-20261218`): triage & fix:
   - `pipeline_execution_single_file_project_hint_temp_sources_fails_win_2026-12-13`
   - `wsffi_backend_plugin_bridge_lld_link_subsystem_undefined_win_2026-12-13`
   - `native_build_coordinator_silent_death_before_link_windows_2026-12-14`
4. **Unmerged Worktrees Auditor** (`work/rel100-unmerged-audit-20261218`): audit clean local worktrees (`simple-crt-ci-followup-20261211`, `simple-subsystem5-compositor-20261211`, `simple-wave2-crt-followup-20261211`) and land any still-valid un-superseded commits.

### Track B — Carbon Windows x86/x86_64 Bug Closure Lanes (4 Agents, 47 Shard Items)

#### Lane W1 — Scripts, Shell Guards & Bootstrap Policies (`work/carbon-win-w1-scripts-20261218`, 10 items)
Zero `simple.exe` test-runner contention (runs via `scripts/` in MSYS/Git Bash & PowerShell):
1. `phase2_one_thread_mir_admission_frontend_share_2026-12-15`
2. `phase2_windows_one_thread_plan_cannot_run_file_obj_2026-12-16`
3. `bootstrap_scv_literal_brace_source_identity_2026_10_12`
4. `windows_materialized_consumer_head_inventory_bound_2026-11-08`
5. `windows_native_checkout_symlinks_materializer_contract_2026_10_12`
6. `host_env_wsl_inherits_windows_host_config_2026-12-17`
7. `windows_extern_census_symbol_sources_2026-11-07`
8. `windows_stage_runnable_pe_admission_2026-11-07`
9. `windows_unresolved_runtime_guard_ignores_pe_import_owners_2026-11-07`
10. `windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22`

#### Lane W2 — Host C Runtime Selfchecks (`work/carbon-win-w2-cruntime-20261218`, 7 items)
Compiled directly with host `clang`/`gcc` (zero full-workspace Rust rebuilds or `simple_test_runner` overlap):
1. `windows_core_http_client_unavailable_2026_10_27`
2. `windows_env_snapshot_drops_explicit_empty_2026_11_10`
3. `trace_owned_process_windows_adapter_no_c_unit_test_2026-11-06`
4. `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16`
5. `windows_runtime_file_publish_noreplace_long_path_2026-09-14`
6. `posix_gated_runtime_symbols_invisible_on_windows_2026-08-31`
7. `windows_production_dynamic_backend_provider_incomplete_2026-10-05`

#### Lane W3 — Pure-Simple Unit & Integration Specs (`work/carbon-win-w3-specs-20261218`, 11 items)
Runs `.spl` reproducers sequentially on Windows `simple`:
1. `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16`
2. `test_runner_fanout_no_host_memory_admission_windows_2026-12-15`
3. `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout`
4. `orchestrator_validators_require_slash_rooted_paths_windows_2026-12-12`
5. `coordinator_per_child_blocking_probe_16ms_round_2026-12-16`
6. `windows_path_duality_native_vs_shell_tmp_2026-09-18`
7. `windows_stage4_compiler_backfill_capsule_missing_2026-12-15`
8. `t32_directory_alias_snapshot_provider_missing_2026_10_12`
9. `native_build_inprocess_link_access_violation_2026-11-05`
10. `2026-12-16_orphaned_simple_mcp_servers_survive_dead_parent_windows`
11. `bootstrap-builder-owner-native-string-methods-2026-09-30`

#### Lane W4 — Stage 2/3/4, MSVC CI & Driver/Seed Audits (`work/carbon-win-w4-stage-ci-20261218`, 16 + 3 items)
1. `msvc_multidrive_retention_loses_stage2_evidence_2026_11_30`
2. `msvc_private_pin_gitlink_native_reparse_2026_11_30`
3. `bootstrap_rust_toolchain_sysroot_resolution_2026-09-08`
4. `windows_bootstrap_cmp_authority_missing`
5. `bootstrap_older_compiler_runtime_source_list_skew_2026-12-15`
6. `stage2_matrix_compiler_cli_build_exceeds_campaign_serial_nm_codegen_2026-12-14`
7. `windows_p4_scv_admission_compiler_import_rss_2026_11_30`
8. `BUG-WIN-HIR-WORKER-DIAGNOSTICS-20261010`
9. `windows_scv_inventory_cold_init_memory_2026-11-07`
10. `native_build_tiny_probe_compile_hang_900s_2026-12-13`
11. `BUG-GNU-PHASE2-HOST-ALIAS-LINK-20261027`
12. `stage2_parent_runtime_inheritance_fails_under_parallel_load_2026-11-14`
13. `stage3_native_build_heap_corruption_c0000374_2026_11_08`
14. `module_loader_project_import_outside_project_cwd_root_fails_win_2026-12-13`
15. `module_resolver_test_single_file_mode_assert_fails_win_2026-12-13`
16. `jit_sandbox_native_windows_fault_guard_stub_aborts_test_process_2026-12-13`
- Deferred/Blocked status audit: `cross_target_link_no_runtime_2026_10_26`, `pipeline_execution_native_tests_missing_win_runtime_bundle_2026-12-13`, `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01`.

---

## 3. Closure Policy & Guardrails (Tracking v2 §9)

1. Fix any failing reproducer cleanly first; add/update regression tests before closing.
2. Close a shard (`status: closed` + `bug_closure` row) **only** when every `bug_acceptance` criterion has a real executed passing receipt (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id: windows_x86_64`).
3. Items whose acceptance explicitly requires a full Stage 2/3/4 native bootstrap campaign or Rust seed rebuild retain honest partial verification receipts and remain `verification_pending`.
4. Every modified `.sdn` file must be resealed with `scripts/check/reseal-sdn-crc32.shs` and verified with `scripts/check/check-sdn-crc32-sealed.shs`.
5. Every PR targets `--base release/1.0.0`, passes `scripts/audit/direct-env-runtime-guard.shs --staged`, receives a `gh pr review --comment`, and is merged cleanly.
