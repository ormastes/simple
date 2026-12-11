# Plan 4 — Common bootstrap on Linux

Baseline: [release/1.0.0 @ 7dfdc5d890](https://github.com/ormastes/simple/commit/7dfdc5d890bcc08165a690383caa75f53a71683d), December 11 2026, 10:15 KST. Scope: 406 unfinished TODOs and 891 unresolved valid bug records before exclusions. Five mutually exclusive plans cover 386 open, unreserved records only. Blocked, fixing, verification-pending, workaround and deferred records remain in the original trackers and are outside these plans. This is a planning snapshot; no implementation or test execution is claimed.

## Exclusive assignment and shared dependencies

First match wins: (1) explicit Phase 1-only or Rust seed build/deploy dependency without explicit later-phase reference, including seed-first twin tasks; (2) remaining P0/P1; (3) remaining specific environment, with or without rebuild; (4) remaining common bootstrap; (5) remaining common/undetermined. Phase 1 references spanning later stages go to the appropriate later plan. Text and scope metadata provide routing signals, not confirmed closure requirements. The owner reviews the current source tracker before execution. Unconfirmed flags mean no matching dependency signal; they do not prove absence. All priority and status values are from the pinned snapshot.

| Plan | TODO | Bug | Total |
|---|---:|---:|---:|
| 1. Rust Simple and Phase 1 | 0 | 2 | 2 |
| 2. P0/P1 release priority | 32 | 4 | 36 |
| 3. Special environment including bootstrap | 3 | 20 | 23 |
| 4. Common bootstrap on Linux | 26 | 50 | 76 |
| 5. Remaining common work | 85 | 164 | 249 |
| Total available | 146 | 240 | 386 |

## Queue policy

Only valid rows with status open are assigned. Exclude named-owner open rows and all other statuses, including verification pending and blocked. Previously implemented or explicitly reserved work stays in its existing tracker workflow. An open row can still have earlier investigation notes; confirm ownership and implementation state before claiming it. No tracker state was changed. Unpublished work may be invisible.

## Execution
1. Use Linux x86-64 as default shared producer; coordinate with the existing bootstrap owners and Phase 1 producer receipts. Pin source, target and toolchain. Inspect scripts/bootstrap/bootstrap.shs for supported options and run its dry-run before production builds.
2. Phase 2: trusted compiler admission. Phase 3: debug/self-hosted producer, native object/link paths. Phase 4: release compiler, full CLI and smoke tests. Phase 5: essential executables if a row requires them. Optional Phase 6/7 only when a specific backend/linker obligation calls for it.
3. Reuse source/target/backend/producer-matched cache objects; retain stage artifacts and report timing, peak memory, disk, first failure and test results. Start regressions as soon as the minimum required stage is admitted. Do not rebuild all stages for each record.
4. Batch common compiler, library, runtime, linker, build/test runner and tool regressions for assigned open rows. Run independent focused tests while bootstrap is running. A source fix is not full runtime evidence. Compare required build and runtime performance against existing budgets.
5. Publish stage receipts for plans 2 and 3. If actual acceptance requires another host, coordinate that qualification with the platform owner while preserving primary tracker ownership.

## Closure contract

For each ID assign a named owner, confirm prerequisites and minimum artifact, preserve the original acceptance criterion, record source commit, artifact identity, host/backend and test result, and update the canonical tracker through existing tooling. Share implementation and regression evidence for cross-linked TODOs and bugs; close each against its own criterion. If an open row becomes blocked or moves to verification pending, remove it from this assignment queue and retain its tracker state. Retain explicit dispositions for unavailable hardware or owner decisions. Reconcile new/reopened records daily using the same precedence; no record may be dropped or assigned twice.

## Complete work register

Each row is one exclusive primary assignment. Environment and bootstrap columns indicate provisional signals; exact target and required stage come from the original record. Phase tags may refer to historical attempts; TBD is a review task. TODO area / bug scope is original tracker metadata.

| Tracker | ID | Priority | Status | Environment | Rebuild/seed | Referenced phase | Area/scope |
|---|---|---|---|---|---|---|---|
| Bug | `char_literal_lexer_switch_staged_2026-11-03` | P2 | open | unconfirmed | yes | 2,3 | unclassified |
| Bug | `gui_web_2d_vulkan_renderdoc_blockers_2026-06-23` | P2 | open | unconfirmed | yes | TBD | unclassified |
| Bug | `interp_private_names_selfhost_check_2026-11-09` | P2 | open | unconfirmed | yes | 2 | unclassified |
| Bug | `jit_error_paths_followups_2026-12-03` | P2 | open | unconfirmed | yes | TBD | unclassified |
| Bug | `parser_parity_if_expression_else_indent_2026-11-15` | P2 | open | unconfirmed | yes | 2 | 0 |
| Bug | `retained_manual_system_link_old_seed_abi_2026_10_25` | P2 | open | unconfirmed | yes | 4 | unclassified |
| Bug | `seed_array_literal_lambda_into_typed_fn_local_false_e1003_2026-12-10` | P2 | open | unconfirmed | yes | TBD | unclassified |
| Bug | `seed_bound_closure_direct_call_not_checked_2026-12-10` | P2 | open | unconfirmed | yes | TBD | unclassified |
| Bug | `seed_closure_alias_escapes_fn_signature_binding_2026-12-10` | P2 | open | unconfirmed | yes | TBD | unclassified |
| Bug | `seed_named_fn_array_literal_result_false_e1003_2026-12-10` | P2 | open | unconfirmed | yes | TBD | unclassified |
| Bug | `specs_assert_against_nonexistent_product_paths_2026-08-10` | P2 | open | unconfirmed | yes | 2 | unclassified |
| Bug | `stage2_binary_vulkan_backend_init_segfault_2026-08-09` | P2 | open | unconfirmed | yes | 2 | unclassified |
| Bug | `text_len_codepoint_switch_2026-11-03` | P2 | open | unconfirmed | yes | 2 | unclassified |
| Bug | `undeclared_imported_symbols_census` | P2 | open | unconfirmed | yes | TBD | unclassified |
| Bug | `windows_scv_inventory_cold_init_memory_2026-11-07` | P2 | open | unconfirmed | yes | 3,4 | unclassified |
| TODO | `1129` | P2 | open | unconfirmed | yes | 2 | bootstrap |
| TODO | `1142` | P2 | open | unconfirmed | yes | 5 | compiler |
| TODO | `437` | P2 | open | unconfirmed | yes | 2,3 | build |
| TODO | `439` | P2 | open | unconfirmed | yes | 2 | build |
| TODO | `440` | P2 | open | unconfirmed | yes | 3 | compiler |
| TODO | `510` | P2 | open | unconfirmed | yes | 4 | test_runner |
| TODO | `804` | P2 | open | unconfirmed | yes | TBD | bootstrap |
| TODO | `881` | P2 | open | unconfirmed | yes | 2 | bootstrap |
| TODO | `895` | P2 | open | unconfirmed | yes | TBD | compiler |
| TODO | `923` | P2 | open | unconfirmed | yes | 3 | resource |
| TODO | `957` | P2 | open | unconfirmed | yes | TBD | maintenance |
| Bug | `bootstrap_diagnostic_multifile_check_startup_blocker_2026-08-02` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `bootstrap_stage3_surface_driver_segfault_2026-08-12` | P3 | open | unconfirmed | yes | 2,3 | unclassified |
| Bug | `bootstrap_stage4_segfault_and_native_all_60s_file_timeout_2026-08-17` | P3 | open | unconfirmed | yes | 3,4 | unclassified |
| Bug | `cross_module_public_symbol_collisions_2026-08-16` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `deployed_simple_runtime_missing_blocks_mcdc_rt_hal_2026-08-25` | P3 | open | unconfirmed | yes | 2,3 | unclassified |
| Bug | `docker_cross_language_profile_native_link_2026-06-08` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `effect_glass_screenshot_specs_exceed_solo_timeout_2026-08-19` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `formal_verification_2_0_execution_linkage_and_test_runtime` | P3 | open | unconfirmed | yes | TBD | unclassified |
| Bug | `layout_gpu_semantic_device_boundary_2026-07-31` | P3 | open | unconfirmed | yes | 4 | unclassified |
| Bug | `ora_batch_aa_pre_existing_red_specs_2026-08-26` | P3 | open | unconfirmed | yes | 3,4 | unclassified |
| Bug | `platform_module_shadowing_and_unknown_import_segv_2026-09-01` | P3 | open | unconfirmed | yes | 2 | unclassified |
| Bug | `readonly_struct_receiver_copy_registry_exhaustion_2026-08-12` | P3 | open | unconfirmed | yes | 2 | unclassified |
| Bug | `resolve_methods_never_runs_on_real_compile_path_2026-09-01` | P3 | open | unconfirmed | yes | TBD | unclassified |
| Bug | `robust_lint_lane_scan_latency_2026-08-21` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `simple_frontend_profile_runtime_unavailable_2026-09-03` | P3 | open | unconfirmed | yes | TBD | unclassified |
| Bug | `simpleos_native_performance_campaign_runtime_admission_blocked_2026-08-20` | P3 | open | unconfirmed | yes | 3,4 | unclassified |
| Bug | `simpleos_stage3_native_ast_mode_cache_segfault_2026-08-20` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `stage2_per_module_codegen_scales_with_closure_2026-11-02` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `stage3_driver_hir_lowering_spins_after_parse_fix_2026-09-21` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `stage3_f030_final_parse_marker_rss_growth_2026-08-08` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `stage3_mir_runtime_error_trace_segv_2026-08-15` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `stage3_mir_values_equal_segv_after_full_hir_2026-08-25` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `stage3_no_gc_parse_hir_retention_2026-08-25` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `stage3_post_parse_surface_window_has_no_receipts_2026-08-17` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `stage3_surface_freeze_segv_blocks_mcdc_rt_hal_verification_2026-08-25` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `stage3_worker_reaped_silently_in_hir_typecheck_2026-09-05` | P3 | open | unconfirmed | yes | 3 | unclassified |
| Bug | `stage4_bootstrap_receipt_planner_unavailable_2026-08-15` | P3 | open | unconfirmed | yes | 3,4 | unclassified |
| Bug | `stage4_cli_entry_closure_resolver_probe_unverified_2026-07-26` | P3 | open | unconfirmed | yes | 3,4 | unclassified |
| Bug | `stage4_full_cli_unlinkable_579_unresolved_runtime_symbols_2026-09-01` | P3 | open | unconfirmed | yes | 3,4 | unclassified |
| Bug | `stage4_link_undefined_peer_symbols_2026-07-28` | P3 | open | unconfirmed | yes | 3,4 | unclassified |
| Bug | `starfive_dtb_policy_rv64_object_link_2026-08-20` | P3 | open | unconfirmed | yes | TBD | unclassified |
| Bug | `string_char_code_at_o_index_fallback_on_non_ascii_text_2026-08-28` | P3 | open | unconfirmed | yes | TBD | unclassified |
| Bug | `tiny_ui_web_wm_integration_blockers_2026-08-14` | P3 | open | unconfirmed | yes | TBD | unclassified |
| Bug | `vhdl_manifest_selfhosted_test_runtime_misrouted_2026-08-12` | P3 | open | unconfirmed | yes | TBD | unclassified |
| Bug | `web_draw_ir_8k_frame_switch_native_build_timeout_2026-08-11` | P3 | open | unconfirmed | yes | TBD | unclassified |
| TODO | `1121` | P3 | open | unconfirmed | yes | 1 | compiler |
| TODO | `1134` | P3 | open | unconfirmed | yes | TBD | compiler |
| TODO | `1138` | P3 | open | unconfirmed | yes | TBD | compiler |
| TODO | `1141` | P3 | open | unconfirmed | yes | TBD | compiler |
| TODO | `171` | P3 | open | unconfirmed | yes | 4 | general |
| TODO | `324` | P3 | open | unconfirmed | yes | TBD | general |
| TODO | `330` | P3 | open | unconfirmed | yes | 4 | general |
| TODO | `973` | P3 | open | unconfirmed | yes | TBD | orchestration |
| TODO | `975` | P3 | open | unconfirmed | yes | 4 | test_runner |
| TODO | `976` | P3 | open | unconfirmed | yes | TBD | bootstrap |
| TODO | `977` | P3 | open | unconfirmed | yes | TBD | bootstrap |
| TODO | `978` | P3 | open | unconfirmed | yes | TBD | bootstrap |
| TODO | `979` | P3 | open | unconfirmed | yes | 4 | bootstrap |
| TODO | `988` | P3 | open | unconfirmed | yes | TBD | gpu |
| TODO | `990` | P3 | open | unconfirmed | yes | TBD | runtime |

Sources: [TODO DB](https://github.com/ormastes/simple/blob/7dfdc5d890bcc08165a690383caa75f53a71683d/doc/08_tracking/todo/todo_db.sdn); [bug DB and shards](https://github.com/ormastes/simple/tree/7dfdc5d890bcc08165a690383caa75f53a71683d/doc/08_tracking/bug); [bootstrap CLI](https://github.com/ormastes/simple/blob/7dfdc5d890bcc08165a690383caa75f53a71683d/scripts/bootstrap/bootstrap.shs).
