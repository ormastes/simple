# Closed rows judged by the tracking policy, 2026-12-24

Lane vpclean-l4, linux_aarch64. Tracking data only; no test and no build was run.

**Method.** `src/app/tracking/main.spl close --tracker=bug <row> --disposition=<stored> --dry-run`
with seed 457c6e4a4ba5 (source b30c7374e11). The rows were read from a scratch root that has the
shards of the list and the frozen `bug_db.sdn`. Two rows were also run on the full tree, with the
same verdicts.

**Rows.** The 30 closed rows of the needs-verification cleanup: 28 of the 222 rows, and 2 rows that
the lanes filed and closed later. All have v2 fields, so the v2 rule applies to all; none was judged
by an older rule.

**Result.** Before: 23 allowed, 7 refused. After: 30 allowed. All seven faults were in the fields.
No row went back to verification_pending. No receipt was changed.

| Row | Before | After | Cause | Change |
|---|---|---|---|---|
| `a174_aggregate_receiver_provenance_2026_10_16` | allowed_common_global | allowed_common_global | - | - |
| `adaptive_map_nil_payload_key_presence_2026-09-27` | allowed_common_global | allowed_common_global | - | - |
| `armv7_windows_backend_plugin_target_rejected_2026_10_26` | allowed_route_complete | allowed_route_complete | - | - |
| `BUG-INT-POW-NEGATIVE-EXPONENT-LANES-DIFFER-20261209` | refused_wrong_route | allowed_common_global | all six criteria name the route `primary`, which has no selector | groups `seed_specs`, `stage2_cranelift`, `stage2_llvm`, `stage2_run`, as the criteria are named |
| `BUG-NATIVE-F32-MIXED-ARITH-PRECISION-20261210` | allowed_non_fix_terminal | allowed_non_fix_terminal | - | - |
| `compiler_lib_order_flakes_condvar_snapshot_discriminants_2026-12-13` | refused_wrong_route | allowed_route_complete | route `windows_seed` has no selector | group `windows_seed`: Windows, x86_64, seed |
| `coordinator_per_child_blocking_probe_16ms_round_2026-12-16` | allowed_route_complete | allowed_route_complete | - | - |
| `enum_named_payload_default_dropped_2026_10_16` | allowed_common_global | allowed_common_global | - | - |
| `gzip_untyped_reader_byte_array_text_dispatch_2026_10_21` | allowed_common_global | allowed_common_global | - | - |
| `lsp_heavy_query_child_exceeds_timeout_2026_11_07` | allowed_route_complete | allowed_route_complete | - | - |
| `lsp_tree_handlers_drop_nodes_found_in_closure_2026-12-23` | needs_triage | allowed_common_global | component `app.lsp` is outside the taxonomy | `developer_tools.lsp` |
| `mem_guard_owner_attribution_trap_report_missing_2026-08-05` | refused_wrong_platform | allowed_route_complete | Linux and macOS in one group; both must match, so no receipt fits | one group for each system; both are required |
| `native_build_target_flag_not_propagated_to_env_target_2026-11-16` | allowed_common_global | allowed_common_global | - | - |
| `phase2_runner_empty_limit_classification_2026_10_28` | allowed_route_complete | allowed_route_complete | - | - |
| `required_comment_lint_skips_else_and_flags_parser_arms_2026-12-22` | allowed_common_global | allowed_common_global | - | - |
| `selfhosted_duplicate_method_last_wins_2026-12-22` | allowed_route_complete | allowed_route_complete | - | - |
| `selfhost_import_alias_lost_to_glob_bound_type_2026-12-22` | refused_wrong_route | allowed_common_global | two seed specs without a route were compared with the Stage 2 group | group `source_specs`: seed, interpreter |
| `stage2_built_by_stale_seed_leaks_recycled_scope_2026-12-23` | allowed_route_complete | allowed_route_complete | - | - |
| `stage2_capsule_source_identity_is_sha256_of_empty_2026-09-13` | allowed_route_complete | allowed_route_complete | - | - |
| `stage2_matrix_cg_modules_managed_tool_projection_invalid_2026_10_20` | allowed_route_complete | allowed_route_complete | - | - |
| `stage2_method_calls_literals_300s_timeout_2026-11-08` | allowed_route_complete | allowed_route_complete | - | - |
| `stage2_parse_shard_segv_named_type_find_2026-11-13` | allowed_route_complete | allowed_route_complete | - | - |
| `stage2_phase_verification_cannot_bind_target_c_inputs_windows_msvc_2026-12-22` | allowed_route_complete | allowed_route_complete | - | - |
| `stage3_native_build_heap_corruption_c0000374_2026_11_08` | allowed_route_complete | allowed_route_complete | - | - |
| `t32_directory_alias_snapshot_provider_missing_2026_10_12` | refused_wrong_route | allowed_route_complete | the route fields hold conditions, not a group name | the same conditions as groups `win_interp`, `posix_interp`, `posix_native` |
| `web_render_button_overflow_label_start_aligned_2026-11-29` | allowed_common_global | allowed_common_global | - | - |
| `web_style_producer_4s_per_node_interpreted_lane_2026-07-29` | allowed_route_complete | allowed_route_complete | - | - |
| `windows_bootstrap_cmp_authority_missing` | allowed_route_complete | allowed_route_complete | - | - |
| `windows_bootstrap_failure_bundle_collects_zero_files_2026-12-21` | needs_triage | allowed_common_global | component `ci.windows_build` is outside the taxonomy; route `primary` has no selector | `infrastructure.ci`; `primary` is seed, interpreter |
| `wm_drag_enlarges_window_below_minimum_size_2026-12-23` | allowed_common_global | allowed_common_global | - | - |

`BUG-NATIVE-F32-MIXED-ARITH-PRECISION-20261210` is closed as a duplicate. The policy allows that
without reading its criteria, so this verdict says nothing about its evidence.

**Held rows, fields corrected.** They stay held; the policy now names only what is missing.

| Row | Change | Still missing |
|---|---|---|
| `cross_language_actual_execution_mode_receipt_missing_2026-08-12` | component `app.cli` to `toolchain.cli` | `crit_smf_receipt`, `blk_vpl4_smf_load` |
| `native_build_threads1_specs_vs_fail_closed_pool_2026-12-22` | component `test.specs` to `testing`; groups `nested_stage2`, `pool_policy`, `windows` | `crit_env_set_specs`, `crit_sharding_byte_identity`, `crit_windows_specs` and their blockers |
| `native_spl_lane_runtime_c_legacy_value_representation_divergence` | component `app.compile` to `toolchain.cli` | `crit_lane_c_exit_42`, `blk_vpl4_lane_c_broken` |

The components follow `tracking_component_candidate_for_path` in `tracking_taxonomy.spl`.

**Gates.** The seven rows were on release as closed. The gap in the gates, and 16 rows of other owners
with a component outside the taxonomy, are in
`bug_close_gates_accept_rows_the_tracking_policy_refuses_2026-12-24`.
By reading, `simple tracking check` reports a component outside the taxonomy, but no gate runs it for bugs, and it
does not compare a route with the selector groups. A run of it did not finish in 110 s on the loaded host.

**To confirm by the owners.** Two selector values come from the way the named test runs and not from the text of the
criterion: `primary` = seed, interpreter on the Windows failure bundle row, and `execution=interpreter` of
`stage2_run` on the integer power row. On the mem guard row existing selectors were replaced, not added.
