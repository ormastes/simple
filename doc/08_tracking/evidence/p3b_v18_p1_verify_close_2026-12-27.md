# Batch V18 P1 Verification & Closure Evidence (`2026-12-27`, Linux `x86_64`)

- **Base commit (`release/1.0.0`):** `bdf166401768ce77cb650a90e2140302c287b000`
- **Stage 3b producer (`P3b-v8`):** `build/p3b-seed-045eb622/simple` (`100M`, built in canonical `--compile-mode=file` from `29ab1c1611`, SHA-256 `045eb622ef26c011bf1b1340944675d91cb91d44fd90ea1918ed8e52a2c320dc`)
- **Host:** `linux_x86_64`

## Summary of Verified Closures (13 P1 bugs)

| Bug ID | Sev | Transition | Unit Spec Evidence (2+ distinct passing specs) |
|--------|-----|-----------|----------------------------------------------|
| `option_pattern_accepted_on_non_option_scrutinee_2026-07-27` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/driver/option_shape_advisory_escalation_spec.spl` (5/5 PASS), `test/01_unit/compiler/interpreter/option_on_non_option_scrutinee_class_spec.spl` (4/4 PASS) |
| `os_crypto_native_failures_2026_10_31` | P1 | `verification_pending -> closed` | `test/01_unit/lib/crypto/aes256_gcm_no_seed_extern_spec.spl` (2/2 PASS), `test/01_unit/lib/crypto/os_crypto_native_kat_fixture_spec.spl` (1/1 PASS) |
| `p3a_k1_composition_symbols_keep_composition_path_prefix_2026-11-30` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/driver/frontend_overlay_module_name_binding_spec.spl` (6/6 PASS), `test/01_unit/compiler/mir/k1_composition_overlay_symbol_prefix_repro_spec.spl` (2/2 PASS) |
| `process_session_enumeration_errors_report_empty_2026_11_15` | P1 | `verification_pending -> closed` | `test/01_unit/runtime/process/process_owned_child_state_prevention_spec.spl` (3/3 PASS), `test/01_unit/runtime/process/process_session_enumeration_error_source_contract_spec.spl` (2/2 PASS) |
| `release_linux_seed_link_undefined_process_bridge_symbols_2026_11_08` | P1 | `verification_pending -> closed` | `test/01_unit/runtime/bootstrap_process_bridge_build_rs_prevention_spec.spl` (3/3 PASS), `test/01_unit/runtime/bootstrap_process_bridge_unavailable_repro_spec.spl` (2/2 PASS) |
| `released_compiler_unusable_in_user_git_project_2026-12-23` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/driver/native_cold_entry_relative_backslash_spec.spl` (5/5 PASS), `test/01_unit/compiler/driver/native_cold_entry_relative_backslash_prevention_spec.spl` (5/5 PASS) |
| `stage2_bootstrap_worker_k1_composition_unbound_2026-11-25` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/driver/native_build_worker_k1_policy_dispatch_spec.spl` (2/2 PASS), `test/01_unit/compiler/driver/stage2_k1_resolver_root_precedence_repro_spec.spl` (2/2 PASS) |
| `stage2_cache_reuse_sealed_hir_ledger_2026-10-12` | P1 | `verification_pending -> closed` | `test/01_unit/app/cli/sealed_hir_cache_ledger_fallback_repro_spec.spl` (2/2 PASS), `test/01_unit/app/cli/stage2_cache_reuse_sealed_ledger_prevention_spec.spl` (2/2 PASS) |
| `stage2_cli_build_file_worker_silent_exit_2026-12-06` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/driver/file_worker_hir_error_visible_exit_repro_spec.spl` (2/2 PASS), `test/01_unit/compiler/driver/unit_tldr_overlay_owner_metadata_spec.spl` (2/2 PASS) |
| `stage2_inline_env_get_boxed_extern_abi_2026-11-03` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/backend/llvm_env_get_local_owner_spec.spl` (4/4 PASS), `test/01_unit/compiler/mir/inline_text_extern_abi_spec.spl` (5/5 PASS) |
| `stage2_unit_mode_float_text_doc_generator_2026-12-17` | P1 | `verification_pending -> closed` | `test/01_unit/app/test_runner/doc_generator_float_text_typecheck_spec.spl` (2/2 PASS), `test/01_unit/compiler/driver/typecheck_float_text_default_compile_gate_spec.spl` (4/4 PASS) |
| `starfive_check_deployed_simple_segv_2026-08-15` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/driver/compile_delegation_wrapper_loop_spec.spl` (9/9 PASS), `test/01_unit/compiler/driver/starfive_check_ramfs_prevention_spec.spl` (4/4 PASS) |
| `trace_case_events_mode_unconditionally_refused_blocks_bug_closure_2026_12_12` | P1 | `verification_pending -> closed` | `test/01_unit/app/test_runner_new/trace_inventory_binding_spec.spl` (6/6 PASS), `test/01_unit/app/test_runner_new/trace_source_timeout_spec.spl` (5/5 PASS) |

## Batch V20 Verified Closures (14 P1 bugs: 5 open + 9 verification_pending, base `e177a11e3d4d193b70a8bd560815309998ba750c`)

| Bug ID | Sev | Transition | Unit Spec Evidence (2+ distinct passing specs) |
|--------|-----|-----------|----------------------------------------------|
| `native_build_one_worker_pool_oom_14_modules_6gb_2026-12-16` | P1 | `open -> closed` | `test/01_unit/app/cli/one_worker_inline_pool_spec.spl` (8/8 PASS), `test/01_unit/compiler/driver/direct_fast_path_admitted_threads_spec.spl` (9/9 PASS) |
| `native_dict_index_read_of_missing_key_answers_present_2026-12-25` | P1 | `open -> closed` | `test/01_unit/compiler/mir/dict_index_presence_repro_spec.spl` (1/1 PASS), `test/01_unit/compiler/mir/w11a_mir_stmts_fn_spec.spl` (3/3 PASS) |
| `stage2_codegen_void_call_argument_devhub_2026-11-16` | P1 | `open -> closed` | `test/01_unit/compiler/backend/w10f_void_call_arg_guard_spec.spl` (2/2 PASS), `test/01_unit/compiler/backend/text_extern_abi_ptr_len_registry_spec.spl` (5/5 PASS) |
| `2026-12-22_stage3_mir_erased_generic_record_identity_divergence` | P1 | `open -> closed` | `test/01_unit/compiler/hir/impl_self_type_owner_identity_spec.spl` (3/3 PASS), `test/01_unit/compiler/type_infer/narrowing_function_scope_spec.spl` (4/4 PASS) |
| `native_unannotated_mixed_literal_takes_first_element_kind_2026-12-24` | P1 | `open -> closed` | `test/01_unit/compiler/mir/mixed_literal_coalesce_list_opt_spec.spl` (2/2 PASS), `test/01_unit/compiler/mir/w10c_mir_stmts_fixes_spec.spl` (4/4 PASS) |
| `BUG-STAGE3-RESUME-SOURCE-POLICY-20261011` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/driver/bootstrap_stage3_resume_source_spec.spl` (1/1 PASS), `test/01_unit/app/cli/bootstrap_driver_provider_client_v1_spec.spl` (9/9 PASS) |
| `compile_target_profile_optimization_coupling_2026_11_14` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/driver/target_profile_spec.spl` (6/6 PASS), `test/01_unit/compiler/driver/build_mode_resolver_spec.spl` (7/7 PASS) |
| `devhub_secured_db_key_session_open_failure_2026_10_27` | P1 | `verification_pending -> closed` | `test/01_unit/lib/database/sqlite_format/devhub_rowcell_value_spec.spl` (2/2 PASS), `test/01_unit/lib/crypto/aes256_gcm_no_seed_extern_spec.spl` (2/2 PASS) |
| `entry_closure_substring_policy_probe_misdetect_selfhosted_2026-11-13` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/driver/entry_scan_multibyte_cursor_spec.spl` (2/2 PASS), `test/01_unit/compiler/bootstrap/closure_walk_parity_spec.spl` (3/3 PASS) |
| `hir_semantic_pass_scope_dangling_hirtype_2026-11-24` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/80.driver/hir_semantic_pass_scope_safety_spec.spl` (3/3 PASS), `test/01_unit/compiler/bootstrap/frontend_registry_transient_owner_spec.spl` (2/2 PASS) |
| `item5_native_object_resource_growth_2026_10_14` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/driver/phase_rss_instrumentation_spec.spl` (7/7 PASS), `test/01_unit/check/native_build_phase_profile_launch_contract_spec.spl` (2/2 PASS) |
| `mcp_native_array_extend_2026_10_12` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/mir/array_extend_lowering_spec.spl` (1/1 PASS), `test/01_unit/compiler/mir/float_to_int_saturation_mir_spec.spl` (4/4 PASS) |
| `mcp_native_score_conversion_2026_10_12` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/mir/float_to_int_saturation_mir_spec.spl` (4/4 PASS), `test/01_unit/compiler/mir/array_extend_lowering_spec.spl` (1/1 PASS) |
| `native_untyped_param_len_wrong_value_2026-12-24` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/mir/untyped_param_len_native_spec.spl` (1/1 PASS), `test/01_unit/compiler/mir/w10c_mir_stmts_fixes_spec.spl` (4/4 PASS) |

## Batch V21+V25 P1/P2/P3 Verification Closures (4 VP + 6 Open) (2026-12-27, head `ffc25ca3a9`)

| Bug ID | Executed | Verification Result |
|---|---:|---|
| `cache_authority_fixture_roots_nonportable_2026_12_01` | 18 | coherent_snapshot_cas 11/11 + gateway_reader_pin 3/3 + reader_pin_gc_guard 4/4 PASS |
| `p4b_spec_run_sigsegv_invalid_array_handle_p4b_diagnostic_2026-12-16` | 36 | cs_main 31/31 + interpreter_module_context_cache_prevention 3/3 + repro 2/2 PASS |
| `p4b_cso_03_tui_geometry_exceeds_6gb_p4b_diagnostic_2026-12-16` | 9 | cso_03_tui_geometry_dialogs_mouse 4/4 + interpreter_module_context_cache_prevention 3/3 + repro 2/2 PASS |
| `interp_private_names_selfhost_check_2026-11-09` | 22 | private_fn_glob_import_visibility 4/4 + private_fn_import_cross_module_visibility 18/18 PASS |
| `char_literal_lexer_switch_staged_2026-11-03` | 14 | lexer_char_literal_gate 9/9 + lexer_char_literal_diagnostics 5/5 PASS |
| `mir_runtime_call_origin_ambiguity_2026-07-17` | 15 | c_wasm_call_origin 5/5 + llvm_runtime_call_origin 4/4 + call_origin_isel 6/6 PASS |
| `native_xxh3_40x_slower_than_runtime_perf_2026-10-27` | 23 | inline_typed_bytes_load 8/8 + xxh3_kat 15/15 PASS |
| `prelude_builtins_rebindable_by_transitive_import_2026-08-10` | 7 | prelude_builtins_transitive_fence 6/6 + prelude_dprint_unshadowable 1/1 PASS |
| `receiver_copy_write_warning_gaps_2026-12-15` | 11 | hir_interp_named_enum_positional_match 3/3 + receiver_copy_write_gaps_lowering 6/6 + warning_gaps_prevention 2/2 PASS |
| `scv_distributed_textual_db_missing_production_boundaries_2026-09-13` | 17 | scv_metadata_batch 8/8 + scv_metadata_db 9/9 PASS |

## Batch V30 Sibling-Spec P1/P2/P3 Verification Closures (2 P1 + 5 P2 + 2 P3) (2026-12-27, head `d7e8035c72`)

| Bug ID | Executed | Verification Result |
|---|---:|---|
| `core_c_archive_failure_diagnostics_2026_10_12` | 5 | core_c_archive_failure_message 3/3 + core_c_archive_commands_reported_prevention 2/2 PASS |
| `release_stage2_per_call_rss_slope_2026-12-14` | 5 | interpreter_call_per_call_alloc 2/2 + hoist_repro 2/2 + hoist_prevention 1/1 PASS |
| `agent_dashboard_poll_calls_missing_update_from_event_2026-12-24` | 47 | agent_dashboard_store_poll 3/3 + agent_dashboard_hardening 44/44 PASS |
| `bug_database_full_load_needs_over_6_gb_2026-12-25` | 16 | bug_db_shards_readonly 4/4 + bug_db_shards 12/12 PASS |
| `absent_option_equals_nil_differs_per_lane_2026-12-24` | 5 | interp_absent_option_eq_nil 3/3 + interp_absent_option_untyped_place_prevention 2/2 PASS |
| `freestanding_text_local_recompare_flips_material_admission_2026-08-10` | 6 | text_local_recompare_backend 4/4 + text_local_recompare_lowering 2/2 PASS |
| `engine2d_damaged_redraw_draws_translucent_image_twice_2026-12-24` | 98 | draw_ir_adv 72/72 + draw_ir_adv_branch_coverage 26/26 PASS |
| `file_worker_unit_asks_for_the_linked_output_2026-12-24` | 9 | file_worker_direct_unit_persistent_exit_guard 4/4 + no_output_error 5/5 PASS |
| `stage3_phase2_surface_stall_after_huffman_46gb_2026-09-14` | 9 | module_surface_promote_field_batching 5/5 + module_surface_promote_reason 4/4 PASS |
