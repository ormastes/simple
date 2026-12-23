# Parallel bug closure plan, 23 December 2026

- **Goal:** close every open and verification-pending bug that does not need a physical board.
- **Scope:** `ormastes/simple` `release/1.0.0`, `ormastes/simple-os`, `simple-caret-suite`, `simple-ide`, `simple-browser`. The trackers of `simple-erp`, `simple-payment`, `simple-restaurant`, `simple-spostgre`, `simple.nvim` and `svllm` have no active rows.
- **Census base:** release `cceac36c7b2`; satellites at their `main` tips of 23 December, 09:45 KST.
- **Host:** `thor`, Linux aarch64, 14 cores, 122 GiB, shared with other sessions.

## Lanes

"Open" includes `investigating` and `blocked` rows. Each row is in exactly one lane. The lists are in the appendix.

| Lane | Wave | Work | Open | Verify | Total | Needs | Result |
|---|---:|---|---:|---:|---:|---|---|
| C1 | 1 | Compiler and bootstrap rows, P0/P1 | 3 | 57 | 60 | Pinned Stage 2 + seed | closes |
| C2 | 1 | Compiler and bootstrap rows, P2 | 19 | 74 | 93 | Pinned Stage 2 + seed | closes |
| C3 | 2 | Compiler and bootstrap rows, P3 | 10 | 50 | 60 | Pinned Stage 2 + seed | closes |
| V1 | 1 | Other rows awaiting verification, P0/P1 | 4 | 29 | 33 | Seed specs, pinned Stage 2 | closes |
| V2 | 2 | Other rows awaiting verification, P2/P3 | 4 | 82 | 86 | Seed specs, pinned Stage 2 | closes |
| O1 | 1 | Open defects, P0/P1: code fixes | 14 | 0 | 14 | Source fix + spec | fixes, then closes |
| O2 | 2 | Open defects, P2/P3: code fixes | 86 | 0 | 86 | Source fix + spec | fixes, then closes |
| Q1 | 1 | SimpleOS and firmware in QEMU | 4 | 25 | 29 | QEMU 8.2.2, OVMF, AAVMF | closes or adds a receipt |
| Q2 | 2 | FreeBSD in QEMU (arm64 image cached, KVM) | 0 | 5 | 5 | FreeBSD 14.4 VM | receipt; closes if all routes pass |
| H1 | 3 | Rows that share one instrumented Stage 2 build | 0 | 22 | 22 | One serial full build | one build, many receipts |
| X1 | 3 | Windows and macOS rows | 6 | 61 | 67 | Other hosts or CI | receipt from that host, then closes |
| R0 | 2 | Rows whose source is frozen here | 2 | 0 | 2 | simple-os / caret-suite PRs | fix in the owning repo |
| S1 | 1 | `simple-os` tracker | 29 | 30 | 59 | simple-os checkout, QEMU | fixes and closes |
| S2 | 1 | `simple-caret-suite`, `simple-ide`, `simple-browser` trackers | 7 | 5 | 12 | their checkouts | fixes and closes |
| **Total** | | | **188** | **440** | **628** | | |

Excluded because they need a board: 5 rows in `simple` and 9 in `simple-os`. 4 satellite rows are also tracked in `simple` and are counted once, there.

Lane membership comes from the blocker, acceptance and scope tables plus text matching. A lane that finds a row in the wrong place hands it back; it does not work on it.

## Ownership

Two sessions share this plan.

| Session | Lanes |
|---|---|
| This plan's author | C1, C2, V1, O1, Q1, S1, S2, then O2, R0 and the open rows of V2, C3 and X1 |
| `simple-98` (branches `work/rel100-vp-*`) | The verification-pending rows of V2, C3, X1, H1 and Q2; these start now, not in wave 2 or 3 |

A full Stage 2 build for H1 is announced to the other session before it starts.

## What was checked before assigning work

| Tool | Result |
|---|---|
| Stage 2 `stage2-w9` (sha256 `12300caf1aed`, admitted, source commit `eefba6a212f`) | `run`, `compile` (Cranelift) and `native-build` (LLVM) produce correct programs |
| Stage 2 `stage2-b` (sha256 `c977f89e6f12`, not admitted, built in a worktree now at `92c632e24ed`) | `run` and `compile` work; use for fixes newer than `stage2-w9` |
| Stage 2 `test` | Not in the binary. Specs run on the seed `bin/local/simple` (sha256 `7822808ad2d7`) |
| rc.82 linux-aarch64 package | Ladder rung 1 only, so it is not Stage 3 or Stage 4 evidence |
| QEMU | 8.2.2 for x86_64, aarch64 and riscv64. x86_64 needs `QEMU_MODULE_DIR`. Records that say QEMU is missing on `thor` are out of date |

Pinned copies are in `~/.cache/bugclose-20261223/`. A binary counts as evidence for a fix only if the fix is an ancestor of the binary's source commit.

## Rules for every lane

1. Work in a separate worktree on a `work/*` branch from `origin/release/1.0.0` (or the satellite's `main`).
2. Claim each bug with `scripts/check/bug-claim.shs show <id> --intent for_fixing --session <lane>`. Skip a bug that another live session holds.
3. Edit only the bug's own shard and evidence file. Never edit `bug_db.sdn`, `todo_db.sdn` or generated reports; the coordinator does that.
4. Close a bug only with two different existing `*_spec.spl` files that ran and passed, one as reproducer and one as prevention, plus the receipts that `tracking_acceptance_policy.md` asks for. A `multi_platform` bug needs every declared route, so `thor` alone cannot close it.
5. If the evidence is missing, leave the row as it is and record what was run and what is still needed. Do not weaken a test to close a bug.
6. Source under a prefix in `config/check/frozen_migrated_sources.sdn` is fixed in the owning repository.
7. Take one slot of `~/.cache/bugclose-20261223/heavy.shs` for each native build, cargo build or QEMU run. Do not start a bootstrap.
8. Open draft PRs. The coordinator merges after an independent review finds no P0 or P1 problem and the local gates pass.

## Order

1. **Wave 1, now:** C1, C2, V1, O1, Q1, S1, S2.
2. **Wave 2, as wave 1 lanes finish:** C3, V2, O2, Q2, R0, and what is left of wave 1.
3. **Wave 3, needs something this plan does not control:**
   - H1 needs one full Stage 2 build with memory and time logging. Another session is running the Stage 2 test matrix for `922ec935bda`. Reuse its result if it is recent enough; otherwise run one build after it ends.
   - X1 needs a Windows or macOS host, or a CI run. Group the rows into one checklist per host.

Each wave ends with a new census from the trackers. The plan is finished when only board rows and rows with a named outside blocker are left.

## Appendix: assignments

Order within a lane is by severity. `o` is open and `v` is awaiting verification.

### C1

- P0 v `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12`
- P0 v `stage3_bootstrap_closure_mir_lowering_retention_2026_10_20`
- P0 v `stage3_hir_contract_model_partial_integration_2026_08_14`
- P1 o `2026-12-22_stage3_mir_erased_generic_record_identity_divergence`
- P1 v `BUG-BOOTSTRAP-FROZEN-PLUGIN-SCOPE-20261011`
- P1 v `bootstrap_intensive_acceptance_harness_fabricated_evidence_2026-12-01`
- P1 v `build11_stage3_compile_context_corruption_2026-08-14`
- P1 v `cli_closure_required_field_init_omitted_2026-12-12`
- P1 v `entry_closure_substring_policy_probe_misdetect_selfhosted_2026-11-13`
- P1 v `full_cli_phase3_root_process_exceeds_50g_during_hir_readoption_2026-11-22`
- P1 v `gui_8k_native_renderer_artifact_build_timeout_2026-08-13`
- P1 v `indexed_char_to_i64_silent_zero_family_2026-08-10`
- P1 v `interpreter_index_store_leaves_unknown_value_rc71_2026-12-13`
- P1 v `item5_native_object_resource_growth_2026_10_14`
- P1 v `item5_phase3_early_mir_crash_2026_10_14`
- P1 v `jit_class_mutation_drop_characterization_2026-07-04`
- P1 v `library_unit_activation_spec_exceeds_6gib_2026-12-12`
- P1 v `linux_bootstrap_llvm18_vs_llvm23_authority_2026_10_12`
- P1 v `llvm_constants_lost_ret_zero_2026_08_01`
- P1 v `mir_dict_read_bare_struct_provenance_2026-11-07`
- P1 v `mir_enum_payload_inline_none_lowered_as_nil_2026-11-10`
- P1 v `native_build_fabricates_weak_stub_for_unimplemented_extern_2026-08-18`
- P1 v `native_build_tree_rss_no_default_budget_2026-12-16`
- P1 v `native_decoded_hir_functions_dict_listed_key_reads_absent_2026-12-12`
- P1 v `option_pattern_accepted_on_non_option_scrutinee_2026-07-27`
- Important v `ownership_flow_transfer_refinement_verification_2026-11-07`
- P1 v `p3a_k1_composition_symbols_keep_composition_path_prefix_2026-11-30`
- P1 v `p4b_spec_run_sigsegv_invalid_array_handle_p4b_diagnostic_2026-12-16`
- P1 v `phase2_matrix_hir_cache_decode_refusal_missing_module_surface_2026-11-12`
- P1 v `placeholder_lambda_as_fn_param_callback_unevaluated_2026-07-20`
- P1 v `rc3_struct_field_release_use_after_free_2026-12-22`
- P1 v `release_linux_seed_link_undefined_process_bridge_symbols_2026_11_08`
- P1 v `release_stage2_parse_rss_jump_7gb_2026-12-14`
- P1 v `release_stage2_per_call_rss_slope_2026-12-14`
- P1 v `s3_parse_selected_result_freed_by_transient_scope_2026-11-02`
- P1 v `s3_selfbuild_stale_surface_index_impls_backend_2026-11-07`
- P1 v `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28`
- P1 v `selfhosted_hir_interp_narrow_cast_store_keeps_wide_2026-12-22`
- P1 v `selfhosted_llvm_float_truncated_across_blocks_2026-12-22`
- P1 v `selfhosted_signed_narrow_int_no_wrap_2026-12-22`
- P1 v `selfhosted_u64_shift_right_sign_fills_2026-12-22`
- P1 v `shard_worker_fallback_import_hir_relowered_2026-12-16`
- P1 o `simpleos_ci_stage2_matrix_refused_whole_program_2026-12-22`
- P1 v `stage2_bootstrap_worker_k1_composition_unbound_2026-11-25`
- P1 v `stage2_cache_reuse_sealed_hir_ledger_2026-10-12`
- P1 o `stage2_compiler_cli_build_exceeds_14400s_row_timeout_aarch64_2026-12-20`
- P1 v `stage2_dotq_presence_value_is_nil_sentinel_2026-11-03`
- P1 v `stage2_generic_tail_unwrap_reboxes_record_2026-11-19`
- P1 v `stage2_if_val_text_option_transport_tls_end_2026-11-04`
- P1 v `stage2_inline_env_get_boxed_extern_abi_2026-11-03`
- P1 v `stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16`
- P1 v `stage2_nvfs_posix_driver_dbfs_namespace_and_lambda_slot_mir_2026-12-17`
- P1 v `stage2_unit_mode_float_text_doc_generator_2026-12-17`
- P1 v `stage2_untyped_receiver_builtin_methods_2026-11-07`
- P1 v `stage3_closure_loop_rss_growth_after_provider_feed_2026_10_20`
- P1 v `stage3_lookup_or_invalid_returns_unrelated_symbol_id_2026-08-18`
- P1 v `stage3_numeric_interpolation_slot_corruption_2026-08-13`
- P1 v `stage3_parse_stalls_at_tail_43_files_2026-08-17`
- P1 v `stage3_selfhost_vtable_field_offset_relro_segv_2026-08-06`
- P1 v `text_index_char_compiler_codegen_switch_held_2026-11-03`

### C2

- P2 v `a174_named_enum_payload_owner_2026_10_16`
- P2 o `app_launchers_no_admitted_runtime_aarch64_linux_2026_10_19`
- P2 v `backend_interpreter_symbol_type_unresolved_monomorphize_2026-08-11`
- P2 o `bootstrap_mode_extern_i32_return_read_as_i64_2026-12-23`
- P2 v `bootstrap_phase_c_cranelift_argv_missing_runtime_bundle_2026_12_11`
- P2 v `call_site_arity_never_checked_2026-08-04`
- P2 v `check_costs_two_seconds_per_function_decl_2026-08-10`
- P2 v `check_run_diagnostics_help_text_and_type_check_gaps_2026-07-20`
- P2 v `checked_in_seed_stale_vs_release_miscompiles_aot_2026-11-06`
- P2 v `class_field_array_dict_bracket_reads_native_unsafe_2026-11-06`
- P2 v `compiler_driver_v1_bootstrap_activation_blocked_on_callable_loader_2026-08-14`
- P2 v `core_purity_runtime_split_blocked_native_const_resolution_2026-07-08`
- P2 v `cranelift_sibling_module_static_visibility_expr_dispatch_2026_12_11`
- P2 v `credential_kdf_multi_derivation_spec_aborts_runner_2026-08-08`
- P2 o `deployed_bin_simple_still_seed_2026-08-05`
- P2 v `direction_b_simple_run_link_flag_unimplemented_2026-11-29`
- P2 v `draw_ir_producer_allocation_counter_selfhost_gap_2026-07-31`
- P2 o `duplicate_top_level_function_lane_divergence_2026-12-22`
- P2 v `first_object_latency_stage2_2026-11-01`
- P2 o `fn_method_self_mutation_lane_divergence_2026-12-14`
- P2 v `full_bootstrap_blocked_rust_inputs_changed_concurrent_sessions_2026-08-15`
- P2 v `full_cli_native_target_admission_and_refresh_2026_11_30`
- P2 v `gpu_probe_then_create_toctou_2026-08-04`
- P2 v `guard_wiring_optout_false_exemptions_2026-08-06`
- P2 v `gui_web_2d_vulkan_renderdoc_blockers_2026-06-23`
- P2 o `hir_module_global_symbol_never_marked_mutable_2026-12-23`
- P2 v `hir_unit_specs_hang_over_300s_2026-11-06`
- P2 v `hosted_wm_runtime_dso_unadmitted_security_evidence_2026-07-29`
- P2 v `interp_frontend_gap_chain_2026-12-14`
- P2 o `interp_frontend_hir_lowering_rss_over_6gb_2026-12-14`
- P2 v `interp_private_names_selfhost_check_2026-11-09`
- P2 o `interp_text_bracket_slice_cuts_bytes_2026-12-22`
- P2 v `interpreter_copyout_specs_near_6gb_2026-12-15`
- P2 v `interpreter_eval_access_calls_drifted_duplicate_definitions_2026-08-11`
- P2 o `iterator_protocol_traits_missing_from_src_lib_2026_12_11`
- P2 v `js_engine_no_dom_bom_globals_2026-07-11`
- P2 v `len_bounded_byte_scanners_non_ascii_2026_11_14`
- P2 v `linux_secure_server_perf_runtime_blockers_2026-08-14`
- P2 v `mir_shard_route_unresolved_enum_name_method_2026_12_12`
- P2 v `mir_text_bytes_unresolved_inferred_trim_receiver_2026-10-23`
- P2 v `native_array_concat_dispatch_bootstrap_2026_10_16`
- P2 v `native_build_file_worker_second_owner_exit1_empty_stderr_2026_12_11`
- P2 v `native_build_shard_timeout_reported_as_crash_2026_11_11`
- P2 v `native_by_value_array_param_push_copy_retained_2026-12-10`
- P2 o `native_closure_index_write_reaches_captured_array_2026-12-22`
- P2 v `native_text_scalar_validation_failure_2026_10_18`
- P2 o `native_trait_typed_return_receiver_unresolved_2026-08-09`
- P2 v `native_zero_arg_method_receiver_not_marshalled_2026-07-19`
- P2 o `office_formula_some_in_plain_cellvalue_2026-12-23`
- P2 v `option_binding_passed_to_nonoptional_param_accepted_2026-12-13`
- P2 v `optional_try_nominal_owner_missing_2026_10_21`
- P2 v `os_crypto_jit_unresolved_symbol_rootcause_2026-07-30`
- P2 v `outline_block_native_prerequisites_2026_10_16`
- P2 v `p1_qualified_check_result_constructor_selects_lean_owner_2026_11_30`
- P2 v `p4b_cso_03_tui_geometry_exceeds_6gb_p4b_diagnostic_2026-12-16`
- P2 v `phase2_linux_parse_worker_estimate_2026-10-30`
- P2 v `pure_llvm_archive_provider_redeclares_local_symbols_2026-12-13`
- P2 v `pure_simple_interpreter_has_no_rt_vulkan_binding_2026-12-11`
- P2 o `python_style_format_specs_literal_on_self_hosted_2026-12-23`
- P2 o `rc74_spk_runtime_missing_spl_cranelift_new_aot_module_config_v2_2026_12_12`
- P2 v `resource_borrow_pinning_not_enforced_2026-08-07`
- P2 v `riscv_gate_evidence_seed_attributed_bin_release_clobbered_2026-07-27`
- P2 v `schema_exact_binding_admits_implicit_any_erasure_2026-11-07`
- P2 v `scv_pack_v2_verify_skips_manifest_and_entry_hashes_2026-12-21`
- P2 v `seed_interp_local_to_i64_unwrap_shifts_by_tag_2026_11_09`
- P2 o `seed_push_tail_and_byval_aliases_2026-12-13`
- P2 v `seed_unwrapped_optional_dict_index_field_type_any_2026-12-16`
- P2 o `seed_value_struct_param_copied_when_sibling_param_is_mut_2026-12-23`
- P2 v `selfhost_plain_fn_receiver_not_value_copy_2026-12-15`
- P2 v `selfhosted_bare_sqrt_call_unresolved_2026-12-22`
- P2 v `selfhosted_llvm_int_pow_undeclared_simple_pow_2026-12-22`
- P2 v `selfhosted_nested_fn_self_call_unresolved_2026-12-22`
- P2 v `selfhosted_unsigned_bitnot_lanes_disagree_2026-12-22`
- P2 v `simple_check_diagnostics_contract_raw_parser_error_not_stable_format_2026-07-20`
- P2 v `spec_child_processes_ignore_execution_mode_parity_specs_compare_jit_to_jit_2026_12_12`
- P2 v `stage2_bare_tuple_return_type_index_arity_2026-11-07`
- P2 v `stage2_cranelift_codegen_copies_function_per_call_2026-12-22`
- P2 v `stage2_hir_interp_retains_heap_per_expression_2026-12-16`
- P2 o `stage2_hls_loopback_unbound_externs_2026-12-22`
- P2 v `stage2_interp_free_fn_same_name_as_method_calls_method_2026-12-22`
- P2 v `stage2_interp_push_aliases_shared_array_2026-12-13`
- P2 v `stage2_mir_shard_flat_pool_text_len_minus1_2026_10_22`
- P2 o `stage2_presence_operator_in_interpolation_wrong_2026-12-23`
- P2 v `stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13`
- P2 v `stage2_sanity_reverse_reference_publish_refused_2026_10_22`
- P2 v `stage3_hir_cache_direct_route_misses_sharded_entries_2026_10_20`
- P2 o `stage4_full_cli_pure_runtime_provider_authority_missing_2026-12-14`
- P2 v `stage4_post_hir_corrupt_module_runaway_2026-08-02`
- P2 v `stage4_resume_from_admitted_gap_2026-08-14`
- P2 v `stored_array_copy_preexisting_mut_and_push_aliasing_2026-12-17`
- P2 v `system_cover_gate_reports_791_legacy_feature_specs_as_failures_2026-08-04`
- P2 v `undeclared_imported_symbols_census`
- P2 v `wm_production_fullscreen_evidence_security_registry_any_field_infer_2026-08-09`

### C3

- P3 v `BUG-INT-POW-NEGATIVE-EXPONENT-LANES-DIFFER-20261209`
- P3 o `bin_simple_is_seed_aarch64_stage3_blocked_2026-09-04`
- P3 v `bootstrap_determinism_check_races_live_working_tree_2026-08-21`
- P3 v `bootstrap_stage3_surface_driver_segfault_2026-08-12`
- P3 v `bootstrap_stage4_selfhost_parse_memory_blowup_2026-07-20`
- P3 v `browser_renderer_linux_pre_exec_sandbox_gap_2026-07-28`
- P3 v `browser_webgpu_js_wasm_spec_perf_2026-06-14`
- P3 v `compiler_interpreter_integration_real_gaps_found_2026-09-06`
- P3 o `cross_module_public_symbol_collisions_2026-08-16`
- P3 v `deployed_simple_runtime_missing_blocks_mcdc_rt_hal_2026-08-25`
- P3 v `dict_struct_key_identity_keyed_copied_key_misses_2026-09-13`
- P3 v `function_argument_types_unchecked_2026-09-01`
- P3 v `gui_vulkan_window_blank_wsi_capture_2026-08-19`
- P3 v `gui_widget_renderdoc_goal_blockers_2026-06-23`
- P3 v `hir_unresolved_first_decl_is_decimal_digit_full_closure_2026-09-04`
- P3 o `host_io_stdio_module_unusable_2026-12-22`
- P3 v `jit_interpreter_script_main_global_split_2026-12-16`
- P3 v `layout_gpu_semantic_device_boundary_2026-07-31`
- P3 v `llvm_struct_receiver_guard_never_on_main_2026-12-22`
- P3 o `method_call_on_result_returns_garbage_sentinel_2026-09-06`
- P3 v `native_build_default_worker_budget_26gib_refuses_pool_at_49gb_free_2026-11-09`
- P3 v `native_trailing_default_param_guard_three_stage_red_2026-08-17`
- P3 v `nvme_gen_spec_exceeds_runner_budget_after_rescoring_2026-09-01`
- P3 v `p3_cold_hir_unresolved_public_interfaces_2026-10-05`
- P3 v `parser_deprecation_warnings_only_printed_under_frontend_trace_2026-12-11`
- P3 v `perf_specs_blocked_no_self_hosted_binary_and_unregistered_font_fixture_2026-08-18`
- P3 v `production_gui_font_offload_runtime_readback_2026-06-23`
- P3 v `pure_simple_returned_object_scope_parity_2026-12-11`
- P3 o `readonly_struct_receiver_copy_registry_exhaustion_2026-08-12`
- P3 v `receiver_copy_write_warning_gaps_2026-12-15`
- P3 v `return_type_result_mismatch_class_audit_2026-08-08`
- P3 v `riscv_gen2_stateful_retire_lineage_contract_2026-08-12`
- P3 v `scv_receipt_bridge_module_surface_name_path_mismatch_2026_12_12`
- P3 v `seed_rust_build_not_reproducible_2026-11-02`
- P3 o `selfhosted_int_pow_negative_exponent_answers_zero_2026-12-22`
- P3 v `semantic_live_execution_r100_scope_generation_mismatch_2026_12_12`
- P3 v `server_compiler_bootstrap_moving_rust_inputs_2026-08-12`
- P3 v `simple_lint_ast_rules_unwired_2026-07-19`
- P3 v `simpleos_stage3_native_ast_mode_cache_segfault_2026-08-20`
- P3 v `smf_interpret_cache_never_admits_default_writer_rows_2026-12-12`
- P3 v `smf_manifest_written_but_never_verified_2026-08-17`
- P3 v `sosix_stage2_blocked_by_runtime_wide_int_merge_2026-08-11`
- P3 v `stage2_interp_unbound_rt_allocation_owner_identity_2026-12-14`
- P3 v `stage3_driver_hir_lowering_spins_after_parse_fix_2026-09-21`
- P3 v `stage3_f030_final_parse_marker_rss_growth_2026-08-08`
- P3 v `stage3_mir_runtime_error_trace_segv_2026-08-15`
- P3 v `stage3_mir_values_equal_segv_after_full_hir_2026-08-25`
- P3 o `stage3_no_gc_parse_hir_retention_2026-08-25`
- P3 v `stage3_phase2_surface_stall_after_huffman_46gb_2026-09-14`
- P3 v `stage3_post_parse_surface_window_has_no_receipts_2026-08-17`
- P3 v `stage3_scv_inventory_noncanonical_and_stage2_struct_push_segv_2026-09-20`
- P3 o `stage3_surface_freeze_segv_blocks_mcdc_rt_hal_verification_2026-08-25`
- P3 v `stage3_worker_reaped_silently_in_hir_typecheck_2026-09-05`
- P3 v `stage4_bootstrap_receipt_planner_unavailable_2026-08-15`
- P3 o `stage4_cli_entry_closure_resolver_probe_unverified_2026-07-26`
- P3 v `stage4_deploy_timeout_blocks_release_path_guard_2026-07-08`
- P3 v `std_suite_failures_are_unbuilt_features_2026-09-20`
- P3 v `test_only_functions_family_census_2026-08-04`
- P3 o `unit_spec_hangs_42_excluded_2026-08-27`
- P3 v `vhdl_manifest_selfhosted_test_runtime_misrouted_2026-08-12`

### V1

- P1 v `BUG-UI-PROVIDER-ROOT-ROUTING-20261012`
- P1 v `caret_cs_host_provider_exports_2026_10_11`
- P1 v `check_token_text_interner_survives_file_scope_teardown_2026-11-07`
- P1 v `cold_hir_diagnostic_helper_closure_2026_10_11`
- P1 v `compile_target_profile_optimization_coupling_2026_11_14`
- P1 v `compiled_free_len_call_wrong_value_2026-12-22`
- P1 o `compiled_mir_static_scalar_result_read_as_array_2026-12-23`
- P1 v `deployed_selfhost_env_set_miscompile_segv_2026-07-14`
- P1 v `devhub_secured_db_key_session_open_failure_2026_10_27`
- P1 o `dict_get_bool_option_compares_its_tagged_word_2026-12-23`
- P1 v `duplicate_public_symbols_differing_return_types_jit_misdispatch_2026-08-09`
- P1 v `enum_bare_name_collision_registry_2026-08-01`
- P1 v `full_cli_unresolved_rt_cli_and_hosted_runtime_symbols_2026-11-30`
- P1 v `hir_semantic_pass_scope_dangling_hirtype_2026-11-24`
- P1 v `leak_check_missing_canonical_provider_imports_2026_10_12`
- P1 v `mcp_native_array_extend_2026_10_12`
- P1 v `mcp_native_score_conversion_2026_10_12`
- P1 v `mcp_native_source_form_gaps_2026_10_11`
- P1 v `mcp_score_tagged_text_local_provenance_2026_10_12`
- P1 v `native_build_one_worker_pool_oom_14_modules_6gb_2026-12-16`
- P1 v `native_generic_body_operator_on_tagged_words_2026-12-23`
- P1 v `native_generic_result_pair_arithmetic_on_tagged_words_2026-12-22`
- P1 o `optional_bool_condition_is_presence_when_compiled_2026-12-23`
- P1 v `phase_ladder_linux_runner_lost_unseen_log_block_2026-12-16`
- P1 v `pure_transient_scope_reused_array_address_2026-12-13`
- P1 v `scv_chunk_publication_concurrent_reader_2026-10-05`
- P1 v `seed_efa9a1b_native_build_threads2_oom_6gb_2026-12-15`
- P1 v `seed_parser_anonymous_fn_same_line_closer_leaks_indent_2026-11-07`
- P1 v `selfhosted_u64_divide_and_order_signed_2026-12-23`
- P1 o `static_method_leaf_guess_calls_foreign_static_2026-12-23`
- P1 v `trace_case_events_mode_unconditionally_refused_blocks_bug_closure_2026_12_12`
- P1 v `typecheck_presence_facts_leak_across_functions_2026-12-23`
- P1 v `web_showcase_vector_font_evidence_style_budget_truncation_2026-08-01`

### V2

- P2 v `a174_aggregate_receiver_provenance_2026_10_16`
- P2 v `adaptive_map_nil_payload_key_presence_2026-09-27`
- P2 v `bool_typed_parameter_accepts_non_bool_and_jit_corrupts_it_2026-08-04`
- P2 v `cuda_session_unconfirmed_retirement_owner_2026-12-22`
- P2 v `doctest_surfaces_registered_but_not_executed_2026-09-19`
- P2 v `draw_ir_8k_native_evidence_blocked_2026-08-12`
- P2 v `duplicate_check_eager_semantic_native_closure_2026-07-24`
- P2 v `editor_jit_run_route_blockers_2026-05-28`
- P2 o `engine2d_vulkan_physical_display_8k_gate_2026-08-12`
- P2 v `enum_named_payload_default_dropped_2026_10_16`
- P2 v `flat_pool_reader_mir_lowering_spec_slow_2026-11-12`
- P2 v `game_sdk_live_web_window_and_vulkan_present_2026-12-20`
- P2 v `gui_content_software_window_rss_growth_26mb_per_frame_2026-11-30`
- P2 v `gzip_optional_collection_payload_provenance_2026_10_21`
- P2 v `gzip_untyped_reader_byte_array_text_dispatch_2026_10_21`
- P2 v `hir_shard_worker_env_allowlist_silent_inprocess_fallback_2026-11-22`
- P2 v `host_compositor_draw_ir_frame_residue_2026-12-03`
- P2 v `interp_uint_mixed_int_arith_diverges_from_jit_2026-11-06`
- P2 v `jit_caret_392_unregistered_externs_hybrid_splice_2026-11-13`
- P2 v `lsp_heavy_query_child_exceeds_timeout_2026_11_07`
- P2 v `lsp_tree_handlers_drop_nodes_found_in_closure_2026-12-23`
- P2 v `mir_runtime_call_origin_ambiguity_2026-07-17`
- P2 o `module_qualified_call_takes_method_by_leaf_name_2026-12-23`
- P2 v `native_build_cold_init_admission_wall_386s_2026-11-07`
- P2 v `native_build_target_flag_not_propagated_to_env_target_2026-11-16`
- P2 v `native_build_threads1_specs_vs_fail_closed_pool_2026-12-22`
- P2 v `native_cache_mir_fingerprint_prerequisite_blocked_2026-08-02`
- P2 v `native_closure_walks_bind_dotted_imports_differently_2026_10_20`
- P2 v `native_generic_future_await_refused_2026-11-29`
- P2 v `native_optional_fn_payload_binding_arity_mir_2026_10_20`
- P2 v `native_test_wrapper_filename_name_max_2026_11_08`
- P2 v `native_text_rc3_char_from_code_loop_6x_slower_2026-12-17`
- P2 v `native_theme_package_aggregate_return_nil_2026-07-24`
- P2 v `native_xxh3_40x_slower_than_runtime_perf_2026-10-27`
- P2 v `non_discriminating_spec_family_2026-08-08`
- P2 v `parser_nested_block_do_import_typed_var_gaps_2026_11_07`
- P2 v `phase2_private_sffi_cross_owner_export_unresolved_2026-10-27`
- P2 v `phase2_runner_empty_limit_classification_2026_10_28`
- P2 v `prelude_builtins_rebindable_by_transitive_import_2026-08-10`
- P2 v `pure_hosted_tui_missing_runtime_abi_2026-12-13`
- P2 v `pure_parser_const_generic_params_no_hir_typecheck_2026_12_11`
- P2 v `puresql_native_mir_failures_2026_10_25`
- P2 v `seed_array_option_local_memory_growth_2026-12-11`
- P2 v `seed_live_scope_object_retention_2026-12-11`
- P2 v `seed_nested_call_rfind_missing_2026-11-15`
- P2 v `selfhost_import_alias_lost_to_glob_bound_type_2026-12-22`
- P2 v `selfhosted_duplicate_method_last_wins_2026-12-22`
- P2 v `slang_tts_istft_vocoder_decode_slow_in_spec_2026-11-19`
- P2 v `stored_array_copy_exit_before_overwrite_shares_buffer_2026-12-17`
- P2 v `supervised_builder_unwired_and_no_peak_rss_2026-08-17`
- P2 v `test_coverage_wrapper_native_build_refused_by_scv_admission_2026_10_19`
- P2 v `test_runner_native_producer_failure_reported_as_exit_minus_one_empty_output_2026-11-12`
- P2 v `unresolved_type_declared_nowhere_family_2026-08-01`
- P2 v `web_style_producer_4s_per_node_interpreted_lane_2026-07-29`
- P3 v `BUG-NATIVE-F32-MIXED-ARITH-PRECISION-20261210`
- P3 v `cross_language_actual_execution_mode_receipt_missing_2026-08-12`
- P3 v `draw_ir_tiled_8k_software_timeout_2026-08-11`
- P3 v `engine2d_vulkan_swapchain_registry_disconnect_2026-08-11`
- P3 o `engine2d_vulkan_window_8k_gate_is_device_present_proxy_2026-08-31`
- P3 o `external_layout_trace_takes_first_owner_by_leaf_2026-12-23`
- P3 v `global_sffi_ratchets_drift_and_expose_unhardened_families_2026-08-26`
- P3 v `iterator_collect_generic_restoration_2026-07-17`
- P3 v `kernel_launch_grammar_no_stream_slot_2026-08-25`
- P3 v `leak_check_source_hir_spec_timeout_900s_2026_12_12`
- P3 v `lib_specs_import_133_modules_that_do_not_exist_2026-08-04`
- P3 v `linux_vulkan_renderdoc_reason_forwarding_spec_daemon_timeout_2026-06-28`
- P3 v `llm_strict_host_completion_blockers_2026-06-29`
- P3 v `native_build_hir_cache_0_disables_positional_route_sharding_2026-11-09`
- P3 v `native_spl_lane_runtime_c_legacy_value_representation_divergence`
- P3 v `no_direct_rt_frozen_baseline_exceeded_2026-11-30`
- P3 v `ora_batch_aa_pre_existing_red_specs_2026-08-26`
- P3 v `pure_simple_ctype_perf_gap_2026-05-18`
- P3 v `quic_h3_transport_tls_blocker_2026-08-20`
- P3 v `required_comment_lint_skips_else_and_flags_parser_arms_2026-12-22`
- P3 v `robust_lint_lane_scan_latency_2026-08-21`
- P3 v `seed_by_value_param_relink_residual_jit_divergence_2026-12-16`
- P3 v `seed_per_call_env_rebuild_o_globals_regression_2026-08-21`
- P3 v `sffi_authority_census_ambient_call_gap_2026-08-24`
- P3 v `simple_compiler_lib_test_build_memory_2026-12-11`
- P3 v `simple_ring_async_base_open_evidence_2026-08-26`
- P3 v `spkc_p3_authority_publication_atomic_journal_nonadmission_2026-08-26`
- P3 v `stale_spec_cluster_premise_false_148_live_specs_2026-08-23`
- P3 v `starfive_dtb_policy_rv64_object_link_2026-08-20`
- P3 v `web_draw_ir_8k_frame_switch_native_build_timeout_2026-08-11`
- P3 v `web_render_button_overflow_label_start_aligned_2026-11-29`
- P3 v `web_showcase_4k_frame_time_unbudgeted_2026-09-13`

### O1

- P0 o `native_array_alloc_failure_silent_short_array_rc78_2026-12-23`
- P1 o `caret_cs_jit_lane_never_frees_rss_growth_2026-11-14`
- P1 o `native_array_element_bind_copies_and_leaks_2026-12-23`
- P1 o `native_dropped_array_never_freed_rc78_2026-12-23`
- P1 o `native_fn_array_element_call_crashes_rc78_2026-12-23`
- P1 o `native_generic_struct_getter_int_field_zero_2026-12-23`
- P1 o `native_if_expr_u8_array_widens_and_copies_2026-12-23`
- P1 o `native_rt_alloc_null_unchecked_before_field_store_rc78_2026-12-23`
- P1 o `native_script_main_toplevel_state_split_2026-12-22`
- P1 o `native_u64_array_store_ge_2pow60_leaks_box_2026-12-23`
- P1 o `native_u8_array_oob_read_returns_zero_2026-12-23`
- P1 o `phase2_crc32_i64_width_spill_2026_10_27`
- P1 o `sdk_downloads_point_at_deleted_release_no_published_release_2026-12-21`
- P1 o `selfhosted_method_overload_runs_last_definition_2026-12-23`

### O2

- P2 o `BUG-NATIVE-RESULT-CHAR-UNWRAP-20261017`
- P2 o `bug_add_rc78_ignores_flags_2026-12-23`
- P2 o `compiler_product_set_aside_by_merge_rollback_never_relanded_2026-12-22`
- P2 o `credentials_from_clock_or_source_text_2026-12-23`
- P2 o `f32_unsuffixed_literal_width_interp_vs_compiled_2026-12-22`
- P2 o `fn_self_mutation_migration_2026-12-14`
- P2 o `hosted_wm_glyph_oracle_uncalibratable_2026-08-01`
- P2 o `llvm_backend_specs_hidden_failures_2026-12-22`
- P2 o `llvm_optional_narrow_slot_keeps_wide_2026-12-22`
- P2 o `native_build_missing_default_plugins_root_2026-12-23`
- P2 o `native_primitive_to_i64_ufcs_collision_2026-07-24`
- P2 o `native_u8_array_repeat_literal_word_per_element_2026-12-23`
- P2 o `nil_return_non_optional_deferred_2026-10-31`
- P2 o `option_narrow_trait_field_assign_empty_owner_2026-11-29`
- P2 o `panic_exit_hangs_while_thread_reads_stdin_2026-12-23`
- P2 o `privspawn_text_arguments_refused_in_compiled_code_2026-12-23`
- P2 o `process_run_reads_child_output_without_limit_2026-12-23`
- P2 o `prores_cuda_aot_preflight_no_receipt_2026-12-22`
- P2 o `rc_releases_without_linux_x86_64_package_2026-12-23`
- P2 o `release_compiler_spec_failures_without_record_2026-12-23`
- P2 o `resource_decl_and_sffi_attribute_not_parsed_2026-08-07`
- P2 o `retained_manual_system_link_old_seed_abi_2026_10_25`
- P2 o `scv_identity_correction_not_atomic_2026-12-22`
- P2 o `seed_arm_debug_spy_acceptance_native_build_lane_2026-12-16`
- P2 o `seed_interp_mkdirat_extern_missing_2026-12-23`
- P2 o `seed_native_module_alias_constructor_2026-12-22`
- P2 o `seed_placeholder_nested_call_in_interpolation_2026-12-23`
- P2 o `seed_runtime_cache_misses_most_headers_2026-12-23`
- P2 o `specs_assert_against_nonexistent_product_paths_2026-08-10`
- P2 o `thor_linux_aarch64_container_and_ssh_lanes_blocked_2026-12-19`
- P2 o `vacuous_spec_corpus_census_and_inert_assertion_forms_2026-08-02`
- P2 o `vhdl_backend_specs_eight_failures_after_mirstatic_field_2026-12-22`
- P3 o `architecture_rule_audit_2026-08-10`
- P3 o `arity_census_reaudit_declaration_side_defects_2026-08-04`
- P3 o `check_script_wiring_orphans_2026-08-01`
- P3 o `check_scripts_vacuity_census_2026-08-17`
- P3 o `cli_depgraph_routed_to_missing_app_2026-12-22`
- P3 o `compiler_semantic_cache_weakness_audit_2026-09-01`
- P3 o `fake_gate_audit_2026-08-11`
- P3 o `file_handle_no_follow_writable_open_missing_2026-12-22`
- P3 o `formal_verification_2_0_execution_linkage_and_test_runtime`
- P3 o `full_cli_static_fast_path_link_closure_2026-09-03`
- P3 o `gate_oracle_soundness_census_2026-08-11`
- P3 o `hand_written_constant_time_loops_2026-12-23`
- P3 o `inline_lambda_assignment_body_error_node_2026-12-22`
- P3 o `item07_containers_ac05_ac07_ac08_unimplemented_2026-12-19`
- P3 o `jit_interpreter_keys_compiled_code_by_bare_name_2026-12-22`
- P3 o `jit_interpreter_spec_any_signature_example_fails_2026-12-22`
- P3 o `linux_riscv32_hosted_unsupported_2026-11-20`
- P3 o `llvm_function_operators_call_missing_runtime_2026-12-22`
- P3 o `lsp_tree_handlers_unreached_undeclared_types_2026-12-23`
- P3 o `native_build_fixed_cost_floor_hides_incrementality_2026-08-08`
- P3 o `native_build_interpreted_worker_rss_blowup_2026-08-18`
- P3 o `native_build_per_file_driver_overhead_2026-08-21`
- P3 o `native_erased_by_name_method_dispatch_absent_2026-08-18`
- P3 o `native_untyped_return_fn_drops_tail_value_2026-09-13`
- P3 o `preexisting_main_gate_debt_blocking_all_prs_2026-08-31`
- P3 o `private_import_visibility_remainder_1312_pairs_2026-11-13`
- P3 o `quick_runner_and_run_new_tests_cannot_start_2026-12-23`
- P3 o `resolve_methods_never_runs_on_real_compile_path_2026-09-01`
- P3 o `riscv_gen2_qualification_receipt_authority_2026-08-12`
- P3 o `scv_distributed_textual_db_missing_production_boundaries_2026-09-13`
- P3 o `scv_fallback_parser_version_not_bumped_after_tail_node_fix_2026-12-19`
- P3 o `scv_fallback_spec_premise_stale_after_auto_cold_init_2026-12-19`
- P3 o `scv_identity_ids_repeat_after_restore_2026-12-22`
- P3 o `scv_snapshot_exit_1_though_recorded_2026-12-22`
- P3 o `seed_extern_drift_test_five_unregistered_2026-12-23`
- P3 o `seed_interpolation_reads_int_dict_literal_as_format_2026-12-22`
- P3 o `seed_jit_option_wrapper_per_call_not_released_2026-12-22`
- P3 o `seed_unreachable_format_spec_code_2026-12-23`
- P3 o `simple_frontend_profile_runtime_unavailable_2026-09-03`
- P3 o `simple_web_html_layout_renderer_layout_paint_coverage_gap_2026-08-07`
- P3 o `spipe005_residual_assertion_free_examples_2026-08-01`
- P3 o `squashed_snapshot_e274cd33719_gutted_81_files_2026-09-07`
- P3 o `stale_snapshot_clobber_4edef8fab8e_2026-08-26`
- P3 o `status_zero_callers_left_alone_2026-12-23`
- P3 o `std_init_bare_export_of_reexported_name_unbound_2026-12-22`
- P3 o `string_interp_malformed_brace_warning_to_error_2026-11-09`
- P3 o `table_aes_remaining_in_c_runtime_2026-12-23`
- P3 o `theme_snapshot_catalog_review_hard_stop_2026-07-27`
- P3 o `tiny_ui_web_wm_integration_blockers_2026-08-14`
- P3 o `undefined_import_called_exits_zero_2026-08-17`
- P3 o `use_list_names_never_checked_2026-08-04`
- P3 o `verification_layer_orphans_and_dangling_refs_2026-08-02`
- P3 o `wm_native_regression_gate_blocked_2026-07-29`
- P3 o `wp18_taclebench_import_blocked_by_network_fetch_2026-08-07`

### Q1

- P1 v `llvm_import_path_mangling_os_prefix_mismatch_2026-06-15`
- P1 v `seed_emit_object_superlinear_hang_large_module_2026-07-20`
- P1 v `self_hosted_simpleos_target_native_build_crash_2026-07-11`
- P1 v `simpleos_32bit_multi_argument_call_width_mismatch_2026-12-23`
- P1 v `simpleos_32bit_text_replace_needs_division_helper_2026-12-23`
- P1 v `simpleos_x86_32_fs_exec_entry_did_not_build_2026-12-23`
- P1 v `simpleos_x86_64_self_hosted_kernel_link_refused_2026-12-23`
- P2 v `aes_gcm_encrypt_length_unchecked_and_rewound_hardening_2026-11-13`
- P2 v `f27_manual_continuation_riscv_formal_overlay_workaround_2026-11-22`
- P2 v `freestanding_text_local_recompare_flips_material_admission_2026-08-10`
- P2 v `gui_web_2d_retained_metal_simd_wm_perf_evidence_gap_2026-07-06`
- P2 v `layoutglyph_struct_array_i64_field_tag_shift_readback_2026-07-20`
- P2 v `native_tuple_spill_clobber_across_call_2026-07-19`
- P2 v `nvme_rv32_firmware_build_timeout_2026-07-05`
- P2 v `sfnt_fvar_option_match_nil_baremetal_2026-08-04`
- P2 v `shim_init_keepalive_function_ptr_cast_breaks_interpreter_2026-08-06`
- P2 v `simpleos_64bit_print_text_reads_address_as_value_2026-12-23`
- P2 v `simpleos_arm64_unwrap_or_self_unwraps_any_enum_2026-12-23`
- P2 v `simpleos_direct_lfb_blend_span_qemu_gate_2026-08-12`
- P2 v `simpleos_simple_web_decode_string_fault_storm_2026-07-12`
- P2 v `simpleos_ssp_codegen_feature_lag_2026-06-28`
- P2 o `simpleos_toolchain_deployment_desktop_boot_blockers_2026-08-14`
- P2 o `simpleos_wm_lane_not_board_runnable_2026-08-08`
- P2 v `simpleos_x64_ssh_live_banner_exchange_timeout_2026-06-29`
- P2 o `simpleos_x86_32_wm_host_seam_runtime_missing_2026-12-23`
- P2 o `sosix_qemu_matrix_remaining_owners_2026-08-14`
- P2 v `vulkan_icd_virtio_and_gpu_probe_report_no_real_device_enumeration_2026-08-11`
- P2 v `wm_glass_qemu_evidence_contract_p1_2026-07-27`
- P3 v `simpleos_shared_codepoint_text_header_not_included_2026-12-23`

### Q2

- P1 v `process_session_enumeration_errors_report_empty_2026_11_15`
- P1 v `smf_aarch64_elf_relocations_dropped_2026-11-13`
- P1 v `stage3_scv_inventory_noncanonical_2026_09_20`
- P2 v `bootstrap_portability_prefix_owner_drift_2026_10_12`
- P2 v `bootstrap_portability_stale_owner_contracts_2026_10_12`

### H1

- P1 v `compiler_cli_native_build_worker_spab_decode_rss_2026-12-17`
- P1 v `core_c_archive_failure_diagnostics_2026_10_12`
- P1 v `hir_phase_rss_slope_retained_bodies_2026-11-19`
- P1 v `hir_worker_prologue_exceeds_internal_timeout_2026-11-20`
- P1 v `llvm_plugin_pipeline_optional_raw_cast_2026-11-09`
- P1 v `nativeall_text_byte_facade_exports_missing_2026_11_07`
- P1 v `per_file_worker_rss_runaway_stage2_producer_2026-12-17`
- P1 v `stage2_cli_build_file_worker_silent_exit_2026-12-06`
- P1 v `stage2_cranelift_codegen_scope_default_off_2026-11-07`
- P1 v `stage2_lexer_snapshot_restore_copy_quadratic_parse_rss_2026-12-20`
- P1 v `stage2_native_build_codegen_worker_sigabrt_no_diagnostic_2026-11-12`
- P1 v `stage2_whole_program_mir_memory_growth_2026-11-01`
- P2 v `native_build_hir_sigsegv_under_20g_cgroup_cuda_port_closure_2026-11-22`
- P2 v `native_doctest_route_rejects_declaration_only_and_main_examples_2026-11-12`
- P2 v `ssa_write_count_quadratic_scan_2026_10_25`
- P2 v `stage2_frontend_smoke_wall_time_120_180s_on_24gb_host_2026-11-17`
- P2 v `stage2_hir_unresolved_reexport_chase_130s_per_module_2026-12-16`
- P2 v `stage2_matrix_cg_modules_managed_tool_projection_invalid_2026_10_20`
- P2 v `stage2_method_calls_literals_300s_timeout_2026-11-08`
- P2 v `stage2_parse_shard_segv_named_type_find_2026-11-13`
- P3 v `stage2_admission_source_quiescence_unsatisfiable_in_shared_tree_2026-08-31`
- P3 v `stage2_capsule_source_identity_is_sha256_of_empty_2026-09-13`

### X1

- P0 v `stage3_current_source_hir_rss_termination_2026_08_14`
- P0 v `stage3_macos_full_graph_hir_sigsegv_2026_09_21`
- P1 v `BUG-STAGE3-RESUME-SOURCE-POLICY-20261011`
- P1 v `bootstrap_scv_literal_brace_source_identity_2026_10_12`
- P1 v `cache_authority_fixture_roots_nonportable_2026_12_01`
- P1 v `ci_stage2_native_build_one_file_fails_windows_msvc_and_linux_2026-12-21`
- P1 v `mir_builder_take_window_whole_copy_superlinear_lowering_rss_2026-12-20`
- P1 v `nativeall_process_capture_tuple_provider_missing_2026_11_06`
- P1 v `os_crypto_native_failures_2026_10_31`
- P1 v `phase2_candidate_native_smokes_access_violation_2026_11_02`
- P1 v `phase2_one_thread_mir_admission_frontend_share_2026-12-15`
- P1 v `release_stage1_native_build_worker_sigsegv_2026_10_20`
- P1 v `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16`
- P1 v `stage2_compiler_cli_build_rss_exceeds_63gib_cap_aarch64_2026-12-19`
- P1 v `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16`
- P1 v `stage2_phase_verification_cannot_bind_target_c_inputs_windows_msvc_2026-12-22`
- P1 v `t32_directory_alias_snapshot_provider_missing_2026_10_12`
- P1 v `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16`
- P1 v `windows_bootstrap_cmp_authority_missing`
- P1 v `windows_core_http_client_unavailable_2026_10_27`
- P1 v `windows_production_dynamic_backend_provider_incomplete_2026-10-05`
- P1 v `windows_stage4_compiler_backfill_capsule_missing_2026-12-15`
- P2 v `2026-10-30_summary_store_byte_paging_spec_timeout_after_value_q_fix`
- P2 v `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout`
- P2 v `armv7_windows_backend_plugin_target_rejected_2026_10_26`
- P2 v `bootstrap_older_compiler_runtime_source_list_skew_2026-12-15`
- P2 v `bug_claim_cross_namespace_lock_recovery_2026_11_29`
- P2 o `char_condition_type_check_staged_2026-11-03`
- P2 o `char_literal_lexer_switch_staged_2026-11-03`
- P2 v `coordinator_per_child_blocking_probe_16ms_round_2026-12-16`
- P2 v `cross_target_link_no_runtime_2026_10_26`
- P2 v `editor_sdl_dock_visual_placement_2026-09-23`
- P2 v `gui_winit_window_not_registered_window_server_2026-07-06`
- P2 v `host_config_stage3_file_workers_zero_refused_2026-12-17`
- P2 v `host_env_wsl_inherits_windows_host_config_2026-12-17`
- P2 v `macos_vulkan_2d_vector_font_empty_batch_native_fault_2026-07-26`
- P2 v `mem_infra_parity_specs_cranelift_arm_demotes_to_interpreter_2026-08-09`
- P2 o `mingw_cross_link_coff_private_fallback_not_primary_symbol_2026-12-21`
- P2 v `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30`
- P2 o `native_build_coordinator_silent_death_before_link_windows_2026-12-14`
- P2 v `stage2_hir_lower_worker_dies_exit_minus1_no_diagnostic_2026-12-16`
- P2 v `stage2_matrix_compiler_cli_build_exceeds_campaign_serial_nm_codegen_2026-12-14`
- P2 v `stage3_native_build_heap_corruption_c0000374_2026_11_08`
- P2 v `stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13`
- P2 v `test_invocation_fixed_setup_cost_caps_every_sweep_2026-08-17`
- P2 v `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07`
- P2 v `trace_seed_interp_refuses_owned_process_v3_2026-11-06`
- P2 v `trace_seed_lacks_owned_process_v3_adapter_2026-11-06`
- P2 v `windows_bootstrap_failure_bundle_collects_zero_files_2026-12-21`
- P2 v `windows_p4_scv_admission_compiler_import_rss_2026_11_30`
- P2 v `windows_scv_inventory_cold_init_memory_2026-11-07`
- P2 v `windows_stage_runnable_pe_admission_2026-11-07`
- P3 v `bootstrap_macos_blocked_seed_compile_and_linux_only_stage3_authority_2026-09-06`
- P3 v `compatibility_aliases_retained_unreachable_targets_2026-07-19`
- P3 v `compiler_lib_order_flakes_condvar_snapshot_discriminants_2026-12-13`
- P3 v `gui_renderdoc_feature_coverage_spec_daemon_timeout_2026-06-28`
- P3 v `hir_worker_12gb_rss_and_silent_kb_override_2026-12-13`
- P3 o `macos_full_cli_gui_admission_process_proof_2026-07-27`
- P3 v `mem_guard_owner_attribution_trap_report_missing_2026-08-05`
- P3 o `native_build_tiny_probe_compile_hang_900s_2026-12-13`
- P3 v `self_hosted_symbol_table_hirtype_garbage_at_rest_2026-08-31`
- P3 v `spm_windows_sdk_install_path_msvc_abi_gaps_2026-12-21`
- P3 v `stage3_selfhost_zerokind_compile_specialized_template_release_macos_2026-09-05`
- P3 v `std_bcrypt_hash_always_2a_prefix_2026-12-15`
- P3 v `web_css_package_authority_adapter_2026-07-27`
- P3 v `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01`
- P3 v `wm_scene_web_lane_layout_scrambled_2026-07-03`

### R0

- P3 o `refused_spawn_ignored_by_remaining_callers_2026-12-22`
- P3 o `scv_settlement_no_lazy_fetch_needs_newer_git_2026-12-22`

### S1

- P1 v `fat32_database_atomic_replace_recovery_missing_2026-08-14`
- P1 v `rv64_web_gate_arm64_import_leak_and_storage_2026-06-15`
- P1 o `simpleos_heap_objects_never_released_2026-12-23`
- P1 v `simpleos_scenario_runner_no_selfhosted_binary_deployed_2026-08-06`
- P1 v `simpleos_x86_64_baremetal_link_ud2_fault_symbol_2026-07-17`
- P1 v `wm_guest_css_var_unresolved_blocks_material_admission_2026-08-09`
- P2 v `arm64_efi_real_firmware_lane_unreproducible_and_unified_lane_uses_kernel_2026-08-11`
- P2 v `arm64_qemu_ivshmem_preboot_2026-07-12`
- P2 v `arm64_simpleos_virtio_blk_durable_write_gap_2026-08-14`
- P2 v `comment_cheat_absent_capabilities_2026-08-10`
- P2 o `fs_exec_ring3_fork_unreachable_spawnwait_2026-08-06`
- P2 v `nvme_fw_rv64_direct_build_timeout_2026-07-07`
- P2 o `pure_simple_provider_host_runtime_capsule_link_required_2026-08-14`
- P2 v `rv64_ed25519_alpha_pure_sha512_timeout_2026-06-12`
- P2 v `sci_launcher_policy_projection_owner_api_missing_2026-08-14`
- P2 v `simpleos_arm64_el0_server_syscall_and_virtio_net_gap_2026-08-14`
- P2 v `simpleos_bump_heap_no_free_interactive_session_2026-07-26`
- P2 v `simpleos_harden_probe_build_target_2026-06-28`
- P2 o `simpleos_in_guest_toolchain_execution`
- P2 v `simpleos_qemu_virtio_serial_host_gpu_transport_2026-07-30`
- P2 v `simpleos_wm_gate_provenance_reject_after_boot_chain_fixes_2026-08-04`
- P2 v `simpleos_x86_64_wm_ipc_port_error14_2026-12-21`
- P2 v `tls_signature_positive_verification_blockers_2026-06-06`
- P3 v `arm32_qemu_release_lineage_and_nonce_gap_2026-08-11`
- P3 o `arm64_desktop_engine2d_media_chain_blockers_2026-09-01`
- P3 o `arm64_wm_vulkan_real_firmware_lane_blocked_2026-09-01`
- P3 o `baremetal_i686_no_real_firmware_boot_lane_2026-11-16`
- P3 o `direct_abi_syscall_enforcement_coverage_2026-08-11`
- P3 o `ipc_wire_canonical_recv_abi_never_landed_2026-09-06`
- P3 v `multiarch_boot_evidence_never_produced_2026-08-04`
- P3 o `pid1_target_service_manager_missing_2026-08-11`
- P3 v `riscv64_qemu_release_lineage_and_nonce_gap_2026-08-11`
- P3 v `simpleos_arm64_qmp_input_transport_missing_2026-07-24`
- P3 o `simpleos_artifact_manifest_signer_safe_io_zeroization_blockers_2026-08-24`
- P3 o `simpleos_checksum_target_artifact_admission_gap_2026-08-20`
- P3 v `simpleos_combined_server_qemu_gate_stale_auth_toolchain_2026-08-21`
- P3 o `simpleos_cpu_interrupt_quiescence_arch_adapter_blocker_2026-08-24`
- P3 o `simpleos_dbd_dbfs_tls_auth_gap_2026-08-20`
- P3 o `simpleos_evidence_cryptographic_admission_gap_2026-08-20`
- P3 o `simpleos_fat32_transactional_mount_owner_blocked_2026-08-24`
- P3 v `simpleos_harness_silent_native_build_2026-07-26`
- P3 o `simpleos_native_performance_campaign_runtime_admission_blocked_2026-08-20`
- P3 o `simpleos_process_tool_target_artifact_admission_gap_2026-08-20`
- P3 o `simpleos_server_exit_cleanup_integration_blocker_2026-08-24`
- P3 o `simpleos_sftp_vfs_live_path_unavailable_2026-08-21`
- P3 o `simpleos_syscall_mount_table_bypass_2026-08-24`
- P3 o `simpleos_target_native_image_continuity_2026-08-20`
- P3 o `simpleos_text_tool_target_artifact_admission_gap_2026-08-20`
- P3 o `simpleos_wm_4k_footprint_exceeds_heap_window_2026-07-14`
- P3 o `simpleos_wm_render_lanes_blocked_on_pure_simple_bin_2026-08-19`
- P3 o `simpleos_x86_64_wm_rt_string_concat_heap_growth_2026-12-22`
- P3 o `sosix_owned_ipc_v1_continuation_and_cross_arch_reachability_2026-08-11`
- P3 v `sosix_qemu_external_host_admission_and_collector_gaps_2026-08-11`
- P3 o `sosix_vfs_ipc_receive_abi_mismatch_2026-08-11`
- P3 o `virtio_map_bar_capability_authority_2026-08-02`
- P3 v `wm_scene_css_render_perf`
- P3 v `wm_taskbar_pin_persistence_transaction_2026-07-29`
- P3 v `x86_32_qemu_release_lineage_nonce_and_clean_source_gap_2026-08-11`
- P3 v `x86_64_qemu_release_lineage_nonce_and_clean_source_gap_2026-08-11`

### S2

- P3 v `caret_launch_plan_live_probe_no_deadline_2026-12-16` (simple-caret-suite)
- P3 o `cs_orchestrator_register_worker_inventory_sdn_unreachable_2026-12-19` (simple-caret-suite)
- P3 o `cs_client_startup_38s_on_interpreter_seed_2026-12-19` (simple-caret-suite)
- P2 v `llm_caret_native_closure_admission_2026-08-11` (simple-caret-suite)
- P3 v `cs_mouse_open_new_session_variants_no_producer_2026-12-16` (simple-caret-suite)
- P2 v `caret_kimi_cli_pane_refused_no_checked_launch_plan_caller_2026-12-12` (simple-caret-suite)
- P2 o `caret_worker_no_controller_identity_plaintext_token_2026-12-16` (simple-caret-suite)
- P2 v `caret_linux_podman_launch_no_session_record_2026-11-30` (simple-caret-suite)
- P2 o `office_native_sheets_render_segv_2026-12-03` (simple-ide)
- P3 o `web_request_port_evidence_authenticity_2026-08-25` (simple-browser)
- P3 o `html_css_full_goal_fixture_render_credit_2026-11-30` (simple-browser)
- P3 o `browser_has_no_vulkan_render_lane_2026-08-15` (simple-browser)

### Excluded: board

- P2 v `kv260_rv32_fabric_uart_not_routed_golden_is_sim_2026-07-25`
- P3 v `rv32_exec_core_no_external_debug_ports_2026-07-22`
- P1 v `starfive_check_deployed_simple_segv_2026-08-15`
- P2 v `x25519mlkem768_neon_rvv_ntt_not_implemented_2026-08-08`
- P3 o `boot_layout_a9_board_blocked_2026-09-19`
- P3 o `board_vulkan_cross_arch_boundary_only_x86_64_proven_2026-08-11` (simple-os)
- P3 o `board_vulkan_no_headless_lavapipe_pixel_dump_binary_2026-08-11` (simple-os)
- P3 v `cmdstream_boundary_no_intel_gpu_on_capture_host_2026-08-11` (simple-os)
- P2 v `kv260_ps_bd_pl_clk0_unreachable_jtag_bringup_2026-07-24` (simple-os)
- P3 o `riscv_fpga_port_bugs` (simple-os)
- P3 o `simpleos_physical_board_bringup_hardware_blocked_2026-08-11` (simple-os)
- P3 o `simpleos_riscv64_nvfs_root_board_blocked_2026-10-03` (simple-os)
- P3 o `simpleos_vulkan_board_gap_venus_is_qemu_only` (simple-os)
- P3 o `starfive_tigard_shifted_tap_ids_2026-08-20` (simple-os)
