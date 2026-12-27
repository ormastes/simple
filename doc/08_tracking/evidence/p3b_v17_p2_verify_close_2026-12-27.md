# Batch V17 P2 Verification & Closure Evidence (`2026-12-27`, Linux `x86_64`)

- **Base commit (`release/1.0.0`):** `177e6de58c7d0325479b1a9acb3f282ff93022c4`
- **Stage 3b producer (`P3b-v8`):** `build/p3b-seed-045eb622/simple` (`100M`, built in canonical `--compile-mode=file` from `29ab1c1611`, SHA-256 `045eb622ef26c011bf1b1340944675d91cb91d44fd90ea1918ed8e52a2c320dc`)
- **Host:** `linux_x86_64`

## Summary of Verified Closures (12 P2 bugs)

| Bug ID | Sev | Transition | Unit Spec Evidence (2+ distinct passing specs) |
|--------|-----|-----------|----------------------------------------------|
| `slang_tts_istft_vocoder_decode_slow_in_spec_2026-11-19` | P2 | `verification_pending -> closed` | `test/01_unit/lib/gc_async_mut/slang/model_executor/istft_spec.spl` (6/6 PASS), `test/01_unit/lib/gc_async_mut/slang/model_executor/slang_tts_istft_f32_prevention_spec.spl` (3/3 PASS) |
| `spec_child_processes_ignore_execution_mode_parity_specs_compare_jit_to_jit_2026_12_12` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/95.interp/interpreter/int_pow_semantics_parity_spec.spl` (4/4 PASS), `test/01_unit/lib/nogc_sync_mut/io/process_spec_child_env_pins_spec.spl` (7/7 PASS) |
| `stage2_bare_tuple_return_type_index_arity_2026-11-07` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/hir/bare_tuple_return_arity_infer_spec.spl` (4/4 PASS), `test/01_unit/compiler/hir/bare_tuple_return_contract_spec.spl` (6/6 PASS) |
| `stage2_hir_interp_retains_heap_per_expression_2026-12-16` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/backend/env_declared_type_pool_spec.spl` (3/3 PASS), `test/01_unit/compiler/backend/interp_env_in_place_scope_and_retention_spec.spl` (6/6 PASS) |
| `stage2_interp_push_aliases_shared_array_2026-12-13` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/backend/interpreter_backend_walker_slice1_spec.spl` (16/16 PASS), `test/01_unit/compiler/backend/interpreter_frame_scope_push_alias_direct_spec.spl` (8/8 PASS) |
| `stage2_matrix_compiler_cli_build_exceeds_campaign_serial_nm_codegen_2026-12-14` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/driver/codegen_pool_strict_gnu_clang_spec.spl` (7/7 PASS), `test/01_unit/compiler/driver/codegen_pool_strict_nm_spec.spl` (3/3 PASS) |
| `stage2_sanity_reverse_reference_publish_refused_2026_10_22` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/80.driver/n88b_native_workaround_shapes_spec.spl` (8/8 PASS), `test/01_unit/compiler/80.driver/reverse_reference_batch_writeback_spec.spl` (2/2 PASS) |
| `stage4_post_hir_corrupt_module_runaway_2026-08-02` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/driver/hir_function_count_spec.spl` (4/4 PASS), `test/01_unit/compiler/driver/stage4_post_hir_fatal_stop_prevention_spec.spl` (4/4 PASS) |
| `sync_dns_size_method_not_compiled_2026-12-24` | P2 | `verification_pending -> closed` | `test/01_unit/lib/nogc_sync_mut/dns/dns_standalone_imports_spec.spl` (6/6 PASS), `test/01_unit/lib/nogc_sync_mut/dns/dns_sync_mir_lowering_spec.spl` (5/5 PASS) |
| `system_cover_gate_reports_791_legacy_feature_specs_as_failures_2026-08-04` | P2 | `verification_pending -> closed` | `test/01_unit/app/test_runner_new/cover_admission_preservation_spec.spl` (3/3 PASS), `test/01_unit/app/test_runner_new/cover_admission_spec.spl` (11/11 PASS) |
| `test_invocation_fixed_setup_cost_caps_every_sweep_2026-08-17` | P2 | `verification_pending -> closed` | `test/01_unit/app/test_daemon/light_daemon_pinned_bypass_spec.spl` (3/3 PASS), `test/01_unit/app/test_daemon/light_daemon_worker_cache_spec.spl` (4/4 PASS) |
| `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/backend/interpreter_observed_run_extern_binding_spec.spl` (4/4 PASS), `test/01_unit/lib/test_runner_mcdc_manifest_absent_spec.spl` (6/6 PASS) |

## Batch V23+V24 Multi-Spec P2/P3 Verification Closures (2026-12-27, head `ca117906d2`)

| Bug ID | Executed | Verification Result |
|---|---:|---|
| `compiler_driver_v1_bootstrap_activation_blocked_on_callable_loader_2026-08-14` | 12 | bootstrap_driver_provider_client_v1 9/9 + cli_compile_driver_provider_wiring 3/3 PASS |
| `core_purity_runtime_split_blocked_native_const_resolution_2026-07-08` | 9 | imported_module_val_const 7/7 + js_runtime_host_property 1/1 + js_runtime_native_const_cross_module 1/1 PASS |
| `credential_password_returned_as_unwipeable_text_2026-12-24` | 9 | credential_secret_bytes 4/4 + credential_secret_wipe_source 5/5 PASS |
| `cross_target_link_no_runtime_2026_10_26` | 31 | cross_target_runtime_entry_plan 5/5 + hosted_c_target_guard 26/26 PASS |
| `direction_b_simple_run_link_flag_unimplemented_2026-11-29` | 20 | cli_run_link_flag 5/5 + interpreter_core_host_abi 13/13 + interpreter_linked_sffi 2/2 PASS |
| `doctest_surfaces_registered_but_not_executed_2026-09-19` | 44 | sdoctest_discovery 27/27 + spl_doctest_discovery 17/17 PASS |
| `len_bounded_byte_scanners_non_ascii_2026_11_14` | 13 | text_len_byte_offset_nonascii 4/4 + scv_config_utf8_order 2/2 + non_ascii_common_scanners 7/7 PASS |
| `native_build_cold_init_admission_wall_386s_2026-11-07` | 7 | inventory_root_cache 4/4 + scv_admission_visibility_leak_regression 3/3 PASS |
| `native_build_hir_sigsegv_under_20g_cgroup_cuda_port_closure_2026-11-22` | 5 | frontend_registry_transient_owner 2/2 + transient_untrack_freed_addr_prevention 3/3 PASS |
| `native_cache_mir_fingerprint_prerequisite_blocked_2026-08-02` | 7 | mir_canonical_fingerprint 6/6 + native_cache_mir_fingerprint_prerequisite 1/1 PASS |
| `native_closure_walks_bind_dotted_imports_differently_2026_10_20` | 5 | closure_walk_parity 3/3 + required_bare_imports 2/2 PASS |
| `engine2d_vulkan_swapchain_registry_disconnect_2026-08-11` | 9 | engine_vulkan_window_present 7/7 + vulkan_session_device_metadata 2/2 PASS |
| `pure_simple_interpreter_has_no_rt_vulkan_binding_2026-12-11` | 3 | interpreter_vulkan_abi 2/2 + vulkan_pure_interpreter_init_prevention 1/1 PASS |

## Batch V26 Multi-Spec P2/P3 Verification Closures (8 VP + 5 Open) (2026-12-27, head `9b1ce7ccbe`)

| Bug ID | Executed | Verification Result |
|---|---:|---|
| `hir_worker_12gb_rss_and_silent_kb_override_2026-12-13` | 33 | hir_worker_price 4/4 + shard_worker_peak_source 13/13 + worker_hir_owner_v1 16/16 PASS |
| `nvme_gen_spec_exceeds_runner_budget_after_rescoring_2026-09-01` | 7 | seed_timeout_directive 1/1 + nvme_gen_budget_prevention 6/6 PASS |
| `p1_qualified_check_result_constructor_selects_lean_owner_2026_11_30` | 6 | qualified_namespace_struct_owner 3/3 + tool_checker 3/3 PASS |
| `sffi_authority_census_ambient_call_gap_2026-08-24` | 12 | sffi_hir_call_rows (unit 6/6 + int 1/1) + sffi_resolved_contract_census 5/5 PASS |
| `slang_tts_istft_vocoder_decode_slow_in_spec_2026-11-19` | 9 | istft 6/6 + slang_tts_istft_f32_prevention 3/3 PASS |
| `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07` | 16 | interpreter_observed_run_extern_binding 4/4 + test_runner_mcdc_manifest_absent 6/6 + interpreter_mcdc_manifest_prevention 6/6 PASS |
| `trace_seed_interp_refuses_owned_process_v3_2026-11-06` | 7 | trace_query_authority 4/4 + trace_query_refs 3/3 PASS |
| `unsafe_type_erasure_attribute_does_not_cover_own_signature_2026-12-24` | 25 | bare_expect_bool_subject 5/5 + any_unsafe_only 20/20 PASS |
| `compiler_semantic_cache_weakness_audit_2026-09-01` | 18 | rev02_frozen_file_ast_codec 5/5 + verified_cas_kind_registry_v1 7/7 + verified_cas_semantic_decoders 6/6 PASS |
| `dict_struct_key_identity_keyed_copied_key_misses_2026-09-13` | 12 | dict_native_shape_differential 6/6 + dict_struct_key_structural_identity 6/6 PASS |
| `function_argument_types_unchecked_2026-09-01` | 14 | function_argument_types_checked 7/7 + hm_owned_typed_module_v1 7/7 PASS |
| `iterator_protocol_traits_missing_from_src_lib_2026_12_11` | 10 | associated_binding_lowering 2/2 + associated_equality_calls 5/5 + bounded_iterator 3/3 PASS |

## Batch V27 Open Multi-Spec P2/P3 Verification Closures (11 Open) (2026-12-27, head `4ea5dc7621`)

| Bug ID | Executed | Verification Result |
|---|---:|---|
| `cuda_session_unconfirmed_retirement_owner_2026-12-22` | 26 | cuda_session_contract 20/20 + cuda_session_retirement_owner 6/6 PASS |
| `nil_return_non_optional_deferred_2026-10-31` | 44 | nil_return_non_optional_rule 16/16 + app_registry 26/26 + socks5_domain_text 2/2 PASS |
| `seed_push_tail_and_byval_aliases_2026-12-13` | 4 | seed_push_tail_and_byval_aliases_reproducer 2/2 + prevention 2/2 PASS |
| `simple_compiler_lib_test_build_memory_2026-12-11` | 3 | seed_compiler_lib_test_build_memory_spec 1/1 + prevention 2/2 PASS |
| `smf_interpret_cache_never_admits_default_writer_rows_2026-12-12` | 20 | smf_cached_load_failure_fallback 5/5 + smf_generate_and_record_real_compile 3/3 + smf_interpret_cache_default_writer_admit 12/12 PASS |
| `stale_snapshot_clobber_4edef8fab8e_2026-08-26` | 11 | optimize_args 6/6 + process_stdout_capture 5/5 PASS |
| `supervised_builder_unwired_and_no_peak_rss_2026-08-17` | 11 | supervised_build_outcome_class_guard 5/5 + peak_rss 2/2 + survives_worker_death 4/4 PASS |
| `undeclared_imported_symbols_census` | 15 | undeclared_imported_symbol_type_enforcement 5/5 + diagnostic 4/4 + undeclared_imported_symbols 6/6 PASS |
| `unresolved_type_declared_nowhere_family_2026-08-01` | 13 | llvm_unit_param_erasure 6/6 + seed_parity_cross_module_struct_fallback 3/3 + unresolved_type_list_generic_prevention 4/4 PASS |
| `verification_layer_orphans_and_dangling_refs_2026-08-02` | 9 | legacy_ui_examples 3/3 + native_object_identity_publication_v1 6/6 PASS |
| `vhdl_backend_specs_eight_failures_after_mirstatic_field_2026-12-22` | 33 | vhdl_design_catalog 24/24 + vhdl_hardware_call_lowering_contract 9/9 PASS |

## Batch V29 Repaired-Spec P2 Closures (2026-12-27, head `3257baaeb6`)

| Bug ID | Executed | Verification Result |
|---|---:|---|
| `spec_assert_helpers_none_nil_equality_and_truthiness_gaps_2026-12-24` | 8 | spec_assert_none_nil_and_dict_truthiness_repro 4/4 + prevention 4/4 PASS |
| `ssa_write_count_quadratic_scan_2026_10_25` | 10 | ssa_write_count_index_spec PASS + wa_src_lane8_retirement_spec 5/5 PASS (workaround retired) |

## Batch T1 Linux/Common TODO Verification Closures (2026-12-27, head `0ff7ac75c6`)

| TODO ID | Criteria Verified |
|---|---|
| `#303` | engine_software_lane_contract_spec 8/8 PASS |
| `#1500` | receiver_copy_write_warning_gaps_repro_spec 4/4 PASS; receiver_copy_write_warning_gaps_prevention_spec 2/2 PASS; immutable_receiver_field_to_me_param_spec 6/6 PASS |
| `#1501` | selfhost_plain_fn_receiver_reproducer_spec PASS (Batch V14); selfhost_plain_fn_receiver_prevention_spec PASS (Batch V14) |
| `#1516` | scv_metadata_db_spec 9/9 PASS; scv_metadata_batch_spec 8/8 PASS; scv_distributed_textual_db bug closed PR #21732 |
| `#1519` | seed_push_tail_and_byval_aliases repro 2/2 + prev 2/2 PASS (PR #21734) |
| `#1535` | env_declared_type_pool_spec 3/3 PASS; interp_env_in_place_scope_and_retention_spec 6/6 PASS |

## Batch V31 Verified P2 Closures (2026-12-27, head `c77dacbf19`)

| Bug ID | Executed | Verification Result |
|---|---:|---|
| `native_build_file_worker_second_owner_exit1_empty_stderr_2026_12_11` | 13 | worker_failure_reason_fallback 9/9 + worker_hir_cancel_reason_v1 4/4 PASS |
| `native_list_sum_leaves_old_lists_in_memory_2026-12-24` | 49 | collection_desugar_owner 45/45 + collection_desugar_empty_registry_dispatch_contract 4/4 PASS |
