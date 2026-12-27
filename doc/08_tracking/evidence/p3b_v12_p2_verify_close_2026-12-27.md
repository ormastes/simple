# Batch V12 P2 Verification & Closure Evidence (`2026-12-27`, Linux `x86_64`)

- **Base commit (`release/1.0.0`):** `268cfdd8f60a6b0c94c8faddc1ac80e1b3adbc68`
- **Stage 3b producer (`P3b-v8`):** `build/p3b-seed-045eb622/simple` (`100M`, built in canonical `--compile-mode=file` from `29ab1c1611`, SHA-256 `045eb622ef26c011bf1b1340944675d91cb91d44fd90ea1918ed8e52a2c320dc`)
- **Host:** `linux_x86_64`

## Summary of Verified Closures (13 P2 bugs)

| Bug ID | Sev | Transition | Unit Spec Evidence (2+ distinct passing specs) |
|--------|-----|-----------|----------------------------------------------|
| `interpreter_eval_access_calls_drifted_duplicate_definitions_2026-08-11` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/interpreter/dict_literal_dispatch_spec.spl` (1/1 PASS), `test/01_unit/compiler/interpreter/option_result_method_dispatch_spec.spl` (7/7 PASS) |
| `jit_method_name_as_callback_gives_wrong_result_2026-12-25` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/seed/seed_jit_method_name_callback_repro_spec.spl` (2/2 PASS), `test/01_unit/compiler/seed/seed_jit_method_name_callback_prevention_spec.spl` (1/1 PASS) |
| `len_bounded_byte_scanners_non_ascii_2026_11_14` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/lint/text_len_byte_offset_nonascii_spec.spl` (4/4 PASS), `test/01_unit/lib/scv/scv_config_utf8_order_spec.spl` (2/2 PASS) |
| `list_count_with_a_value_gives_the_length_2026-12-26` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/backend/list_count_with_value_repro_spec.spl` (3/3 PASS), `test/01_unit/compiler/backend/list_count_with_value_prevention_spec.spl` (6/6 PASS) |
| `mir_default_pad_miss_emits_short_call_silently_2026-12-23` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/50.mir/default_pad_miss_trace_spec.spl` (2/2 PASS), `test/01_unit/compiler/50.mir/default_pad_owner_proven_short_call_spec.spl` (4/4 PASS) |
| `module_variable_with_lambda_initializer_cannot_be_assigned_native_2026-12-24` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/50.mir/module_var_lambda_initializer_assign_spec.spl` (5/5 PASS), `test/01_unit/compiler/hir/reassigned_lambda_variable_interpreter_spec.spl` (8/8 PASS) |
| `mut_number_parameter_not_written_back_2026-12-25` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/seed/seed_mut_number_param_writeback_repro_spec.spl` (2/2 PASS), `test/01_unit/compiler/seed/seed_mut_number_param_writeback_prevention_spec.spl` (2/2 PASS) |
| `native_build_cold_init_admission_wall_386s_2026-11-07` | P2 | `verification_pending -> closed` | `test/01_unit/app/compiler_entrypoint/inventory_root_cache_spec.spl` (4/4 PASS), `test/01_unit/app/compiler_entrypoint/scv_admission_visibility_leak_regression_spec.spl` (3/3 PASS) |
| `native_build_hir_sigsegv_under_20g_cgroup_cuda_port_closure_2026-11-22` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/bootstrap/frontend_registry_transient_owner_spec.spl` (2/2 PASS), `test/01_unit/runtime/transient_untrack_freed_addr_prevention_spec.spl` (3/3 PASS) |
| `native_by_value_array_param_push_copy_retained_2026-12-10` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/50.mir/array_local_overwrite_push_release_spec.spl` (15/15 PASS), `test/01_unit/compiler/50.mir/by_value_array_param_push_overwrite_free_spec.spl` (6/6 PASS) |
| `native_cache_mir_fingerprint_prerequisite_blocked_2026-08-02` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/50.mir/mir_canonical_fingerprint_spec.spl` (6/6 PASS), `test/01_unit/compiler/driver/native_cache_mir_fingerprint_prerequisite_spec.spl` (1/1 PASS) |
| `native_closure_walks_bind_dotted_imports_differently_2026_10_20` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/bootstrap/closure_walk_parity_spec.spl` (3/3 PASS), `test/01_unit/compiler/driver/required_bare_imports_spec.spl` (2/2 PASS) |
| `native_file_worker_refuses_mcdc_streaming_2026-12-24` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/driver/file_worker_mcdc_streaming_repro_spec.spl` (1/1 PASS), `test/01_unit/compiler/driver/file_worker_mcdc_streaming_prevention_spec.spl` (3/3 PASS) |
