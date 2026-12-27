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
