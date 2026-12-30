# Batch V10 Verification & Closure Evidence (`2026-12-27`, Linux `x86_64`)

- **Base commit (`release/1.0.0`):** `abf0a3ddae97159e81191474a6d5f1762e7ba8d6`
- **Stage 3b producer (`P3b-v8`):** `build/p3b-seed-045eb622/simple` (`100M`, built in canonical `--compile-mode=file` from `29ab1c1611`, SHA-256 `045eb622ef26c011bf1b1340944675d91cb91d44fd90ea1918ed8e52a2c320dc`)
- **Host:** `linux_x86_64`

## Summary of Verified Closures (15 P1 bugs)

| Bug ID | Sev | Transition | Unit Spec Evidence (2+ distinct passing specs) |
|--------|-----|-----------|----------------------------------------------|
| `interpreter_advice_of_other_module_never_runs_2026-12-24` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/interpreter/interpreter_program_advice_spec.spl` (12/12 PASS), `test/01_unit/compiler/backend/imported_module_statements_run_spec.spl` (17/17 PASS) |
| `interpreter_needed_value_behind_statement_2026-12-24` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/backend/imported_module_statements_run_spec.spl` (17/17 PASS), `test/01_unit/compiler/interpreter/interpreter_program_advice_spec.spl` (12/12 PASS) |
| `library_unit_activation_spec_exceeds_6gib_2026-12-12` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/80.driver/library_unit_activation_v1_spec.spl` (16/16 PASS), `test/01_unit/compiler/backend/interpreter_run_abi_set_current_dir_spec.spl` (1/1 PASS) |
| `mcp_server_ctx_tools_retain_store_per_call_2026-12-23` | P1 | `verification_pending -> closed` | `test/01_unit/app/mcp/ctx_index_cache_spec.spl` (7/7 PASS), `test/01_unit/app/mcp/mcp_ctx_cache_scope_reclaim_spec.spl` (2/2 PASS) |
| `native_build_tree_rss_no_default_budget_2026-12-16` | P1 | `verification_pending -> closed` | `test/01_unit/app/cli/shard_tree_default_budget_spec.spl` (12/12 PASS), `test/01_unit/app/cli/shard_tree_nested_grant_spec.spl` (21/21 PASS) |
| `native_dict_get_coalesce_of_present_class_crashes_2026-12-25` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/50.mir/dict_get_coalesce_object_spec.spl` (2/2 PASS), `test/01_unit/compiler/50.mir/dict_get_optional_value_spec.spl` (6/6 PASS) |
| `native_dict_of_bare_floats_get_reads_bits_2026-12-25` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/50.mir/dict_get_optional_value_spec.spl` (6/6 PASS), `test/01_unit/compiler/50.mir/dict_get_coalesce_object_spec.spl` (2/2 PASS) |
| `native_literal_with_list_element_beside_text_2026-12-24` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/mir/w10d_list_elem_beside_text_spec.spl` (1/1 PASS), `test/01_unit/compiler/hir/w10f_untyped_float_list_spec.spl` (4/4 PASS) |
| `native_module_function_value_direct_call_does_not_build_2026-12-25` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/mir/w10d_module_fn_value_direct_call_spec.spl` (3/3 PASS), `test/01_unit/compiler/mir/module_value_slot_native_spec.spl` (10/10 PASS) |
| `native_module_value_named_after_another_reads_it_live_2026-12-24` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/mir/module_value_slot_native_spec.spl` (10/10 PASS), `test/01_unit/compiler/backend/imported_module_statements_run_spec.spl` (17/17 PASS) |
| `native_optional_element_other_reads_tagged_2026-12-23` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/mir/optional_elements_other_values_native_prevention_spec.spl` (2/2 PASS), `test/01_unit/compiler/mir/optional_plain_slot_kinds_native_prevention_spec.spl` (3/3 PASS) |
| `native_optional_in_plain_slot_stores_address_2026-12-23` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/mir/optional_plain_slot_native_repro_spec.spl` (1/1 PASS), `test/01_unit/compiler/mir/optional_plain_slot_kinds_native_prevention_spec.spl` (3/3 PASS) |
| `native_optional_payload_of_result_reads_address_2026-12-25` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/mir/option_payload_places_native_spec.spl` (17/17 PASS), `test/01_unit/compiler/mir/optional_plain_slot_kinds_native_prevention_spec.spl` (3/3 PASS) |
| `native_untyped_generic_argument_declared_option_equals_plain_false_2026-12-25` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/mir/c12b_option_generic_eq_spec.spl` (2/2 PASS), `test/01_unit/compiler/mir/option_payload_places_native_spec.spl` (17/17 PASS) |
| `native_untyped_list_beside_integer_list_reads_near_zero_2026-12-25` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/hir/w10f_untyped_float_list_spec.spl` (4/4 PASS), `test/01_unit/compiler/mir/w10d_list_elem_beside_text_spec.spl` (1/1 PASS) |
