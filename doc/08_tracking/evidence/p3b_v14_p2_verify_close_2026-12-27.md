# Batch V14 P2 Verification & Closure Evidence (`2026-12-27`, Linux `x86_64`)

- **Base commit (`release/1.0.0`):** `8046d0abdf6a6aa31893d06f4340a40b2a160f69`
- **Stage 3b producer (`P3b-v8`):** `build/p3b-seed-045eb622/simple` (`100M`, built in canonical `--compile-mode=file` from `29ab1c1611`, SHA-256 `045eb622ef26c011bf1b1340944675d91cb91d44fd90ea1918ed8e52a2c320dc`)
- **Host:** `linux_x86_64`

## Summary of Verified Closures (14 P2 bugs)

| Bug ID | Sev | Transition | Unit Spec Evidence (2+ distinct passing specs) |
|--------|-----|-----------|----------------------------------------------|
| `native_test_wrapper_filename_name_max_2026_11_08` | P2 | `verification_pending -> closed` | `test/01_unit/lib/nogc_sync_mut/test_runner/temp_path_uniqueness_contract_spec.spl` (9/9 PASS), `test/01_unit/lib/nogc_sync_mut/test_runner/temporary_artifact_filename_spec.spl` (3/3 PASS) |
| `native_zero_arg_method_receiver_not_marshalled_2026-07-19` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/50.mir/zero_arg_method_receiver_operand_spec.spl` (5/5 PASS), `test/01_unit/compiler/70.backend/zero_arg_receiver_backend_spec.spl` (4/4 PASS) |
| `p1_qualified_check_result_constructor_selects_lean_owner_2026_11_30` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/interpreter/qualified_namespace_struct_owner_spec.spl` (3/3 PASS), `test/01_unit/compiler/verification/tool_checker_spec.spl` (3/3 PASS) |
| `private_function_of_unimported_name_callable_2026-12-24` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/hir/private_unimported_underscore_fn_denied_spec.spl` (7/7 PASS), `test/01_unit/compiler/hir/selective_import_unlisted_warning_spec.spl` (10/10 PASS) |
| `pure_parser_const_generic_params_no_hir_typecheck_2026_12_11` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/frontend/generic_bound_transport_spec.spl` (21/21 PASS), `test/01_unit/compiler/hir/const_generic_param_fail_closed_spec.spl` (4/4 PASS) |
| `resource_borrow_pinning_not_enforced_2026-08-07` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/resource/foreign_call_borrow_origin_spec.spl` (8/8 PASS), `test/01_unit/compiler/resource/resource_borrow_pinning_prevention_spec.spl` (2/2 PASS) |
| `schema_exact_binding_admits_implicit_any_erasure_2026-11-07` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/hir/data_schema_concrete_binding_prevention_spec.spl` (3/3 PASS), `test/01_unit/compiler/hir/data_schema_unbound_name_erasure_prevention_spec.spl` (3/3 PASS) |
| `seed_interp_local_to_i64_unwrap_shifts_by_tag_2026_11_09` | P2 | `verification_pending -> closed` | `test/01_unit/bugs/raw_int_force_unwrap_tag_shift_spec.spl` (3/3 PASS), `test/01_unit/lib/scv/compile_snapshot_retention_spec.spl` (9/9 PASS) |
| `selfhost_plain_fn_receiver_not_value_copy_2026-12-15` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/backend/seed_me_writeback_followups_spec.spl` (39/39 PASS), `test/01_unit/compiler/backend/selfhost_plain_fn_receiver_prevention_spec.spl` (6/6 PASS) |
| `selfhosted_interp_array_set_fill_span_keep_wide_value_2026-12-25` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/backend/interpreter_array_fill_sort_by_spec.spl` (14/14 PASS), `test/01_unit/compiler/backend/interpreter_generic_narrow_prevention_spec.spl` (6/6 PASS) |
| `selfhosted_interp_u64_above_i63_prints_and_floats_signed_2026-12-23` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/mir/interp_u64_print_float_spec.spl` (4/4 PASS), `test/01_unit/compiler/mir/u64_unsigned_ordering_spec.spl` (15/15 PASS) |
| `text_literal_prints_the_name_in_braces_2026-12-23` | P2 | `verification_pending -> closed` | `test/01_unit/app/ffi_gen/generated_rust_braces_spec.spl` (14/14 PASS), `test/01_unit/app/ffi_gen/module_gen_spec.spl` (1/1 PASS) |
| `type_check_return_of_optional_in_lambda_uses_outer_function_2026-12-26` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/type_infer/lambda_return_type_spec.spl` (10/10 PASS), `test/01_unit/compiler/type_infer/non_optional_return_optional_payload_spec.spl` (9/9 PASS) |
| `unit_tldr_vanished_decl_only_provider_not_gated_2026-12-23` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/driver/module_tldr_lexical_sections_spec.spl` (11/11 PASS), `test/01_unit/compiler/driver/unit_tldr_decl_only_provider_gate_spec.spl` (2/2 PASS) |
