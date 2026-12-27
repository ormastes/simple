# Batch V16 P1 Verification & Closure Evidence (`2026-12-27`, Linux `x86_64`)

- **Base commit (`release/1.0.0`):** `4121e978efed9cf54249a88fcee16de8be62c18b`
- **Stage 3b producer (`P3b-v8`):** `build/p3b-seed-045eb622/simple` (`100M`, built in canonical `--compile-mode=file` from `29ab1c1611`, SHA-256 `045eb622ef26c011bf1b1340944675d91cb91d44fd90ea1918ed8e52a2c320dc`)
- **Host:** `linux_x86_64`

## Summary of Verified Closures (10 P1 bugs)

| Bug ID | Sev | Transition | Unit Spec Evidence (2+ distinct passing specs) |
|--------|-----|-----------|----------------------------------------------|
| `check_token_text_interner_survives_file_scope_teardown_2026-11-07` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/frontend/parse_scratch_scope_owner_spec.spl` (5/5 PASS), `test/01_unit/compiler/frontend/token_intern_owner_lifetime_spec.spl` (6/6 PASS) |
| `deployed_selfhost_env_set_miscompile_segv_2026-07-14` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/backend/env_runtime_abi_lowering_spec.spl` (1/1 PASS), `test/01_unit/compiler/backend/text_extern_abi_ptr_len_registry_spec.spl` (5/5 PASS) |
| `enum_bare_name_collision_registry_2026-08-01` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/interpreter/enum_bare_name_discriminant_owner_spec.spl` (3/3 PASS), `test/01_unit/compiler/interpreter/enum_bare_name_module_preference_spec.spl` (3/3 PASS) |
| `gui_8k_native_renderer_artifact_build_timeout_2026-08-13` | P1 | `verification_pending -> closed` | `test/01_unit/app/wm_compare/backend_measurement_retained_switch_spec.spl` (2/2 PASS), `test/01_unit/lib/gc_async_mut/gpu/browser_engine/large_literal_build_budget_spec.spl` (4/4 PASS) |
| `indexed_char_to_i64_silent_zero_family_2026-08-10` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/hir/char_int_context_spec.spl` (19/19 PASS), `test/01_unit/language/text_index_ruby_semantics_spec.spl` (13/13 PASS) |
| `jit_class_mutation_drop_characterization_2026-07-04` | P1 | `verification_pending -> closed` | `test/01_unit/app/tooling/test_db_compiled_spec.spl` (3/3 PASS), `test/01_unit/compiler/interpreter/class_ref/class_element_reference_spec.spl` (4/4 PASS) |
| `leak_check_missing_canonical_provider_imports_2026_10_12` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/hir/leak_check_import_hygiene_spec.spl` (3/3 PASS), `test/01_unit/compiler/hir/leak_check_source_hir_closure_bound_spec.spl` (2/2 PASS) |
| `mir_dict_read_bare_struct_provenance_2026-11-07` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/50.mir/dict_read_struct_owner_prevention_spec.spl` (3/3 PASS), `test/01_unit/compiler/50.mir/dict_read_struct_owner_provenance_spec.spl` (8/8 PASS) |
| `mir_enum_payload_inline_none_lowered_as_nil_2026-11-10` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/50.mir/enum_payload_inline_none_contexts_spec.spl` (5/5 PASS), `test/01_unit/compiler/50.mir/enum_payload_inline_none_imported_optional_struct_spec.spl` (5/5 PASS) |
| `native_primitive_to_i64_ufcs_collision_2026-07-24` | P1 | `verification_pending -> closed` | `test/01_unit/compiler/35.semantics/primitive_receiver_intrinsic_ufcs_precedence_spec.spl` (6/6 PASS), `test/01_unit/compiler/mir/w10d_enum_receiver_own_methods_spec.spl` (4/4 PASS) |
