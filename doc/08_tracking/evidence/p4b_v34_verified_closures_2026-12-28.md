# P4b Verified Closures — Batch V34 (2026-12-28, Linux x86_64)

- **Host:** Linux `x86_64`
- **Verified source SHA (release/1.0.0):** `fa5bf2520126d435666ad0be0d6eb0e57e519441` (and bootstrap tree `903f4d0145` containing `43bdb49edb` `mir_data.spl` fix)
- **Refreshed Stage 4a (`simple-debug`, `--compile-mode=file`, default checkpoint interval):** `sha256=39d35631a6334059c68cd28314a25c418d5d27da346c01d123d975e3c702f561` (114,781,744 bytes, `G-P4A-DYN-SPY-SANITY` PASS)
- **Refreshed Stage 4b (`simple` release, `--compile-mode=file`, default checkpoint interval):** `sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1` (54,234,432 bytes, `--version` `Simple v1.0.0-rc.1`, `SIMPLE_MEMORY_LIMIT_MB=1` rc=137, Hello ELF PASS, `check-simple-core-runtime-smoke.shs` 8/8 smoke binaries PASS)
- **Fresh bootstrap Rust seed (`fa5bf25201`):** `sha256=b98193d7bddbb3a1f789f33fb84ad66a84993aef6e1d8039a38a49ba3d811916`

## Verified Bugs Closed in Batch V34 (19)

| Bug ID | Severity | P4b Stage 4 / Unit Verification Evidence |
|---|---|---|
| `stage3_numeric_interpolation_slot_corruption_2026-08-13` | P1 | `numeric_interpolation_abi_spec.spl` 6/6 PASS; `native_numeric_interpolation_abi_probe.spl` LLVM + Cranelift build=0 run=0 on P4b; full P4b Stage 4 self-host |
| `stage3_lookup_or_invalid_returns_unrelated_symbol_id_2026-08-18` | P1 | `payload_binding_contest_names_agree_source_spec.spl` 5/5 PASS; `check-hir-symbol-table-module-reset.shs` 9/9 PASS; `nested_enum_field_owner/main.spl` LLVM + Cranelift PASS (`NESTED_ENUM_FIELD_OWNER_PASS`) on P4b; full P4b Stage 4 self-host |
| `backend_interpreter_symbol_type_unresolved_monomorphize_2026-08-11` | P2 | `hir_symbol_alias_owner_collision_spec.spl` 4/4 PASS; full Stage 4 P4b `native-build` compiled `src/compiler/70.backend/backend/interpreter.spl` with 0 errors |
| `selfhosted_llvm_float_cast_undefined_out_of_range_2026-12-26` | P2 | `llvm_float_unsigned_cast_spec.spl` 12/12 PASS; `test/fixtures/native/float_cast_every_width/main.spl` compiled by P4b (`--backend llvm --opt-level=aggressive`) matched all 28/28 expected lines byte-for-byte |
| `native_if_val_u64_list_read_signed_2026-12-24` | P2 | `if_val_u64_list_read_unsigned_spec.spl` 6/6 PASS; `if_val_u64_list_read_signed.spl` LLVM + Cranelift PASS (`18446744073709551615 true`) on P4b |
| `selfhosted_compile_native_c_route_fails_empty_2026-12-23` | P2 | `compile_native_backend_route_spec.spl` 6/6 PASS; P4b `compile --native plain_main.spl` rc=0 (`hi`) + LLVM & Cranelift native-build PASS |
| `selfhosted_inprocess_llvm_compile_defines_main_twice_2026-12-23` | P2 | `layout_phase_link_order_spec.spl` 21/21 PASS; P4b `compile --backend=llvm --layout-optimize stage2_struct_push.spl` rc=0 (`a`) |
| `native_build_link_receipt_never_hits_2026-12-23` | P3 | `native_link_receipt_temp_output_spec.spl` 2/2 PASS; `native_link_receipt_input_stability_spec.spl` 4/4 PASS; P4b `SIMPLE_LINK_RECEIPT=1` double build wrote exact `bin.link-receipt` (0 `.tmp` receipts) and hit `[MBH-NFR-002] admission=hit ... link=0` on run 2 |
| `selfhosted_interp_generic_narrow_result_keeps_wide_2026-12-24` | P2 | `interpreter_generic_narrow_prevention_spec.spl` 6/6 PASS; P4b `run test/fixtures/repro/vpclean_r2d/generic_narrow_sum.spl` rc=0 (`464 200 44`) |
| `selfhosted_interpreter_refuses_tuple_dict_key_2026-12-24` | P2 | `interpreter_tuple_dict_key_spec.spl` 8/8 PASS; P4b `run test/fixtures/compiler/tuple_equality/tuple_dict_keys.spl` rc=0 (`array 3 4 -1 lifetime 0 0 0 true equal true true`) |
| `selfhosted_parser_refuses_tag_after_spec_name_2026-12-24` | P2 | P4b `run test/fixtures/repro/vpclean_r2d/tagged_example.spl` rc=0 (`1 total, 1 passed, 0 failed`) |
| `inline_asm_new_always_x86_64_2026-12-23` | P3 | `inline_asm_helper_registers_prevention_spec.spl` 4/4 PASS; `inline_asm_helper_arch_spec.spl` 4/4 PASS both under seed and directly via P4b `run` |
| `docstring_text_built_on_every_call_2026-12-24` | P2 | `discarded_docstring_omitted_spec.spl` 4/4 PASS; `module_docstring_synthetic_main_guard_spec.spl` 2/2 PASS; P4b native LLVM binary emitted `0` occurrences of docstring literal (`out=7`) |
| `u64_list_plus_list_of_other_type_accepted_2026-12-24` | P2 | `array_concat_incompatible_default_gate_spec.spl` 4/4 PASS; P4b native LLVM build rejected `[u64] + [text]` with `E-TYPE-ARRAY-CONCAT` |
| `text_from_bytes_has_no_native_lowering_2026-12-26` | P2 | `text_from_bytes_lowering_spec.spl` 7/7 PASS; P4b native LLVM + Cranelift `text.from_bytes([72u8, 105u8, 33u8])` build=0 run=0 (`Hi!`) |
| `placeholder_without_enclosing_argument_unclear_error_2026-12-24` | P3 | `unbound_placeholder_diagnostic_spec.spl` 5/5 PASS; `placeholder_untyped_places_prevention_spec.spl` 3/3 PASS; P4b native LLVM build emitted `[E-HIR-PLACEHOLDER-002]` |
| `cranelift_f32_value_demoted_again_verifier_error_2026-12-25` | P2 | `cranelift_f32_int_literal_repro_spec.spl` 1/1 PASS; `cranelift_f32_int_literal_prevention_spec.spl` 2/2 PASS; P4b `--backend cranelift --emit-object` compiled all 3 `int_literal_float_slot/{branches,entries,vars}.spl` with 0 verifier errors |
| `ctor_spread_counts_as_argument_in_class_scan_2026-12-24` | P2 | `ctor_omitted_field_class_prescan_spec.spl` 7/7 PASS; `ctor_omitted_field_read_native_spec.spl` 3/3 PASS; P4b native LLVM + Cranelift spread/generic ctor probe build=0 run=0 (`109 ok`) |
| `ctor_type_parameter_field_class_in_scan_2026-12-24` | P2 | `ctor_omitted_field_class_prescan_spec.spl` 7/7 PASS; `ctor_omitted_field_read_native_spec.spl` 3/3 PASS; P4b native LLVM + Cranelift spread/generic ctor probe build=0 run=0 (`109 ok`) |
