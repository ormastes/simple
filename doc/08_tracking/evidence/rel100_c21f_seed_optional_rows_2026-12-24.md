# Rows about optional values in the Rust seed, 24 December 2026

Host: linux aarch64. Seed e25b17ac2688 (e25b17ac2688f829b6c542a426fc002416eaf03eb74a33370ee40fc108d06849), release build without LLVM, source 423b7a5ede6f14e1b73c3289b5a42b3fdd55ede7. Before: 21c05364c248 (before #20060) and 7748996fe086 (#20304). Each program is run on the interpreter and the JIT.

## Closed

| row | reproducer | prevention | program, and what is not covered |
|---|---|---|---|
| seed_jit_generic_method_result_not_unboxed | seed_optional_payload_places_spec 7/7 | seed_row_programs_spec 21/21 | genericmethod.  |
| seed_jit_float_some_into_generic_optional | seed_optional_payload_places_spec 7/7 | seed_row_programs_spec 21/21 | someinto.  |
| seed_jit_bool_optional_unwrap_false | seed_optional_payload_places_spec 7/7 | seed_row_programs_spec 21/21 | boolpayload.  |
| seed_jit_empty_bool_accessor | seed_optional_payload_places_spec 7/7 | seed_row_programs_spec 21/21 | boolpayload.  |
| seed_empty_f32_accessor | seed_optional_payload_places_spec 7/7 | seed_row_programs_spec 21/21 | boolpayload. The cranelift native build named in the row was not run. |
| seed_jit_guarded_optional_passed | seed_optional_payload_places_spec 7/7 | seed_row_programs_spec 21/21 | guardedcall. A guarded field and a wider place are still wrong: seed_jit_guarded_optional_field_or_wider_place_2026-12-24. |
| seed_jit_result_coalesce_keeps | seed_optional_payload_places_spec 7/7 | dotq_cross_engine_parity_spec 21/21 | result_default. The program of the row needs uid 0 and was not run; result_default covers plain and optional payloads. |
| seed_result_coalesce_ok_none | seed_optional_payload_places_spec 7/7 | dotq_cross_engine_parity_spec 21/21 | result_default. Decision 25, addition: an absent payload takes the default on both engines. |
| seed_jit_bool_optional_unwrap_or_false | seed_row_programs_spec 21/21 | seed_optional_payload_places_spec 7/7 | bool_payload line 17 (unwraporbool was right before too). Repaired by #20304. |
| seed_jit_float_array_accessor_leaks | seed_optional_payload_places_spec 7/7 | seed_row_programs_spec 21/21 | accessorleak. Repaired by #20304. ?? and unwrap() still keep a box: seed_jit_float_accessor_default_leaks_box_2026-12-24. |

The programs are in test/fixtures/compiler/seed_rows and test/fixtures/compiler/seed_group2/optional_payload.

## Decision 34, count

Places of the full CLI (entry src/app/cli/main.spl, 1837 modules, 0 failed) that give an optional to a plain slot. Tests, examples and library modules outside this closure were not counted.

- src/compiler/20.hir/generated/hir_codec.spl:7114 hc_dec_hir_module: element of `push` is `i64` unguarded
- src/compiler/20.hir/generated/hir_codec.spl:811 hc_dec_driver_manifest_attr: element of `push` is `i64` unguarded
- src/compiler/20.hir/hir_lowering/_Expressions/expression_core.spl:1401 HirLowering.lower_hir_expr: argument 1 of `HirLowering.lower_hir_expr` is `Expr{6 fields}` unguarded
- src/compiler/20.hir/hir_lowering/async.spl:133 HirLowering.check_async_function: argument 2 of `HirLowering.check_poll_function_signature` is `HirType{2 fields}` unguarded
- src/compiler/50.mir/_MirLowering/module_lowering.spl:3389 MirLowering.lower_module_guarded_v1: the assignment target is `text` unguarded
- src/compiler/50.mir/mir_lowering_stmts.spl:7679 MirLowering.lower_for_iterator: argument 1 of `mir_type_probe_text` is `MirType{1 fields}` expression
- src/compiler/80.driver/driver_hir_cache.spl:1550 hir_cache_store_encoded_in_owned_scope: argument 2 of `_hir_cache_store_receipt_in_owned_scope` is `HirModule{32 fields}` expression
