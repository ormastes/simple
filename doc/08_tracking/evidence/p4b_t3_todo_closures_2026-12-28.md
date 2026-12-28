# P4b Verified TODO Closures — Batch T3 (2026-12-28, Linux x86_64)

- **Host:** Linux `x86_64`
- **Source SHA:** `879a63dc02485b9083ad39f20f12bf0a38efa1c4` (PR #21867) / `fa5bf2520126d435666ad0be0d6eb0e57e519441`
- **Refreshed Stage 4b (`simple` release, `--compile-mode=file`, default MIR checkpoint interval):** `sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1`
- **Fresh bootstrap Rust seed (`fa5bf25201`):** `sha256=b98193d7bddbb3a1f789f33fb84ad66a84993aef6e1d8039a38a49ba3d811916`

## Closed VP TODOs (7)

| TODO | Priority | Verification Evidence |
|---|---|---|
| `#754` | P1 | Fixed `check-hosted-text-bytes-abi.shs` (PR #21867) and passed 100% end-to-end incl. `rt_unwrap_flat_nil_selfcheck` (`FLAT_UNWRAP_PRESENT_21_OK` + `nil`/`empty-pop`/`boxed-none` None trap); unit specs `c_runtime_unwrap_entrypoints_spec` 22/22, `transient_text_data_pointer_twin_spec` 3/3, `option_flat_nil_spec` 4/4 PASS; Stage 4 P4b downstream flat-nil probe compiled `rc=0`, printed `PRESENT=21`, and trapped `panic: unwrap called on None` (`rc=1`) |
| `#1227` | P1 | `native_const_type_void_checked_join_host_facade_spec.spl` 10/10, `untyped_if_match_value_join_slot_spec.spl` 5/5, `untyped_if_match_value_join_acceptance_spec.spl` 4/4 PASS with `SIMPLE_SPEC_COMPILER=$P4B` |
| `#1228` | P2 | `cranelift_codegen_state_div_guard_spec.spl` 5/5 and `cranelift_signed_div_guard_prevention_spec.spl` 1/1 PASS with `SIMPLE_SPEC_COMPILER=$P4B` |
| `#1230` | P2 | `generic_class_fn_field_signature_spec.spl` 3/3, `generic_fn_field_signature_and_erased_comparator_spec.spl` 4/4, `erased_generic_class_optional_field_roundtrip_spec.spl` 8/8, `fn_field_call_spec.spl` 2/2 PASS with `SIMPLE_SPEC_COMPILER=$P4B` |
| `#1522` | P1 | `typecheck_float_text_default_compile_gate_spec.spl` 4/4, `doc_generator_float_text_typecheck_spec.spl` 2/2 PASS; Stage 4 P4b `native-build --emit-object src/app/test_runner/nogc_sync_mut/doc_generator.spl` succeeded `rc=0` (`doc_generator.o`, 5,824,864 bytes, 0 `E-TYPE-FLOAT-TEXT` errors) |
| `#1586` | P2 | Stage 4 P4b `native-build test/03_system/native/primitive_to_i64_collision.spl` succeeded `rc=0` and executed returning expected exit code `42` |
| `#1588` | P2 | `test/01_unit/compiler/codegen/option_narrow_trait_field_native_spec.spl` 7/7 PASS with `SIMPLE_SPEC_COMPILER=$P4B` |
