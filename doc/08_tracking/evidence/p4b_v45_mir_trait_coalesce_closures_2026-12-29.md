# Batch V45 Verified P2 MIR Lowering Closures on `release/1.0.0` (2026-12-29)

- **Host:** `linux_x86_64`
- **Producer Compiler:** Stage 4b `P4b` (`bin/simple`, `sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1`)
- **Implementation PR:** `ormastes/simple#22116` (head `45f4531c0b408bfbae27fab86e09f0aa824e4b28`, merge `b232bce9ab426578307a9e2b9480254de07a1f41`)

## Closed Bugs (2)

1. **`native_panic_as_trait_result_missing_implementation_2026-12-24`** (`P2`, `common`, `compiler.mir`, `reviewed`)
   - Added `native_trait_diverge_v1.spl` and guarded `coerce_native_trait_object` / `coerce_native_trait_assignment*` plus sealed unreachable post-diverge continuation blocks with `Abort` in `function_lowering.spl`, `expr_index_return_match_v1.spl`, `expr_optional_coalesce_v1.spl`, and `mir_lowering_stmts.spl`.
   - Reproducer: `test/01_unit/compiler/mir/native_panic_trait_result_repro_spec.spl` (`2/2 PASS` on `P4b`)
   - Prevention: `test/01_unit/compiler/mir/native_panic_trait_result_prevention_spec.spl` (`3/3 PASS` on `P4b`)

2. **`native_null_coalesce_wide_int_default_wraps_into_narrow_optional_2026-12-26`** (`P2`, `common`, `compiler.mir`, `reviewed`)
   - Added `enum_payload_int_widening_v1.spl` and wired lossless integer fitting into `null_coalesce_optional_fallback_type` and `null_coalesce_expr_optional_type_v1` so narrowing, signed-into-unsigned, and same-width unsigned-into-signed optional defaults fail with fatal `E1003` while preserving valid widening and float joins.
   - Reproducer: `test/01_unit/compiler/mir/null_coalesce_wide_int_optional_repro_spec.spl` (`2/2 PASS` on `P4b`)
   - Prevention: `test/01_unit/compiler/mir/null_coalesce_wide_int_optional_prevention_spec.spl` (`3/3 PASS` on `P4b`)
