# Batch V43 Verified P2 Closures on `release/1.0.0` (2026-12-29)

- **Producer Compiler:** Stage 4b `P4b` (`bin/simple`, `sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1`)
- **Host:** `linux_x86_64`
- **Implementation PR:** `ormastes/simple#22076` (head `681a4abf6217e9b6bb1cf14d66fd3d30d665e8f8`, merge `25fe776bc393898906facd001f02a5db6d347dad`)

## Closed Bugs (2)

1. **`schema_type_binding_fails_on_any_warning_2026-12-24`** (`P2`, `common`, `compiler.hir`, `reviewed`)
   - Root fix (`8419e6b10c`) split `HirLowering.warnings` out of `HirLowering.errors`; all 7 diagnostic gates (`data_type_binding_v1.spl:38,47,62,64`, `data_semantic_type_identity_v1.spl:217,225,255`) tolerate coded lowering warnings while still failing closed on real errors and refusing `Any` in schema types.
   - Reproducer: `test/01_unit/compiler/hir/schema_type_binding_warning_repro_spec.spl` (`1/1 PASS` on `P4b`)
   - Prevention: `test/01_unit/compiler/hir/schema_type_binding_warning_prevention_spec.spl` (`2/2 PASS` on `P4b`)

2. **`question_dot_drops_result_err_2026-12-23`** (`P2`, `common`, `compiler.type_infer`, `reviewed`)
   - PR `#22076` (`25fe776bc3`) marks `optional_chain_desugar` temporaries for `Result` receivers (`__optchain_result_`) and refuses `?.` on `Result` receivers with mandatory compile error `error[E1003] [E-RESULT-OPTIONAL-CHAIN]` in `inference_control.spl`, `inference_expr.spl`, `hir_typecheck_consumer_v1.spl`, and `check_diagnostic.spl`, while keeping `expr?`, `expr.ok?.member`, `Option<T>?.`, and `Option<Result<T, E>>?.` valid.
   - Reproducer: `test/01_unit/compiler/type_infer/question_dot_result_repro_spec.spl` (`2/2 PASS` on `P4b`)
   - Prevention: `test/01_unit/compiler/type_infer/question_dot_result_prevention_spec.spl` (`3/3 PASS` on `P4b`)
   - Regression: `optional_chain_desugar_spec.spl` (`11/11 PASS`), `result_coalesce_spec.spl` (`5/5 PASS`), `P4b check` OK.
