# Native MIR rejects a lambda calling a fn declared inside the enclosing fn

Status: VERIFICATION_PENDING (P3)

Found 2026-12-17 (closeout1-l6-native) while verifying
`native_struct_closure_capture_hang_2026-06-05`.

`native-build --backend=llvm` (Stage 2, 2026-12-15) of
`test/01_unit/compiler/codegen/fixtures/struct_closure_capture_thread_nested.spl`
(`fn worker` declared inside `main`, then called from a `thread_spawn` lambda)
fails with:

    MIR lowering error: indirect callable lacks a proven function signature

The error comes from `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:12442`.
The interpreter prints the expected value. Moving `worker` to top level
builds and runs (`CLOSURE CAPTURE result=41`). The i64-id workaround in the
2026-06-05 doc has the same shape, so it also fails.

Expected: a local fn named directly in a lambda lowers as a direct call or
as a closure with a known signature.

Prevention: `struct_closure_capture_thread_native_spec.spl` case 2 accepts
either this diagnostic or the right value; it never accepts a hang or the stub 0.
Once this is fixed, tighten that case to require result=1 and verify native_struct_closure_capture_hang_2026-06-05 with its exact repro.

## Fix & Verification (2026-12-17, `verification_pending`)

- **Frontend signature preservation:** `src/compiler/10.frontend/core/parser_stmts.spl`
  and `src/compiler/10.frontend/core/_ParserPrimary/primary_expr.spl` (`parse_fn_lambda_after_kw_typed`,
  `parser_function_type_tag`) now preserve explicit `-> RetType` when desugaring
  a named local `fn NAME(params) -> RetType: ...` into a local lambda binding.
- **MIR signature propagation:** `src/compiler/50.mir/mir_lowering_stmts.spl`
  (`is_lambda_bind`) resolves and records the lambda's `HirTypeKind.FuncPtr` via
  `resolve_lambda_binding_hir_type_v1` / `infer_lambda_body_return_hir_type_v1`
  and `remember_local_hir_type`. `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`
  also marks non-capturing word-ABI lambdas as `params_known: true` and preserves
  `FuncPtr` HIR types when unpacking captured locals inside enclosing lambdas.
- **Unit evidence (`e43aa62e059a128859dff20448270104e740e509`, `linux-aarch64-seed-deployed`):**
  - Reproducer/prevention (`RED -> GREEN`, `3/3` PASS): `test/01_unit/compiler/mir/local_fn_called_from_lambda_signature_spec.spl`
    (verifies both explicit `fn worker(x: i64) -> i64` and inferred-return local `fn`, plus LLVM IR lowering via `optimize_module` + `MirToLlvm` with zero compile errors).
  - Sibling MIR specs (`--no-session-daemon`): `lambda_bound_call_direct_spec.spl` (`6/6`), `lambda_lift_symbol_owner_spec.spl` (`1/1`), `array_any_closure_lowering_spec.spl` (`3/3`).
  - `test/01_unit/compiler/codegen/struct_closure_capture_thread_native_spec.spl` skips (`2/2` skipped) in this worktree because no rebuilt native compiler binary is present.
- **Pending:** Rebuild native compiler binary and run `test/01_unit/compiler/codegen/fixtures/struct_closure_capture_thread_nested.spl` (`struct_closure_capture_thread_native_spec.spl`) to confirm end-to-end native execution (`result=1`) and close `native_struct_closure_capture_hang_2026-06-05` / TODO 1360.


## 2026-12-17 carbon-bugclose-L3 re-verification (`verification_pending`, `linux_aarch64`)

- `test/01_unit/compiler/mir/local_fn_called_from_lambda_signature_spec.spl`: 3/3 PASS on `SEED` (`--mode=interpreter`, `SIMPLE_LIB=src`).
- `test/01_unit/compiler/codegen/struct_closure_capture_thread_native_spec.spl` with `SIMPLE_SPEC_COMPILER=$STAGE2` (pinned `519d0a7279b1594d9d414a51528d97c924e265640529cd81d64221b44690dea7`): 0/2 FAIL (spec invokes `native-build` without `--entry-closure`, hitting whole-project worker RSS/exit 1).
- Direct `STAGE2 native-build --entry-closure --backend=llvm` on `test/01_unit/compiler/codegen/fixtures/struct_closure_capture_thread_nested.spl`: still fails at MIR lowering (`MIR lowering error: indirect callable lacks a proven function signature` at `:10:29`) because pinned `STAGE2` precedes the `p15-abi-mir` fix in `release/1.0.0`.
- Status remains `verification_pending` awaiting a rebuilt native Stage 2/3 compiler binary.
