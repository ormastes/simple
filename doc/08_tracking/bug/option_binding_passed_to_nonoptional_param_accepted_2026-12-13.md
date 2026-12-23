# Compiler accepts an `T?` pattern binding passed to a non-optional `T` parameter

**Filed:** 2026-12-13 (found while fixing `stage2_interp_copyout_spec_segv_over_8g_2026-12-13`)
**Status:** closed 2026-12-23: rc.78 refuses both optional arguments by default and accepts the guarded ones. Proof: `doc/08_tracking/evidence/rel100_c21f_stage4_rows_2026-12-23.md`. The "keep open" and "remaining" notes below are history.
**Severity:** P2 (a type error compiles clean and becomes a nil dereference / SIGSEGV on self-hosted binaries)
**Area:** type checking (HIR lowering / semantic validation), both seed and self-hosted

## Reproduction

`src/compiler/35.semantics/critical_alloc_closure.spl` before commit `d96a160e0ff`:

```simple
fn critical_alloc_expr_detail(expr: HirExpr) -> text:
    match expr.kind:
        case HirExprKind.Range(start, end, _, step):    # start/end: HirExpr?
            val start_detail = critical_alloc_expr_detail(start)   # HirExpr? -> HirExpr
```

`HirExprKind.Range` declares `start: HirExpr?, end: HirExpr?`
(`src/compiler/20.hir/hir_definitions.spl`). The call passes an optional
binding to a parameter typed `HirExpr`. Neither the Rust seed nor the Stage 2
self-hosted compiler reports a diagnostic; Stage 2 compiled the module into the
compiler binary. At run time an open range (`xs[1..]`) supplies `None`/nil, and
`match expr.kind` dereferences tagged nil (0x3 & ~7 = 0) -> SIGSEGV.

## Expected

A type error at the call site (`expected HirExpr, found HirExpr?`), as for any
other `T?` -> `T` flow without an unwrap/match. Owner rule "never widen nil"
applies: the fix is to reject, not to accept nil.

## Notes

- The same pattern-binding-to-param path likely exists for every optional enum
  payload field; a census of `case X(a, ...)` arms passing `a` to a non-optional
  parameter would find the rest. The `step` field of the same arm was already
  matched Some/None, so the author knew it was optional - only the type checker
  could have caught start/end.

## 2026-12-13 · Rust compiler library

The direct HIR probe accepted an unguarded optional struct binding in a
required parameter. The checker now reports E1003 with E-OPTION-ARG when
an immutable optional binding is passed to its required struct or enum
slot. It checks the final slot order and narrows guarded named arguments
before comparing types. Guarding the first field does not prove presence
of the second.

The compiler library tests live in
`src/compiler_rust/compiler/tests/optional_call_argument.rs`. The system
wrapper is `test/03_system/compiler/optional_call_argument_spec.spl`.

Keep this P2 open for the self-hosted path. Its E-OPTION-ARG reporting
depends on typecheck severity. Verify the original Range case under the
release profile and require rejection before execution.

### Self-hosted inference follow-up

Lowering recorded Item? on the Range bindings, but custom enum patterns
skipped binding those types in inference. The focused receipt spec
`optional_enum_payload_argument_spec.spl` reproduced zero diagnostics
before the fix. Through the compiler library interpreter it now reports one
Advisory-mode error for the unguarded use and accepts both controls.
Keep open for a rebuilt release-profile CLI run on the original program.

## 2026-12-17 · Lane 3 follow-up (TODO 1366 & TODO 1525)

- **Rust seed (`src/compiler_rust/compiler/src/hir/lower/expr/calls.rs`):** extended `check_optional_binding_argument` beyond `Struct`/`Enum` to also reject unguarded scalar optional locals/payload bindings (`i64?`/`u*`/`f*`/`bool?`/`char?`/`text?`) passed to required scalar parameters (`E1003` + `E-OPTION-ARG`), while keeping `if val` and presence-guarded bindings accepted (`cargo test --test optional_call_argument` 17/17 PASS; `cargo test --lib hir::` 781/781 PASS).
- **Pure-Simple (`30.types`/`80.driver`):** fixed `if val` and early-return narrowing under `TypecheckPassSeverity.Deny` (`d3c4bd1f311`, TODO 1525). `optional_enum_payload_argument_spec.spl` (4/4), `option_arg_into_plain_param_receipt_spec.spl` (20/20, including `if val` under `Deny`), `typecheck_deny_if_val_narrowing_spec.spl` (6/6), and `typecheck_deny_if_val_narrowing_prevention_spec.spl` (3/3) all pass.
- **Remaining for closure (`verification_pending`):**
  1. Rebuilt Rust seed (`bin/local/simple`) and rebuilt Stage 2 release CLI verification on the original `Range` and scalar reproducers.
  2. Owner decision on promoting `[enum payload] E-OPTION-ARG` in default `Advisory` CLI compiles (`collect_module_fn_value_receipt_v1` / `driver_hir_pipeline_lowering.spl`).
