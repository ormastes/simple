# Compiler accepts an `T?` pattern binding passed to a non-optional `T` parameter

**Filed:** 2026-12-13 (found while fixing `stage2_interp_copyout_spec_segv_over_8g_2026-12-13`)
**Status:** open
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
