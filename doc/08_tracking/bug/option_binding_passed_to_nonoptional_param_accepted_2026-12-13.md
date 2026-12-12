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
