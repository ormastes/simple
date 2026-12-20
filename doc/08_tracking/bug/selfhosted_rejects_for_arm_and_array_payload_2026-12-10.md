# Self-hosted compiler rejects two MIR sources the Rust seed tolerates (For arm + Array payload mismatch)

- **Date:** 2026-12-10
- **Status:** fixed by 9953354e000 ("fix(mir): two self-hosted type errors from 194839ddd57")
- **Bug ref:** 194839ddd57
- **Blocks:** every full self-hosted (P4-class) compiler build at release tip — ~30
  modules failed in the p4rel b5x build until these two source sites were fixed
  (the rest cascaded as dependents). The p4rel lane had carried an equivalent
  `@workaround(lane p4rel b5x)` commit; it is retired by the upstream fix.

## Symptoms

A full-closure native build with a self-hosted compiler fails ~30 modules; the
Rust seed compiles the same tree cleanly. Two distinct source-level causes:

1. `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`
   (`rsf_stmt_may_change_place_v1`): a `case HirStmtKind.For(...)` arm matched
   a variant that does not exist — `HirStmtKind`
   (src/compiler/20.hir/hir_definitions.spl) has only Expr/Let/Assign/Block/
   AsmAssert; a loop statement is `HirStmtKind.Expr` wrapping a
   `HirExprKind.For`. The seed's match lowering tolerates the unmatched arm;
   the self-hosted compiler rejects it. Fix: match `HirExprKind.For` and keep
   the iterable-mention logic (the generic child walk would also reach the
   children, but the explicit arm documents the read-vs-change distinction).

2. `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`
   (`lower_unresolved_array_push`, chain-copy fallback):
   `MirType(kind: MirTypeKind.Array(MirType.i64(), None))` passed `None` as the
   `size` payload, but `Array(element: MirType, size: i64)` takes a plain i64 —
   a payload type mismatch. The landed fix (9953354e000) uses
   `MirType(kind: MirTypeKind.Array(MirType.i64(), 0))` — an explicit zero size,
   NOT `Slice`: `maybe_copy_array_value` only inspects `MirTypeKind.Array(elem,
   _)` arms, so a `Slice` fallback would miss the copy path. (The p4rel lane's
   earlier @workaround commit 9906f8a2ea2 used `Slice`; it linked but diverged
   from the upstream fix and is superseded by it.)

## Tests

- Grep sweep at fix time: no other `HirStmtKind.For(` arms or
  `Array(_, None)` payload mismatches in src/.
- E2E: a clean self-hosted full build at release tip without the lane
  workaround (p4rel lane, post-merge) is the release-blocking confirmation;
  the Rust seed cannot exercise the rejection.
