# Self-hosted compiler rejects two MIR sources the Rust seed tolerates (For arm + Array payload mismatch)

- **Date:** 2026-12-10
- **Status:** fixed (source; e2e confirmation = a clean self-hosted build without the lane workaround)
- **Bug ref:** 194839ddd57
- **Blocks:** every full self-hosted (P4-class) compiler build at release tip — ~30
  modules failed in the p4rel b5x build until the two source sites were fixed
  (the rest cascaded as dependents).

## Symptoms

A full-closure native build with a self-hosted compiler fails ~30 modules; the
Rust seed compiles the same tree cleanly. Two distinct source-level causes:

1. `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`
   (`rsf_stmt_may_change_place_v1`): a `case HirStmtKind.For(_, iterable,
   body, _)` arm matches a variant that **does not exist** —
   `HirStmtKind` (src/compiler/20.hir/hir_definitions.spl:872) has only
   Expr/Let/Assign/Block/AsmAssert; for-loops are expressions. The arm was
   dead code. The seed's match lowering tolerates the unmatched arm; the
   self-hosted compiler rejects it. The generic `case _` child walk
   (`hir_children_of`) already visits for-loop children (iterable expr + body
   block, recursively), so removing the arm is semantics-preserving.

2. `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`
   (`lower_unresolved_array_push`, chain-copy fallback):
   `MirType(kind: MirTypeKind.Array(MirType.i64(), None))` passes `None` as
   the `size` payload, but `Array(element: MirType, size: i64)` takes a plain
   i64 — a payload type mismatch. The unsized form is
   `Slice(element: MirType)`; the fallback now uses
   `MirType(kind: MirTypeKind.Slice(MirType.i64()))`.

## Fix

Both sites corrected in source (this change). The p4rel lane had carried an
equivalent `@workaround(lane p4rel b5x)` commit (9906f8a2ea2 in their local
tree); this is the upstream fix so the workaround can be dropped.

## Tests

- No other `HirStmtKind.For(` arms or `Array(_, None)` payload mismatches
  exist in src/ (grep sweep).
- Behaviour-preservation: the `case _` child walk covers for-loop children;
  the Array→Slice change only affects the type tag of an unsized fallback
  copy, which `maybe_copy_array_value` handles as a slice.
- E2E: a clean self-hosted full build at release tip without the lane
  workaround (p4rel lane, after this merge) is the release-blocking
  confirmation; the Rust seed cannot exercise the rejection.
