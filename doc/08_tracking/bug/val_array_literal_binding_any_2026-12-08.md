# Unannotated `val` of an array literal resolves its binding type to `Any` (E-MIR-TYPE-Any), while the identical `var` binding infers `[i64]`

- Date: 2026-12-08
- Status: FIXED (compiler fix `95550b6de28` on `release/1.0.0`; fixture de-annotation + regression specs in PR #16228, 2026-12-12, `kimi-win-rel100-sub1-lane14`)
- Class: pure-Simple compiler (frontend parser type-tag synthesis -> HIR/MIR lowering); NOT the Rust seed
- Found by: Windows sweep lane `compcore-remaining-20261208` (work/compcore-remaining-20261208), classifying the two remaining `array_move_lowering_spec` failures left uninvestigated by wave-1 PR #14669.

## Minimal repro

```simple
fn run() -> i64:
    val v = [1]
    v.len()
```

Lowered through `parse_full_frontend` -> `hir_lowering_for_module.lower_module`
-> `MirLowering.lower_module` (in-process, the `move_lower` helper shape of
`test/01_unit/compiler/50.mir/array_move_lowering_spec.spl`).

Observed: `mir_lowering.errors` contains
`E-MIR-TYPE-Any: `Any` erased to a tagged i64 slot at MIR lowering (warning under profile ''; fatal under critical)`
(emitted in the `case HirTypeKind.Any` arm of `lower_type`,
`src/compiler/50.mir/_MirLowering/function_lowering.spl`, ~2309-2332 at
eab83452e14).

The `var` form is clean:

```simple
fn run() -> i64:
    var v = [1]
    v.len()
```

-> errors empty. An annotated val is also clean: `val v: [i64] = [1]`.

## Scope

- Any unannotated `val` bound to an array literal trips it, including when the
  val is only passed on (`val v = [1]; f(v)` with `f(a: [i64])`).
- Struct-construction fixtures (`val st = St(output: v, count: 0)`) inherit it.
- `var` bindings, annotated vals, and direct literals in argument position
  (`St(output: [1], count: 0)`) are clean.
- Reproduced on every available seed: simple-local-20261126c (rev 1f476a3829),
  20261127g, 20261205-enumblock8, 20261205-lazyjit-beta (rev 97777aa6234) —
  so the asymmetry predates the 2026-12-05 Windows sweep and is not a
  sweep-seed artifact.

## Root cause (locality)

Both `StmtKind.Val` and `StmtKind.Var` lower through the identical binding
pipeline (`src/compiler/20.hir/hir_lowering/statements.spl`, Val arm ~1440 and
Var arm ~1469: `binding_source_type` / `binding_payload_type` against the same
lowered initializer), so the divergence is downstream of the shared HIR
binding code — most likely a mutability-keyed path in MIR Let lowering
(`src/compiler/50.mir/mir_lowering_stmts.spl`, the disc==1 early-Let path /
`case HirStmtKind.Let` arm) that re-derives the local's HIR type for a
non-mutable symbol from a source that still carries the un-inferred `Any`
element type. Exact site not pinned.

## Impact

- Cosmetic under profile '' (warning + erased i64 slot; copies/ownership
  analysis is unaffected — `array_move_lowering` copy counts stay correct), but
  fatal under `SIMPLE_SAFETY_PROFILE=critical`, and it pollutes every spec that
  asserts `errors == ""` on fixtures using the unannotated val-array idiom.
- `test/01_unit/compiler/50.mir/array_move_lowering_spec.spl` examples
  "param, val and projection args add no copy" and "a struct built from a val
  local is not owned (copy kept)" were annotated (`val v: [i64] = ...`) on
  2026-12-08 to keep them green; remove the annotations once this is fixed
  (measured: annotated fixtures keep the same copy counts, 0 and 1).

## Suggested next step

Trace the val Let local's HIR type from `hir_lowering/statements.spl` Val arm
through `mir_lowering_stmts.spl` Let lowering and compare against the var arm;
the var path's inferred `[i64]` element type is the reference behavior.
Precedent for the spec-side handling: doc/08_tracking/bug/mir_lane1_provider_struct_2026-11-04.md
(same spec, same E-MIR-TYPE-Any signature, fixed by typing the fixture).

## Resolution (2026-12-12, `kimi-win-rel100-sub1-lane14`)

### Exact divergence site (pinned)

The asymmetry was upstream of the shared HIR `StmtKind.Val` / `StmtKind.Var`
arms (`src/compiler/20.hir/hir_lowering/statements.spl:1434-1581`), in the flat
parser (`src/compiler/10.frontend/core/parser_stmts.spl`):

1. `parse_val_decl_stmt` (`:1754`), `parse_lazy_val_decl_stmt` (`:1775`), and
   the walrus `:=` path (`:1545`) called `infer_expr_type_from_parse(init)` when
   no `: T` annotation was written. For `EXPR_ARRAY_LIT`,
   `infer_expr_type_from_parse` (`:250`) returned `TYPE_ARRAY_ANY`.
2. `_FlatAstBridge/convert_nodes.spl:476-477` converted `TYPE_ARRAY_ANY` into
   `TypeKind.Array(TypeKind.Named("__any"), None)`.
3. Because that synthesized type was non-`Infer`, HIR's `StmtKind.Val` arm
   (`statements.spl:1452-1458`) set `v_has_annotation = true` and produced
   `HirTypeKind.Array(HirTypeKind.Any, None)`, which hit the `HirTypeKind.Any`
   arm of `MirLowering.lower_type`
   (`src/compiler/50.mir/_MirLowering/function_lowering.spl:2350-2373`) and
   emitted `E-MIR-TYPE-Any`.
4. `parse_var_decl_stmt` never called `infer_expr_type_from_parse`, leaving
   `type_tag = 0` (`TypeKind.Infer`). HIR's `StmtKind.Var` arm therefore took
   the unannotated path (`vr_has_annotation = false`), and MIR inferred
   `Array(I64, N)` from the literal elements.

### Compiler fix and immutability

Commit `95550b6de28` (2026-12-08, "fix(parser): stop synthesizing
TYPE_ARRAY_ANY on unannotated val array literals", already an ancestor of
`9342f9f776e` on `release/1.0.0`) changed `infer_expr_type_from_parse` to
return `0` (`TYPE_VOID` -> `TypeKind.Infer`) for `EXPR_ARRAY_LIT`.

Verified on the fresh Windows seed
(`src/compiler_rust/target/win-gnu/bootstrap/simple.exe`, `--mode=interpreter
--clean`): unannotated `val v = [1]` and `var v = [1]` now produce identical
HIR `Let` types (`Infer(0, 0)`; numeric widths still come from context) and
identical MIR locals (`Array(I64, 1)`, `insts=6`, `errors=""`), including
under `SIMPLE_SAFETY_PROFILE=critical`. `val` keeps `HirSymbol.is_mutable ==
false` (required by `am_symbol_is_var_local` in
`src/compiler/50.mir/array_move/mir_array_move.spl:357-378` so a struct built
from a `val` local stays non-owned and keeps its copy), while `var` keeps
`is_mutable == true`. Explicit `[any]` annotations still emit `E-MIR-TYPE-Any`.

### Regression coverage and fixture cleanup

- `test/01_unit/compiler/50.mir/array_move_lowering_spec.spl`:
  - Removed the temporary `: [i64]` annotations from "param, val and projection
    args add no copy" (`val v = [1, 2]`, copies=0) and "a struct built from a
    val local is not owned (copy kept)" (`val v = [1]`, copies=1).
  - Added "array move lowering: unannotated val/var literal parity" (3
    examples) covering `val` vs `var` `.len()`, indexing, `[i64]` call args,
    struct construction, and copy counts (0 for `val` struct arg / dead `var`
    move, 1 for `val` move-source) under `SIMPLE_SAFETY_PROFILE=critical`.
- `test/01_unit/compiler/10.frontend/val_array_literal_binding_any_spec.spl`
  (new, 7 examples): flat-AST `TYPE_VOID` vs `TYPE_ARRAY_ANY` checks for `val`,
  `lazy val`, `:=`, and `var`; explicit `[i64]` annotation preservation; HIR
  `Let`/symbol type parity and `is_mutable` parity (`false` for `val`, `true`
  for `var`); MIR local-type/instruction-count parity across int, nested,
  text, bool, float, call, struct, enum, and struct-construction fixtures under
  both default and `critical` profiles; and an explicit `[any]` negative
  control that still trips `E-MIR-TYPE-Any` under `critical`.
