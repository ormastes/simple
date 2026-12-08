# Unannotated `val` of an array literal resolves its binding type to `Any` (E-MIR-TYPE-Any), while the identical `var` binding infers `[i64]`

- Date: 2026-12-08
- Status: OPEN
- Class: pure-Simple compiler (HIR/MIR lowering); NOT the Rust seed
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
