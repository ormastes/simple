# Calc: direct evaluation of a circular reference returned a silent number (2026-12-09)

**Status:** FIXED in two steps. The first fix (PR #15673) was **incomplete**
and is corrected by the WP-13 cycle/depth follow-up (`work/wp13-cycle-depth-fix-20261209`).

## Symptom
With `A1 = B1+1` and `B1 = A1+1`, `formula.evaluate_formula("A1", sheet)`
returned a `NumberVal` instead of an error. The recalc driver
(`file_formats.recalculate_formula_cells`) was already correct (`#CIRC!` via
`_ff_dep_plan`); only direct evaluation (no recalc pass) was affected.

## Cause
`src/app/office/sheets/formula.spl` `_resolve_cell_value` returns `f64`. At
`depth > MAX_EVAL_DEPTH` it returned `0.0`, and the `ErrorVal` from
`_evaluate_formula`'s own depth bound was flattened to a number by
`_to_number`, so the cycle surfaced as an arbitrary finite value.

## First fix (PR #15673) and why it was incomplete
`_resolve_cell_value` set a module-level `_depth_bound_hit` at its bound and
`evaluate_formula` turned it into `ErrorVal("Circular reference")`. Two
defects remained (post-merge review):

- **P1 — parity hole.** Only the `_resolve_cell_value` bound set the flag. The
  `_evaluate_formula` bound returned an `ErrorVal` that `_to_number` /
  `_a_value_of` flatten to 0.0 without the flag. Plain refs step depth by 2,
  while AGGREGATE, the A-variants (MAXA/MINA/...), info functions,
  CELL("contents") and OFFSET/INDIRECT evaluate a referenced cell's formula
  directly at `depth+1`, shifting parity: with `A1 = MAXA(B1)`, `B1 = A1+1`,
  `evaluate_formula("A1")` errored but `evaluate_formula("B1")` returned a
  finite number.
- **P2 — mislabel.** Depth exhaustion was reported as a cycle. At 2 depth per
  hop, `MAX_EVAL_DEPTH = 64` is reached by an acyclic `=A(n-1)+1` chain of
  ~33 cells, so a 40-row chain evaluated directly (e.g. by
  `sheets_app._recalculate_formulas`) said "Circular reference".

## Corrected fix
- `formula._eval_cell_formula(ref, expr, sheet, depth)` is the single path for
  evaluating a referenced cell's formula (all seven former direct
  `_evaluate_formula(expr, sheet, depth+1)` sites, incl. `_resolve_cell_value`).
  It keeps a stack of cells being evaluated (`_visiting_cells`); re-entering a
  cell on the stack sets `_cycle_hit`. A cycle is now caught on its first
  repeat, independent of depth parity or the functions it passes through.
- Both depth bounds set `_depth_bound_hit`. `evaluate_formula` reports
  `_cycle_hit` as "Circular reference" and otherwise `_depth_bound_hit` as the
  distinct "Formula nesting too deep".
- The recalc driver (`file_formats.recalculate_formula_cells`) parks settled
  cells, so a 40-row chain still recalculates to 40 there.

## Open
- `sheets_app._recalculate_formulas` (`src/app/office/sheets/sheets_app.spl:290`)
  still evaluates every cell directly with no dependency order or parking, so a
  chain longer than ~32 cells shows `#ERR: Formula nesting too deep` there
  (honest, no longer mislabelled). Unblock: route it through
  `file_formats.recalculate_formula_cells`.

## Specs (`test/01_unit/app/office/sheets/calc_recalc_matrix_spec.spl`)
- Repro (first fix): "returns a typed error, not a number, when a cyclic cell
  is evaluated directly"; generalization: "reports a cycle reached through a
  range or a function as an error on direct evaluation".
- Repro P1: "reports a cycle through MAXA as circular from either cell of the
  cycle"; generalization: "reports a cycle through OFFSET and INDIRECT as
  circular from either cell".
- Repro P2: "never labels a long acyclic chain as a circular reference"
  (40-row chain; recalc driver gives 40; a real cycle on the same sheet still
  says circular).
