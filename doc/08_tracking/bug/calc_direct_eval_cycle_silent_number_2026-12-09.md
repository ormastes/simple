# Calc: direct evaluation of a circular reference returned a silent number (2026-12-09)

**Status:** FIXED (WP-13 Calc recalc slice)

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

## Fix
`_resolve_cell_value` sets module-level `_depth_bound_hit` at the bound;
`evaluate_formula` clears it before and, if set after, returns
`CellValue.ErrorVal("Circular reference")`.

## Specs
- Repro: `test/01_unit/app/office/sheets/calc_recalc_matrix_spec.spl`
  "returns a typed error, not a number, when a cyclic cell is evaluated directly"
- Generalization: same file, "reports a cycle reached through a range or a
  function as an error on direct evaluation" (SUM over a range, ABS of a cycle
  cell, and no flag leak into the next acyclic evaluation).
- Sabotage (removing the flag set) turns both red; restored -> 14/14 green.
