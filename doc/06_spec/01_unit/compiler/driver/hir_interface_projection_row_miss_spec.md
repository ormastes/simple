# Interface projection with missing HIR rows

Run `bin/simple test test/01_unit/compiler/driver/hir_interface_projection_row_miss_spec.spl`.

- A healthy module loses ordinary bodies and retains its function count.
- A genuinely absent row returns the entire module, reports -1 and increments
  the projection miss counter exactly once.
- A failed file-worker unit names at most three unpassed claims and reports
  how many additional claims remain.

The native worker acceptance check requires a rebuilt Stage 2 to load
decoded modules for the test runner. Verify a positive body-drop count
for ordinary imported definitions and no missing-row diagnostics.
