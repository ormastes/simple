# Native: a char arm beside nil prints nothing

**Status:** fixed (2026-12-27)
**Severity:** P2
**Found:** 2026-12-24

`val r = if c: ch else: nil` with a char: `"{r}"` is empty for a present value. Release printed a number.

Measured in the review of the optional joins on b39058ff6cf. Not traced.

## Resolution (2026-12-27, Wave 2E-1)

- Verified already fixed natively on `release/1.0.0`: `val r = if c: ch else: nil` and helper functions returning `char?` interpolate present `char` values cleanly and absent values as `nil`.
- Pinned natively: `test/01_unit/compiler/mir/mir_expr_wave2e1_p2_repro_spec.spl` and `test/01_unit/compiler/mir/mir_expr_wave2e1_p2_prevention_spec.spl`.
