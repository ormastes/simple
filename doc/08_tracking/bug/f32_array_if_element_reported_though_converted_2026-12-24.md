# An if expression as element of an [f32] literal is reported though its value is right

**Status:** FIXED (P3) — 2026-12-26 (lane L9, `src/compiler/30.types/type_infer/inference_expr.spl`)

`fn a7(c: bool) -> [f32]: return [(if c: 3 else: 4), 6]` gives the right f32 values on both lanes
(fixture `test/fixtures/compiler/int_literal_float_slot/branches.spl`), but a default build prints
`[W-TYPE-ARRAY-ELEM] (return) an array of f64 where an array of f32 is declared`: an element that is an
if expression is synthesized by the check, so float literal arms count as f64.

Expected: the arms are checked against the declared element type, as a plain literal element is
(`inference_expr.spl`, `float_literal_takes_declared`). Pinned in `array_element_invariance_spec`.
