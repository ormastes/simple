# Native code computes in f32 where an f32 meets an f64 in an `if`, a `match` or `??`

**Status:** FIXED (P2, 2026-12-27, wave4c) — widened `f32? ?? f64?` in `null_coalesce_optional_fallback_type` and widened `F32` `NullCoalesce` merge slots to `F64` when fallback is `F64` (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`, `src/compiler/50.mir/_MirLowering/module_lowering.spl`). Verified all 8 programs and 90/90 cells of `f32_literal_operand_type_spec.spl` via `test/01_unit/compiler/mir/native_f32_with_f64_join_repro_spec.spl` and `test/01_unit/compiler/mir/native_f32_with_f64_join_prevention_spec.spl`.
**Found:** 2026-12-24, reviews 90, 95 and 101 of `work/rel100-f32-literal-c21f`

## What is wrong

By decision 26 an f32 beside an f64 is an f64. The HIR interpreter does this. Native code (LLVM IR linked with the C runtime) takes the f32 type and loses the digits of the f64 side. `d` is the f64 16777217.0, `y` an f32, `o` an empty `f32?`, `q` an empty `f64?`:

| program | interpreter | native |
|---|---|---|
| `((if c: y else: d) * 1.0) as i64`, c false | 16777217 | 16777216 |
| `val v = if c: y else: d; (v * 1.0) as i64` | 16777217 | 16777216 |
| `val v = match c: case true: y; case false: g64()` then `(v * 1.0) as i64` | 16777217 | 16777216 |
| `val r = if d > 1.0: (o ?? d) else: 0.5; (r * 1.0) as i64` | 16777217 | 16777216 |
| `((o ?? q ?? 16777217.0) * 1.0) as i64` | 16777217 | 16777216 |
| `((o ?? p ?? d) * 1.0) as i64`, `p` an empty `f32?` | 16777217 | 16777216 |
| `val v = o ?? (if d > 1.0: d else: d + 1.0); (v * 1.0) as i64` | 16777217 | 16777216 |
| `fn r() -> f64: (o ?? g)` with an f64 `g` of 0.1, `r() == g` | true | false |

All of them are the same on release (daf814fcb3c, reviewer's run; the last one on the author's run).

## Notes

- Right on both lanes after `work/rel100-f32-literal-c21f`: `(o ?? d) * 1.0`, a call as the fallback, `val v: f64 = o ?? g64()`, a plain literal arm beside an f32 arm or an f64 arm.
- The MIR join of arm types and the `??` merge slot take the payload or first-arm type. The repair belongs to the arm join of decision 26.
- The last line is the one open cell of `test/fixtures/compiler/f32_literal/source_by_use.spl` (row nil_f64, column ret); the spec pins it as 0 with a comment.
- Not run: Cranelift, a self-hosted binary.
