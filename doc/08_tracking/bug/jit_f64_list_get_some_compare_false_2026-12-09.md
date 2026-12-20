# Seed JIT: `[f64].get(i) == Some(x)` is false for a present element (2026-12-09)

- **Severity:** P2
- **Status:** fixed (2026-12-11, `work/subsystem1-seed-numeric-20261211`)
- **Component:** Rust seed JIT lowering of `x == Some(..)` over an f64 payload
- **Found by:** review of `work/seed-option-eq-to-be-none-20261209` (pre-existing on base)

## Summary

Under `simple run` (the JIT lane), comparing a list `get` result of a
`[f64]` with `Some(<float>)` answers `false` even when the element is present
and equal. The interpreter (`SIMPLE_EXECUTION_MODE=interpret`, and
`simple test`) answers `true`. Payloads other than f64 (text, i64) compare
correctly on the JIT.

## Reproduction

```
fn main():
    val xs: [f64] = [0.0, 2.5]
    print "z={xs.get(0) == Some(0.0)} t={xs.get(1) == Some(2.5)} m={xs.get(5) == Some(0.0)} c={(xs.get(0) ?? 1.0) == 0.0}"
main()
```

| Lane | Output |
|---|---|
| `simple run` (JIT), base `1b22f401760` | `z=false t=false m=false c=true` |
| `simple run` (JIT), branch head | `z=false t=false m=false c=true` |
| `SIMPLE_EXECUTION_MODE=interpret` (both) | `z=true t=true m=false c=true` |
| `simple test`, same comparisons in an `it` (both) | pass |

`z` and `t` should be `true`.

## Notes

- Likely cause: the `x == Some(y)` lowering in
  `src/compiler_rust/compiler/src/hir/lower/expr/operators.rs` normalizes both
  sides with `rt_unwrap_or_self` and compares them as ANY. A packed `[f64]`
  `get` result and a boxed `Some(f64)` payload probably do not meet in the same
  tagged float representation. This is not verified.
- Workaround used in `src/lib/nogc_sync_mut/js/engine/jit_optimizing.spl`:
  `(xs.get(i) ?? 1.0) != 0.0`. It is correct on both lanes.
- Related owner decision 2026-12-07: a native `d.get` over f64 is a real
  tagged Option.

## Fix (2026-12-11)

Confirmed root cause: an explicit typed `Some(x)` stores raw IEEE-754 bits in
`RuntimeEnum.payload`, whereas `[f64].get(i)` (and `return x` into `f64?`)
produces a flat tagged float. `rt_unwrap_or_self` returns the raw bits
unchanged, so `rt_native_eq` compared raw bits against a tagged float word.

- Added `rt_option_float_tagged` (Rust `runtime/src/value/objects.rs` and C
  twin `src/runtime/runtime_native.c`), which normalizes a present float
  optional (raw-bits `Some`, boxed-float `Some`, or flat tagged float) or an
  erased integer operand to a tagged float so `rt_native_eq` applies IEEE `==`
  (`Some(NaN) == Some(NaN)` is false, `Some(-0.0) == Some(0.0)` is true).
- HIR `operators.rs`: `x == Some(y)` (including `Some(x) == Some(y)` with a
  float payload) uses `rt_option_float_tagged` when the `Some` payload or the
  subject optional is a float, promoting a bare integer subject to `f64`
  first. `both_same_scalar_optional` became `same_scalar_optional_class`,
  covering `f32`/`f64` (class 1, normalized through `rt_option_float_tagged`)
  and `u64` (class 0).
- `rt_native_eq` (`value/sffi/equality.rs` and `rt_core_enum_eq` in
  `runtime_native.c`) compares two canonical `Option::Some` enums as floats
  when either payload is already a tagged float (generic/untyped producers
  crossing `any`).
- `mir/float_option_inline.rs` rewrites `rt_option_float_tagged` of an inline
  `(tag, bits)` pair directly to `BoxFloat(bits)`.

Tests: `src/compiler_rust/compiler/tests/seed_option_float_equality_parity.rs`
(6 tests) and
`test/01_unit/compiler/95.interp/interpreter/option_float_equality_parity_spec.spl`
(4 examples).

## 2026-12-18 Verification Check (`lane6_seed_w2`, `windows-x86_64`)

- **Verdict:** `fixed` (verified on Windows x86_64 against `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`, rebuilt `debug/simple.exe` `sha256:1960f3a9662dc32d05ef6ea730834582cb2d1d671f555c90d6f7259f2705d572`).
- `cargo test -p simple-compiler --test seed_option_float_equality_parity`: `6 passed; 0 failed`.
- `test/01_unit/compiler/95.interp/interpreter/option_float_equality_parity_spec.spl`: `4 total, 4 passed, 0 failed` (`RC=0`, interpreter + `--mode=jit`).
- `test/01_unit/compiler/mir/jit_f64_option_equality_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`, interpreter + `--mode=jit`).
