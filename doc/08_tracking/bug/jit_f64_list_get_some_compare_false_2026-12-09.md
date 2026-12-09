# Seed JIT: `[f64].get(i) == Some(x)` is false for a present element (2026-12-09)

- **Severity:** P2
- **Status:** open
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
