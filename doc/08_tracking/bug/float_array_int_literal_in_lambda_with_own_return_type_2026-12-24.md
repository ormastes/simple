# Integer literals in a float array returned by a lambda with its own return type are not floats

**Status:** OPEN (P2)
**Found:** 2026-12-24, review 74 round 2 and the float array work (decision 26)

## What is wrong

```simple
fn isf(x: f64) -> i64:
    if (x / 2) * 2.0 == x: 1 else: 0

fn take(xs: [f64]) -> i64:
    isf(xs[0]) * 100 + (xs[1] * 2.0) as i64

fn lam_tail() -> i64:
    val f = fn() -> [f64]: [3, 4]
    take(f())

fn lam_block() -> i64:
    val f = fn() -> [f64]:
        return [3, 4]
    take(f())

fn lam_typed_block() -> i64:
    val f: fn() -> [f64] = \:
        return [3, 4]
    take(f())
```

Each wants 108. Natively (LLVM IR linked with the C runtime, Rust seed running the compiler as source) `lam_tail()` gives 100, and `lam_block()` and `lam_typed_block()` stop with `array index out of bounds: index is 0 but length is 0`. The HIR interpreter gives no value for a program that holds one of the block forms.

## Cause, as far as read

The parser drops a lambda's own return annotation in expression position (`parse_fn_lambda_after_kw` discards the function type; `ExprKind.Lambda` has parameters and a body only), so HIR has no declared slot type for the body. The out-of-bounds stop of the block forms is a second defect of block lambdas that return an array.

## Notes

- A lambda whose type is declared at the binding and whose body is a tail expression (`val f: fn() -> [f64] = \: [3, 4]`) is right on both lanes.
- Not run: Cranelift, a self-hosted binary.
