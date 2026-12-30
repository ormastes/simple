# A float literal is accepted in an integer part of a declared tuple

**Status:** FIXED (P2, 2026-12-26, rel100-lane-c23)
**Found:** 2026-12-24, review 95 of `work/rel100-f32-literal-c21f`

## What is wrong

```simple
fn bad() -> i64:
    val t: (i64, i64) = (0.5, 1)
    val s = t.0 + t.1
    (s * 10) as i64
```

This is not refused. `bad()` gives 15 on the HIR interpreter and natively (LLVM IR linked with the C runtime, Rust seed running the compiler as source): the part keeps the float 0.5 although it is declared i64. Where the sum is returned as a float (`t.0 + t.1` in a function `-> f64`), the interpreter gives 1.5 and native code 1 (reviewer probe, review 101).

## Expected

A type error at the declaration: a float into an integer slot is a type error (owner decision 2026-11-24), in a tuple part as in a plain binding.

## Notes

- HIR lowering records the declared part types of such a binding (`try_register_local_tuple_type`); the wrong literal is not checked against them.
- Not run: Cranelift, a self-hosted binary.
