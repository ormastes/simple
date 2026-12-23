# A literal passed through a function value of type fn(f32) is not rounded on the interpreter

**Status:** OPEN (P2)
**Found:** 2026-12-24, review 82 of `work/rel100-f32-literal-c21f` (programs in `fx82/` of the review)

## What happens

`fn ap(f: fn(f32) -> i64): f(0.1)`: the interpreter keeps the f64 bits, native code rounds to f32. `val f: fn(f32) -> i64 = \\x: ..; f(0.1)` keeps the f64 bits on both lanes. Review 82, fx82/b1.spl. Same on the base.

## Repair

Not done.
