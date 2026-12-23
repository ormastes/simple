# `x == 0.1` in a lambda passed as fn(f32) is false natively: the parameter is not typed f32 inside the lambda

**Status:** OPEN (P2)
**Found:** 2026-12-24, review 82 of `work/rel100-f32-literal-c21f` (programs in `fx82/` of the review)

## What happens

`fn ap(f: fn(f32) -> i64): f(0.1)`: the interpreter keeps the f64 bits, native code rounds to f32. `val f: fn(f32) -> i64 = \\x: ..; f(0.1)` keeps the f64 bits on both lanes. Review 82, fx82/b1.spl. Same on the base.

## Repair

Not done.

## Which lane is wrong (corrected 2026-12-24, review 82 round 2)

The native lane is the wrong one. `ap(\x: yes(x == 0.1))` with `fn ap(f: fn(f32) -> i64): f(0.1)` must give 1: an f32 parameter compared with the literal 0.1 is true (decision 13). Native code rounds the argument to f32 and compares it with the f64 literal, because `x` has no f32 type inside the lambda and the literal is not cast: 0. The interpreter gives 1 only because it does not round the argument. The id of this row keeps its first name.
