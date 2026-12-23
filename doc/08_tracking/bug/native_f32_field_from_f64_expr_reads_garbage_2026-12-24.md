# Native code reads back garbage from an f32 field constructed from an f64 expression

**Status:** OPEN (P1)
**Found:** 2026-12-24, review 82 of `work/rel100-f32-literal-c21f` (programs in `fx82/` of the review)

## What happens

`P(v: d)` with `struct P: v: f32` and an f64 `d` reads back as neither the f64 nor the f32 value in native code (review 82, fx82/c.spl answer 9; last digit 3). Every other f64-to-f32 store rounds natively; the interpreter rounds. Same on the base. The implicit f64 to f32 store is not decided (decision 13), but the value must be one of the two.

## Repair

Not done.
