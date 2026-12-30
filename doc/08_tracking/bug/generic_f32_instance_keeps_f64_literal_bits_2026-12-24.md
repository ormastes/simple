# A literal stored through a generic T bound to f32 keeps the f64 bits

**Status:** FIXED (P2, 2026-12-26 rel100-lane-c27, `2e7975c9c8`, `test/01_unit/compiler/20.hir/generic_f32_instance_literal_bits_spec.spl`)
**Found:** 2026-12-24, review 82 of `work/rel100-f32-literal-c21f` (programs in `fx82/` of the review)

## What happens

`Bx<f32>(v: 0.1)` keeps the f64 bits of 0.1 and `idt(g) + 0.1` with `fn idt<T>(x: T) -> T` is f64 arithmetic, on both lanes alike (review 82, fx82/b2.spl). Decision 13 says f32. Since the store rule, `idt(h) == 0.1` for `val h: f32 = 0.1` is false on the interpreter too (true before; native false before and after).

## Repair

Not done.
