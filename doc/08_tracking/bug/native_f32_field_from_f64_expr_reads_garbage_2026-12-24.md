# Native code reads back garbage from an f32 field constructed from an f64 expression

**Status:** CLOSED 2026-12-25 (native build with the rc.83 compiler right, S2C without the repair wrong; `doc/08_tracking/evidence/vpclean_r3a_2026-12-25.md`)
**Found:** 2026-12-24, review 82 of `work/rel100-f32-literal-c21f` (programs in `fx82/` of the review)

## What happens

`P(v: d)` with `struct P: v: f32` and an f64 `d` reads back as neither the f64 nor the f32 value in native code (review 82, fx82/c.spl answer 9; last digit 3). Every other f64-to-f32 store rounds natively; the interpreter rounds. Same on the base. The implicit f64 to f32 store is not decided (decision 13), but the value must be one of the two.

## Repair

`f32_slot_local_v1` (`src/compiler/50.mir/mir_lowering_stmts.spl`): an f64 value on its way into a field declared f32 is rounded to f32, in a field assignment (also compound, where the sum is a double) and in a constructor. An f32 field keeps float bits in its word; the 64 bits of a double were written there (IR: `bitcast double ... to i64`, `store i64`), and the read takes the low 32 bits.

`test/01_unit/compiler/mir/f32_field_store_native_repro_spec.spl` with the fixture `test/fixtures/compiler/f32_field_store/store.spl`, compiled, linked and run: before `compound 0 0 0 0`, `ctor 0 0 0`; after `compound 1500 400 1000 501`, `ctor 500 500 1`, equal to the interpreter. f64 fields and `p.v = p.v + x` unchanged.

The implicit f64 to f32 store stays undecided as a rule (decision 13); here the value is rounded, as every other native f32 store and the interpreter do. Not run: Cranelift, a self-hosted binary, a field of a class behind an optional, a generic field.
