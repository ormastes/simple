# A narrow sum through a generic function is not wrapped

**Status:** CLOSED (2026-12-24): right with an admitted Stage 2, LLVM and Cranelift; see the row.
**Date:** 2026-12-23

`fn sum<T>(a: T, b: T) -> T: a + b`. `sum(200u8, 100u8)` is 44 by the narrow rule, since `T` is `u8`. Both seed lanes give 44. The self-hosted lanes:

| use | native before | native after | HIR interpreter |
|---|---|---|---|
| `val r: u8 = sum(200u8, 100u8)` | 44 | 44 | 44 |
| `sum(200u8, 100u8) as i64` | 300 | 44 | 300 |
| `val r = sum(a, b)` with `u8` locals, then `r as i64` | 300 | 44 | 300 |
| `val r: i8 = sum(100i8, 100i8)` | -56 | -56 | -56 |
| `val r: u16 = sum(65000u16, 1000u16)` | 464 | 464 | 464 |

## Cause and fix

The erased body adds two words and has no width. The call site knows the type: it records the scalar the call bound `T` to (`erased_scalar_result_types`). Two gaps in `src/compiler/50.mir`:

- the result word was never cut to the bound type. `remember_erased_scalar_call_result` now wraps it where the call produces it (decode, cast to the narrow type, widen, box), so every consumer reads 44: a cast, `==`, a later operator, interpolation. The first version wrapped only in `lower_cast_or_convert`, which left `"{sum(200u8, 100u8)}"` at 300 and `sum(200u8, 100u8) == 44u8` false (review 26, D3);
- a suffixed literal argument (`200u8`) reaches MIR as a cast of a literal and bound nothing; `remember_erased_scalar_call_result` takes the type from it.

## Not fixed

- The HIR interpreter still gives 300 for the two forms without a narrow binding (`.. as i64` and an inferred binding). Column 4 is measured on release at e8fe34b6523, where the narrow stores of another lane are in; before that every row was unwrapped (300, 200, 66000). Narrow stores and casts in the interpreter belong to that lane; this record is the note for it.

## Verification

- `test/01_unit/compiler/mir/generic_body_operators_spec.spl` "wraps a narrow result at the type the call bound" (native half): red without the fix, green with it.
- `test/fixtures/repro/rel100_value_gaps/generic_narrow_sum.spl`, 7 answers, native: before `44 300 -56 300 464 200 44`, after `44 44 -56 44 464 200 44`.
- Pending: the reproducer on a self-hosted compiler built from this source.
