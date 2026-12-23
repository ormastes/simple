# Native code: an operator on two results of a generic call computes on their boxes

**Status:** CLOSED, fixed by `5797bcc6610`. An admitted Stage 2 with the fix (sha256 `e5941fe64de1`, source `52511d7e419`) builds the right program with Cranelift and LLVM. Evidence: `doc/08_tracking/evidence/bugclose_v1_2026-12-23.md`.
**Date:** 2026-12-22

A free generic function returns its `T` as a tagged word (a small integer is `value * 8`). With such a word on both sides of an operator, MIR lowering decoded neither. The program is `test/fixtures/repro/rel100_value_gaps/generic_result_pair.spl`.

| lane | output |
|---|---|
| Rust seed, interpreter and JIT | `sum32=12 sum64=12 bound=35 product=35 minus=-5` |
| rc.78 `run` | `sum32=12 sum64=12 bound=35 product=35 minus=-5` |
| rc.78 `compile --format=native --backend=cranelift` | `sum32=96 sum64=96 bound=2240 product=2240 minus=-40` |
| rc.78 `native-build --backend llvm` | `sum32=96 sum64=96 bound=2240 product=2240 minus=-40` |

`idt(1.5) + idt(2.5)` printed 557314931163282 on rc.78 Cranelift: the two heap boxes were added as integers.

## Cause

`decode_erased_binop_operands` (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`) decodes an erased operand to the type of the plain operand beside it. Two erased operands passed through unchanged, because inside a generic body the type is not known. In a caller that is not generic the type is known from the arguments, and nothing used it. Unary `-` and `~` had no decode at all.

## Fix

- `remember_erased_scalar_call_result` (`switch_operators_calls.spl`) records, for the result local of a call to a function that returns a bare `T`, the integer, float or bool type that every argument in a bare `T` slot carries. The word stays tagged and the local stays `T`-typed, so the consumers that already decode it are unchanged.
- A `val` binding of such a result keeps the record. A `var` does not.
- `decode_erased_binop_operands` decodes both operands when both have a record. Unary `-` and `~` decode an operand that has one.
- The record is reset per function with the other per-local tables.

With the operands decoded to `i32`, the sum of two `i32` results wraps at 32 bits, as `i32 + i32` does since `selfhosted_signed_narrow_int_no_wrap_2026-12-22`.

## Not fixed

- An operator inside a generic body: `fn sum<T>(a: T, b: T) -> T: a + b` gives 96 for `sum(5, 7)` in rc.78 native code, and `fn neg<T>(a: T) -> T: -a` gives -40 for `neg(5)`. The body has no type to decode to; the comment in `decode_erased_binop_operands` records that gap.
- A `var` bound to a generic result, and a result bound to a text, array or record type.
- The seed interpreter and rc.78 `run` give 2147483648 for `(idt(a) + idt(b)) as i64` at the `i32` maximum plus 1; the seed JIT and the fixed native lowering give -2147483648.

## Verification

- `test/01_unit/compiler/mir/generic_result_arithmetic_spec.spl` on the Rust seed running `src/compiler` as source (HIR interpreter, and LLVM IR built with clang and run): 2 of 8 pass without the fix, 8 of 8 with it. The i64 boxing calls of the runtime are replaced by stand-ins in that spec, and the f64 case reads the IR text.
- Done on 2026-12-23: the Stage 2 named above builds the reproducer with `compile --format=native --backend=cranelift` and with `native-build --backend llvm`. Both programs print the seed's line.

## A mutable variable bound to a generic result (fixed 2026-12-23)

The review of 2026-12-23 found these native results, the same before and after the fix, with `a = 5`, `b = 7` and `fn idt<T>(x: T) -> T: x`:

| program | native | expected |
|---|---|---|
| `var s = idt(a)`, then `s = s * idt(b)` | 2240 | 35 |
| `var s = idt(a)`, then `s = s + idt(b)` | 96 | 12 |
| `var s = idt(a)`, then `s += b` | 47 | 12 |
| `var s = idt(a)`, then `s += idt(b)` | lowers to `rt_array_extend_i64` | 12 |

A declared `var s: i64` with the last form does the same. Results of type f32, f64, text and struct, and generic methods, were not run natively.

Fixed under `native_generic_body_operator_on_tagged_words_2026-12-23`, together with operators inside a generic body: the four programs and the declared `var s: i64` form give 35, 12, 12 and 12 in `test/01_unit/compiler/mir/generic_body_operators_spec.spl`. f64, f32, text and struct results were run once against the real C runtime (that record, "Verification"); a generic struct's getter is `native_generic_struct_getter_int_field_zero_2026-12-23`.
