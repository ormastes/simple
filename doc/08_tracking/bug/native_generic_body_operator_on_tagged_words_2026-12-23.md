# An operator inside a generic body computes on the boxes

**Status:** FIXED (2026-12-26; evidence: doc/08_tracking/evidence/bootstrap_verification_x86_64_2026-12-26.md)
**Date:** 2026-12-23

A generic function has one erased body; its `T` values are tagged words. Native code applied `+ - * %`, unary `-` and `< <= > >=` to the words themselves and boxed the result a second time. The program is `test/fixtures/repro/rel100_value_gaps/generic_body_operators.spl`.

| line | every reference lane | rc.78 Cranelift | rc.78 LLVM |
|---|---|---|---|
| i64 `sum dif mul quo rem` of 5, 7 (17, 5) | 12 -2 35 3 2 | 96 -16 2240 3 16 | same as Cranelift |
| f64 `sum dif mul quo` of 1.5, 2.5 | 4.0 -1.0 3.75 0.6 | 505548260769938 -16 -1964097527846254319 0 | 525442180186258 -16 2944033095738738961 0 |
| text `sum("a", "b")` | ab | 416586749077874 | 391291940497842 |
| `less(2.5, 1.5)`, `more_eq(2.5, 2.5)` | false true | not run | true false |
| `twice`, `four` (a generic calling a generic) | 24 48 | 1536 24576 | 1536 24576 |
| `if a < b: a else: b`, `if c: a else: b` | 5 5 | 40 40 (`pick`) | 40 40 |
| `-a` for 5 and 1.5 | -5 -1.5 | not run | -40 -262721090093377 |

Reference lanes: Rust seed interpreter and JIT (sha256 4656de10f253) and rc.78 `run` (sha256 737153014fed); they agree on every line.

The same cause in a caller, found in the review of `native_generic_result_pair_arithmetic_on_tagged_words_2026-12-22`: with `var s = idt(a)`, `s = s * idt(b)` gave 2240, `s = s + idt(b)` 96, `s += b` 47, and `s += idt(b)` was lowered to `rt_array_extend_i64`, also with a declared `var s: i64`.

## Cause

- MIR lowering had no run-time arithmetic for two erased operands ("that gap is reported, not guessed") and fell through to the inline integer operator on the two words.
- The inline result was typed `i64`, so the generic body's return boxed it again.
- The join slot of `if c: a else: b` had no type, so the return boxed the word of the arm a second time.
- A `var` does not keep the scalar type of a generic call result, and `+=` took a tagged right-hand side for a non-numeric value.

## Fix

`src/compiler/50.mir`:

- `lower_erased_dynamic_binop_v1` (`expr_dispatch.spl`): `+ - * / %` and `< <= > >=` with a bare `T` operand call `rt_any_add/sub/mul/div/mod` and `rt_any_lt/gt/le/ge`, the helpers the Rust seed emits for the same operands; they exist in the C runtime, the Rust runtime and `simple_core/core_any_ops.spl`. A plain int or float beside a `T` is boxed first. The arithmetic result stays a tagged `T`.
- Unary `-` on a bare `T` is `rt_any_sub(0, a)`.
- `& | ^ << >>` with a bare `T` operand decode the words to integers, as the seed does, and box the result back (`both(6, 3)`, `either(6, 3)`, `up(3, 2)` gave 16, 56 and 1572864 on rc.78 Cranelift; right is 2, 7 and 12).
- `remember_join_of_type_param_words_v1` (`mir_lowering_stmts.spl`): an `if` or `if`-chain whose arms are all a bare `T` joins to that `T`.
- `lower_compound_combine`: a tagged right-hand side with a known scalar type is decoded; a place that holds a bare `T` is combined by the same helpers and keeps its type.

## Not fixed

- `+` with an i64 operand or sum outside -2^60..2^60: `rt_any_add` adds integers as raw words, so a heap-boxed wide integer is added as an address. `sum(1152921504606846976, 1152921504606846976)` gives 48050460218898 and `sum(9223372036854775807, 1)` gives 192201840891353 with the real C runtime. `- * / %` and the comparisons are right for those values. `rt_tagged_add` handles them, but MIR lowering admits it for the core-c runtime bundle only.
- A generic struct's getter: `Box(v: 5).get()` gives 0 in native code. See `native_generic_struct_getter_int_field_zero_2026-12-23`.
- A `u8` sum that leaves the type: `sum(200u8, 100u8)` is 44 on the seed and 300 on both self-hosted lanes.
- `match` arms that are all a bare `T` were not checked.
- `**` and `~` on a bare `T` were not changed and not run.

## Verification

- `test/01_unit/compiler/mir/generic_body_operators_spec.spl` on the Rust seed running `src/compiler` as source: 2 of 9 pass without the fix, 9 of 9 with it; a tenth case for `& | ^ << >>` was added with its fix. Integer programs run on the HIR interpreter and as LLVM IR built with clang; the C entry stands in for `rt_any_*` with integer-only versions, so that run proves the calls and their operands.
- The same IR linked once, by hand, against a C runtime archive built from release source on 2026-12-22 (`libsimple_rt.a`): 33 of 36 answers equal the interpreter's, among them f64 and f32 sums, products and ordering, text concatenation and ordering, a struct result, a generic method on f64, `var` with `+=`, and i64 `- *` and ordering at 2^62. The three that differ are the two wide `+` cases and the getter above.
- rc.78 `native-build --backend llvm` can only show the state before both fixes, for generic call results: `idt(1.5) + idt(2.5)` prints 525402770505874, the `f32` sum prints an address, and `idt("ab") + idt("cd")` ends in SIGSEGV. The seed JIT prints 4.0, 4.0 and abcd.
- A text scan of the first 8 body lines of the 690 generic functions in `src/compiler`, `src/lib`, `src/app` and `src/os` finds no operator between two bare-`T` parameters.
- Pending: the reproducer on a self-hosted compiler built from this source, with `compile --backend=cranelift` and `native-build --backend llvm`, prints the reference lines.

## Follow-up records (2026-12-23)

The items listed above as not fixed have their own records now:

- `+` outside the 61 bit payload: `native_generic_add_past_60_bits_2026-12-23` (fixed).
- `match` joins of `T` arms, `~` and `**`: `native_generic_match_join_and_complement_2026-12-23` (fixed; `**` is refused).
- `sum(200u8, 100u8)`: `native_generic_narrow_result_not_wrapped_2026-12-23` (fixed in native code; the HIR interpreter still gives 300).
- A bare `T` field of a generic struct: `native_generic_struct_getter_int_field_zero_2026-12-23` (fixed); of a generic class: `native_generic_class_field_raw_word_in_generic_code_2026-12-23` (open).
