# u64 `/ % < <= > >=` are signed on the HIR interpreter

**Status:** VERIFICATION PENDING (P1)
**Date:** 2026-12-23

The self-hosted HIR interpreter divides and orders two integers as `i64`, whatever their type. A `u64` of 2^63 or more is a negative number to it. The program is `test/fixtures/repro/rel100_value_gaps/u64_divide_order.spl`, with `wide = 16000000000000000000`.

| expression | right | rc.78 `run` |
|---|---|---|
| `wide / 4294967296` | 3725290298 | -569676997 |
| `wide % 1000000007` | 784 | -582343224 |
| `wide / 3` | 5333333333333333333 | -815581357903183872 |
| `18446744073709551615 / 2` | 9223372036854775807 | 0 |
| `wide < five`, `<=`, `>`, `>=` | false false true true | true true false false |

Native code is right for two `u64` operands: rc.78 `compile --backend=cranelift` and `native-build --backend llvm`, and both Rust seed lanes, print the right column.

A signed value against a `u64` (`fn below(a: i64, b: u64): a < b`) is the limit listed in the narrow-wrap record, and has a second cause in native code: both operands were compared unsigned, so `below(-1, 5)` is false on rc.78 Cranelift, rc.78 LLVM and the seed JIT. The seed interpreter gives true.

## Cause

- `eval_binop_values` asked for the operand's signedness only for `>>` and for an int beside a non-int. Int/int `Div`, `Mod` and the four orderings used the `i64` operators.
- A bare name carries no type in HIR, so the interpreter could not tell a `u64` local from an `i64` one.
- MIR lowering picked the unsigned compare when either side was `u64`.

## Fix

- HIR lowering (`expression_core.spl`, `int_typed_operand_v1`): the operands of `/ % < <= > >=` (and of the other arithmetic with a `u64` side) carry the integer type of their binding when one side is `u64`.
- Interpreter (`interpreter_binop.spl`, `interpreter_expr.spl`): with an unsigned operand, `/` and `%` are unsigned (`interp_u64_div`) and the orderings go by value (`interp_mixed_order`): a negative signed operand is below every unsigned one.
- MIR lowering (`expr_dispatch.spl`): a signed operand ordered against a `u64` is "signed side negative" joined with the unsigned compare. A plain literal beside a `u64` is a `u64` and keeps the single unsigned compare, also when it is 2^63 or more (`a < 18446744073709551615`).

A literal of 2^63 or more beside a `u64` was a negative `i64` on the interpreter: `fn lt_max(a: u64): a < 18446744073709551615` gives false for 5 on rc.78 `run` and on the seed interpreter. HIR lowering now types every unsuffixed literal beside a `u64` as `u64` (`hir_is_plain_int_literal`); before, only a literal with a non-negative word was.

## Not fixed

- The Rust seed JIT orders a signed value against a `u64` unsigned (`below(-1, 5)` is false). The seed interpreter is right.
- `==` and `!=` of a signed value and a `u64` were not changed and not run: they compare the words.
- Narrow unsigned types on the interpreter were not checked for this: their values fit in the positive `i64` range.

## Verification

- `test/01_unit/compiler/mir/u64_unsigned_ordering_spec.spl` on the Rust seed running `src/compiler` as source: 1 of 6 pass without the fix, 8 of 8 with it (the narrow signed case and the large literal case were added later; the literal case failed on both lanes with the first version of the fix). Each case runs on the HIR interpreter and as LLVM IR built with clang; one case at `OptLevel.Speed`.
- `test/01_unit/compiler/mir/same_width_unsigned_binop_spec.spl` pinned the single compare for `i32` against `u64`; it now pins the join for the four orderings.
- Pending: the reproducer on a self-hosted compiler built from this source prints the header lines with `run`, `compile --backend=cranelift` and `native-build --backend llvm`. The self-hosted Cranelift backend was not run on the new MIR.
