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

## Review follow-up (2026-12-23)

- **Speed.** The first version asked for the signedness of both operands of every integer `/ % < <= > >=`. Now the interpreter tests `has_type_` first, and for a stamped operand the operator class second: HIR lowering stamps an operand only where its type matters, so the unstamped i64 path has one field test for each side. Measured with an i64 loop of 14,000 iterations on the HIR interpreter (three operators and two comparisons each), user CPU seconds, runs alternated, host load 30 to 45:

  | run | seed sha256 | release source | first version | now |
  |---|---|---|---|---|
  | 7 each, at the tip before the merge | 4656de10f253 | median 28.73, min 24.83 | 32.33, 26.74 | 26.41, 23.90 |
  | 7 each, at the merge, private seed copy | 471f3e4839dc | 30.85, 27.24 | 30.92, 29.24 | 31.48, 27.49 |
  | 6 each, `var s: i64` and `var i: i64`, final code | 471f3e4839dc | 32.58, 31.05 | not run | 30.21, 28.86 |

  Runs of one side spread by up to 30%, so these numbers cannot show a 2% bound. By the minimum, the first version is 7 to 8% slower than release source in both runs and the current code is between 7% faster and 1% slower. Rows 1 and 2 measured the `has_type_` gate alone; the operator class test for a stamped operand was added after them and is in row 3. No run mixes two seeds.
- **`==` and `!=`** of a signed value and a `u64` compare by value on both lanes: `-1 == 18446744073709551615u64` is false. Both seed lanes say true. A text scan for a `u64` name compared with a negative literal finds 9 lines in `src`; in all 9 the other side is signed.
- **`/` and `%`** of a signed value and a `u64`: both seed lanes read the signed side as a `u64` (`-10 / 5u64` is 3689348814741910321, `-7 % 5u64` is 4), which is not right by value, and a negative quotient has no `u64` value. HIR lowering refuses it: `E-HIR-MIXED-SIGN-DIV`, asking for a cast. A plain literal beside a `u64` is a `u64` and is not refused. Refused shapes, by probe: an annotated or inferred signed local, a field, a constant, a call result and `xs.len()`. Not refused: a `for` variable, a literal, a product of literals, a cast.
- **Census for the new error.** 418 files of `src/compiler`, `src/lib`, `src/app` and `src/os` have a `/` or `%` on a line that names a `u64` thing. Each was parsed and lowered alone by the self-hosted front end with the check on (the seed runs it as source; a control file with `u / n` is reported). One site is refused, `src/os/tools/simplebox/simplebox_fs_applets.spl:627` (`entries.len() / 2u64`), and has a cast now. Limit: a file lowered alone does not know types from other modules, so a site whose `u64` or signed operand type comes from an import is not counted.

## Not fixed

- The Rust seed: its JIT orders a signed value against a `u64` unsigned (`below(-1, 5)` is false), both lanes compare `-1 == 18446744073709551615u64` as true, and both accept the mixed `/` and `%`.
- A mixed `/` or `%` whose operand types HIR lowering does not know (a call result without a typed binding) is not refused.

## Verification

- `test/01_unit/compiler/mir/u64_unsigned_ordering_spec.spl` on the Rust seed running `src/compiler` as source: 1 of 6 pass without the fix, 10 of 10 with it (the narrow signed, large literal, equality and refusal cases were added later; the literal case failed on both lanes with the first version of the fix). Each case runs on the HIR interpreter and as LLVM IR built with clang; one case at `OptLevel.Speed`.
- `test/01_unit/compiler/mir/same_width_unsigned_binop_spec.spl` pinned the single compare for `i32` against `u64`; it now pins the join for the four orderings.
- Pending: the reproducer on a self-hosted compiler built from this source prints the header lines with `run`, `compile --backend=cranelift` and `native-build --backend llvm`. The self-hosted Cranelift backend was not run on the new MIR.
