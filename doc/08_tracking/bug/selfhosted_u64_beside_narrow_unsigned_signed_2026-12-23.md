# The result of `+ - *` between a u64 and a narrower unsigned value is read as signed

**Status:** FIXED (P1, verified 2026-12-27 wave1a-vp-verify)
**Date:** 2026-12-23

## What goes wrong

A `u64` beside a `u8`, `u16` or `u32` gives a result that the next operation reads as an `i64`. With `a: u64 = 2^63 + 1000` and `b: u8 = 1`:

| expression | right | self-hosted, both lanes |
|---|---|---|
| `(a + b) > 5` | true | false |
| `((a + b) / 2) as i64` | 4611686018427388404 | -4611686018427387403 |
| `(a - b) > 5`, `(b + a) > 5` | true | false |
| `(a * b) > 5` with a = 3074457345618258603, b = 3 | true | false |
| `val s = a + b` then `(s / 2) as i64` | 4611686018427388404 | -4611686018427387403 |
| `(a \| b) > 5`, `(a ^ b) > 5`, `(a ** b) > 5` | true | false |
| `(h.w + s.v) > 5` through a `u64` and a `u8` field, `(ws[0] + xs[0]) > 5` through elements | true | false |
| `val s = if c: a else: b` then `(s / 2) as i64` | 4611686018427388404 | interpreter -4611686018427387404; native right only because the u64 arm comes first |

The same for `u16` and `u32`. No error and no warning: a silent wrong value. The direct operations are right (`a / b`, `a % b`, `a > b`, `b < a`, also through fields and elements), and so is `a << b` and `a >> b`, which take the type of the left operand.

Where it was seen: release `63914034d07`, the self-hosted HIR interpreter and the LLVM IR of the same tree built with clang, both run from source by the Rust seed. rc.78 `run` prints the same values for `fn mix(a: u64, b: u8)` (-9223372036854775807, false, false, -4611686018427387903 for the sum of 2^63 and 1, its two comparisons with 5 and its half). The Rust seed's own interpreter is right.

## Cause

Not the cause of `selfhosted_u64_divide_and_order_signed_2026-12-23`: there the operation read its operands signed. Here the operation is right and its result has no type.

- HIR lowering (`expression_core.spl`) typed the result of arithmetic as `u64` only when the other side is a `u64` or a plain literal. Beside a `u8` the node had no type, and the interpreter reads the sign of `/`, `%` and the orderings from the operand's type.
- MIR lowering (`expr_dispatch.spl`) has the same condition of its own for the MIR result type: `i64` beside a `u8`.
- A third site, on the interpreter only: the join of two branch types (`binding_join_type`) knows only identical types, so `val s = if c: a else: b` gave the local no type. Native code is right only when the u64 arm comes first: it takes the type of the first arm of an `if` or `match` expression, which is its own defect (`native_if_match_value_takes_first_arm_type_2026-12-23`, review 75) and is not repaired here.

## The rule

Decision 22 with amendment 1: a `u64` beside a narrower unsigned type stays a `u64`. A `u64` beside a signed type is unchanged by this repair (it has the mixed-sign diagnostics).

## Repair

- HIR lowering: `+ - * / % ** & | ^` with a `u64` on one side and a `u8`, `u16` or `u32` on the other has the type `u64`; each operand carries its own type.
- MIR lowering: the same operations have the MIR result type `U64` (`mir_type_is_narrow_unsigned_v1`). The operands were already widened to `U64` by `mir_narrow_unsigned_integer_common_type`.
- `binding_join_type`: a `u64` arm and a narrower unsigned arm join to the `u64`.

A compound assignment (`s += b` with `s: u64`) was right before: the slot gives the type. Unary minus keeps the type of its operand and has no second operand.

## Verification

All on the Rust seed running `src/compiler` as source (private seed, sha256 471f3e4839dc); the native column is the LLVM IR of the tree built with clang.

- `test/01_unit/compiler/mir/u64_unsigned_ordering_spec.spl`: 10 of 15 without the repair (the five new cases fail; `0 -4611686018427387403 0 0 0 -4611686018427387403` on both lanes for each of `u8`, `u16`, `u32`, the same wrong values for constants at `OptLevel.Speed`), 15 of 15 with it. The field and element case runs on the interpreter only: the spec's clang harness does not link the runtime that structs and arrays need.
- A 38-answer program (`+ - * / %`, the orderings, each of `u8`, `u16`, `u32` on either side, fields, elements, a local sum): 16 answers wrong on both lanes before, 38 right on both after.
- A 7-answer program linked with the C runtime (a sum through a field and through an array element, the joined branches, `**`): before, the interpreter has 6 wrong and native code 5 (the joined branches are right there, with the u64 arm first); after, 7 right on both lanes.
- Neighbours: `same_width_unsigned_binop_spec` 10 of 10, `narrow_int_same_width_wrap_spec` 20 of 20, `interpreter_narrow_int_range_spec` 11 of 11, `u64_shift_right_unsigned_spec` 6 of 6.

Not run: rc.78 or any other self-hosted binary, Cranelift, the Rust seed's own lanes. To check on the next Phase 3 binary: `fn mix(a: u64, b: u8)` above with `run` and with `native-build`.
