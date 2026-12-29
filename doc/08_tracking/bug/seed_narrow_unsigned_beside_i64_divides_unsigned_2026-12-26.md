# Rust seed: `/` and `%` of a narrow unsigned value and a signed one divide unsigned

**Status:** CLOSED (P2, fixed 2026-12-29 — see `doc/08_tracking/evidence/wave5f16b_seed_arith_2026-12-29.md`)
**Date:** 2026-12-26

## What goes wrong

Both seed lanes read the signed operand as unsigned. The numbers are wrong and no message is given.
Measured on release `d776189cb8c`, seed s198h, aarch64 Linux.

| operation | self-hosted interpreter | native | seed interpreter | seed JIT |
|---|---|---|---|---|
| `(-100 as i64) / 7u32` | -14 | -14 | 2454267012 | 2635249153387078788 |
| `100u32 / (-7 as i64)` | -14 | -14 | 0 | 0 |
| `100u32 % (-7 as i64)` | 2 | 2 | 100 | 100 |

## Rule (decided 2026-12-26)

Every u8, u16 and u32 fits in an i64. The unsigned operand is widened by value and the operation is a signed 64-bit one: -14 and 2. The self-hosted lanes are right.

An i64 beside a u64 is another case: the self-hosted compiler refuses it (`E-HIR-MIXED-SIGN-DIV`), and that stays.

## Repair

One spec with these cases in every lane, red first, beside `test/01_unit/compiler/mir/narrow_int_same_width_wrap_spec.spl`.

## Related

- `interp_uint_mixed_int_arith_diverges_from_jit_2026-11-06`: the missing wrap of `+ - *` in the seed. Division chooses its sign separately.
- `test/01_unit/compiler/mir/compound_assign_same_as_binary_spec.spl` pins the self-hosted lanes, for `x / y` and `x /= y`.
