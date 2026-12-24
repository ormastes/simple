# Native code takes the type of the first arm of an `if` or `match` expression

**Status:** OPEN (P1). Two shapes of literal arms beside a `u64` are still signed (24 Dec 2026)
**Date:** 2026-12-23

## What goes wrong

In native code (LLVM IR of the tree, NoOpt) the value of an `if` or `match` expression has the type of its FIRST arm. A later arm of another integer type is cut or re-read to it. Silent wrong value. Found by review 75; release `37031b3216f` and the tip of `work/rel100-u64-narrow-unsigned-c21f` give the same.

| program | right | native | self-hosted interpreter (tip) |
|---|---|---|---|
| `val s = if c: b else: a` (b: u8, a: u64 = 2^63 + 1000, c false), `(s / 2) as i64` | 4611686018427388404 | 116 (the u64 cut to 8 bits) | right |
| the same with `val s: u64 = ...` declared | 4611686018427388404 | 116 | right |
| the same, `s > 300` | true | false | right |
| u8 arm first, u16 arm second (65535), `(s + s) * 2` | 262140 | 1020 | 262140 |
| u64 arm first, i64 or i8 arm second (-1), `s < 0` | true | false (read as a u64) | true |
| the last one in a three-way `if` and in a `match` | true | false | true |

## The rule to repair to

Decision 22 with amendment 1: the MIR result type is the joined type of all arms. The same type stays; two different integer types give i64; a u64 beside a narrower unsigned type stays u64. Each arm is converted to the joined type, and a declared type of the binding wins.

## Related

- `selfhosted_u64_beside_narrow_unsigned_signed_2026-12-23`: `binding_join_type` repaired the interpreter side of the u64 and narrow unsigned join only.

## Not measured

Optimised levels, Cranelift, rc.78 or another self-hosted binary, the Rust seed's own lanes. The numbers are the reviewer's (irprobe, seed 21c05364c248 running `src/compiler` as source).

## A literal arm beside u64 arms (2026-12-24, after review 89)

The MIR join (489a25f4fde) joins the types of typed arms. A plain literal arm has no type there and counts as an i64, so `if c: 1 else: a` with a u64 `a` was an i64 value: `a > 9223372036854775807` read false on both lanes.

Repair in HIR lowering (`u64_literal_arms_kind_v1`, `statements.spl`): when every typed arm is unsigned and one of them is a u64, a plain literal arm is given the u64 type, as a literal operand beside a u64 is. Nothing else is converted; the join of typed arms stays in MIR.

`test/01_unit/compiler/mir/int_arm_join_type_spec.spl`: 9 of 10 on release, 10 of 10 with the repair. The other nine cases pin what release has right on both lanes: u64 with a narrower unsigned arm, two other integer types, three-way if and match, a match on text or a tuple (fixture, compiled and run), element reads, a negated literal arm, a literal arm beside a u8 arm for an i64 slot, return or argument and where the value is unused (300, no refusal), and `val s: u8 = if c: b else: -1` staying E1003.

An earlier form of this branch (`work/rel100-native-arm-join-c21f`, reviews 86 and 89) joined all arms in HIR and refused a literal that does not fit the other arms. It is abandoned: the refusal was wrong for an i64 slot and for an unused value, and it hid `-1` from the u8 slot check.

Still wrong, not repaired here:
- A plain literal arm beside a u64 arm in a match on text or on a tuple (`match t: "b": 1; _: a`): for 9223372036854776808 `s / 2` is negative on both lanes, on release too. The literal arm is typed before the match is turned into nested tests, and that is not enough (review 92).
- A nested `if` of literals as an arm: `if c: (if d: 1 else: 3) else: a` with a u64 `a` is signed on both lanes (review 92).
- `val s = if c: b else: return 77` (u8), then `val t = if c: a else: s` with a u64 `a`: `t / 2` is signed on both lanes (-4611686018427387404 for 9223372036854776808).
- The interpreter reads a u64 that comes out of a match on text or on a tuple as signed; native is right.
- `narrow_int_binding_untyped_with_literal_arm_2026-12-24`.
