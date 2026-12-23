# Native code takes the type of the first arm of an `if` or `match` expression

**Status:** VERIFICATION PENDING (P1)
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
