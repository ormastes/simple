# `~` of an unsigned narrow value: the lanes disagree

**Status:** CLOSED (P2), fixed by `31584586e1c`. An admitted Stage 2 with the fix (sha256 `e5941fe64de1`, source `52511d7e419`) prints the nine values with `run`, Cranelift and LLVM. The seed half is a row of its own. Evidence: `doc/08_tracking/evidence/bugclose_v1_2026-12-23.md`.
**Date:** 2026-12-22

`(~a) as i64` with a `u32` `a` of 0 was 4294967295 in self-hosted native code and -1 on the self-hosted HIR interpreter and on both lanes of the Rust seed. The program is `test/fixtures/repro/rel100_value_gaps/unsigned_bitnot.spl`.

| lane | wide | same | shifted | ret | wide8 | wide64 |
|---|---|---|---|---|---|---|
| value of the type | 4294967295 | true | 268435455 | 4294967295 | 255 | 15 |
| self-hosted native (LLVM IR from this source) | 4294967295 | true | 268435455 | | 255 | 15 |
| self-hosted HIR interpreter, before | -1 | false | -1 | | -1 | -1 |
| Rust seed interpreter | -1 | false | -1 | 4294967295 | -1 | -1 |
| Rust seed JIT | -1 | false | 1152921504606846975 | -1 | -1 | 15 |

`same` is `~a == 4294967295u32`, `shifted` is `(~a) >> 4u32`, `ret` is the result of `fn ret(a: u32) -> u32: ~a`, `wide64` is `(~a) >> 60u64` for a `u64`.

## What is right

- The documentation says only that `~a` is "Bitwise NOT" (`doc/07_guide/quick_reference/syntax_quick_reference.md`).
- The two seed lanes do not agree with each other: the shift differs, and the JIT returns -1 from a function declared `-> u32`. Neither is a usable reference.
- `selfhosted_signed_narrow_int_no_wrap_2026-12-22` made HIR leave `~` of an unsigned narrow value untyped "as the seed does", while MIR lowers it at the operand's type. So the two self-hosted lanes disagreed.
- A `u32` cannot hold -1, and `-a` already keeps the type of an unsigned operand. Decision: `~` keeps the type of its operand, as native code already computes it. The library depends on nothing else: `sha256_core.spl:44`, `sha1.spl:38` mask the result with a `u32`, and `poly1305.spl:225` stores it in a `u32`.

This reverses the rule that `selfhosted_signed_narrow_int_no_wrap_2026-12-22` (PR #19684) chose for unsigned `~`, and it differs from both seed lanes for `wide`. All 331 lines with `~` in `src/lib`, `src/compiler`, `src/app` and `src/os` were read: none widens or compares the result of `~` on an unsigned narrow value without a mask or a store.

## Fix

HIR (`expression_core.spl`): `-` and `~` of a narrow integer, signed or unsigned, carry the operand's type, so the interpreter wraps the result. `-` and `~` of a `u64` carry `u64`, so a later `>>` is logical. Native code is unchanged.

## Not fixed

- The Rust seed: both lanes still give -1 for `(~a) as i64`, and they disagree on `(~a) >> n` and on the returned value. A seed change needs a seed build and redeploy. Tracked as [`seed_unsigned_bitnot_width_wrong_in_both_lanes_2026-12-23`](seed_unsigned_bitnot_width_wrong_in_both_lanes_2026-12-23.md).

## Verification

- `test/01_unit/compiler/mir/unsigned_bitnot_width_spec.spl` on the Rust seed running `src/compiler` as source (HIR interpreter, and LLVM IR built with clang and run): 0 of 3 pass without the fix, 3 of 3 with it. A fourth case runs at `OptLevel.Speed`; 4 of 4 pass. Without the fix the native half of every case was already right.
- Done on 2026-12-23: the reproducer on the Stage 2 named above, with `run`, prints the first line of the table.
