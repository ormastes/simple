# Self-hosted compiler: `>>` of a u64 fills with the sign bit

**Status:** CLOSED 2026-12-25, see `doc/08_tracking/evidence/vpclean_r3b_2026-12-25.md`
**Date:** 2026-12-22

A u64 of 2^63 or more was shifted right as an i64 when it came from a typed local, a literal or a sum. The program is `test/fixtures/repro/rel100_value_gaps/u64_shift_right.spl`.

| lane | param, local, cast, lit, expr |
|---|---|
| Rust seed, interpreter and JIT | `9223372036854775807 3725290298 9223372036854775807 9223372036854775807 15` |
| rc.78 `run` | `-1 -569676998 -1 -1 -1` |
| rc.78 `compile --format=native --backend=cranelift` | `9223372036854775807 3725290298 9223372036854775807 9223372036854775807 -1` |
| rc.78 `native-build --backend llvm` | `9223372036854775807 -569676998 9223372036854775807 -1 -1` |

## Cause

Both native backends and the HIR interpreter read the sign of `>>` from the type of the left operand.

- MIR gave every integer operator the result type `i64`, so `(a + b) >> n` with two u64 operands shifted an `i64`, and `val wide: u64 = (a as u64) * (b as u64)` bound the name to that `i64` local.
- `val big: u64 = 18446744073709551615` bound the name to the literal's `i64` local.
- In HIR a bare name carries no type, so the interpreter's `interp_hir_expr_unsigned(left)` was false for every variable.

## Fix

- MIR (`expr_dispatch.spl`): `+ - * / % ** & | ^` of two u64 operands and `<<` `>>` of a u64 give a u64. LLVM also stops marking such a sum `nsw`.
- MIR (`mir_lowering_stmts.spl`): an `i64` initializer of a binding declared `u64` is cast to `u64`.
- HIR (`expression_core.spl`): the same operators carry the type `u64` on the expression, and the left operand of a u64 shift carries its type.

## Relation to `u64_shift_signed_outside_typed_fn_2026-09-03`

Not the same defect, so that record stays closed. It is about the Rust seed's interpreter, and its program is right on the seed today (both lanes print the values above). This record is about the self-hosted lanes, where the seed's fix has no effect.

## Follow-up (2026-12-23)

- A plain literal beside a u64 takes its type, in HIR and in MIR. Before this, `((a + 1) >> 60u64)`, `((a * 31) >> 7u64)`, `((a | 1) >> 1u64)` and `((1 + a) >> 60u64)` with `a` = 2^63 were -8, -72057594037927936, -4611686018427387904 and -8 on both lanes.
- The spec has 6 cases now, one of them at `OptLevel.Speed`; 6 of 6 pass.

## Not fixed

- With `run`, `>>` still sign-fills when the left operand is a tuple element, a branch value or a coalesced `u64?` (`test/fixtures/repro/bugclose_c1/u64_shift_untyped_operand.spl`, 2026-12-23). Cranelift is right.
- On the HIR interpreter `/`, `%` and `< <= > >=` of two u64 values are still signed: for `wide` = 16000000000000000000, `wide / 4294967296` is -569676997, `wide % 1000` is -616 and `wide > 5` is false (rc.78 `run` and the current source). Both native lanes are right there. `Value.Int` has no sign, and those operators take no type from their operands.
- A negative signed value compared with a u64, as listed in `selfhosted_signed_narrow_int_no_wrap_2026-12-22`.

## Verification

- `test/01_unit/compiler/mir/u64_shift_right_unsigned_spec.spl` on the Rust seed running `src/compiler` as source (HIR interpreter, and LLVM IR built with clang and run): 1 of 4 pass without the fix, 4 of 4 with it.
- HIR lowering time on the seed, 3 alternated pairs, ms without / with the fix: `sha256.spl` 1762 1715 1760 / 1755 1770 1814; `statements.spl` 4072 6372 4145 / 3747 3730 4132. No slowdown.
- Met on 2026-12-23 by a Stage 2 built from 92c632e24ed: the reproducer through a self-hosted compiler built from this source, with `run`, with `compile --format=native --backend=cranelift` and with `native-build --backend llvm`. All three must print the seed's line.
