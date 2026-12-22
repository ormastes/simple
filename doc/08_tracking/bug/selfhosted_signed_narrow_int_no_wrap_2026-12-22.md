# Self-hosted compiler: narrow integer arithmetic does not wrap at its width

**Status:** VERIFICATION PENDING (P1)
**Date:** 2026-12-22

`x + y` with two `i32` operands kept 64 bits. A division, right shift, comparison or widening cast of the result then used a value that `i32` cannot hold. The program below is `test/fixtures/repro/llvm_i32_wrap/main.spl`.

| lane | half_product, compare_sum, widen, shift, half_u32, narrow |
|---|---|
| Rust seed | `32768 true 65536 -1073741824 32768 true` |
| rc.78 `run` | `2147516416 false 4295032832 1073741824 2147516416 false` |
| rc.78 `compile --backend=cranelift` | `2147516416 false 4295032832 1073741824 32768 true` |
| rc.78 LLVM `native-build` | `-2147450880 false 4295032832 1073741824 32768 true` |

## Cause

- MIR lowering kept the operand type only for `u8`, `u16` and `u32` with `+ - * **`. A signed result, a quotient or a shift got type `i64`.
- A signed narrow value compared with a wider integer: MIR cast the wider operand down, so `5i32 < 4294967296` was false.
- LLVM marked `i32` arithmetic `nsw`.
- The HIR interpreter's `Value.Int` has no width and nothing told it the type of a result.
- The MIR constant folder computed in 64 bits and stored the unwrapped value in a narrow constant.

## Rule implemented

The rule is what the seed does wherever its interpreter and JIT agree. `narrow_int_result_code` (`src/compiler/20.hir/hir_operators.spl`) states it once, for HIR typing and for MIR.

- Two operands of one narrow type give that type for `+ - * / % ** & | ^`. So does an unsuffixed non-negative literal that fits beside a narrow operand.
- `>>` has the type of its left operand. `<<` does too for `i8`, `i16`, `i32` and `u32`.
- Unary minus keeps the type; `~` keeps it for signed types.
- A comparison widens the narrow operand. The wider one is never truncated.
- A compound assignment wraps at the type of its target.
- `i64` and `u64` arithmetic is unchanged.

## Left alone, because the seed's two lanes disagree

- `u8` and `u16` `<<` (see `interp_uint_mixed_int_arith_diverges_from_jit_2026-11-06`).
- A negated or suffixed literal: `x + -1`, `x + 1i64`.
- A negative signed value compared with a `u64`. Both operands compare as `i64`, as before for values that fit. A `u64` of 2^63 or more is still compared as negative.

A literal that does not fit stays wide by decision. The seed wraps some of these: `100i8 + 200` is 44 and `5i32 + 5000000000` is 705032709.

GPU kernels keep their previous signed result types and comparisons.

## Cranelift and `phase2_crc32_i64_width_spill_2026_10_27`

`test/fixtures/repro/rel100_c21f_b/narrow_width_ops.spl` should print the right answer except for its `u8` shift, which stays 4080. This is from reading the adapter, not from a run. It keeps integers in 64 bits and narrows a `BinOp` or a `Cast` at its destination type. MIR used to give these shifts, and `u32` arithmetic with a plain literal, an `i64` destination. Now `+ - *` have the narrow destination and a shift is followed by a cast to it. No adapter change is known to be needed.

## Cost

One `i32` loop, `h = h * 31 + i`, 10^9 iterations, `clang -O2` on aarch64: 0.78 to 0.80 s before and after, with identical machine code. The generated IR uses `mul i32` and `add i32` and no longer extends and truncates in each step. A loop that widens `i * k` to `i64` in every iteration went from 0.128 to 0.145 s, because the wrapped value must be extended; it gave a wrong sum before.

The HIR interpreter's `i64` path is unchanged: 600 calls of a small `i64` function took 1.34 s before and after. Lowering 33 `src/lib` and `src/compiler` files gave the same errors before and after; HIR lowering took 20.1 s before and 21.1 s after (one run each, not alternated).

## Changed expectation

`interpreter_narrow_int_range_spec.spl` pinned 258 in a `u8` array element after `declared_xs[0] += 258`. PR #17651 (todo 1147, commit `1c08b1dceaf`) added it in a test of the E1003 literal check. No record found says 258 is intended. The terms of that program, one by one:

| lane | `256 as u8` | `x -= 200` (i8 127) | `xs[0] = 256` | `declared_xs[0] += 258` |
|---|---|---|---|---|
| seed interpreter | 0 | -73 | 256 (through a variable) | 2 |
| seed JIT | 0 | -73 | 0 (through a variable) | 2 |
| rc.78 LLVM `native-build` | 0 | -73 | 0 | 2 |
| HIR interpreter, before | 256 | -73 | 256 | 258 |
| HIR interpreter, after | 256 | -73 | 256 | 2 |

The seed rejects the literal `xs[0] = 256` with E1003, so its rows assign a variable holding 256.

## Casts and plain stores in the HIR interpreter

Fixed separately: `selfhosted_hir_interp_narrow_cast_store_keeps_wide_2026-12-22`. There `xs[0] = 256`, `declared_xs[0] += 258` and `x -= 200` on an `i8` became E1003, so the program in the table above is no longer accepted.

## Verified

- `test/01_unit/compiler/mir/narrow_int_same_width_wrap_spec.spl`, on the seed running `src/compiler` as source. Each program runs on the HIR interpreter and as LLVM IR built with clang.
- The MIR destination types the Cranelift adapter wraps at: the same spec and `same_width_unsigned_binop_spec.spl`.

## Not verified

- No self-hosted binary was built from the fix, so the four lanes above were not re-run.
- Cranelift output was not executed.
