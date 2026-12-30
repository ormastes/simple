# Rust seed: `~` of an unsigned value is wrong, and its two lanes disagree

**Status:** CLOSED on 2026-12-24, checked with a seed built from 2d6841e1801 (evidence/rel100_c21f_seed6_rows_2026-12-24.md).
**Date:** 2026-12-23

`test/fixtures/repro/rel100_value_gaps/unsigned_bitnot.spl` with `a` of 0, seed sha256 `7822808ad2d7`, linux aarch64:

| Expression | Value of the type | Interpreter | JIT |
|---|---|---|---|
| `(~a) as i64`, `u32` | 4294967295 | -1 | -1 |
| `~a == 4294967295u32` | true | false | false |
| `(~a) >> 4u32` | 268435455 | -1 | 1152921504606846975 |
| `~a` returned as `u32` | 4294967295 | 4294967295 | -1 |
| `(~a) as i64`, `u8` | 255 | -1 | -1 |
| `(~a) >> 60u64`, `u64` | 15 | -1 | 15 |

The self-hosted half is `selfhosted_unsigned_bitnot_lanes_disagree_2026-12-22`, fixed and closed. A seed change needs a seed
build and a redeploy.

## Resolution (2026-12-23, source fix pending rebuilt seed deployment)

- `src/compiler_rust/compiler/src/interpreter/expr/ops.rs`: `UnaryOp::BitNot`
  now preserves `Value::UInt { width }` (masking at 8/16/32/64 bits) and wraps
  narrow signed `Value::Int` values using `static_int_width`/`wrap_signed`,
  matching `UnaryOp::Neg`.
- `src/compiler_rust/compiler/src/codegen/instr/basic_ops.rs`: `UnaryOp::BitNot`
  now narrows and zero-extends `U8`/`U16`/`U32` (and sign-extends `I8`/`I16`/`I32`)
  to `types::I64`, matching `UnaryOp::Neg` and preventing high-bit sign leakage.
- `src/compiler_rust/compiler/src/codegen/mir_inline.rs`: `remap_param_load`
  no longer forwards `u8`/`u16`/`u32`/`u64` parameter loads directly from
  untyped caller `ConstInt`s, preserving parameter width/signedness across inlining.
- `src/compiler_rust/compiler/src/mir/lower/lowering_expr_ops.rs`: `lower_unary_expr`
  emits an identity typed `MirInst::Cast` for `UnaryOp::BitNot` on narrow/unsigned
  integer operands so literal and subexpression operands retain their declared type
  in `vreg_types`.
- `src/compiler_rust/compiler/src/codegen/llvm/{instructions.rs,functions.rs,emitter.rs}`:
  `compile_unaryop` now takes `operand_ty` and narrows+extends `UnaryOp::BitNot`
  results for `u8`/`u16`/`u32`/`i8`/`i16`/`i32` on LLVM too.
- Added regression tests in `src/compiler_rust/compiler/tests/unsigned_bitnot_test.rs`
  covering all expressions in `unsigned_bitnot.spl` plus `u16`, non-zero `u32`,
  signed `i32`, direct literals, and subexpressions across both interpreter and
  Cranelift JIT.
- Closed for the interpreter and the JIT; the LLVM half of the change has not been run.
