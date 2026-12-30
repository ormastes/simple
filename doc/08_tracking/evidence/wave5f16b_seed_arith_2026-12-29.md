# Wave 5F-16b Evidence: Rust Seed Narrow-Unsigned Division and JIT u64/f32 Float Comparison Parity

**Date:** 2026-12-29
**Base SHA:** `40c21b2d6088facf14c848c16c9985b99959a131` (`origin/release/1.0.0`, short `40c21b2d60`; rebuilt seed built on `2dd7aee5b3`, cleanly rebased with zero conflict onto `40c21b2d60`)
**Platform:** `linux-x86_64`
**Rebuilt Seed Artifact Digest (SHA-256):** `0e614a5a67ec65a7ae8aaa37166eb308cda23091867a9205c331295756d6940d` (`src/compiler_rust/target/release/simple`, removed before commit)
**Old Seed Baseline:** `7ceca7d5543f57c0c3ddada936494fdb983cd3fe`
**Bugs Closed:**
1. `seed_narrow_unsigned_beside_i64_divides_unsigned_2026-12-26` (P2)
2. `seed_jit_u64_max_not_equal_float_2026-12-23` (P2)

---

## Bug 1: `seed_narrow_unsigned_beside_i64_divides_unsigned_2026-12-26`

### Root Cause
1. **Rust seed Cranelift JIT (`src/compiler_rust/compiler/src/codegen/instr/core.rs`):**
   - `compile_binop` set `unsigned_divide = lhs_signed == Some(false) || rhs_signed == Some(false)`, so any narrow unsigned integer (`u8`, `u16`, `u32`) beside a signed integer (`i8`, `i16`, `i32`, `i64`) emitted `udiv`/`urem` instead of widening the narrow unsigned operand by value and performing signed 64-bit `sdiv`/`srem`. For `(-100 as i64) / 7u32` the JIT returned `2635249153387078788`, for `100u32 / (-7 as i64)` it returned `0`, and for `100u32 % (-7 as i64)` it returned `100`.
   - Non-float `BinOp::Div`/`BinOp::Mod` also consumed `coerce_binop_operands` outputs widened with unconditional `uextend` instead of `ensure_i64_typed(pre_lhs/pre_rhs, signed)`, losing sign bits on narrow signed operands (`i8`/`i16`/`i32`).
2. **Rust seed HIR & Cranelift VReg typing (`src/compiler_rust/compiler/src/hir/lower/expr/operators.rs`, `src/compiler_rust/compiler/src/codegen/instr/body.rs`):**
   - `u32 / i64` and `u32 % i64` kept the left operand's unsigned type `u32` instead of `i64` when the signed RHS is not an in-range non-negative plain integer literal, causing downstream signed comparisons (`(100u32 / (-7 as i64)) == -14`, `q < 0`) to treat the signed 64-bit quotient as unsigned.
3. **Rust seed LLVM backend (`src/compiler_rust/compiler/src/codegen/llvm/instructions.rs`):**
   - Mirrored the same `either_unsigned` `udiv`/`urem` dispatch, zero-extension of narrow signed `Div`/`Mod` operands, and `normalize_integer_width` truncation of `u8`/`u16`/`u32` divided by signed `i64`.
4. **Rust seed interpreter (`src/compiler_rust/compiler/src/interpreter/expr/ops.rs`):**
   - The old seed (`7ceca7d554`) returned `2454267012` / `0` / `100`; `origin/release/1.0.0` already guards narrow unsigned arithmetic via `uint_arith_wrap_width`, yielding `-14` / `-14` / `2` for both binary and compound `/=` / `%=`.

### Fix
1. Added `div_mod_is_unsigned(lhs_ty, rhs_ty)` in `src/compiler_rust/compiler/src/codegen/instr/core.rs`: returns `true` only when either operand is `u64` or both operands are statically unsigned (`u8`/`u16`/`u32` pairs), and `false` for narrow unsigned beside any signed operand.
2. Updated `BinOp::Div` and `BinOp::Mod` in `core.rs` to widen `pre_lhs`/`pre_rhs` via `ensure_i64_typed(..., lhs_signed/rhs_signed)` so narrow signed operands sign-extend and narrow unsigned operands zero-extend.
3. Updated `hir/lower/expr/operators.rs` and `codegen/instr/body.rs` (`binop_result_type`) to type mixed narrow-unsigned + signed `Div`/`Mod` as `TypeId::I64` (preserving `u8`/`u16`/`u32` when the RHS is a non-negative plain literal in range, e.g. `x_u32 / 2`).
4. Mirrored the `unsigned_div_mod` dispatch, signed extension, and non-truncating mixed result in `src/compiler_rust/compiler/src/codegen/llvm/instructions.rs`.

### Verification (RED -> GREEN)
- **Rust unit tests (`cargo test -p simple-compiler --lib -- ordering_dispatch_tests`):**
  - `div_mod_narrow_unsigned_beside_signed_uses_signed_64bit` + 5 sibling unit tests: `6 passed; 0 failed`.
- **Old seed (RED):**
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_narrow_unsigned_signed_div_repro_spec.spl`: `0 passed, 1 failed` (`RC=1`; `Expected 2635249153387078788 to equal -14`, `Expected 0 to equal -14`, `Expected 100 to equal 2`).
  - Interpreter `seed_narrow_unsigned_signed_div_repro_spec.spl`: `0 passed, 1 failed` (`RC=1`).
  - JIT `seed_narrow_unsigned_signed_div_prevention_spec.spl`: `1 passed, 3 failed` (`RC=1`).
  - Interpreter `seed_narrow_unsigned_signed_div_prevention_spec.spl`: `1 passed, 3 failed` (`RC=1`).
- **Rebuilt seed `0e614a5a67ec65a7ae8aaa37166eb308cda23091867a9205c331295756d6940d` (GREEN):**
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_narrow_unsigned_signed_div_repro_spec.spl`: `1 passed, 0 failed` (`RC=0`).
  - Interpreter `seed_narrow_unsigned_signed_div_repro_spec.spl`: `1 passed, 0 failed` (`RC=0`).
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_narrow_unsigned_signed_div_prevention_spec.spl`: `4 passed, 0 failed` (`RC=0`).
  - Interpreter `seed_narrow_unsigned_signed_div_prevention_spec.spl`: `4 passed, 0 failed` (`RC=0`).

### Specs
- Reproducer: `test/01_unit/compiler/mir/seed_narrow_unsigned_signed_div_repro_spec.spl`
- Prevention: `test/01_unit/compiler/mir/seed_narrow_unsigned_signed_div_prevention_spec.spl`

---

## Bug 2: `seed_jit_u64_max_not_equal_float_2026-12-23`

### Root Cause
Running the bug's reproducer command `cargo test -p simple-compiler --test mixed_int_float_equality_parity mixed_int_float_equality_jit` on `origin/release/1.0.0` (`2dd7aee5b3`) failed with `JIT failed at row 19`, and both halves of mixed integer/float comparison parity in `src/compiler_rust/compiler/src/codegen/instr/core.rs` (`coerce_binop_operands`) were implicated:
1. On the old seed (`7ceca7d554`), `coerce_binop_operands` converted `u64` via `fcvt_from_sint`, making `umax == 18446744073709551616.0` return `false` and `umax != 18446744073709551616.0` return `true` (Wave 5F-12b wired `int_to_float` with `fcvt_from_uint`, but `mixed_int_float_equality_jit` still ran a reduced `JIT_SOURCE` that omitted high-bit `u64` rows).
2. On `origin/release/1.0.0` (`2dd7aee5b3`), `coerce_binop_operands` still converted an integer operand compared against `f32` down to `types::F32` (`fcvt_from_sint.f32` / `fcvt_from_uint.f32`) instead of widening the `f32` operand to `types::F64` (exact for every `f32`) and converting the integer to `types::F64` (matching the interpreter's `numeric_float_equality` and `<`/`<=`/`>`/`>=`). For `wide: i64 = 16777217`, `wide == 16777216.0f32` rounded `16777217` to `16777216.0f32` and returned `true`, failing row 19 of `mixed_int_float_equality_jit`.
3. `nullable_eq_promotes_mixed_int_float` in `mixed_int_float_equality_parity.rs` also still carried a stale pre-fix assertion expecting `u64::MAX == -1` instead of mathematical cross-sign inequality (`!nullable_eq`).

### Fix
1. Added `widen_f32_for_int: bool` to `coerce_binop_operands` in `src/compiler_rust/compiler/src/codegen/instr/core.rs`, set to `true` for all six comparison operators (`Eq`, `NotEq`, `Lt`, `Gt`, `LtEq`, `GtEq`) and `false` for arithmetic (`Add`, `Sub`, `Mul`, `Div`, `Mod`). When `true` and one operand is `F32` beside an integer, `coerce_binop_operands` emits `fpromote(F64, f32_val)` and `int_to_float(..., F64, signed)` (`fcvt_from_uint.f64` for unsigned, `fcvt_from_sint.f64` for signed).
2. Unified `mixed_int_float_equality_parity.rs` so `mixed_int_float_equality_jit` executes the complete `SOURCE` (all 42 rows including `high`, `h1`, `umax == 18446744073709551616.0`, `umax != 18446744073709551616.0`, ordering of `umax` vs `2^64`, `high == 9223372036854775808.0f32`, and `wide == 16777216.0f32` / `wide != 16777216.0f32` / `wide > 16777216.0f32`) identically to `mixed_int_float_equality_interpreter`, and updated the stale `u64::MAX` vs `-1` assertion in `nullable_eq_promotes_mixed_int_float`.

### Verification (RED -> GREEN)
- **Rust tests on `2dd7aee5b3` pre-fix (RED):**
  - `cargo test -p simple-compiler --test mixed_int_float_equality_parity`: `1 passed; 2 failed` (`mixed_int_float_equality_jit` failed at row 19; `nullable_eq_promotes_mixed_int_float` failed at line 141).
- **Rust tests post-fix (GREEN):**
  - `cargo test -p simple-compiler --test mixed_int_float_equality_parity`: `3 passed; 0 failed` (both interpreter and JIT pass all 42 rows of `SOURCE`).
  - `cargo test -p simple-compiler --lib -- ordering_dispatch_tests`: `6 passed; 0 failed` (including `coerce_binop_int_f32_comparison_widens_both_to_f64`).
- **Old seed (RED):**
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_jit_u64_max_float_eq_repro_spec.spl`: `0 passed, 2 failed` (`RC=1`).
  - Interpreter `seed_jit_u64_max_float_eq_repro_spec.spl`: `2 passed, 0 failed` (`RC=0`).
  - JIT `seed_jit_u64_max_float_eq_prevention_spec.spl`: `1 passed, 2 failed` (`RC=1`).
  - Interpreter `seed_jit_u64_max_float_eq_prevention_spec.spl`: `3 passed, 0 failed` (`RC=0`).
- **Rebuilt seed `0e614a5a67ec65a7ae8aaa37166eb308cda23091867a9205c331295756d6940d` (GREEN):**
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_jit_u64_max_float_eq_repro_spec.spl`: `2 passed, 0 failed` (`RC=0`).
  - Interpreter `seed_jit_u64_max_float_eq_repro_spec.spl`: `2 passed, 0 failed` (`RC=0`).
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_jit_u64_max_float_eq_prevention_spec.spl`: `3 passed, 0 failed` (`RC=0`).
  - Interpreter `seed_jit_u64_max_float_eq_prevention_spec.spl`: `3 passed, 0 failed` (`RC=0`).
  - Existing `test/01_unit/compiler/u64_to_f64_comparison_spec.spl`: JIT `9 passed, 0 failed` (`RC=0`); Interpreter `9 passed, 0 failed` (`RC=0`).
  - Existing Wave 5F-12b specs (`seed_jit_u64_float_arith_repro_spec.spl`, `seed_jit_u64_float_arith_prevention_spec.spl`): JIT `1/1` and `3/3` (`RC=0`).

### Specs
- Reproducer: `test/01_unit/compiler/mir/seed_jit_u64_max_float_eq_repro_spec.spl`
- Prevention: `test/01_unit/compiler/mir/seed_jit_u64_max_float_eq_prevention_spec.spl`
