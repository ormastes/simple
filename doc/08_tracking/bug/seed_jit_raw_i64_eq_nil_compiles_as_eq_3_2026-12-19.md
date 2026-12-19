# Seed JIT: raw `i64` compared with `nil` compiles as `== 3`

**Status:** FIXED (P2)
**Found:** 2026-12-19 (PR #18482, `host_heap.spl` probe & `Map<i64, _>`).

## Symptom

In `src/compiler_rust/compiler/src/mir/lower/lowering_expr_ops.rs`, `lower_binary_expr` lowered `BinOp::Eq | BinOp::NotEq` between an unboxed non-optional scalar (`i64`, `bool`, `u8`..`u64`, `char`) and `HirExprKind::Nil` via the default integer comparison against `lower_nil_expr()` (`ConstInt { value: 3 }`). Consequently `(3 == nil)` evaluated to `true`, so atomic handle `#3` from `atomic_int_new(0)` read as `nil` and `Map<i64, _>` failed under the JIT.

## Fix

Added `is_unboxed_non_optional_scalar` and a dedicated `BinOp::Eq | BinOp::NotEq` branch in `lower_binary_expr` (`src/compiler_rust/compiler/src/mir/lower/lowering_expr_ops.rs`) for `HirExprKind::Nil` paired with an unboxed non-optional scalar (`BOOL | I8..U64 | CHAR`, excluding `is_tagged_optional_slot`, `ANY`, `NIL`, `VOID`, `F32`, `F64`): lowers the value side to preserve side effects and returns `lower_bool_expr(op == BinOp::NotEq)`.

## Verification

Verified at `3f2c6fbd5ae6c8b8398c120e80afb90a76a15fa5` on rebuilt bootstrap seed (`/tmp/carb-hi-H1-target/bootstrap/simple`, sha256 `01533eebc68f236fdebeaa0aa26946a744f1fbfa64837eddbfdb4c8dc3353c47`):
- `cargo test -p simple-compiler --lib mir::lower::lowering_expr_ops`: 2/2 passed
- `cargo test -p simple-compiler --lib mir::lower -- --skip array_release_tests::keeps_`: 1056/1056 passed
- `SIMPLE_EXECUTION_MODE=jit` `test/01_unit/compiler/jit/jit_raw_i64_eq_nil_spec.spl`: 4/4 passed
- `test/01_unit/compiler/jit/jit_raw_i64_eq_nil_prevention_spec.spl` (JIT vs interpreter parity probe): 1/1 passed
