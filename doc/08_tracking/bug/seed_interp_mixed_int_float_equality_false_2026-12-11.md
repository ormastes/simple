# Seed interpreter: mixed int/float `==` and `!=` return false instead of promoting numerically

- **Date:** 2026-12-11
- **Status:** fix implemented (Rust seed interpreter)
- **Severity:** P2
- **Shard:** `doc/08_tracking/bug/db/seed_interp_mixed_int_float_equality_false_2026-12-11.sdn`
- **Repro spec:** `test/01_unit/compiler/u64_to_f64_comparison_spec.spl`

## Repro

```simple
val neg: i64 = -5
val high: u64 = 0x8000000000000000u64
neg == -5.0                       # seed interpreter: false (expected true)
high == 9223372036854775808.0     # seed interpreter: false (expected true)
high != 9223372036854775808.0     # seed interpreter: true  (expected false)
```

Meanwhile `high >= 9223372036854775808.0` and `neg < 0.0` already promote
numerically in the interpreter and return `true`.

## Root cause

`BinOp::Eq` and `BinOp::NotEq` in
`src/compiler_rust/compiler/src/interpreter/expr/ops.rs` fell through to
`left_val.unwrap_option_payload() == right_val.unwrap_option_payload()`, which
uses derived `Value` equality: `Value::Int(-5)` and `Value::Float(-5.0)` (or
`Value::UInt` and `Value::Float`) are different enum variants, so equality was
always `false` regardless of numeric value.

## Fix

Added `numeric_float_equality` in `interpreter/expr/ops.rs`: after the existing
`uint64_word_eq`, nil/`Option::None`, and `__eq__`/`__ne__` guards, and after
unwrapping `Some(payload)`, when at least one side is a float and both sides
are numeric scalars (`Int`, `UInt`, `Float`, `Float32`), both sides are
promoted with the same `float_kind` + `as_float` rule used by `<` / `<=` / `>`
/ `>=` (`f32` widens exactly to `f64`; `u64` converts as unsigned).
Non-numeric pairs (`bool`, `text`, enums) keep derived `Value` equality.

The same derived-equality fallback also lived in `Value::nullable_eq`
(`src/compiler_rust/compiler/src/value.rs`), which backs the SSpec matcher
intercepts `expect(a == b)` (`interpreter_call/bdd.rs`) and
`expect(x).to_equal(y)` / `to_not_equal(y)` (`interpreter_method/mod.rs`) —
so `expect(neg == -5.0)` still returned `false` even after `BinOp::Eq` was
fixed. `nullable_eq` now shares `uint64_word_eq` + `numeric_float_equality`,
`BinOp::Eq`/`NotEq` delegate to `nullable_eq`, and `bdd.rs` routes `==`/`!=`
through the canonical binary evaluator (`eval_cmp_on_values`) so `__eq__` /
`__ne__` overloads are honoured there too.

## Follow-up outside this lane

Cranelift JIT's `coerce_binop_operands`
(`src/compiler_rust/compiler/src/codegen/instr/core.rs`) still converts a mixed
int operand with `fcvt_from_sint` even when its static type is unsigned
(`u64`). That pre-existing codegen gap affects `<` / `>=` as well as `==` /
`!=` for `u64 >= 2^63` (LLVM already selects `uitofp` via `mixed_uitofp`).
High-bit `u64` rows are covered on the interpreter in the parity test; the JIT
parity rows cover signed `i64` and `f32`/`f64`.

## Tests

- `test/01_unit/compiler/u64_to_f64_comparison_spec.spl`: 9/9 passed
  (`--mode=interpreter`, rebuilt seed), extended with `!=`, zero / `-0.0`,
  negative `i64` / `i64::MIN`, and `f32` mixed cases.
- `src/compiler_rust/compiler/tests/mixed_int_float_equality_parity.rs`:
  3/3 passed — interpreter (32 rows), Cranelift JIT (20 signed/f32 rows),
  and `nullable_eq_promotes_mixed_int_float`.
