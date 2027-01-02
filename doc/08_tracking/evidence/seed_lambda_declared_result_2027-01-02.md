# Verification Evidence: Seed Lambda Declared Result Conversion (Lane A)

- **Date:** 2027-01-02
- **Branch base:** `release/1.0.0` (`bc55a4a8031deb44a3deb82c90fa5cf8219ca8ad`)
- **Host environment:** `linux-x86_64`
- **Bugs closed:**
  1. `seed_lambda_declared_result_refused_2026-12-31` (P1)
  2. `seed_interpreter_lambda_result_not_converted_2026-12-31` (P2)
- **Design / review reference:** `doc/08_tracking/bug/seed_lambda_declared_result_refused_2026-12-31.md`

## Root Cause

1. **`seed_lambda_declared_result_refused_2026-12-31` (HIR / JIT):**
   - Although PR #22730 added `lambda_result_value` in `src/compiler_rust/compiler/src/hir/lower/expr/control.rs` for basic scalar/optional lambda conversions, four edge-case classes remained:
     - Optional numeric control-flow bodies (`fn(x: i64) -> f64?: if x > 1: x else: nil`, `match`, `fn(x: i64) -> u64?: if x > 1: x else: nil`) produced `i64?` from `optional_scalar_join` and were refused with `E1003` instead of coercing inner branches and updating the enclosing control-expression type.
     - `fn(x: i64) -> f64?: Some(x)` and `if ...: Some(x) else: nil` lowered `Some(...)` with `TypeId::ANY`, leaving the lambda's `HirType::Function.ret` as `TypeId::ANY` so callers failed to unbox `f64?` (printing raw shifted float bits `576742227280134144`).
     - `fn(x: i64) -> i64?: Some("bad")`, `Some(Some(x))`, `Some(nil)`, `Some(None)`, and `fn(x: i64) -> i64: None` / `Option.None` / `if ... else: nil` bypassed `E1003` refusal because `Some(...)` and `Option.None` lower with `TypeId::ANY`.
     - Numeric `if`/`match` branches returning into `-> bool` bypassed `E1003` refusal when nested in control flow.
2. **`seed_interpreter_lambda_result_not_converted_2026-12-31` (Interpreter):**
   - `Value::Lambda` (`LambdaParams`) discarded `Expr::Lambda.return_type`, so neither `exec_lambda_impl` nor any of the ~30 callers of `eval_lambda_body` (or isolated thread workers) converted lambda return values to the declared result type.
   - `fn(x: i64) -> f64: 7` returned `Value::Int(7)` (printed `7` instead of `7.0`), `fn(x: i64) -> u8: x` with `259` returned `Value::Int(259)` (instead of wrapped `u8` `3`), and `fn(x: i64) -> i64?: x` returned bare `Value::Int(5)` (instead of `Option::Some(5)`).
   - `infer_optional_scalar_expr_type` recognized `Value::Function` return types for bare optional scalar display but omitted `Value::Lambda`, causing bare display parity drift against named functions and JIT.

## Fix Summary

- **HIR / JIT (`seed_lambda_declared_result_refused_2026-12-31`):**
  - `src/compiler_rust/compiler/src/hir/lower/module_lowering/function.rs`: exposed `expr_has_nil_return_path`, `is_float_or_optional_float`, `validate_bool_return_expr`, and `validate_optional_return_payload` to `crate::hir::lower`.
  - `src/compiler_rust/compiler/src/hir/lower/expr/numeric_array.rs`: recognized `Option.Some` and `Option_dot_Some` alongside `Some` and `Option::Some` in `coerce_numeric_for_float_slot`.
  - `src/compiler_rust/compiler/src/hir/lower/expr/control.rs`:
    - Added nil/None path, numeric-for-`bool`, and optional-payload `E1003` guards to `lambda_result_value`.
    - Routed float/optional-float lambda results through `coerce_return_float_value` and added `coerce_lambda_optional_int_value` for optional integer control-flow/Some coercion (preserving `E1003` for float-to-int).
    - Preserved declared `T?` return types on `HirType::Function` in `lower_lambda` when `body_ty == TypeId::ANY` for `Some(...)` / optional control-flow bodies.
- **Interpreter (`seed_interpreter_lambda_result_not_converted_2026-12-31`):**
  - `src/compiler_rust/compiler/src/value.rs`: stored `return_type: Option<Type>` on `LambdaParams` with `LambdaParams::with_return_type` and `return_type()`.
  - `src/compiler_rust/compiler/src/interpreter/expr/control.rs`: preserved `Expr::Lambda.return_type` on `Value::Lambda`.
  - `src/compiler_rust/compiler/src/interpreter_helpers/lambda_body.rs`: added `convert_lambda_return_value` (optional `T?`/`Option<T>` wrapping excluding `any?`, symmetric `Option::Some` unwrapping for concrete non-optional types, signed/unsigned width wrapping, int/float conversions, tuple/array/dict/symbol coercion) and threaded `return_type: Option<&Type>` through `eval_lambda_body` and all ~30 call sites across `interpreter/expr/ops.rs`, `interpreter_helpers/*`, `interpreter_helpers_option_result.rs`, `interpreter_call/builtins.rs`, `interpreter_eval.rs`, and `interpreter_method/*`.
  - `src/compiler_rust/compiler/src/interpreter_call/block_execution.rs` & `src/compiler_rust/compiler/src/interpreter_call/core/lambda.rs`: added `exec_block_closure_into_with_return_type`, kept `current_fn_return_type` intact across nested `exec_block_closure_mut_inner` blocks, and applied `convert_lambda_return_value` in `exec_lambda_impl`.
  - `src/compiler_rust/compiler/src/interpreter_call/bdd.rs` & `src/compiler_rust/compiler/src/interpreter_extern/concurrency.rs`: respected declared lambda return types in BDD fast path and isolated thread workers.
  - `src/compiler_rust/compiler/src/interpreter/node_exec.rs`: added `Value::Lambda`, `Expr::Lambda`, and struct-field function types to `infer_optional_scalar_expr_type` for bare optional scalar display parity with named functions and JIT.

## Rebuilt Seed Binary

- **Artifact SHA-256:** `7d3f29bbdba60266c3b57f30f2df3cdabb2228b408f132088d769a3b0f88dcfc`

## Live Before vs After Verification

| Bug | Case | Before | After |
|---|---|---|---|
| P1 | `fn(x: i64) -> f64?: if x > 1: x else: nil` (strict JIT) | `E1003` refusal | `3.0` / `-1.0` (interp + strict JIT parity) |
| P1 | `fn(x: i64) -> f64?: Some(x)` (strict JIT) | raw shifted bits `576742227280134144` | `3.0` (interp + strict JIT parity) |
| P1 | `fn(x: i64) -> u64?: if x > 1: x else: nil` (strict JIT) | `E1003` refusal | `3` / `9` (interp + strict JIT parity) |
| P1 | `fn(x: i64) -> i64?: Some("bad")` / `Some(Some(x))` / `Option.None` for `i64` | accepted without `E1003` | refused at compile time with `E1003` |
| P2 | `fn(x: i64) -> f64: 7` (interpreter) | printed `7` | prints `7.0` (matches named fn and JIT) |
| P2 | `fn(x: i64) -> u8: x` with `259` (interpreter) | printed `259` | prints `3` (matches named fn) |
| P2 | `fn(x: i64) -> i64?: x` with `5` (interpreter) | bare `Int(5)` (`{f(5):?}` = `5`) | `Option::Some(5)` (`{f(5):?}` = `Option::Some(5)`, matches named fn and JIT) |
| P2 | HOFs (`map`, `reduce`, `Option.map`, `Result.map`, `|>`, `times`, `then_else`, `tuple.map`, `dict.map_values`, struct fields, early `return`) | unconverted values | converted consistently across all call sites |

## Verification Results

- Rust tests (`cargo test -j 2`):
  - `simple-compiler --test seed_lambda_declared_result_conversion`: **5 passed, 0 failed**
  - `simple-compiler --test seed_hir_accessor_match_lambda_jit`: **12 passed, 0 failed**
  - `simple-compiler --test seed_named_function_result_conversion`: **9 passed, 0 failed**
  - `simple-compiler --lib lambda_body`: **5 passed, 0 failed**
- Simple specs on rebuilt seed binary (`linux-x86_64`):
  - `test/01_unit/compiler/seed/seed_lambda_declared_result_conversion_spec.spl`: **6/6 PASS** (`executed=6 passed=6 failed=0`)
  - `test/01_unit/compiler/seed/seed_lambda_declared_result_prevention_spec.spl`: **4/4 PASS** (`executed=4 passed=4 failed=0`)
  - `test/01_unit/compiler/seed/seed_interpreter_lambda_result_repro_spec.spl`: **4/4 PASS** (`executed=4 passed=4 failed=0`)
  - `test/01_unit/compiler/seed/seed_interpreter_lambda_result_prevention_spec.spl`: **4/4 PASS** (`executed=4 passed=4 failed=0`)
  - `test/01_unit/compiler/seed/seed_named_function_result_repro_spec.spl`: **4/4 PASS** (`executed=4 passed=4 failed=0`)
  - `test/01_unit/compiler/seed/seed_named_function_result_prevention_spec.spl`: **7/7 PASS** (`executed=7 passed=7 failed=0`)
