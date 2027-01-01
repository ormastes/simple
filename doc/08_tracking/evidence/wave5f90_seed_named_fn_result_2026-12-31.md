# Wave 5f90 Evidence: `seed_named_function_result_not_converted_or_refused_2026-12-31`

- **Date:** 2026-12-31
- **Branch base:** `origin/release/1.0.0` (`697189e0832e32632282c771302b57cfb60f9364`)
- **Host environment:** `linux-x86_64`
- **Bug ID:** `seed_named_function_result_not_converted_or_refused_2026-12-31` (P1)
- **Owner spec / decoupled review ref:** `doc/08_tracking/bug/seed_lambda_declared_result_refused_2026-12-31.md`

## Root Cause

Named functions with a declared return type had four gaps in Rust seed HIR lowering (`src/compiler_rust/compiler/src/hir/lower/module_lowering/function.rs`, `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs`, `src/compiler_rust/compiler/src/hir/lower/expr/control.rs`):

1. **Integer -> float return (`fn f(x: i64) -> f64: x`):** MIR only converted integer literals (`float_slot_from_int_literal`), leaving integer variables/expressions uncast so raw integer bits (`3`) were returned in an `f64` slot (`1.5e-323`).
2. **`nil` / `None` / `Option.None` / `Option::None` for non-optional return (`fn f() -> i64: nil`):** `hir_types_compatible` unconditionally admitted `TypeId::NIL` (and `Option.None` / `Option::None` lower as `ANY`-typed globals), allowing `nil`/`None` to escape into non-optional slots.
3. **Number for `bool` return (`fn f(x: i64) -> bool: x`):** `hir_types_compatible` unconditionally admitted numeric types for `TypeId::BOOL`, allowing `2` to pass into a `bool` return slot.
4. **Wrong payload for `T?` / `Option<T>` (`fn f() -> i64?: "bad"` and nested `Some(Some(...))` / `Some(x: T?)` / `Some(None)`):** `validate_declared_return_type` treated `Pointer`/`Enum` optional types as non-plain aggregates and downgraded the mismatch to a warning instead of rejecting with E1003; additionally `Some(...)` carries `TypeId::ANY` in HIR so `Some(...)` payload arguments and nested optional wrappers were unchecked.

## Fix Summary

- `src/compiler_rust/compiler/src/hir/lower/module_lowering/function.rs`:
  - Removed numeric-to-`bool` admission from `hir_types_compatible`.
  - Added `validate_declared_return_expr`, `validate_bool_return_expr`, `validate_bool_return_stmts`, `validate_optional_return_payload`, `validate_optional_return_stmts`, `validate_optional_payload_type`, `expr_has_nil_return_path`, `expr_is_option_or_nil_ctor`, and `is_synthetic_result_projection` to enforce compile-time `error[E1003]` for Cases 2, 3, and 4 on tail expressions, explicit `return` statements, `Option.None` / `Option::None` globals, nested `Some(Some(...))` / `Some(x: T?)` / `Some(None)` in non-nested `T?`, and `LetIn` / `If` / `Block` / `UnsafeBlock` ending in `HirStmt::If`, while preserving diverging `panic`/`exit`, `T?`/`Option<T>`/`Any`/`()`/raw-pointer `nil` returns, `Option<i64?>` nested optionals, `x.? -> bool`, synthetic `Result.ok`/`Result.err` projections, `Any`/generic returns, and valid optional values.
  - Added `coerce_return_float_value`, `updated_coerced_float_ty`, and `coerce_return_float_tail` recursing symmetrically through `Cast`, `LetIn`, `If`, `Block`, and `UnsafeBlock` (including trailing `HirStmt::If`) using `coerce_numeric_for_float_slot` to convert integer and mismatched-width float returns (including `f64?`/`f32?` and `match`/`unsafe` blocks) while updating enclosing control-expression types (`i64?`/`i64` -> `f64?`/`f32?` or `f64`/`f32`) so MIR never re-tags boxed optional float pointers as integers.
- `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs`:
  - Routed explicit `Node::Return` in named functions through `validate_declared_return_expr` and `coerce_return_float_value`.
- `src/compiler_rust/compiler/src/hir/lower/expr/control.rs`:
  - Exported `hir_expr_definitely_returns` / `hir_has_nil_path` to `crate::hir::lower` and routed named-function `lower_return_stmt_in_expr_context` (`return` inside `match` expression arms / `do` blocks) through the same validation and float coercion.

## Rebuilt Release Seed Binary

- **Path:** `src/compiler_rust/target/release/simple`
- **Build command:** `systemd-run --user --scope -p MemoryMax=8G -- env CARGO_BUILD_JOBS=2 cargo build --release --bin simple`
- **SHA-256:** `c0df2b1b91890dad98b77990eca0549db429924dc1a29902bad150b60c66068f`

## Live Before vs After Verification (4 Exact Repros + 3 Review P1 Shapes)

| Case | Program | Before (pre-fix seed JIT) | After (rebuilt seed JIT & native) |
|---|---|---|---|
| 1 | `fn f(x: i64) -> f64: x` with `f(3)` | `1.5e-323` (`0.000...0015`) | `3.0` (default JIT, strict JIT, interpreter, `--native`) |
| 2 | `fn f() -> i64: nil` | printed `3` (exit 0) | `error[E1003]` declared `i64` but returns `nil` (exit 1) |
| 3 | `fn f(x: i64) -> bool: x` with `f(2)` | `<special:4>` / wrong bool (exit 0) | `error[E1003]` declared `bool` but returns `i64` (exit 1) |
| 4 | `fn f() -> i64?: "bad"` | warning + `Option::Some(2399880893281)` (exit 0) | `error[E1003]` declared `i64?` but returns `text` (exit 1) |
| P1-1 | `fn f() -> i64: Option.None` / `Option::None` | escaped as raw pointer | `error[E1003]` declared `i64` but returns `nil` (exit 1) |
| P1-2 | `fn f() -> i64?: Some(Some(1))` / `Some(x: i64?)` / `Some(None)` | escaped as nested wrapper | `error[E1003]` wraps optional or `nil` inside `Some(...)` (exit 1) |
| P1-3 | `return match` / `unsafe:` ending in statement `if` (Cases 1, 3, 4) | bypassed coercion / checks | Case 1 yields `3.0`; Cases 3 & 4 refused with `error[E1003]` |
| P1-NEW-1 | `return if c: x else: None` / `return match` into `-> f64?` / `-> f32?` | stale `i64?` type produced bogus float | `Some(3.0)` / `None` (strict JIT and interpreter parity) |

## Verification Results

- Rust integration tests:
  - `cargo test -p simple-compiler --test seed_named_function_result_conversion`: **9 passed, 0 failed**
  - `cargo test -p simple-compiler --test seed_hir_accessor_match_lambda_jit`: **12 passed, 0 failed**
- Simple specs on rebuilt release seed (`MemoryMax=5G`, `linux-x86_64`):
  - `test/01_unit/compiler/seed/seed_named_function_result_repro_spec.spl`: **4/4 PASS** (`executed=4 passed=4 failed=0`)
  - `test/01_unit/compiler/seed/seed_named_function_result_prevention_spec.spl`: **7/7 PASS** (`executed=7 passed=7 failed=0`)
  - `test/01_unit/compiler/seed/seed_lambda_declared_result_conversion_spec.spl`: **6/6 PASS** (`executed=6 passed=6 failed=0`)
  - `test/01_unit/compiler/mir/dict_items_lowering_spec.spl`: **11/11 PASS** (`executed=11 passed=11 failed=0`)
  - `test/01_unit/compiler/hir/untyped_tail_return_infer_spec.spl`: **23/23 PASS** (`executed=23 passed=23 failed=0`)
