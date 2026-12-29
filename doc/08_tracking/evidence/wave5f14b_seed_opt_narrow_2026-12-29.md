# Wave 5F-14b Evidence: Rust Seed Optional Literal Match, `if val .?` Presence, and Direct Narrow Integer Returns

**Date:** 2026-12-29
**Base SHA:** `742036f7bbd700e444217084dd784516fe22bdbb` (`origin/release/1.0.0`, short `742036f7bb`; rebased cleanly from `23b9b9f994` with zero overlap in HIR/MIR/Cranelift/interpreter)
**Platform:** `linux-x86_64`
**Rebuilt Seed Artifact Digest (SHA-256):** `9213eb3b9e2e65b213a79a0e0f2c772ef05254f0d85f21675ad4e5f8e5988881` (`src/compiler_rust/target/release/simple`, removed prior to commit)
**Bugs Closed:**
1. `seed_match_literal_and_if_val_exists_on_optional_2026-12-26` (P2)
2. `seed_narrow_return_value_not_wrapped_when_used_directly_2026-12-23` (P2)

---

## Bug 1: `seed_match_literal_and_if_val_exists_on_optional_2026-12-26`

### Root Cause
1. **Optional literal/range match arms (HIR + Interpreter):**
   - In `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs` (`lower_pattern_condition_stmt`, `Pattern::Literal` and `Pattern::Range`) and `src/compiler_rust/compiler/src/hir/lower/expr/control.rs` (`lower_pattern_condition`, `Pattern::Literal` and `Pattern::Range`), non-`nil` literal/range comparisons emitted `BinOp::Eq` / `rt_string_eq` directly against the raw `Option` word. Because raw `NIL_VALUE == 3`, absent `nil` matched `case 3:` and `case 1..=5:` on Cranelift JIT/native, while `Some(3)`, `Some("hi")`, `Some(true)`, `Some(1.5)` missed because their tagged/boxed words did not match the raw literal.
   - In `src/compiler_rust/compiler/src/interpreter_patterns.rs` (`Pattern::Literal` and `Pattern::Range`), non-`nil` patterns did not peel `Option::Some(inner)`, so `case 3:`, `case "hi":`, `case true:`, `case 1..=5:` missed `Some(...)` on the seed interpreter.
2. **`if val` / `elif val` / `while val` / expr `if val` over `.?` (HIR):**
   - All four `let_pattern` lowering sites (`stmt_lowering.rs` `elif val`, `if val`, `while val`, and `control.rs` `lower_if_let_expr`) unwrapped `Expr::ExistsCheck(inner)` and passed the unwrapped subject directly to `if_let_pattern_condition`, which always emitted `rt_is_some(subject)` instead of `rt_is_present(subject)`. As a result, `if val v = x.?` entered on empty `[i64]? = []` and empty `text? = ""` in Cranelift JIT/native, disagreeing with `if x.?`, `match x.?`, and the seed interpreter.

### Fix
1. Added shared helpers `lower_non_nil_literal_pattern_condition` and `lower_range_pattern_condition` in `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs` (called from both `stmt_lowering.rs` and `control.rs`). When `self.is_option_type(subject_ty)` is true, they guard with `rt_is_some(subject_ref)` (short-circuit `BinOp::And`) and compare against `rt_unwrap_or_self(subject_ref)` typed to the inner payload type (`i64`, `u8`, `text`, `bool`, `f64`, etc.), routing text/char payloads to `rt_string_eq`.
2. Updated `src/compiler_rust/compiler/src/interpreter_patterns.rs` (`Pattern::Literal` and `Pattern::Range`) to handle `Expr::Nil` first, peel one `Option::Some(inner)` layer for non-`nil` literals/ranges, and return `Ok(false)` for `Option::None` / `Value::Nil`.
3. Threaded `was_exists_check = matches!(cond, Expr::ExistsCheck(_))` from all four `let_pattern` sites (`stmt_lowering.rs` `elif val`, `if val`, `while val`, and `control.rs` `lower_if_let_expr`) into `if_let_pattern_condition`. When `was_exists_check` is true, non-scalar subjects test `rt_is_present(subject_ref)` (matching `lower_condition` `.?` semantics: empty arrays/strings/dicts are absent, while `Some(0)` and `Some(false)` stay present); statically non-optional primitive scalars evaluate to `Bool(true)`; plain `if val v = x:` without `.?` retains `rt_is_some`.

### Verification (RED -> GREEN)
- **Rust unit tests (`cargo test -p simple-compiler --lib`):**
  - `hir::lower::tests::control_flow_tests::optional_match_literal_guards_with_rt_is_some_and_unwraps`: PASS
  - `hir::lower::tests::control_flow_tests::if_elif_while_val_exists_check_uses_rt_is_present`: PASS
  - `interpreter::interpreter_patterns::tests::literal_and_range_patterns_unwrap_option_some_and_reject_none`: PASS
- **Old seed (RED):**
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_opt_match_literal_if_val_repro_spec.spl`: `0 passed, 2 failed` (`Expected three to equal nil`, `Expected other to equal three`, `Expected entered:0 to equal absent`, `Expected entered: to equal absent`, `RC=1`).
  - Interpreter `seed_opt_match_literal_if_val_repro_spec.spl`: `1 passed, 1 failed` (`RC=1`).
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_opt_match_literal_if_val_prevention_spec.spl`: `0 passed, 2 failed` (`RC=1`).
  - Interpreter `seed_opt_match_literal_if_val_prevention_spec.spl`: `1 passed, 1 failed` (`RC=1`).
- **Rebuilt seed `9213eb3b9e2e65b213a79a0e0f2c772ef05254f0d85f21675ad4e5f8e5988881` (GREEN):**
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_opt_match_literal_if_val_repro_spec.spl`: `2 passed, 0 failed` (`RC=0`).
  - Interpreter `seed_opt_match_literal_if_val_repro_spec.spl`: `2 passed, 0 failed` (`RC=0`).
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_opt_match_literal_if_val_prevention_spec.spl`: `2 passed, 0 failed` (`RC=0`).
  - Interpreter `seed_opt_match_literal_if_val_prevention_spec.spl`: `2 passed, 0 failed` (`RC=0`).

### Specs
- Reproducer: `test/01_unit/compiler/mir/seed_opt_match_literal_if_val_repro_spec.spl`
- Prevention: `test/01_unit/compiler/mir/seed_opt_match_literal_if_val_prevention_spec.spl`

---

## Bug 2: `seed_narrow_return_value_not_wrapped_when_used_directly_2026-12-23`

### Root Cause
1. **Seed interpreter (`src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs`):**
   `execute_function_body` called `coerce_to_declared_unsigned` and `coerce_to_declared_float` on the returned value, omitting signed narrow integer coercion (`-> i8`, `-> i16`, `-> i32`, and optional variants). Consequently `r32(4000000000)` returned `8000000000` when used directly.
2. **Seed MIR lowering (`src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs` and `lowering_core.rs`):**
   Neither explicit `HirStmt::Return` (nor `lower_lambda_return`) nor implicit tail `Terminator::Return(Some(vreg))` narrowed integer return values to a declared narrow return type (`i8`/`i16`/`i32`/`u8`/`u16`/`u32`), and `box_scalar_for_tagged_slot` boxed wide ints into optional narrow slots (`u8?`/`i32?`) without narrowing.
3. **Seed Cranelift codegen (`src/compiler_rust/compiler/src/codegen/instr/body.rs`):**
   In `Terminator::Return`, widening a narrow Cranelift integer (`I8`/`I16`/`I32`) to the uniform `I64` ABI return slot always emitted `uextend`, which would zero-extend negative signed returns (`i8`/`i16`/`i32`) instead of sign-extending them.

### Fix
1. Added `coerce_to_declared_signed_type` in `src/compiler_rust/compiler/src/interpreter/node_exec.rs` (handling type aliases, capability wrappers, `i8`/`i16`/`i32`/`i64`, `iN?`, and `Option<iN>`), updated `coerce_to_declared_unsigned` to also handle aliases/capabilities/`Option<uN>`, re-exported it in `interpreter/mod.rs`, and invoked it at the function return boundary in `interpreter_call/core/function_exec.rs`.
2. Added `narrow_int_for_return` and `optional_narrow_int_inner` in `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs` (always emitting `MirInst::Cast` for narrow integer return types so wide body arithmetic cannot leak high bits), wired it into explicit `HirStmt::Return` and `lower_lambda_return` (`lowering_stmt.rs`), implicit tail return (`lowering_core.rs` using `tail_expr_type`), and `box_scalar_for_tagged_slot` for optional narrow ints.
3. Updated `Terminator::Return` in `src/compiler_rust/compiler/src/codegen/instr/body.rs` to use `sextend` when widening signed narrow integer return values (`I8`/`I16`/`I32`) to the uniform `I64` ABI register and `uextend` for unsigned/bool values.

### Verification (RED -> GREEN)
- **Rust unit tests (`cargo test -p simple-compiler --lib`):**
  - `mir::lower::tests::basic_lowering::narrow_int_return_emits_cast_for_explicit_and_implicit_returns`: PASS
  - `interpreter::interpreter_call::core::function_exec::tests::narrow_signed_and_unsigned_return_coercion_wraps_direct_values`: PASS
- **Old seed (RED):**
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_narrow_return_direct_repro_spec.spl`: `0 passed, 1 failed` (`Expected 300 to equal 44`, `Expected 301 to equal 45`, `Expected 8000000000 to equal -589934592`, `Expected 8000000001 to equal -589934591`, `RC=1`).
  - Interpreter `seed_narrow_return_direct_repro_spec.spl`: `0 passed, 1 failed` (`RC=1`).
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_narrow_return_direct_prevention_spec.spl`: `0 passed, 2 failed` (`RC=1`).
  - Interpreter `seed_narrow_return_direct_prevention_spec.spl`: `0 passed, 2 failed` (`RC=1`).
- **Rebuilt seed `9213eb3b9e2e65b213a79a0e0f2c772ef05254f0d85f21675ad4e5f8e5988881` (GREEN):**
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_narrow_return_direct_repro_spec.spl`: `1 passed, 0 failed` (`RC=0`).
  - Interpreter `seed_narrow_return_direct_repro_spec.spl`: `1 passed, 0 failed` (`RC=0`).
  - JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) `seed_narrow_return_direct_prevention_spec.spl`: `2 passed, 0 failed` (`RC=0`).
  - Interpreter `seed_narrow_return_direct_prevention_spec.spl`: `2 passed, 0 failed` (`RC=0`).

### Specs
- Reproducer: `test/01_unit/compiler/mir/seed_narrow_return_direct_repro_spec.spl`
- Prevention: `test/01_unit/compiler/mir/seed_narrow_return_direct_prevention_spec.spl`
