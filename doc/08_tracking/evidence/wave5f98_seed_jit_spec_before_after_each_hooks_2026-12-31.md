# Wave5f98 Evidence: Seed JIT Spec Entry Real before_each and after_each Hook Execution

- Bug ID: `seed_jit_spec_entry_before_each_failure_is_not_counted_2026-12-24`
- Branch: `work/fix-seed-jit-spec-hooks-wave5f98-20261231`
- Base: `origin/release/1.0.0` (`18dc298254fdcfabba93639a82e19c935a7261e5`)
- Environment: `linux-x86_64`
- Rebuilt Release Seed Binary: `src/compiler_rust/target/release/simple`
- Rebuilt Release Seed SHA-256: `37e44885db17b0b47442972b52db173a09fcef9895cd717d886d5c4b96e03eea`
- Date: `2026-12-31`

## Root Cause

1. In `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs` (`try_lower_bdd_statement`), `before_each` previously lowered its body inline once in place (and recorded a stop-gap dropped unsupported expression so JIT spec entry bailed out to the interpreter or stopped under `SIMPLE_JIT_STRICT_ALL=1`), while `after_each` was dropped completely.
2. In `src/compiler_rust/runtime/src/value/bdd_sffi.rs`, `rt_bdd_before_each` and `rt_bdd_after_each` stored raw callback values in `BDD_BEFORE_EACH` / `BDD_AFTER_EACH` that were never retained, invoked, or released.
3. Furthermore, expression-only `lower_do_block` in `src/compiler_rust/compiler/src/hir/lower/expr/control.rs` bypassed statement-level `try_lower_bdd_statement`, so `expect(...)` and `fail(...)` inside a hook lambda body needed explicit statement-level BDD lowering.

## Fix Summary

1. **HIR hook closure lowering** (`src/compiler_rust/compiler/src/hir/lower/expr/control.rs` `lower_bdd_hook_lambda` and `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs` `try_lower_bdd_statement`):
   - Lower `before_each` and `after_each` blocks into real zero-argument `HirExprKind::Lambda` closures whose bodies run through `lower_node` / `try_lower_bdd_statement` (preserving full `expect`, matcher, and `fail` lowering) and pass the resulting tagged `RuntimeClosure` (`extern "C" fn(RuntimeValue) -> RuntimeValue` via Cranelift `L$boxed` thunk) to `rt_bdd_before_each` / `rt_bdd_after_each`.
   - Support colon-blocks (`before_each:`), explicit lambdas (`before_each(fn(): ...)`), immutable local captures, module globals, and named function references (`before_each(fn_name)`).
   - Fail closed (recording a dropped unsupported expression) when a hook captures a mutable function/describe-local `var`, since Cranelift closures capture locals by value rather than mutable cell, preserving interpreter parity.
   - Keep `before_all` and `after_all` stop-gap drop recording intact (`seed_jit_spec_entry_library_hook_and_after_all_failures_pass_2026-12-24`).
2. **Runtime BDD hook lifecycle and memory safety** (`src/compiler_rust/runtime/src/value/bdd_sffi.rs`):
   - `rt_bdd_before_each` and `rt_bdd_after_each` validate the `RuntimeClosure` via `rt_closure_func_ptr`, pin it with `rt_closure_retain`, and register it on the enclosing describe group stack level.
   - `rt_bdd_it_start` and `rt_bdd_it_start_rv` clear the prior example failure state, set `BDD_INSIDE_IT = true`, and invoke active `before_each` hooks outer-to-inner via `extern "C" fn(RuntimeValue) -> RuntimeValue` on a cloned snapshot (preventing `RefCell` reentrancy issues).
   - `rt_bdd_it_end` invokes active `after_each` hooks inner-to-outer while `BDD_INSIDE_IT` is still `true` and BEFORE finalizing `BDD_EXPECT_FAILED`, so failing `after_each` hooks fail the example, `fail(...)` in hooks records an example failure, and `after_each` still runs when an example fails.
   - `rt_bdd_describe_end` pops the finished group's hook vectors (preserving root level 0) and calls `rt_closure_release` on every popped hook; `rt_bdd_clear_state` releases all retained pins on reset.
   - `rt_bdd_skip_tag_rv` uses internal non-hook start/end helpers so rejected skip tags do not invoke hooks.

## Verification Results

### Rust Unit and Integration Tests

- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime bdd_sffi`: PASS (including `test_bdd_before_each_and_after_each_order_failure_and_scoping` verifying hook order, failure propagation, sibling isolation, and zero leaked closure pins via `closure_pin_stats`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-driver --test jit_spec_entry_counts`: 9/9 PASS.
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test bdd_skip_tag --test same_name_fn_binding --test struct_matcher_eq`: 9/9 PASS.

### Live Verification on Rebuilt Release Seed (`37e44885db17b0b47442972b52db173a09fcef9895cd717d886d5c4b96e03eea`)

- `test/fixtures/repro/boot_seed/jit_spec_entry_before_each_failure_passes.spl`:
  - Strict JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_JIT_STRICT_ALL=1`): `executed on cranelift-jit: 0 passed, 1 failed, 0 skipped`, exit 1.
  - Non-strict JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_JIT_STRICT_ALL=0`): `executed on cranelift-jit: 0 passed, 1 failed, 0 skipped`, exit 1.
  - Interpreter (`SIMPLE_EXECUTION_MODE=interpret`): `passed=0 failed=1`, exit 1.
- `test/01_unit/bugs/seed_jit_spec_entry_before_each_hooks_repro_spec.spl`:
  - Interpreter: 1/1 PASS (`outcome=OK`, rc=0).
  - Strict Cranelift JIT: `executed on cranelift-jit: 1 passed, 0 failed, 0 skipped` (`outcome=OK`, rc=0).
- `test/01_unit/bugs/seed_jit_spec_entry_before_each_hooks_prevention_spec.spl`:
  - Interpreter: 6/6 PASS (`outcome=OK`, rc=0).
  - Strict Cranelift JIT: `executed on cranelift-jit: 6 passed, 0 failed, 0 skipped` (`outcome=OK`, rc=0).
- Regression specs (all PASS on both interpreter and strict Cranelift JIT):
  - `test/01_unit/bugs/seed_jit_spec_entry_after_all_hook_repro_spec.spl`: 1/1 PASS.
  - `test/01_unit/bugs/seed_jit_spec_entry_after_all_hook_prevention_spec.spl`: 1/1 PASS.
  - `test/01_unit/bugs/seed_jit_spec_entry_nested_group_repro_spec.spl`: 1/1 PASS.
  - `test/01_unit/bugs/seed_jit_spec_entry_nested_group_prevention_spec.spl`: 3/3 PASS.
