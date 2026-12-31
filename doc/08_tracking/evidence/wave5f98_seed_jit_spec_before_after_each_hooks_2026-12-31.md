# Wave5f98 Evidence: Seed JIT Spec Entry Real before_each and after_each Hook Execution

- Bug ID: `seed_jit_spec_entry_before_each_failure_is_not_counted_2026-12-24`
- Branch: `work/fix-seed-jit-spec-hooks-wave5f98-20261231`
- Base: `origin/release/1.0.0` (`18dc298254fdcfabba93639a82e19c935a7261e5`)
- Environment: `linux-x86_64`
- Rebuilt Release Seed Binary: `src/compiler_rust/target/release/simple`
- Rebuilt Release Seed SHA-256: `6c4b7d831dd8790c408f021f793c8218896377135b5c89ae2eaac407f69af233`
- Date: `2026-12-31`

## Root Cause

1. In `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs` (`try_lower_bdd_statement`), `before_each` previously lowered its body inline once in place (and recorded a stop-gap dropped unsupported expression so JIT spec entry bailed out to the interpreter or stopped under `SIMPLE_JIT_STRICT_ALL=1`), while `after_each` was dropped completely.
2. In `src/compiler_rust/runtime/src/value/bdd_sffi.rs`, `rt_bdd_before_each` and `rt_bdd_after_each` stored raw callback values in `BDD_BEFORE_EACH` / `BDD_AFTER_EACH` that were never retained, invoked, or released.
3. Expression-only `lower_do_block` and single-expression lambda lowering in `src/compiler_rust/compiler/src/hir/lower/expr/control.rs` bypassed statement-level `try_lower_bdd_statement`, so `expect(...)` and `fail(...)` inside hook closures or higher-order hook variables failed to lower to `rt_bdd_*` assertions.

## Fix Summary

1. **HIR hook closure lowering and ABI safety** (`src/compiler_rust/compiler/src/hir/lower/expr/control.rs`, `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs`):
   - Lower `before_each` and `after_each` blocks into real zero-argument `HirExprKind::Lambda` closures via `lower_bdd_hook_lambda` whose bodies run through `lower_node` / `try_lower_bdd_statement` (preserving full `expect`, matcher, and `fail` lowering) and pass the resulting tagged `RuntimeClosure` (`extern "C" fn(RuntimeValue) -> RuntimeValue` via Cranelift `L$boxed` thunk) to `rt_bdd_before_each` / `rt_bdd_after_each`.
   - Enforce strict compile-time arity and type validation: missing args (`before_each()`), extra/named args, lambdas with `params.len() > 0`, and non-inline expressions whose `HirType` is not statically proven `HirType::Function { params, .. }` with `params.is_empty()` fail closed via `record_dropped_unsupported_expr` without emitting any `rt_bdd_before_each` / `rt_bdd_after_each` call.
   - Build hook captures strictly from live lexical bindings in `ctx.local_map` (sorted and deduplicated) and restore `ctx.local_map` across `lower_bdd_body`, preventing dead local slots from earlier sibling `describe` blocks from poisoning mutable-capture checks or capturing uninitialized slots.
   - Support narrow BDD assertion lowering (`try_lower_bdd_assertion_in_lambda`: `expect(...).to_*`, `fail(...)`, and `expect a == b` only when no non-nil return type is declared and neither `ctx.local_map` nor module-local declarations shadow the name) inside `lower_do_block` and single-expression lambdas, and guard `try_lower_bdd_statement` / `try_lower_bdd_matcher_statement` against `ctx.local_map` shadowing so higher-order hook variables (`val h = fn(): expect(1).to_equal(1); before_each(h)`) work cleanly on Cranelift JIT while non-spec lambdas with `test`/`skip`/`expect` parameters are never hijacked.
   - Fail closed when a hook captures a live mutable function/describe-local `var`, preserving interpreter parity while supporting module globals, immutable `val` locals, and zero-arg named function values.
   - Keep `before_all` and `after_all` stop-gap drop recording intact (`seed_jit_spec_entry_library_hook_and_after_all_failures_pass_2026-12-24`).
2. **Runtime BDD hook lifecycle, reentrancy safety, and defense-in-depth** (`src/compiler_rust/runtime/src/value/bdd_sffi.rs`):
   - `rt_bdd_before_each` and `rt_bdd_after_each` validate the `RuntimeClosure` via `validate_bdd_hook_closure` (non-zero handle, valid `rt_closure_func_ptr`, and boundary-facts arity not `>= 1`), pin valid closures with `rt_closure_retain`, and record invalid handles as `BddHook::Invalid` entries so examples fail closed instead of silently passing or invoking an unsound ABI cast.
   - `snapshot_before_each_hooks` and `snapshot_after_each_hooks` call `rt_closure_retain` on every closure while holding the `BDD_*` `RefCell` borrow and return an RAII `RetainedHooks` guard whose `Drop` releases all snapshot pins, preventing reentrant `rt_bdd_describe_end()` / `rt_bdd_clear_state()` inside a hook from freeing running or queued closures (and protecting unwind paths).
   - `rt_bdd_it_start` and `rt_bdd_it_start_rv` reset example failure state, set `BDD_INSIDE_IT = true`, and invoke active `before_each` hooks outer-to-inner.
   - `rt_bdd_it_end` invokes active `after_each` hooks inner-to-outer while `BDD_INSIDE_IT` is still `true` and before finalizing `BDD_EXPECT_FAILED`, so failing `after_each` hooks fail the example, `fail(...)` in hooks records an example failure, and `after_each` still runs when an example fails.
   - `rt_bdd_describe_end` pops the finished group's hook vectors (preserving root level 0) and calls `rt_closure_release` on every popped hook; `rt_bdd_clear_state` releases all retained pins on reset.
   - `rt_bdd_skip_tag_rv` uses internal non-hook start/end helpers so rejected skip tags do not invoke hooks.

## Verification Results

### Rust Unit and Integration Tests

- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime bdd_sffi`: 13/13 PASS (including `test_bdd_before_each_and_after_each_order_failure_and_scoping`, `test_bdd_reentrant_clear_and_describe_end_retain_snapshot_without_uaf_or_pin_leak`, and `test_bdd_invalid_and_nonzero_arity_hooks_fail_closed` with zero leaked closure pins verified via `closure_pin_stats`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-driver --test jit_spec_entry_counts`: 13/13 PASS (including non-zero arity fn/lambda fail-closed without SIGSEGV, non-callable / missing arg fail-closed, sibling `describe` reusing local name `var y` then `val y`, higher-order hook variable `val h = fn(): expect(...)` pass and fail cases, and non-spec lambdas with `test`/`skip`/`expect` parameters).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test bdd_skip_tag --test same_name_fn_binding --test struct_matcher_eq`: 9/9 PASS.

### Live Verification on Rebuilt Release Seed (`6c4b7d831dd8790c408f021f793c8218896377135b5c89ae2eaac407f69af233`)

- `test/fixtures/repro/boot_seed/jit_spec_entry_before_each_failure_passes.spl`:
  - Strict JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_JIT_STRICT_ALL=1`): `executed on cranelift-jit: 0 passed, 1 failed, 0 skipped`, exit 1.
  - Non-strict JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_JIT_STRICT_ALL=0`): `executed on cranelift-jit: 0 passed, 1 failed, 0 skipped`, exit 1.
  - Interpreter (`SIMPLE_EXECUTION_MODE=interpret`): `passed=0 failed=1`, exit 1.
- `test/01_unit/bugs/seed_jit_spec_entry_before_each_hooks_repro_spec.spl`:
  - Interpreter: 1/1 PASS (`outcome=OK`, rc=0).
  - Strict Cranelift JIT: `executed on cranelift-jit: 1 passed, 0 failed, 0 skipped` (`outcome=OK`, rc=0).
- `test/01_unit/bugs/seed_jit_spec_entry_before_each_hooks_prevention_spec.spl`:
  - Interpreter: 10/10 PASS (`outcome=OK`, rc=0).
  - Strict Cranelift JIT: `executed on cranelift-jit: 10 passed, 0 failed, 0 skipped` (`outcome=OK`, rc=0).
- Regression specs (all PASS on both interpreter and strict Cranelift JIT):
  - `test/01_unit/bugs/seed_jit_spec_entry_after_all_hook_repro_spec.spl`: 1/1 PASS.
  - `test/01_unit/bugs/seed_jit_spec_entry_after_all_hook_prevention_spec.spl`: 1/1 PASS.
  - `test/01_unit/bugs/seed_jit_spec_entry_nested_group_repro_spec.spl`: 1/1 PASS.
  - `test/01_unit/bugs/seed_jit_spec_entry_nested_group_prevention_spec.spl`: 3/3 PASS.
