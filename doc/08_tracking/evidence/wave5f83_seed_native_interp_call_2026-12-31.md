# Evidence: seed_native_interp_call_switch_returns_nil_2026-12-23 (wave5f83)

- Date: 2026-12-31
- Branch: `work/fix-seed-native-interp-call-wave5f83-20261231` (off `origin/release/1.0.0`, base `b9411d9b2b`)
- Environment: `linux-x86_64`
- Code commit SHA: `b374d01838e6bfe6b0d74335af90ee281d96ec6c`
- Rebuilt release seed binary: `src/compiler_rust/target/release/simple`
- Rebuilt release seed SHA-256: `c05bb514e132ed19f40436e2b2fd594eab5aafb32c807bd02ea27559afaff72a`

## Root Cause

1. In `src/compiler_rust/compiler/src/pipeline/execution.rs` (`compile_module_to_native_binary_with_context`), `allow_interp_calls` included `bootstrap_mode || std::env::var("SIMPLE_NATIVE_ALLOW_INTERP_CALLS").as_deref() == Ok("1")`. Under `SIMPLE_BOOTSTRAP=1`, single-file native compilation turned a compilability refusal into a warning and rewrote calls to `rt_interp_call` via `mir::apply_hybrid_transform`.
2. A standalone native binary has no embedded interpreter. In `src/runtime/runtime_native.c`, `rt_interp_call` delegated to `rt_function_not_found`, which printed `Simple runtime error: function not found: slow` and returned `rt_core_nil()`, letting the native executable continue with a corrupted value and exit `0`. In `src/compiler_rust/runtime/src/value/sffi/interpreter_bridge.rs`, `default_interp_call` and `default_interp_eval` similarly returned `RuntimeValue::NIL`.

## Audit Summary

- Audited `SIMPLE_NATIVE_ALLOW_INTERP_CALLS`, `allow_interp_calls`, `bootstrap_mode`, `require interpreter fallback`, and `SIMPLE_BOOTSTRAP` across `src/`, `scripts/`, `test/`, and `.github/`.
- Confirmed no script, workflow, or test compiles a single file with `SIMPLE_BOOTSTRAP=1` relying on `allow_interp_calls` fallback, and `pipeline/native_project/` (`native-build`) does not use `allow_interp_calls` or `apply_hybrid_transform`.
- Confirmed embedded interpreter / SMF / JIT execution registers real handlers via `set_interp_call_handler` / `set_interp_eval_handler` (`src/compiler_rust/compiler/src/interpreter_sffi.rs`) and continues to resolve routed calls normally.

## Changes Made

1. `src/compiler_rust/compiler/src/pipeline/execution.rs`:
   - Dropped `bootstrap_mode ||` from `allow_interp_calls` so `SIMPLE_BOOTSTRAP=1` refuses reachable interpreter-only functions during single-file native compilation just like default mode.
   - Enabled dead-function pruning (`if !options.shared`) consistently in `bootstrap_mode` as well so unreachable imported helpers never falsely block valid single-file native builds under `SIMPLE_BOOTSTRAP=1`.
   - Updated warning and help diagnostics to reflect the fail-closed runtime trap (exit 70).
2. `src/compiler_rust/runtime/src/value/sffi/interpreter_bridge.rs`:
   - Updated `default_interp_call` and `default_interp_eval` to print a clear diagnostic naming the unavailable interpreter call/eval to stderr, flush stderr/stdout, call `crate::sandbox_exit::before_fatal()`, and terminate with `NOT_FOUND_EXIT_CODE` (`70`, `EX_SOFTWARE`).
   - Added diagnostic wording tests, a child-process exit-70 verification test, and mutex serialization for tests that swap global handler pointers.
3. `src/runtime/runtime_native.c`:
   - Updated `rt_interp_call` to print the matching standalone-native diagnostic naming the callee to stderr, flush stderr/stdout, and `exit(70)` instead of returning `rt_core_nil()`.
4. Added regression and prevention coverage:
   - `src/compiler_rust/compiler/tests/seed_native_interp_call_refusal.rs` (4 integration tests)
   - `test/01_unit/compiler/seed/seed_native_interp_call_switch_repro_spec.spl` (2 examples)
   - `test/01_unit/compiler/seed/seed_native_interp_call_switch_prevention_spec.spl` (3 examples)

## Before vs After Live Verification (`linux-x86_64`)

Reproducer program: `fn slow(v: i64?) -> text` using `v.?`, called from `fn main() -> i32` printing `"got {s}"` and returning `0`.

### Before (pre-fix seed `d1e8b743b913`)
- Default (`compile repro.spl --native`): `compile_rc=1`, refused with `cannot compile to standalone native binary ... slow: [TryOperator]`.
- `SIMPLE_BOOTSTRAP=1`: bypassed compilability check with `warning: 1 function(s) require interpreter fallback; calls to them will silently return nil in this standalone native binary`, then failed later at link on missing `rt_value_raw_i64`.
- `SIMPLE_NATIVE_ALLOW_INTERP_CALLS=1`: `compile_rc=0` with warning; running produced binary gave `run_rc=0`, stdout `got `, stderr `Simple runtime error: function not found: slow`.

### After (rebuilt seed `c05bb514e132ed19f40436e2b2fd594eab5aafb32c807bd02ea27559afaff72a`, commit `b374d01838e6bfe6b0d74335af90ee281d96ec6c`)
- Default (`compile repro.spl --native`): `compile_rc=1`, refused with `error: semantic: cannot compile to standalone native binary: 1 function(s) contain constructs that require the interpreter: - slow: [TryOperator]`.
- `SIMPLE_BOOTSTRAP=1`: `compile_rc=1`, refused at the exact same compilability check with `error: semantic: cannot compile to standalone native binary: 1 function(s) contain constructs that require the interpreter: - slow: [TryOperator]`.
- `SIMPLE_NATIVE_ALLOW_INTERP_CALLS=1`: `compile_rc=0` with updated exit-70 warning; running produced binary gave `run_rc=70`, empty stdout (no `got `), stderr `Runtime error: interpreter call 'slow' is unavailable in a standalone native binary (no embedded interpreter)`.

## Verification Results

- `cargo test -p simple-runtime --lib value::sffi::interpreter_bridge`: 7 passed, 0 failed
- `cargo test -p simple-runtime --lib value::sffi::error_handling`: 7 passed, 0 failed
- `cargo test -p simple-compiler --test seed_native_interp_call_refusal`: 4 passed, 0 failed
- `cargo test -p simple-compiler --lib mir::hybrid`: 5 passed, 0 failed
- `cargo test -p simple-compiler --lib compilability`: 32 passed, 0 failed
- `cargo test -p simple-driver --lib smf_interp_snapshot`: 1 passed, 0 failed
- `cargo test -p simple-driver --lib smf_with_interp_fallback_function_runs_through_embedded_snapshot`: 1 passed, 0 failed
- `seed test test/01_unit/compiler/seed/seed_native_interp_call_switch_repro_spec.spl`: 2 passed, 0 failed
- `seed test test/01_unit/compiler/seed/seed_native_interp_call_switch_prevention_spec.spl`: 3 passed, 0 failed
- `seed test test/01_unit/compiler/backend/smf_standalone_interp_fallback_repro_spec.spl`: 1 passed, 0 failed
