# Wave P1 Evidence — Standalone SMF Interp-Fallback Closure and LLVM Wide-Int Global Array Init

- **Date:** 2026-12-22
- **Lane:** P1 (`wave-h-rust-fixer`)
- **Branch:** `work/rel100-carbon-wave-p1-rust-smf-close-and-llvm-wide-20261222`
- **Base SHA:** `5f1e910f36e351bc89c58959a4b08dbde7eb362b`
- **Environment:** `linux_aarch64_gb10` (`Linux 6.17.0-1032-nvidia aarch64`, LLVM `23.1.0`)
- **Bootstrap seed SHA-256 (unchanged):** `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5` (carries H1+K1+L1+M1+N1+O1; seed was NOT rebuilt because `--features llvm` is disabled in the Cranelift bootstrap seed and PR #7517 is already compiled into the base seed)

## Target 1 — `[P2] smf_standalone_interp_fallback_functions_unavailable_2026-06-14` (`CLOSED`)

### PR #7517 Rust Tests (5/5 PASS)

All Cargo commands ran serially inside `systemd-run --user --scope -p MemoryMax=8G` with `CARGO_BUILD_JOBS=2`.

1. `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib file_backed_smf_with_interp_fallback_embeds_snapshot_section`
   ```
   test pipeline::execution::tests::file_backed_smf_with_interp_fallback_embeds_snapshot_section ... ok
   test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 6333 filtered out; finished in 0.02s
   ```
2. `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib interp_snapshot_requires_a_file_backed_entry_and_is_absent_without_fallback`
   ```
   test pipeline::execution::tests::interp_snapshot_requires_a_file_backed_entry_and_is_absent_without_fallback ... ok
   test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 6333 filtered out; finished in 0.01s
   ```
3. `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib interp_snapshot_payload_round_trips_and_rejects_unknown_version`
   ```
   test pipeline::execution::tests::interp_snapshot_payload_round_trips_and_rejects_unknown_version ... ok
   test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 6333 filtered out; finished in 0.00s
   ```
4. `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-driver --lib smf_with_interp_fallback_function_runs_through_embedded_snapshot`
   ```
   test exec_core::jit_top_level_statement_tests::smf_with_interp_fallback_function_runs_through_embedded_snapshot ... ok
   test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 600 filtered out; finished in 0.02s
   ```
5. `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-driver --lib smf_interp_snapshot_survives_source_removal_and_is_absent_without_fallback`
   ```
   test exec_core::jit_top_level_statement_tests::smf_interp_snapshot_survives_source_removal_and_is_absent_without_fallback ... ok
   test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 600 filtered out; finished in 0.01s
   ```

### New CU-015 Specs (both PASS under default `TMPDIR` and `TMPDIR=/tmp/`, 0 leaks, 0 `W-STR-BRACE-001/002`)

- Reproducer: `test/01_unit/compiler/backend/smf_standalone_interp_fallback_repro_spec.spl`
- Prevention: `test/01_unit/compiler/backend/smf_standalone_interp_fallback_prevention_spec.spl`

Default `TMPDIR`:
```
SPEC FILE VERDICT: test/01_unit/compiler/backend/smf_standalone_interp_fallback_repro_spec.spl outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0 blocked=0 dropped=0
Results: 1 total, 1 passed, 0 failed
SPEC FILE VERDICT: test/01_unit/compiler/backend/smf_standalone_interp_fallback_prevention_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0
Results: 2 total, 2 passed, 0 failed
```

`TMPDIR=/tmp/`:
```
SPEC FILE VERDICT: test/01_unit/compiler/backend/smf_standalone_interp_fallback_repro_spec.spl outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0 blocked=0 dropped=0
Results: 1 total, 1 passed, 0 failed
SPEC FILE VERDICT: test/01_unit/compiler/backend/smf_standalone_interp_fallback_prevention_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0
Results: 2 total, 2 passed, 0 failed
```

Temp directory leak check (`smf_ifb_*` in `/tmp`): `BEFORE_LEAKS=[] AFTER_LEAKS=[]`.
Zero `W-STR-BRACE-001/002` warnings emitted for either new spec file.

### Standalone SMF CLI Smoke Verification

- `fb.spl` (`.?` `TryOperator` interp-fallback function): `compile` rc=0, contains `.interp_snapshot`, `run` with source rc=7 `RESULT=7`, `run` after deleting `fb.spl` rc=7 `RESULT=7`.
- `plain.spl` (no fallback): `compile` rc=0, no `.interp_snapshot`, `run` rc=5 `PLAIN_OK`.
- `interp_str.spl` (string interpolation): `compile` rc=0, `run` rc=0 `HTTP/1.1 200 OK`.

## Target 2 — `[P3] runtime_from_int_still_truncates_61bit_2026-08-17` (HELD `verification_pending`)

### Rust LLVM Fixes Applied

1. **`src/compiler_rust/compiler/src/codegen/llvm/backend_core.rs` (`generate_module_init`)**
   - Changed visibility of `generate_module_init` to `pub(in crate::codegen::llvm)` (matching `declare_globals`) so the unit test in `codegen::llvm::functions::tests` can invoke it directly.
   - Replaced open-coded `builder.build_left_shift(raw, shift, "box")` for non-zero global integer array initializers with `let value_int = get_rt("rt_value_int", 1);` and `call_i64(value_int, &[raw], "init_int")?`, matching `rt_value_bool` directly above it.
   - Kept the `all_zero` fill loop unchanged because `rt_value_int(0) == 0`.

2. **`src/compiler_rust/compiler/src/codegen/llvm/functions.rs` (`codegen::llvm::functions::tests`)**
   - Added `shared_emitter_box_int_uses_runtime_helper` — exercises `MirInst::BoxInt` via `compile_emitter_simd_instruction` (`LlvmEmitter`), asserts `call i64 @rt_value_int(i64`, asserts no `shl`, and runs `backend.verify()`.
   - Added `global_wide_int_array_init_uses_rt_value_int` — exercises a module global `[i64]` containing `1i64 << 61` (`2305843009213693952`) via `declare_globals` + `generate_module_init`, asserts `@rt_value_int(i64 2305843009213693952)`, asserts no `shl i64`, and runs `backend.verify()`.

### LLVM IR Unit Test Results (3/3 PASS within `MemoryMax=8G`)

All tests ran serially inside `systemd-run --user --scope -p MemoryMax=8G` with `CARGO_BUILD_JOBS=2` against LLVM `23.1.0`:

```
test codegen::llvm::functions::tests::shared_emitter_box_int_uses_runtime_helper ... ok
test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 6459 filtered out; finished in 0.00s
TEST1_RC=0

test codegen::llvm::functions::tests::global_wide_int_array_init_uses_rt_value_int ... ok
test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 6459 filtered out; finished in 0.00s
TEST2_RC=0

test codegen::llvm::functions::tests::shared_emitter_integer_extraction_uses_tag_aware_runtime ... ok
test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 6459 filtered out; finished in 0.00s
TEST3_RC=0
```

### Why Still Held at `verification_pending`

- `backend_core.rs:1114` is now fixed and IR-test-verified, and `LlvmEmitter::emit_box_int` is IR-test-verified.
- Acceptance criterion `crit_llvm_aot_and_cargo_test` (`route_ref=llvm_aot`) still requires end-to-end LLVM AOT runtime binary execution. Static LLVM linking of `simple-driver` was not performed in this lane.
- Blocker `blk_w3b_llvm_aot_and_cargo_boxed_int` is narrowed strictly to end-to-end LLVM AOT runtime binary execution.
