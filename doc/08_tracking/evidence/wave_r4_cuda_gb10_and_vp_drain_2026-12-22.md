# Wave R Lane R4 — Live NVIDIA GB10 CUDA & VP Drain (2026-12-22)

- **Lane:** Wave R Lane R4 (`wave-r4-cuda-gb10-and-vp-drain`)
- **Branch:** `work/rel100-carbon-wave-r4-cuda-gb10-and-vp-drain-20261222`
- **Base commit (`R_BASE`):** `f44a9429e0d97992418a0350c917d821af11e994`
- **Spec fix commit (`FIX_SHA`):** `c3a738335eca71c98c309af7c9e75d97e9861670` (`test/02_integration/gpu/gpu_constraint_solver_cuda_live_spec.spl`)
- **Host:** `linux_aarch64` (NVIDIA GB10, Driver `580.173.02`, `GPU Recovery Action: None`)
- **Host memory snapshot:** `Mem: 121Gi total, 82Gi used, 1.4Gi free, 44Gi shared, 83Gi buff/cache, 38Gi available; Swap: 15Gi total, 15Gi used, 0B free; /dev/shm: 61G total, 57G used, 4.4G avail (93%)`
- **Frozen Bootstrap Seed:** `/tmp/wave-r-base-seed` (SHA-256 `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`)
- **Cargo constraints:** Serial only, `systemd-run --user --scope -p MemoryMax=8G env CARGO_BUILD_JOBS=2`, `-- --test-threads=1`.

## Disposition Summary

| Bug ID | Sev | Prior Status | Final Status | Before `close --dry-run` | After `close --dry-run` / `close` |
|---|---|---|---|---|---|
| `cuda_runtime_not_cuda_stubs_no_dlopen_2026_11_26` | P2 | `verification_pending` | **`closed`** (`fixed`) | `refused_contradictory_failure` (`RC=1`) | `allowed_route_complete` (`RC=0`) |
| `backend_cranelift_signed_div_rem_int_min_neg_one_unguarded_2026-12-12` | P2 | `verification_pending` | **`verification_pending`** (held) | `needs_triage` (`RC=1`) | `verification_pending` (`crit_native_cranelift_exec`, `RC=1`) |
| `check_token_text_interner_survives_file_scope_teardown_2026-11-07` | P1 | `verification_pending` | **`verification_pending`** (held) | `refused_contradictory_failure` (`RC=1`) | `refused_contradictory_failure` (`RC=1`) |
| `check_costs_two_seconds_per_function_decl_2026-08-10` | P2 | `verification_pending` | **`verification_pending`** (held) | `refused_missing_evidence` (`acceptance:none`, `RC=1`) | `verification_pending` (`crit_native_cached_worker_perf`, `RC=1`) |

## Detailed Measurements

### 1. `cuda_runtime_not_cuda_stubs_no_dlopen_2026_11_26` — CLOSED (P2)

- **Cargo unit tests** (serial, `MemoryMax=8G`, `CARGO_BUILD_JOBS=2`, `-- --test-threads=1`, `source_sha=f44a9429e0d97992418a0350c917d821af11e994`, empty `artifact_digest`):
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib cuda -- --test-threads=1`
  - Result: **18 passed; 0 failed; 0 ignored; 1729 filtered out; finished in 1.19s (`RC=0`)**.
- **Live CUDA specs on frozen seed (`SIMPLE_LIB=src SIMPLE_CUDA_TEST=1`):**
  - `test/01_unit/lib/gpu/cuda_io_sffi_extern_abi_spec.spl` (`source_sha=f44a9429e0d97992418a0350c917d821af11e994`): `outcome=OK declared>=3 executed=6 passed=6 failed=0 skipped=0` (`RC=0`).
  - `test/02_integration/gpu/gpu_constraint_solver_cuda_live_spec.spl` **before fix**: `outcome=ERROR declared>=1 executed=1 passed=0 failed=1` (`RC=1`, 7x `expected false to equal true`).
    - Diagnostic run printed `rt_cuda_init = 0`, `vel_module=-201 pos_module=-201` (`CUDA_ERROR_INVALID_CONTEXT`) under `test` runner, whereas `run` succeeded (`vx_a=-1.0 vx_b=1.0 px_a=-0.038 px_b=0.838`).
    - Root cause: fresh test-runner processes have no current CUDA context, and `src/compiler_rust/compiler/src/interpreter_extern/gpu.rs` `rt_cuda_module_load_data_bytes_fn` (lines 2994–3028) omits `dl_ensure_context(fns)` (unlike `src/compiler_rust/runtime/src/cuda_runtime.rs:2743` which calls `ensure_default_context_current()`).
    - Minimal spec fix (`c3a738335eca71c98c309af7c9e75d97e9861670`): import `cuda_driver_init, cuda_set_device` from `std.nogc_async_mut.io.cuda_sffi` and bind device 0 context at the start of `_run_multiblock_cuda_solve()`, mirroring `cuda_io_sffi_extern_abi_spec.spl`.
  - `test/02_integration/gpu/gpu_constraint_solver_cuda_live_spec.spl` **after fix** (`source_sha=c3a738335eca71c98c309af7c9e75d97e9861670`): `outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0` (`933ms`, `RC=0`).
- **CU-015 close evidence:** `reproducer=test/02_integration/gpu/gpu_constraint_solver_cuda_live_spec.spl`, `prevention=test/01_unit/lib/gpu/cuda_io_sffi_extern_abi_spec.spl`.
- **Follow-up note:** `src/compiler_rust/compiler/src/interpreter_extern/gpu.rs` `rt_cuda_module_load_data_bytes_fn` should call `dl_ensure_context(fns)` for parity with `cuda_runtime.rs` (outside Lane R4 owned files).
- **Historical rows:** `rcpt_g1_cudart_cargo_20261221` and `rcpt_g1_cudart_solver_20261221` preserved as `stale` (superseded by 2026-12-22 passing receipts); resolved `blk_thor_gpu_reset_20261219` and `blk_gb10_cuda_oom_and_solver_20261221` removed from active `bug_blockers` (history preserved in `bug_investigation_logs` and the `.md` tracker).

### 2. `backend_cranelift_signed_div_rem_int_min_neg_one_unguarded_2026-12-12` — HELD `verification_pending`

- `test/01_unit/compiler/mir/cranelift_codegen_state_div_guard_spec.spl`: `outcome=OK declared>=5 executed=5 passed=5 failed=0` (`2666ms`, `RC=0`, interpreter mode).
- `test/01_unit/compiler/mir/cranelift_signed_div_guard_prevention_spec.spl`: `outcome=OK declared>=1 executed=1 passed=1 failed=0` (`362ms`, `RC=0`, interpreter mode).
- Native blocker confirmed at `src/runtime/runtime_cranelift_bridge_stub.c:158-162`: `rt_cranelift_new_signature` still calls `rt_trap_unimplemented("rt_cranelift_new_signature")`.
- Added explicit `bug_classification` (`common`, `compiler.backend`, `verification`, `reviewed`), `bug_scope_selectors` (`primary` + `seed_interp`), `bug_acceptance`, `bug_acceptance_receipts` (with `not_run` empty `artifact_digest` for native), `bug_effort`, and `bug_blockers` (`blk_r4_rt_cranelift_new_sig_stub`).

### 3. `check_token_text_interner_survives_file_scope_teardown_2026-11-07` — HELD `verification_pending`

- Confirmed `src/app/check/main.spl:238` calls `core_token_text_intern_reset()` after `lexer_release_parse_source_globals()`.
- Frontend unit specs (interpreter):
  - `test/01_unit/compiler/frontend/token_intern_owner_lifetime_spec.spl`: `6/6 PASS` (`RC=0`).
  - `test/01_unit/compiler/frontend/parse_scratch_scope_owner_spec.spl`: `5/5 PASS` (`RC=0`).
  - `test/01_unit/compiler/frontend/persistent_parse_owner_contract_spec.spl`: `3/5 PASS, 2 FAIL` (`RC=1`, pre-existing contract mismatches).
- Authored probe `test/native_check_token_interner_teardown/main.spl`:
  - Explicit `--mode=interpreter`: `RC=1`, `error[E1002]: function '_mutex_handle_or_abort' not found`.
  - Default `run` and `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`: `RC=21`, emitted `[engine-demotion] reason=hybrid-interp-splice`, `run_check` returned `E-REPO-HYGIENE` with `semantic_complete=false`.

### 4. `check_costs_two_seconds_per_function_decl_2026-08-10` — HELD `verification_pending`

- `test/01_unit/compiler/types/type_infer_generalize_and_symbol_id_dict_spec.spl`: `7/7 PASS` (`RC=0`).
- `src/app/check/main.spl --phase-profile` probe (frozen seed, temp files removed):
  - 1-fn: `parse=0ms`, `semantic=3ms`, `scope_teardown=0ms`, `file_total=5ms`, `wall=16.67s`, `maxrss=1199736KiB` (`RC=0`).
  - 40-fn: `parse=11ms`, `semantic=72ms`, `scope_teardown=39ms`, `file_total=127ms`, `wall=16.14s`, `maxrss=1189992KiB` (`RC=0`).
- Plugged `acceptance:none` false-close hole with explicit `seed_interp` selectors, `bug_acceptance`, `bug_acceptance_receipts` (`not_run` empty `artifact_digest` for native cached worker), and `bug_blockers` (`blk_r4_native_worker_and_superlinear`).
