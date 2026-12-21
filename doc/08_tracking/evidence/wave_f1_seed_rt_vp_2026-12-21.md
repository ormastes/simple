# Wave F Lane F1 — Seed Driver / Runtime / Scope-Release VP Verification (2026-12-21)

- **Lane:** Wave F Lane F1 (`f1-seed-rt-vp`)
- **Branch:** `work/rel100-carbon-wave-f1-seed-rt-vp-20261221`
- **Base commit (`F_BASE`):** `5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`
- **Host:** `linux_aarch64` (NVIDIA GB10 GPU)
- **Tip Rust Seed (`<tip-seed>`):** SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`
- **Cargo execution:** Phase 0 serial results recorded below; no `cargo` commands executed inside Lane F1.

## Phase 0 Serial Cargo Test Results (at `F_BASE`)

| Crate / Target | Filter / Test | Result | Time |
|---|---|---|---|
| `simple-driver` `--lib` | `run_mode_tests` (`native_build_output_mode_passes_through_to_script`, `mode_after_double_dash_stays_program_arg`, `explicit_mode_before_file_is_extracted`, `explicit_mode_after_file_is_extracted`, `invalid_mode_fails_closed`) | **5/5 PASS** | `0.00s` |
| `simple-runtime` `--lib` | `test_process_is_running_probes_os_for_untracked_pid` | **1/1 PASS** | `0.00s` |
| `simple-compiler` `--test` | `scope_object_release` | **30/30 PASS** | `2.46s` |

## Disposition Summary

| Bug ID | Sev | Prior Status | Final Status | Disposition | Reason |
|---|---|---|---|---|---|
| `test_runner_exports_interpreter_mode_to_child_jit_2026-12-01` | P1 | `verification_pending` | **`closed`** | `fixed` | Phase 0 Cargo `run_mode_tests` 5/5 PASS, `test_runner_child_jit_mode_spec.spl` 2/2 PASS, `args_parsing_spec.spl` 27/27 PASS, live CLI `--mode=jit` override verified via `SIMPLE_ENGINE_RECEIPT=1` (`engine=cranelift-jit requested=jit demoted=no`). |
| `rt_process_is_running_lane_drift_non_child_pid_2026-11-26` | P2 | `verification_pending` | **`closed`** | `fixed` | Phase 0 Cargo 1/1 PASS, live interp & JIT probes match on both `std.io_runtime.process_is_running` and raw `rt_process_is_running` (self/parent/init `true`, dead/bogus/0/-1 `false`), `io_runtime_process_is_running_spec.spl` 4/4 PASS, new `rt_process_is_running_non_child_pid_spec.spl` 3/3 PASS. |
| `seed_live_scope_object_retention_2026-12-11` | P2 | `verification_pending` | **`verification_pending`** (refreshed) | held | Phase 0 Cargo `scope_object_release` 30/30 PASS, `jit_object_scope_token_spec.spl` 2/2 PASS, and strict Cranelift JIT `fn score(i)` probe holds flat RSS `23,736 KiB` at N=10/1M/3M (+0 KiB). Held because only 1 direct seed-scope-token `_spec.spl` passes (CU-015 requires 2 distinct existing passing `_spec.spl` files; `returned_struct_wrapper_scope_token_spec.spl` failed 4/5) and a separate `while`-loop-body `BoxItem` probe inside `main()` showed linear RSS growth (`N=10: 23,608 KiB`, `N=1M: 142,016 KiB`, `N=3M: 422,988 KiB`). |
| `seed_run_main_tail_if_print_coerced_to_exit_code_2026-11-06` | P2 | `verification_pending` | **`closed`** | `fixed` | Live `if c: print "a" else: print "b"` probes print `a`/`b` and exit 0 on both interpreter and Cranelift JIT (`SIMPLE_ENGINE_RECEIPT=1` confirmed), `inline_if_as_cast_else_spec.spl` 13/13 PASS, new `inline_if_no_paren_else_print_spec.spl` 3/3 PASS. |

---

## Detailed Verification Evidence

### 1. `test_runner_exports_interpreter_mode_to_child_jit_2026-12-01` (CLOSED P1)

- **Classification:** `common` / `reviewed` (`testing.test_runner`, `verification`). Under §9 (`allowed_common_global`), one eligible passing lane closes globally while keeping platform-specific release qualification gates independent.
- **Phase 0 Cargo:** `cargo test -p simple-driver --lib run_mode_tests` -> **5/5 PASS** (`0.00s`).
- **Live specs on `<tip-seed>` (`SIMPLE_LIB=<worktree>/src`):**
  - `test/01_unit/lib/test_runner/test_runner_child_jit_mode_spec.spl`: `outcome=OK executed=2 passed=2 failed=0` (`RC=0`). Verifies runner scrubs `SIMPLE_EXECUTION_MODE` and `SIMPLE_RUNTIME_MODE` (`rm=[]`) for `process_run_timeout` children on both `--mode=jit` and default mode.
  - `test/01_unit/lib/test_runner/args_parsing_spec.spl`: `outcome=OK executed=27 passed=27 failed=0` (`RC=0`).
- **Live CLI `--mode=jit` override probes (`SIMPLE_ENGINE_RECEIPT=1`, temporary probe removed):**
  - Clean env `--mode=interpret`: `CHILD SIMPLE_EXECUTION_MODE=interpret SIMPLE_RUNTIME_MODE=` / `[engine-receipt] engine=interpreter requested=interpret demoted=no reason=-` (`RC=0`).
  - Clean env `--mode=jit`: `CHILD xs_len=2 SIMPLE_EXECUTION_MODE=jit SIMPLE_RUNTIME_MODE=` (`RC=0`).
  - Inherited `SIMPLE_EXECUTION_MODE=interpret SIMPLE_RUNTIME_MODE=interpreter` + explicit `--mode=jit`:
    - `CHILD SIMPLE_EXECUTION_MODE=jit SIMPLE_RUNTIME_MODE=interpreter`
    - `[engine-receipt] engine=cranelift-jit requested=jit demoted=no reason=-` (`RC=0`).
  - Note: when invoked directly from a shell with `SIMPLE_RUNTIME_MODE=interpreter` already exported, the Rust driver leaves `SIMPLE_RUNTIME_MODE` in the process env (which alone does not force interpreter, as documented in the bug record), while `SIMPLE_EXECUTION_MODE` is explicitly overridden to `jit` and `engine=cranelift-jit` runs un-demoted. Under `simple test`, `process_ops.spl` scrubs both `SIMPLE_EXECUTION_MODE` and `SIMPLE_RUNTIME_MODE` for child processes (`rm=[]`, verified by `test_runner_child_jit_mode_spec.spl`).
- **Prior Windows note:** The 2026-12-18 Windows Stage-4 interpreter hold (`lane-3-win-verify`, 6 interpreter errors + 1 timeout on Stage-4 `simple.exe`) remains documented in the historical investigation log as an independent Stage-4 interpreter qualification item.
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/lib/test_runner/test_runner_child_jit_mode_spec.spl`
  - `prevention=test/01_unit/lib/test_runner/args_parsing_spec.spl`

### 2. `rt_process_is_running_lane_drift_non_child_pid_2026-11-26` (CLOSED P2)

- **Classification:** `common` / `reviewed` (`runtime.abi_sffi`, `verification`).
- **Phase 0 Cargo:** `cargo test -p simple-runtime --lib test_process_is_running_probes_os_for_untracked_pid` -> **1/1 PASS** (`0.00s`).
- **Live non-child PID probes on `<tip-seed>` (`SIMPLE_ENGINE_RECEIPT=1`, dead PID obtained from exited `sh -c 'exit 0'`, temporary probes removed):**
  - Wrapper (`std.io_runtime.process_is_running`):
    - `--mode=interpret` (`engine=interpreter demoted=no`, `RC=0`): `self=3959527:true parent=3959521:true init=1:true dead=3959523:false bogus=999999999:false zero=0:false neg=-1:false`
    - `--mode=jit` (`engine=cranelift-jit demoted=no`, `RC=0`): `self=3959543:true parent=3959521:true init=1:true dead=3959523:false bogus=999999999:false zero=0:false neg=-1:false`
  - Raw extern (`extern fn rt_process_is_running`, bypassing `io_runtime.spl` fallback):
    - `--mode=interpret` (`engine=interpreter demoted=no`, `RC=0`): `RAW self=3959979:true parent=3959972:true init=1:true dead=3959975:false bogus=999999999:false zero=0:false neg=-1:false`
    - `--mode=jit` (`engine=cranelift-jit demoted=no`, `RC=0`): `RAW self=3959987:true parent=3959972:true init=1:true dead=3959975:false bogus=999999999:false zero=0:false neg=-1:false`
- **Specs on `<tip-seed>`:**
  - `test/01_unit/lib/nogc_sync_mut/io/io_runtime_process_is_running_spec.spl`: `outcome=OK executed=4 passed=4 failed=0` (`RC=0`).
  - `test/01_unit/runtime/rt_process_is_running_non_child_pid_spec.spl` (added in F1, calls raw `rt_process_is_running` directly): `outcome=OK executed=3 passed=3 failed=0` (`RC=0`).
  - `test/01_unit/runtime/process_is_running_spec.spl` (pre-existing, `@tag:in-development, linux`): `executed=10 passed=9 failed=1` (`RC=1`; sole failure is unrelated source-text assertion `times out without the external GNU timeout command`). Not modified (outside F1 scope) and not used as CU-015 close evidence.
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/runtime/rt_process_is_running_non_child_pid_spec.spl`
  - `prevention=test/01_unit/lib/nogc_sync_mut/io/io_runtime_process_is_running_spec.spl`

### 3. `seed_live_scope_object_retention_2026-12-11` (HELD `verification_pending`, receipts refreshed)

- **Classification:** `configuration_specific` / `reviewed` (`toolchain.bootstrap_seed`, `verification`, `primary: stage=seed, execution=jit`).
- **Phase 0 Cargo:** `cargo test -p simple-compiler --test scope_object_release` -> **30/30 PASS** (`2.46s`).
- **Live strict Cranelift JIT RSS probes (`/usr/bin/time -v`, `SIMPLE_EXECUTION_MODE=jit --mode=jit`, `SIMPLE_ENGINE_RECEIPT=1`, temporary probes removed):**
  - Function-block-local shape (`fn score(i)` allocating `Sample(value: i, weight: 1)` inside active `rt_transient_array_scope_begin`/`end`, matching `scope_object_release.rs::live_scope_reclaims_completed_block_locals`):
    - `N=10`: `total=55`, `engine=cranelift-jit demoted=no`, `0:00.03`, Max RSS `23736 KiB`, `Exit status: 0`.
    - `N=1,000,000`: `total=500000500000`, `engine=cranelift-jit demoted=no`, `0:00.14`, Max RSS `23736 KiB` (**+0 KiB delta**, < 32 MiB limit), `Exit status: 0`.
    - `N=3,000,000`: `total=4500001500000`, `engine=cranelift-jit demoted=no`, `0:00.41`, Max RSS `23736 KiB` (**+0 KiB delta**), `Exit status: 0`.
  - Adjacent `while`-loop-body shape directly inside `main()` (`val item = BoxItem(a: i, b: i + 1, c: i + 2, d: i + 3)` without a helper function boundary, inside active `rt_transient_array_scope_begin`/`end`):
    - `N=10`: `total=120`, `engine=cranelift-jit demoted=no`, `0:00.03`, Max RSS `23608 KiB`, `Exit status: 0`.
    - `N=1,000,000`: `total=1000002000000`, `engine=cranelift-jit demoted=no`, `0:00.47`, Max RSS `142016 KiB` (**+118408 KiB / +115.6 MiB**), `Exit status: 0`.
    - `N=3,000,000`: `total=9000006000000`, `engine=cranelift-jit demoted=no`, `0:01.49`, Max RSS `422988 KiB` (**+399380 KiB / +390.0 MiB**), `Exit status: 0`.
- **Existing specs on `<tip-seed>`:**
  - `test/01_unit/compiler_core/interpreter/jit_object_scope_token_spec.spl`: `outcome=OK executed=2 passed=2 failed=0` (`RC=0` via `simple test`). Note: `simple run ... --mode=jit` demotes with `reason=jit-bail:no-main-fn` (0/2).
  - `test/01_unit/compiler/50.mir/returned_struct_wrapper_scope_token_spec.spl`: `outcome=ERROR executed=5 passed=4 failed=1` (`RC=1`; failure: `preserves outer returned_struct_scope_tokens across nested lower_function calls`).
  - Adjacent non-seed-ABI specs checked for context only (not counted as seed object-token CU-015 evidence): `seed_jit_dead_struct_temp_free_prevention_spec.spl` 2/2 PASS, `literal_object_local_release_spec.spl` 16/16 PASS, `k1_jit_literal_object_release_exec_spec.spl` 3/3 PASS (emitted non-fatal HIR E1003 error text on `exec_churn_count`).
- **Reason kept `verification_pending`:**
  1. Only 1 existing passing `_spec.spl` directly covers the seed todo 1149 object-token ABI (`jit_object_scope_token_spec.spl`); CU-015 requires two distinct existing passing `_spec.spl` files for closure.
  2. While `fn score(i)` function-block reclamation holds flat RSS (0 KiB growth up to 3M iterations), an inline `while`-loop-body allocation directly in `main()` retains linearly until scope exit (+115.6 MiB at 1M, +390.0 MiB at 3M) and should be triaged explicitly before closing.

### 4. `seed_run_main_tail_if_print_coerced_to_exit_code_2026-11-06` (CLOSED P2)

- **Classification:** `configuration_specific` / `reviewed` (`toolchain.bootstrap_seed`, `verification`, `primary: stage=seed`).
- **Live probes on `<tip-seed>` (`SIMPLE_ENGINE_RECEIPT=1`, temporary probes removed):**
  - `if (1 < 2): print "a" else: print "b"` (`--mode=interpret`, `engine=interpreter demoted=no`): stdout `a`, exit `0`.
  - `if (1 < 2): print "a" else: print "b"` (`--mode=jit`, `engine=cranelift-jit demoted=no`): stdout `a`, exit `0`.
  - `if (1 > 2): print "a" else: print "b"` (`--mode=interpret`, `engine=interpreter demoted=no`): stdout `b`, exit `0`.
  - `if (1 > 2): print "a" else: print "b"` (`--mode=jit`, `engine=cranelift-jit demoted=no`): stdout `b`, exit `0`.
- **Specs on `<tip-seed>`:**
  - `test/01_unit/compiler/parser/inline_if_no_paren_else_print_spec.spl` (added in F1): `outcome=OK executed=3 passed=3 failed=0` (`RC=0`, executes child `SIMPLE_BINARY run` in both `--mode=interpret` and `--mode=jit` for true/false/non-tail cases).
  - `test/01_unit/compiler/parser/inline_if_as_cast_else_spec.spl` (existing): `outcome=OK executed=13 passed=13 failed=0` (`RC=0`).
  - `test/01_unit/compiler/50.mir/inline_if_else_logical_chain_spec.spl` (existing): `outcome=OK executed=6 passed=6 failed=0` (`RC=0`).
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/parser/inline_if_no_paren_else_print_spec.spl`
  - `prevention=test/01_unit/compiler/parser/inline_if_as_cast_else_spec.spl`
