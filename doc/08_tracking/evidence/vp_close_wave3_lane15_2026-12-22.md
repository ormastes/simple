# Wave 3 Lane 15 — Verification-Pending Bug Closure Evidence (2026-12-22)

- **Lane:** `wave3-lane15`
- **Base commit:** `74429d68da761606c3f342959f78ca95ace33d47` (`origin/release/1.0.0`, post-PR `#19667`)
- **Host:** `linux_aarch64`
- **Rust seed:** `bin/simple`, SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11` (`--mode=interpreter`)

## Summary (6 Runtime VP Bugs Closed — Zero Source Edits Needed)

All 6 bugs had their fixes landed in PR `#19667` (`74429d68da761606c3f342959f78ca95ace33d47`):

| Bug ID | Severity | Disposition | Reproducer / Prevention Specs |
|---|---|---|---|
| `isolated_thread_done_flag_data_race_2026-12-22` | P3 | `closed` (`fixed`) | `isolated_thread_barrier_spec.spl` (3/3) + `isolated_thread_done_flag_sync_prevention_spec.spl` (2/2) |
| `isolated_thread_closure_slot_integer_jump_2026-12-22` | P3 | `closed` (`fixed`) | `isolated_thread_spawn_barrier_spec.spl` (2/2) + `isolated_thread_closure_slot_guard_prevention_spec.spl` (2/2) |
| `executor_shutdown_lost_wakeup_2026-12-22` | P2 | `closed` (`fixed`) | `isolated_thread_barrier_spec.spl` (3/3) + `executor_shutdown_lost_wakeup_prevention_spec.spl` (2/2) |
| `executor_threaded_mode_tests_sleep_flake_2026-12-22` | P3 | `closed` (`fixed`) | `isolated_thread_spawn_barrier_spec.spl` (2/2) + `executor_threaded_mode_channel_sync_prevention_spec.spl` (2/2) |
| `isolated_thread_inputs_freed_by_spawner_scope_2026-12-22` | P2 | `closed` (`fixed`) | `isolated_thread_barrier_spec.spl` (3/3) + `isolated_thread_inputs_lifetime_prevention_spec.spl` (2/2) |
| `linux_seccomp_existing_threads_test_fork_hang_2026-12-22` | P3 | `closed` (`fixed`) | `isolated_thread_spawn_barrier_spec.spl` (2/2) + `linux_seccomp_reexec_no_fork_hang_prevention_spec.spl` (2/2) |

## Verification Runs at `74429d68da761606c3f342959f78ca95ace33d47`

### 1. Rust `simple-runtime` Tests
- Command: `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib -j 4 -- executor linux_seccomp_filter_applies_to_existing_threads`
- Result: `test result: ok. 59 passed; 0 failed; 0 ignored; 0 measured; 1712 filtered out; finished in 1.91s` (`rc=0`).
- Covers `executor::handle_tests::*`, `executor::callable_tests::*`, `executor::lifetime_tests::*`, `executor::tests::shutdown_wakes_a_worker_that_is_about_to_wait`, `executor::tests::test_threaded_mode*`, `executor::tests::test_worker_survives_panicking_task`, and `sandbox::linux::tests::linux_seccomp_filter_applies_to_existing_threads`.

### 2. Core-C Runtime Thread Selfchecks
- Command: `sh scripts/check/check-rt-thread-owner-contract.shs`
- Result: `PASS — 2 selfchecks executed (thread owner contract, raw worker arguments), 45 core-C objects linked` (`rc=0`).
  - `rt_thread_owner_contract_selfcheck: ok`
  - `closure slot: checked=52 failed=0`
  - `rt_thread_raw_worker_arg_selfcheck: ok seeds=1..4 checked=4983 failed=0 low_pages=1 shadow=1`

### 3. Simple Unit & Prevention Specs (8/8 PASS, 17/17 Assertions, `rc=0`)
| Spec | Verdict |
|---|---|
| `test/01_unit/lib/nogc_async_mut/isolated_thread_barrier_spec.spl` | `outcome=OK executed=3 passed=3 failed=0` |
| `test/01_unit/lib/nogc_async_mut/isolated_thread_spawn_barrier_spec.spl` | `outcome=OK executed=2 passed=2 failed=0` |
| `test/01_unit/runtime/isolated_thread_done_flag_sync_prevention_spec.spl` (added) | `outcome=OK executed=2 passed=2 failed=0` |
| `test/01_unit/runtime/isolated_thread_closure_slot_guard_prevention_spec.spl` (added) | `outcome=OK executed=2 passed=2 failed=0` |
| `test/01_unit/runtime/executor_shutdown_lost_wakeup_prevention_spec.spl` (added) | `outcome=OK executed=2 passed=2 failed=0` |
| `test/01_unit/runtime/executor_threaded_mode_channel_sync_prevention_spec.spl` (added) | `outcome=OK executed=2 passed=2 failed=0` |
| `test/01_unit/runtime/isolated_thread_inputs_lifetime_prevention_spec.spl` (added) | `outcome=OK executed=2 passed=2 failed=0` |
| `test/01_unit/runtime/linux_seccomp_reexec_no_fork_hang_prevention_spec.spl` (added) | `outcome=OK executed=2 passed=2 failed=0` |
