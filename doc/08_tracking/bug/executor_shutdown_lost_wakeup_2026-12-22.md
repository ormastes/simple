# Executor shutdown can hang forever

Status: closed (P2), fixed in `4ccd3c9e2598aab24da04a4d822185a6b9dfc71b`. Linux aarch64, 2026-12-22.

`FutureExecutor::shutdown` set its flag and called `notify_all` without the queue lock. A
worker that had read the flag as false but was not waiting yet missed the wakeup, waited
forever, and `shutdown` never returned from joining it. Dropping the executor does the
same.

Review found it: 1 hang in 200 parallel test runs, and 38 of 48 processes that start and
stop executors in a loop.

**Fix.** The flag is set while holding the queue lock. The worker holds that lock from
reading the flag until it waits. With it 0 of 48 processes hung,
in review (up to 100,000 starts and stops per process) and again here (20,000 each).

`shutdown_wakes_a_worker_that_is_about_to_wait` plays that worker, so it does not depend
on luck: it fails 5 of 5 runs on the old code and 0 of 20 on the new. All executor and thread tests at 16
threads: 0 failures in 400 runs.

Measured on the commit before the rebase, with an identical patch.

**Not changed.** `shutdown` called from one of the executor's own workers still tries to
join that worker itself, as before.

**Other pools.** The Rust runtime has no other wait of this kind.

- `runtime_pool.c` and the pool in `runtime_thread.c` have no stop flag, and change every
  waited-for state under its lock.
- `src/runtime/platform/async_linux_epoll.c` had the same defect in one error path: when
  only some pool threads could be created, it set `shutdown` and broadcast without the
  lock before joining them. Fixed the same way; compiled, but no test forces that path.
- `src/runtime/platform/async_macos.c` sets the flag before it takes the lock and broadcasts
  under it. No wakeup is lost, but the flag is written without the lock. Not changed.

## Closure

Closed `fixed` on 2026-12-22 (Wave 3 Lane 15, `source_sha=74429d68da761606c3f342959f78ca95ace33d47`, PR `#19667`):

- `cargo test -p simple-runtime --lib -- executor linux_seccomp_filter_applies_to_existing_threads`: 59/59 PASS (incl. `shutdown_wakes_a_worker_that_is_about_to_wait`).
- `test/01_unit/lib/nogc_async_mut/isolated_thread_barrier_spec.spl`: 3/3 PASS.
- `test/01_unit/runtime/executor_shutdown_lost_wakeup_prevention_spec.spl`: 2/2 PASS.
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane15_2026-12-22.md`.
