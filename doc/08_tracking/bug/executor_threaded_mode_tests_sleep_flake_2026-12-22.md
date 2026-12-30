# Executor threaded-mode tests depend on timing

Status: closed (P3), fixed in `db605a07ef7cfac494ee627271642f8656f4ea06`. This row covers the
fixed waits in the tests. The faster tests exposed a real hang in the executor:
[executor_shutdown_lost_wakeup_2026-12-22](executor_shutdown_lost_wakeup_2026-12-22.md).

`test_threaded_mode` slept 100 ms and then required the task to have run;
`test_threaded_mode_current_task_id` gave it 500 ms. On a loaded host the worker can
need longer. Review measured 4 failures in 800 runs at 16 threads (3 of 400 before
the input-lifetime change, 1 of 400 after it).

`test_worker_survives_panicking_task` had the same 100 ms wait. Once the other two
were fixed it failed in 2 of 300 runs, always because the panic was not recorded yet.

All three now wait on a channel a task sends to, with a 60 s limit that only a real
hang reaches. The first also checks that the task ran exactly once. The third sends
from a second task, which the only worker starts after recording the panic.

After: 0 failures in 400 runs of the executor and thread tests at 16 threads here, but 1
hang in 200 in review. With the shutdown fix as well: 0 failures in 400.

Results were measured on the commit before the rebase, with an identical patch.

## Closure

Closed `fixed` on 2026-12-22 (Wave 3 Lane 15, `source_sha=74429d68da761606c3f342959f78ca95ace33d47`, PR `#19667`):

- `cargo test -p simple-runtime --lib -- executor linux_seccomp_filter_applies_to_existing_threads`: 59/59 PASS (incl. `test_threaded_mode`, `test_threaded_mode_current_task_id`, `test_worker_survives_panicking_task`).
- `test/01_unit/lib/nogc_async_mut/isolated_thread_spawn_barrier_spec.spl`: 2/2 PASS.
- `test/01_unit/runtime/executor_threaded_mode_channel_sync_prevention_spec.spl`: 2/2 PASS.
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane15_2026-12-22.md`.
