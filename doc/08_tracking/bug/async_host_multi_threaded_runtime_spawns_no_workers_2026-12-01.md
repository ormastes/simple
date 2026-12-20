# async_host: `HostRuntime.multi_threaded(n)` never runs work on another thread

- **Id:** async_host_multi_threaded_runtime_spawns_no_workers_2026-12-01
- **Severity:** P2. The API name promises OS-thread parallelism; every task
  runs on the thread that calls `run()` / `block_on()`. No wrong value, but
  any claim about cross-thread behaviour of `async_host` is untested.
- **Status:** fixed 2026-12-01 (branch `work/async-unify-mt-20261201`).
  Pinned by the twin scenario "runs a multi-threaded runtime's tasks on
  worker threads within its budget" in
  `test/01_unit/lib/{nogc_async_mut,gc_async_mut}/async_host_shared_scenarios_spec.spl`
  and the GC payload hop case in `async_host_gc_payload_spec.spl`.
- **Observed:** 2026-12-01, `origin/release/1.0.0` `fd79578052b` + async unify
  step 1, Rust seed `f43f68c218e` (interpreter). Task and caller both report
  `thread_current_id() == 1`. Answers the open question in plan section 9
  ("whether `HostRuntime.multi_threaded` really runs work on several threads").

## Cause (read)

`src/lib/nogc_async_mut/async_host/scheduler.spl` `new_multi_threaded`
builds one `WorkStealingQueue` and one `ThreadSafeQueue` per worker and sets
`mode: MultiThreaded`, but nothing spawns a `WorkerThread`
(`async_host/worker_thread.spl` has no caller in `src/lib`), and
`thread_safe_queues` is never read when dispatching. `run_one` runs the task
on the calling thread. `test/01_unit/lib/nogc_async_mut/async_host_mt_spec.spl`
is a placeholder (`it "skipped"`) with the real cases commented out.

## Fix direction

Spawn the workers in `new_multi_threaded` (or on first `run`), feed them
through the existing queues, and publish completion back to the owner
thread through the task context. Lockless rule applies: the current
`thread_safe_queue.spl` is mutex + condvar (plan D5 exception request).

## Fix (2026-12-01)

`HostRuntime` (`async_host/runtime.spl`) now hands each task body of a
`multi_threaded(n)` runtime to an OS thread (`thread_spawn`), at most `n` in
flight (`HostWorkerBudget`). The scheduled poll stays on the owner thread: the
first poll spawns the worker when the budget allows, later polls re-queue
themselves through `HostTaskContext.wake()` until the worker is done, then join
it and copy the worker's result cell into the handle's cell. One writer per
cell and `join` as the happens-before edge, so no lock. Spawning at first poll
keeps cancel-before-dispatch from ever starting a thread.

Still not done: the scheduler's per-worker `WorkStealingQueue`s /
`thread_safe_queues` and `worker_thread.spl` remain unused; tasks are not
stolen between workers. Red before the fix: the hop case reported task thread == caller thread
(Observed, above); the new twin scenario failed on the unfixed runtime; green after: no-GC 19/19,
GC 20/20 (seed `f43f68c218e`, interpreter).

## Follow-up (review of #13366, branch `work/async-unify-mt2-20261201`)

- **Detached workers bounded by the budget.** A cancelled task's worker now
  moves to `HostWorkerBudget.detached` and counts against `limit` until a poll
  sees it done and joins it, so live OS threads never exceed `num_threads`.
  Red: the twin scenario "keeps a cancelled task's still-running worker inside
  the thread budget" (cancel while the 300 ms worker still runs) failed on the
  unfixed runtime (no detached accounting); green no-GC 21/21, GC 22/22.
- **Slot freed before the join.** `_host_worker_release` sets `released` and
  decrements `in_flight` before `join()`, so a body that raises (re-raised by
  the join) does not leak the slot. Not pinned by a spec: the raise reaches the
  owner as a non-panic error that `expect_panic` cannot catch; see
  `worker_thread_panic_escapes_spec_catch_panic_2026-12-01.md`.
- **Deep-queue cost.** Every scheduler pass used to re-poll every queued task,
  and the per-job backoff slept once per waiting task after 64 polls. Tasks
  that find every slot taken now park on `HostWorkerBudget.waiters` and a freed
  slot wakes one; the backoff is one counter on the budget, reset on spawn or
  join, sleeping 1 ms once per `limit` empty polls. Measured with 5 ms tasks on
  `multi_threaded(2)`, seed `f43f68c218e`, loaded shared box (load ~40):

  | queued tasks | ideal | before | after |
  |---|---|---|---|
  | 40 | 100 ms | 489 ms | 265 ms |
  | 200 | 500 ms | 6582 ms | 1311 ms |

  Single short task on `multi_threaded(1)`: 4.9 ms before, 5.6 ms after (the
  thread spawn, not the backoff; single-threaded 1.0-1.1 ms). The remaining
  ~2.6x on the deep queue is per-task thread spawn and polling at interpreter
  speed.
