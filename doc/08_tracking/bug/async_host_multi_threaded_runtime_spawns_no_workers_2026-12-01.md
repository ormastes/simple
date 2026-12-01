# async_host: `HostRuntime.multi_threaded(n)` never runs work on another thread

- **Id:** async_host_multi_threaded_runtime_spawns_no_workers_2026-12-01
- **Severity:** P2. The API name promises OS-thread parallelism; every task
  runs on the thread that calls `run()` / `block_on()`. No wrong value, but
  any claim about cross-thread behaviour of `async_host` is untested.
- **Status:** open. Pinned in
  `test/01_unit/lib/gc_async_mut/async_host_gc_payload_in_development_spec.spl`
  ("runs the completing task on a different OS thread").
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
