# async_host: a run task's value never reaches its `HostTaskHandle`

- **Id:** async_host_task_result_never_reaches_handle_2026-12-01
- **Severity:** P1 for the `async_host` facade. `HostTaskHandle.try_join`,
  `try_join_result` and `join()` cannot observe a task the runtime ran, so
  `runtime.block_on(handle.join())` never returns for a scheduled task.
- **Status:** fixed 2026-12-01 (async unify hostfix PR): the handle now carries an `outcome: HostFuture<T>` result cell that the scheduled thunk (`_host_run_publish` / `_host_run_result_publish`) completes or fails; `join()` returns that cell. Pinned green in `async_host_shared_scenarios_spec.spl` (both tiers). Originally pinned as an in-development scenario in
  `test/01_unit/lib/{nogc_async_mut,gc_async_mut}/async_host_shared_in_development_spec.spl`.
- **Observed:** 2026-12-01, `origin/release/1.0.0` `fd79578052b`, Rust seed
  `f43f68c218e` (interpreter), step 1 of
  `doc/03_plan/language/concurrency/gc_nogc_async_api_unification.md`.

## Reproducer

```simple
var runtime = HostRuntime.new()
val handle = runtime.run_task(\: 5)
runtime.run()
handle.try_join_result()   # None; expected Some(Ok(5))
```

## Cause (read, not traced)

`src/lib/nogc_async_mut/async_host/runtime.spl`: `run_task` schedules
`\: _host_run_ready(f)`, and `_host_run_ready` calls `f()`, drops the value and
returns the poll code `1`. The handle is built once in `_schedule_handle` with
`state: TaskState.Pending, result: nil`; nothing writes `state` or `result`
afterwards, so `is_finished()` stays false and `try_join*` return `None`.
`run_result_task` + `drain_result_errors` set `handle.error` but leave
`state` Pending, so the error is not surfaced either. Only the admission
refusal path (state `Cancelled`, `error` `CapacityExceeded`) is observable.

## Fix direction

Publish the task value into a result cell the handle reads (a `HostPromise`
captured by the scheduled thunk is the existing primitive), and mark the
handle terminal from the scheduler's task context rather than from the
handle's construction-time snapshot. Until then, callers that need a value
must complete a captured `HostPromise` inside the task body.
