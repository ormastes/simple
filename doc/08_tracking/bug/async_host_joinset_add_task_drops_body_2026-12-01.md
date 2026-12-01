# async_host: `HostJoinSet.add_task` never runs its task

- **Id:** async_host_joinset_add_task_drops_body_2026-12-01
- **Severity:** P2. `HostJoinSet` has no importer in `src/`; it is part of the
  `async_host` facade exported by `async_host/__init__.spl`.
- **Status:** fixed 2026-12-01 (async unify hostfix PR): the set owns a single-threaded `HostRuntime`, `add_task` schedules `f` through `run_task`, and `try_join_next` runs one scheduler step when nothing has finished. Pinned green in `async_host_shared_scenarios_spec.spl` (both tiers). Originally pinned as an in-development scenario in
  `test/01_unit/lib/{nogc_async_mut,gc_async_mut}/async_host_shared_in_development_spec.spl`.
- **Observed:** 2026-12-01, `origin/release/1.0.0` `fd79578052b`, Rust seed
  `f43f68c218e` (interpreter), step 1 of
  `doc/03_plan/language/concurrency/gc_nogc_async_api_unification.md`.

## Symptom

`add_task(f)` allocates an id and pushes a `Pending` handle; `f` is never
stored or scheduled. `try_join_next()` reads `completed_queue`, which nothing
fills, so it never yields a task (the scenario sees 0 of 2). Before step 4 of
the plan it also returned `nil` instead of `None`; that half is fixed.

## Fix direction

`HostJoinSet` needs a runtime to run its tasks (take a `HostRuntime` or build
on `run_task` once `async_host_task_result_never_reaches_handle_2026-12-01`
is fixed).
