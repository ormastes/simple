# async_host: `HostJoinSet.add_task` never runs its task

- **Id:** async_host_joinset_add_task_drops_body_2026-12-01
- **Severity:** P2. `HostJoinSet` has no importer in `src/`; it is part of the
  `async_host` facade exported by `async_host/__init__.spl`.
- **Status:** open. Pinned as an in-development scenario in
  `test/01_unit/lib/{nogc_async_mut,gc_async_mut}/async_host_shared_in_development_spec.spl`.
- **Observed:** 2026-12-01, `origin/release/1.0.0` `fd79578052b`, Rust seed
  `f43f68c218e` (interpreter), step 1 of
  `doc/03_plan/language/concurrency/gc_nogc_async_api_unification.md`.

## Symptom

`add_task(f)` allocates an id and pushes a `Pending` handle; `f` is never
stored or scheduled. `try_join_next()` reads `completed_queue`, which nothing
fills, and returns `nil` (not `None`), so `set.try_join_next().is_none()`
fails with "method 'is_none' not found on value of type nil".

## Fix direction

`HostJoinSet` needs a runtime to run its tasks (take a `HostRuntime` or build
on `run_task` once `async_host_task_result_never_reaches_handle_2026-12-01`
is fixed). The `nil` return is part of step 4 of the plan (nil -> None in
`async_host`).
