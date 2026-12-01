# Async runtime layer expert

## Role

Own the MDSOC layer boundary for the SimpleRing/task/profile V1 async runtime
foundation. Common contracts are shared tree nodes; hosted storage, legacy
Future APIs, profile policy, compiler seams, and native providers remain
separate sibling projections.

## Layer ownership

| Layer | Owns | Must not own |
|---|---|---|
| `src/lib/common/contracts/execution` | Versioned ring/task/profile values, enums, validation, canonical fingerprints | Slots, schedulers, OS descriptors, compiler lowering, allocation policy implementation |
| `src/lib/nogc_async_mut/async_ring` | Fixed-capacity ring slots/index queues, lifecycle transitions, generation checks, telemetry | A second Future/task ABI, executor policy, native descriptors |
| `src/lib/nogc_async_mut/async` and `async_host` | Existing Future, promise, poll, executor, timer, and host compatibility behavior | Redefining V1 tokens/completions or silently claiming adapter parity |
| `src/lib/nogc_async_mut/concurrent` and `thread_pool.spl` | OS-thread, cooperative-green, multicore-green, and lower-level task facades | SimpleRing ownership or canonical V1 profile semantics |
| `src/lib/nogc_async_mut_noalloc/async` | Fixed-capacity trace storage and existing no-GC async primitives | Claiming hosted arrays are link-time-static storage or a migrated mission executor |
| `src/compiler/**` | Effect diagnostics and future frame/lowering extension points | Ring mutation, provider calls, task scheduling, implicit-await claims without gates |
| `src/os/async`, `src/os/sosix`, `src/os/drivers` | Native provider translation, capability checks, device completion ingress | New common contract or platform-specific Future ABI |

## Public-to-next-layer rule

Consumers import only the common records (`RingToken`, `RingCompletion`,
`AsyncTaskFrame`, `TaskContext`, `TaskPollResult`, and profile values). A hosted
ring or provider may expose an adapter facade, but sibling layers must not read
its private slots, queue cursors, frame layout, or scheduler state. Native
providers translate at the provider edge and never leak descriptors into the
common contract.

## Load-bearing invariants

- `SimpleRing<Op, Cpl>` is fixed-capacity and one-mutable-owner by default.
- Reserve/commit is the provider visibility boundary; release before commit is
  never provider-visible.
- Ring/slot/generation identity rejects stale, cross-ring, and reused tokens.
- Every admitted single-shot operation has exactly one terminal completion;
  completion carries the exact task key and does not scan Futures.
- `poll(frame, context)` is nonblocking and returns `Ready` or `Pending(token)`.
- Blocking, fallback, allocation, work stealing, detachment, and determinism
  are profile facts that must fail closed when incompatible.
- `AsyncProfile` is configuration/validation/fingerprint data. `implicit` is a
  policy field, not proof of compiler implicit-await support; mission presets do
  not create static storage.

## Existing API boundary

`Future`/`HostFuture` keep their own state, poll, waker, and chaining contracts.
`cooperative_green_spawn` is a current-OS-thread cooperative queue;
`multicore_green_spawn` and `task_spawn` are pool-backed task facades; and
`thread_spawn` is an OS-thread API. None is a V1 executor merely because it
can be wrapped by a future adapter. Compatibility work must report the legacy
surface, mapping/fallback grade, blocking behavior, ownership transfer, and
completion semantics.

One `Waker`: `async_host/waker.spl` (`Waker`/`Context`). The callback `Waker`
once in `io/event_loop.spl` had no constructor call anywhere and was deleted
(async unify R3). The browser's virtual-clock timer/rAF loop is
`ScriptEventLoop` (`gpu/browser_engine/script/event_loop.spl`); `EventLoop`
means the I/O readiness loop in `io/event_loop.spl`. A third, unrelated
`struct EventLoop` (window handle) lives in `nogc_sync_mut/io/window_sffi.spl`.

## Tests and evidence

Use the focused specs:

- `test/01_unit/lib/common/contracts/execution/simple_ring_async_v1_spec.spl`
- `test/01_unit/lib/common/contracts/execution/async_profile_v1_spec.spl`
- `test/01_unit/lib/nogc_async_mut/async_ring/simple_ring_spec.spl`

Additional focused specs cover the software provider, hosted mission admission,
fixed-capacity trace ring, concurrency interleavings, and the five-step system
scenario. They still do not prove native `io_uring`, compiler lowering,
executor migration, link-time-static mission storage, or admitted performance.

## Blockers and migration sequence

The current gap list is: native ready ingress and providers; link-time-static
mission storage/executor integration; compiler task-frame lowering; admitted
pure-Simple performance/RSS/allocation evidence; and formal bounded-concurrency
proofs.
Existing `src/runtime/platform/async_linux_uring.c` is not a V1 conformance
provider by path alone.

Migrate in this order: freeze common contracts; prove a bounded software
provider; add no-GC mission adapters; add explicit Future/green/thread
compatibility adapters; add one native provider at a time; then gate compiler
lowering and retire legacy executors only after parity, boundedness, stale-token,
exact-wake, and cancellation evidence.

Name note: the SDL window init handle in `nogc_sync_mut/io/window_sffi.spl` is
`SdlEventLoop`; `EventLoop` is the I/O readiness loop (`io/event_loop.spl`).

## Update rule

Update this page whenever a layer owner, public facade, invariant, focused test,
or migration gate changes. Do not promote proposal text to current-state
evidence without an executable owner and test.

## SOSIX contract capsule (added 2026-09-05)

`src/lib/common/contracts/sosix/` is a sibling of `contracts/execution`: pure
SOSIX values (operation lifecycle, completions, wait protocol, positioned
descriptors, frozen service IDs, typed errors). It imports only
`contracts/execution`, never `os.*` or `rt_*`. `src/lib/nogc_async_mut/sosix/`
is the hosted composition over `async_ring` (`fs`, `sync`, `time`);
`src/os/sosix/**` consumes the common capsule through `os.sosix.core.*` shims
and must not import the hosted capsule. Enforced by
`scripts/check/check-sosix-capsule-boundaries.shs`. Feature wiki:
`doc/00_llm_process/feature_expert/sosix_runtime_unification/skill.md`.

Actors: one runtime, `std.nogc_async_mut.actor` (`HandlerTable`, `spawn`/`spawn_on`,
`get_scheduler`); `actors/` was retired (async unify R4). Dispatch stamps
`std.log`'s context with the actor id per handler call. Library code calls
`spawn_on(get_scheduler(), ...)`: a bare imported `spawn(...)` can bind to the
language builtin (`imported_spawn_binds_language_builtin_in_run_2026-12-01`).
Trap: importing through the `std.nogc_async_mut.actor` facade gave
`process_set/manager.spl` a second `_next_actor_id`, so its cast actors
reused live ids (`actor_facade_bare_export_loads_second_module_copy_2026-12-01`).
Library code imports `actor.actor` / `actor.spawn` / `actor.scheduler`
directly. Actor-mode `cast` drives the global scheduler on the caller stack
and fails closed if its message is still queued when the
scheduler stops making progress.

## Lockless by default (added 2026-11-04)

Concurrency is lockless by default. Use immutable or content-addressed values,
actors/rings with ownership transfer, CAS on small cells (with a version or tag
against ABA, bounded retry, and a typed failure result per ADR-006), or
per-owner state merged at read time. Files and IPC publish by private write
plus atomic rename. A lock needs a documented exception and an owner, must be
bounded and fail closed, and is never held across await or I/O. Architecture:
`doc/04_architecture/language/concurrency/concurrency_architecture.md`; MDSOC+:
`doc/04_architecture/compiler/mdsoc/mdsoc_architecture_tobe.md#concurrency-lockless-by-default`.

## GC / no-GC async unification (added 2026-12-01)

Plan: `doc/03_plan/language/concurrency/gc_nogc_async_api_unification.md`
(owner decisions D1-D6 at its end; step status in its "Step status" section).
`gc_async_mut` reuses `nogc_async_mut/async_host` and `async_core` through
declaration-free same-path mirror shims (D1). New and migrated imports name
their tier (D2): the resolvers disagree on tier order for a tier-less
`use std.X` — see `doc/08_tracking/bug/std_tier_resolver_orders_disagree_2026-12-01.md`.

Step 1 state: `src/lib/gc_async_mut/{async_core.spl,async_host/*,async/cancellation.spl}`
are pure `export use std.nogc_async_mut....{names}` mirrors. Pinned by the twin
pair `test/01_unit/lib/{nogc_async_mut,gc_async_mut}/async_host_shared_scenarios_spec.spl`
(must differ only in imports + the GC identity case). Traps found there:
`arr.remove(idx)` returns the removed element (never reassign it); a
`HostFuture.poll` needs a `Context`; a task value never reaches its
`HostTaskHandle` (`async_host_task_result_never_reaches_handle_2026-12-01.md`),
so pass values out through a captured `HostPromise`.

Step 2 (GC-payload gate) did NOT pass: values survive the GC mirror on the
seed interpreter, but `HostRuntime.multi_threaded` spawns no workers
(`async_host_multi_threaded_runtime_spawns_no_workers_2026-12-01.md`) and
cyclic payloads leak with no callable collector
(`gc_payload_cycles_never_reclaimed_2026-12-01.md`). Steps 3/5/6/7 of the plan
are held. To run a GC-profile spec compiled: `--library-mode=gc-async-mut`
(not `gc`), `--native-backend=...`, `--kind=unit`, on a directory; the shared
test daemon may refuse it ("does not support pinned native execution").

Step 4: `async_host/` has no `nil` left (it returned `nil` where the type is
`Option`, so `.is_none()` on an empty `try_next()` / unfinished `try_join()`
raised "method is_none not found on nil"). Keep it `None`.

`HostTaskHandle` result model (2026-12-01): the handle holds `outcome:
HostFuture<T>`, the same cell the scheduled thunk publishes into
(`_host_run_publish` / `_host_run_result_publish` in `runtime.spl`, free
functions on purpose — see the JIT-closure comment there). `join()` returns
that cell; `state` is only the construction-time admission snapshot.
`HostJoinSet` owns a single-threaded `HostRuntime` and drives it from
`try_join_next`.

JS engine tiers (async unify R6): the only engine is
`std.nogc_sync_mut.js.engine`. Every `interpreter*.spl` under
`gc_async_mut/js/engine/` and `nogc_async_mut/js/engine/` is a one-line
`export use` mirror; never add bodies there (an `impl JsInterpreter` in a
mirror attaches methods to the canonical class). `engine_tier_mirror_spec`
pins this.

`HostRuntime.multi_threaded(n)` (2026-12-01): each task body runs on its own
OS thread via `thread_spawn`, at most `n` in flight (`HostWorkerBudget`); the
scheduled poll stays on the owner thread and self-wakes until the worker is
done. Worker threads are isolated: a module `var` written in the task body is
NOT visible to the caller — return the value through the handle
(`block_on(handle.join())`) or a captured class cell. Closures handed to
`thread_spawn` must not call private fns of the defining module
(`lambda_private_fn_visibility_at_callee_2026-11-12`; `_host_run_publish` is
`pub` for that reason). The scheduler's work-stealing queues are still unused.
Cancelling a task whose worker runs: the spawn registers a task cleanup that
detaches the worker into `HostWorkerBudget.detached`, where it still counts
against `n` until a later poll joins it (live OS threads never exceed `n`).
The slot is freed before `join()`, so a raising body does not leak it. Tasks
that find every slot taken park on `waiters` and a freed slot wakes one (a
parked task cancelled before its poll hands the wake on; detached workers are
reaped with `free()`, never `join()`, which would re-raise a panicked body)
(200 x 5 ms tasks on 2 workers: 6.6 s -> 1.3 s); one backoff counter on the
budget yields, then sleeps 1 ms once per `n` empty polls after 64. Trap: a
worker `panic` reaches the joiner as a non-panic error, so `expect_panic`
cannot pin it (`worker_thread_panic_escapes_spec_catch_panic_2026-12-01`).

## Browser script pump

The browser uses the existing scheduler and async facades; no second scheduler for scripts or the GUI bridge
(`doc/05_design/ui/web/simple_web_shared_execution.md` 2.2, appendix R.4 e and lane L7).
Read [simple_web_shared_execution](../../feature_expert/simple_web_shared_execution/skill.md) first.

`async_core` is the import point for `Poll` / `CancellationToken` and their
helpers (async unify R5a): `use std.<tier>_async_mut.async_core.{Poll,
poll_unwrap, poll_is_ready, CancellationToken, cancellation_token_new,
cancellation_registry_capacity, cancellation_registry_live_count}`. It
re-exports the legacy `async/` module, so there is one cancellation registry
(`async_core_reexport_spec`). Trap: a spec importing a name a module does NOT
export still passes (test private exemption; only a `[use-warning]` line in
the log), while `bin/simple run` fails with "private fn ... is not visible" —
prove a new re-export with a `run` probe, not only a spec.

R5 next steps (design: plan `gc_nogc_async_api_unification.md` R5.6): R5b
makes `async_core` stop loading legacy `Future` (`TaskState` into
`async_core`, `guard_future` out of `CancellationToken`), then R5c binds
`async fn` through the hooks in `async_host/lang_async.spl` (S1 seed -> L1 ->
C1). Trap measured on seed `f43f68c218e`: importing only
`async_host.future.{HostFuture}` makes an interpreted `async fn` return the
legacy-shaped `Future` and `await` return the object, because `async_core`
re-exports `async/task.spl`, which imports legacy `Future`, and the seed keys
its wrapping on the class name. Owner decisions D7 (keep the async
state-machine generator) and D8 (keep `std.async.sync` and
`std.async.resource_pool`) are final.
