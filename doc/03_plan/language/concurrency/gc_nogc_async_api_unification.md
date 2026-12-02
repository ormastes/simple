# GC / no-GC async API unification plan

**Date:** 2026-12-01. **Status:** plan only, nothing implemented. Source audit at
`16ac9bee262` (`origin/release/1.0.0`). **No build, spec or lint was run for
this document**; every "spec exists" below means the file is present, not that
it passes. Counts were taken with `/usr/bin/grep -rn` at that pin and are
import *lines* unless they say files.

**Requirement (owner):** the async APIs in `src/lib/nogc_async_mut/` and
`src/lib/gc_async_mut/` must be consistent. The no-GC tree holds the
implemented surface; the GC tree should reuse it where possible, with care.

**Executor:** the "JS async" lane (`/home/yoon/dev/simple-js-async`,
`work/js-async-20261201`). Section 7 gives that lane a first step that does not
wait for the rest.

This plan builds on, and does not replace,
[async_infrastructure.md](../../../04_architecture/language/async_infrastructure.md)
(vocabulary = `std.async`, hosted owner = `async_host`),
[async_migration_guide.md](../../../05_design/language/async/async_migration_guide.md)
(GC vs no-GC memory model) and
[concurrency_architecture.md](../../../04_architecture/language/concurrency/concurrency_architecture.md)
(lockless by default).

## 1. What the audit found

1. **The GC tree has no async surface to reconcile.** `gc_async_mut/` has no
   `async/`, `async_host/`, `concurrent/`, `actor/`, `generator.spl`,
   `coroutine.spl` or `thread_pool.spl`, no `async fn`, no `await`, and no file
   that imports `std.async*`. Of its 1,575 `.spl` files, 447 are import-only
   files at a no-GC path that reference `nogc_async_mut` (re-export shims by a
   line-pattern classifier, not individually read), 176 are byte-identical
   copies, 307 diverge and 645 are GC-only (mostly `gpu/`, `slang/`, `pure/`).
   The inconsistency is therefore *absence plus a few drifted copies*, not two
   competing designs.
2. **The real duplication is inside the no-GC tree.** Three stacks do not share
   types: `async/` (`Future<T>`, reached as `std.async`), `async_host/`
   (`HostFuture<T>`) and `async_embedded.spl` (`EmbeddedFuture<T>`). Only
   `async_core.spl` (`Poll`, `AsyncError`, `Priority`) is common.
   "Stable" holds for `async_host/` and `async_core`; it does **not** hold for
   the legacy `async/` executor: `async/executor.spl:95-99` marks a task
   Running then Completed without polling it, and `async/runtime.spl:268`
   carries "Simplified - would return actual value".
   `async_unified.spl` defines nothing (imports plus examples).
3. **What the GC tree does have is hand-rolled and separate:** the browser
   script `EventLoop` (i64 callback ids), the JS interpreter's promise and
   timer queues, `FrameScheduler`, and two pump loops in `BrowserSession` that
   drive them. Plus drifted copies: `message_transfer.spl`, `rc.spl`,
   `atomic.spl`, `types.spl`, and two stale copies of the JS
   `interpreter_async.spl`.
4. **The module resolvers order the tiers differently.** This decides what a
   tier-less `use std.X` means and is the main hazard for "just re-export it":

   | Resolver | Order for `use std.X` |
   |---|---|
   | `src/compiler/10.frontend/core/interpreter/module_loader_resolve.spl:333-409` | nogc_async_mut, nogc_async_immut, nogc_sync_immut, nogc_sync_mut, common, gc_async_mut, ..., nogc_async_mut_noalloc |
   | `src/compiler/00.common/source_root_resolution.spl:9-11` (also `20.hir/hir_lowering/module_surface_registry_index.spl:392,611`) | nogc_async_mut, nogc_sync_mut, nogc_async_immut, common, gc_async_mut, nogc_async_mut_noalloc |
   | `src/compiler/99.loader/module_resolver/resolution.spl:716` `TIER_PRECEDENCE` | common, nogc_async_mut_noalloc, nogc_sync_mut, nogc_async_mut, gc_async_mut |

   Under the third, `std.async.poll` binds to `nogc_async_mut_noalloc/async/poll.spl`
   and `std.concurrent.mutex` to `nogc_sync_mut/concurrent/`. The Rust seed,
   which is what `bin/simple` currently runs, has two more lists:
   `src/compiler_rust/compiler/src/module_resolver/resolution.rs:22-27`
   (nogc_async_mut, nogc_sync_mut, ..., common, gc_async_mut,
   nogc_async_mut_noalloc) and
   `interpreter_module/path_resolution.rs:481-486` (nogc_sync_mut,
   nogc_async_mut, ..., gc_async_mut, nogc_async_mut_noalloc, common). In
   every list read, `nogc_async_mut` precedes `gc_async_mut`, so adding a GC
   mirror should not rebind an existing tier-less importer; in the pure-Simple
   loader it adds a non-fatal "ambiguous import" warning
   (`99.loader/.../resolution.spl:419`). None of the lists read prefers the
   importer's own tier. Only the list literals were read, not every code path
   around them; step 1 pins the binding instead of trusting this paragraph.
5. **GC-to-no-GC imports are flagged by the family model.**
   `src/compiler/35.semantics/gc_boundary_check.spl:279` returns
   `gc_imports_nogc_family` for any `gc_*` module importing a `nogc_*` one.
   That reason is returned before the rank rule, so the mirror exemption
   (`is_family_mirror_facade`, `:248`) does not apply to it, and that
   function's docstring says a mirror crossing the GC boundary is still a
   hard violation. The hard-error entry point `check_runtime_family_import_violations`
   has no caller outside its own module; the lint path
   (`src/app/cli/query_lint.spl:394`) reports warnings. 617 GC files already
   import `nogc_async_mut`. Re-export is the existing convention, but it is a
   tolerated lint finding, not a blessed rule (owner decision D1).

## 2. Inventory

Paths are under `src/lib/`. "specs" = spec files found, not results.
Relationship: **N** no-GC only, **S** GC is already a shim, **D** drifted
duplicate, **G** GC only, **X** duplicated inside no-GC.

| Concept | no-GC owner: symbol / key signatures | Evidence | GC tree | Rel |
|---|---|---|---|---|
| Poll, error, priority | `nogc_async_mut/async_core.spl`: `Poll<T>{Ready(T),Pending}` (defined `async/poll.spl:5`), `AsyncError{CapacityExceeded,Timeout,JoinError(text)}`, `Priority` (lower = more urgent) | `test/01_unit/lib/async_core_spec.spl`, `async_core_importers_prevention_spec.spl`; 11 src + 6 test import lines | none | N |
| Future | `async_host/future.spl:9` `HostFuture<T>`: `ready`, `pending`, `failed(AsyncError)`, `delay(ms)`, `poll(cx: Context) -> Poll<T>`, `me complete`, `me fail`, `map`, `then` | `host_promise_terminal_spec.spl`, `async_host_spec.spl`; `HostFuture` named in 15 src / 12 test files | none | N |
| | `async/future.spl:12` `Future<T>`: `from_value`, `pending`, `poll() -> Poll<T>` (no context, no waker), `timeout(ms)` | 138 tier-less `use std.async.` lines (src + test) | none | N, X |
| | `async_embedded.spl:38` `EmbeddedFuture<T>` | 0 specs | none | N, X |
| Promise | `async_host/promise.spl:8` `HostPromise<T>`: `new() -> (HostFuture<T>, HostPromise<T>)`, `complete(T) -> bool`, `me fail(AsyncError)` | `host_promise_terminal_spec.spl` | none (JS promises are a different thing, see below) | N |
| | `async/promise.spl:7` `Promise<T>` (no `fail`) | `test/03_system/feature/usage/futures_promises_spec.spl` | none | N, X |
| Task handle | `async_host/handle.spl:9` `HostTaskHandle<T>`: `id`, `try_join() -> Option<T>`, `try_join_result() -> Option<Result<T,AsyncError>>`, `join() -> HostFuture<T>`, `me cancel`, `state` | `async_host_handle_cancellation_contract_spec.spl`, `async_host_handle_cleanup_contract_spec.spl`, `async_host_task_identity_spec.spl` | none | N |
| | `async/task.spl:24` `Task` (i32 priority, higher = more urgent) and `async/runtime.spl:32` `Task<T>` / `TaskState<T>` (name collision) | — | none | N, X |
| Runtime, scheduler | `async_host/runtime.spl:27` `HostRuntime`: `new`, `with_workers(usize)`, `multi_threaded(usize)`, `run_task<T>(fn() -> T) -> HostTaskHandle<T>`, `block_on<T>(HostFuture<T>) -> T`, `run`; `async_host/scheduler.spl:229` `HostScheduler`, `:158` `WorkStealingQueue` | `async_host_mt_spec.spl`, `async_host/work_stealing_queue_spec.spl`, `task_error_surfacing_spec.spl`; `HostRuntime` named in 16 src / 17 test files | none | N |
| | `async/executor.spl:7` `Executor` (stub), `async/scheduler.spl:8`, `async/runtime.spl:47` `Runtime` | legacy | none | N, X |
| Combinators | `async_host/combinators.spl`: `join_all`, `select`, `race`, `timeout(f, millis) -> HostFuture<Result<T,AsyncError>>`; `joinset.spl:10` `HostJoinSet<T>`; `unordered.spl:8` `HostFuturesUnordered<T>` | covered by `async_host_spec.spl` | none | N |
| Cancellation | `async/cancellation.spl:26` `CancellationToken`: `new`, `cancel`, `release() -> bool`, `is_cancelled`, `child`, `guard_future() -> Future<bool>` | `cancellation_spec.spl`, `cancellation_token_spec.spl`, `cancellation_lifetime_spec.spl`; 10 src + 9 test import lines | none | N |
| Timers, sleep | `HostFuture.delay(ms)`; `async/timer.spl:16` `TimerFuture`; `async/sleep.spl:26` `SleepFuture` | — | `gpu/browser_engine/script/event_loop.spl:26` `EventLoop` + `timer_api.spl` (virtual clock, i64 callback ids, cap 256); `compositor/frame.spl:22` `FrameScheduler` | G (different job) |
| Async mutex | `async/sync.spl`: `AsyncMutex`, `AsyncSemaphore`, `HostedAsyncMutex.poll_acquire(HostTaskContext)` | `async_host/async_mutex_suspend_spec.spl` | `http_server/ssr_submitter.spl:9` uses tier-less `std.concurrent.mutex` (a blocking lock) | N |
| Channels | `concurrent/channel.spl` (re-export of the `nogc_sync_mut` channel), `concurrent/green_channel.spl` (i64 only) | 97 tier-less `use std.concurrent` lines | none | N |
| Actors, mailbox | `actor/`, `actors/` (a second, different runtime: struct-copy `ActorRuntime` + `spawn_actor`, retired in R4), `concurrent/actor.spl`, `mailbox.spl`, `supervisor.spl`, `gen_server.spl` | `test/03_system/feature/usage/actors_spec.spl`; `gen_*`, `actor_scheduler` have 0 importers and 0 specs | `message_transfer.spl` (drifted, see below), `perf.spl` config types (identical) | N, X, D |
| Message transfer | `nogc_async_mut/message_transfer.spl` (returns `TransferResult.out_of_memory()` on heap exhaustion; guards `rid.value > 0`) | 1 src importer | `gc_async_mut/message_transfer.spl`: same file except it returns a **fake success** (`shared_ref_from(0,0,..)`) at `:356` and `:382` and increfs unguarded at `:403` | D (behaviour) |
| Rc / weak | `nogc_async_mut/rc.spl` (has `Weak.upgrade_rc() -> Rc?`) | — | `gc_async_mut/rc.spl` lacks `upgrade_rc` | D |
| Atomics, unit types | `atomic.spl`, `types.spl` (no-GC is a superset: two extra atomics, `Millis`/`Timestamp`/`PortNumber`) | — | subset copies | D |
| Lazy value | `lazy_val.spl` | — | byte-identical copy | D (cosmetic) |
| Generators, coroutines, fibers | `generator.spl:25` (untyped params), `coroutine.spl`, `fiber/` | 4 test files for generator | none | N |
| Threads, pools | `thread_sffi.spl`, `thread_pool.spl`, `concurrent/multicore_green.spl` | `test/02_integration/lib/thread_pool_async_spec.spl` | none (`worker_api.spl` `SimpleWorker` is an in-memory text queue, no thread) | N |
| I/O event loop | `io/event_loop.spl`: `EventLoop.new() -> Result<EventLoop, IoError>`, `register`, `poll(timeout)`, own `Waker` | `test/02_integration/ui/event_backend_matrix_spec.spl` | `io/event_loop.spl` is already a 6-line `export use` of it | S |
| JS promises, microtasks | `nogc_sync_mut/js/engine/interpreter_async.spl` (780 lines, canonical): `drain_pending_microtasks() -> bool`, `drain_due_timers(now_ms) -> i64`, `take_pending_async_request() -> i64?`, `resolve_async_fetch_response(..)` | `test/01_unit/lib/nogc_sync_mut/js/engine/promise_{all_race,chaining,constructor}_spec.spl`, `test/01_unit/lib/common/js_{promise_microtask_limit,timer_drain_limit,async_fetch}_spec.spl` | `gc_async_mut/js/engine/interpreter_async.spl` (573 lines) and `nogc_async_mut/js/engine/interpreter_async.spl` (490 lines): older copies, no Promise constructor/executor; 34 + 22 src import lines name those tiers | D (stale) |

Hazards recorded during the audit, used by the steps below:

- `nil` standing in for `None` in `async_host/`: 15 non-comment hits
  (`runtime.spl` 5, `joinset.spl` 4, `unordered.spl` 3, `handle.spl`,
  `scheduler.spl`, `task_identity.spl` 1 each).
- Locks: `async_host/thread_safe_queue.spl` (mutex + condvar),
  `actor/mailbox.spl`, `fsync/`, and the blocking `concurrent/mutex.spl`
  (`doc/08_tracking/bug/async_mutex_blocks_carrier_thread_no_suspend_2026-07-28.md`).
- Two unrelated `Waker` types (`io/event_loop.spl`, `async_host/waker.spl`) and,
  in the GC tree, two unrelated `EventLoop` types (`io/event_loop.spl` shim and
  `gpu/browser_engine/script/event_loop.spl`).
- Nothing in the async stacks uses the ownership sigils of
  `doc/05_design/language/misc/memory.md` (`&T`, `*T`, `-T`, `+T`); all state
  is in growable arrays.

## 3. Decisions per concept

**(a)** GC re-exports the no-GC implementation. **(b)** GC keeps its own code
but takes the no-GC shape. **(c)** genuinely different.

| Concept | Decision | Why |
|---|---|---|
| `Poll`, `AsyncError`, `Priority` | (a) | Plain enums, no captures, no allocation policy. |
| `HostFuture`, `HostPromise`, `HostTaskHandle`, `HostRuntime`, combinators, `HostJoinSet`, `HostFuturesUnordered`, `Waker`/`Context` | (a), **gated on step 2** | One result cell and one scheduler is the point of the architecture doc; a second GC scheduler would admit the same task twice. The gate: nothing audited shows who keeps a GC-managed `T` alive while it sits in a `HostFuture<T>` compiled in a no-GC family. |
| `CancellationToken` | (a) | Registry of integer slots; no payload. Its `guard_future()` returns the legacy `Future<bool>`; GC callers use `is_cancelled` and must not build on `guard_future` until the legacy stack is retired (R5). |
| `AsyncMutex`, `AsyncSemaphore` | none now | No GC caller. The one lock in the GC tree (`http_server/ssr_submitter.spl:28`, `SSR_RENDER_GATE`) is a blocking bridge called outside any task, and `poll_acquire` needs a `HostTaskContext`, so it cannot simply swap (D5). |
| Legacy `async/` `Future`/`Promise`/`Executor`/`Runtime`, `async_embedded`, `async_unified` | **not exposed to GC** | Executor is a stub; exposing it would spread the weaker contract. Converging the three no-GC stacks is the architecture doc's job, not this plan's. |
| Channels, actors, generators, coroutines, fibers, thread pool | none now | The GC tree has no user. Add a mirror only when a GC caller appears (no unused code). When it does: channels and mailboxes are (b)/(c) — GC copies on send, no-GC moves on send (migration guide, "Cross-task sharing"). |
| `message_transfer.spl` | (a) after fixing the drift | The GC copy's fake-success is a defect, not a memory-model difference (step 3). |
| `lazy_val.spl`, `perf.spl`, `atomic.spl`, `types.spl` | (a) | No-GC is identical or a superset. |
| `rc.spl` | (b) | Refcount protocol differs on purpose in a GC family; add `Weak.upgrade_rc` so the shape matches, keep the body. |
| Script `EventLoop`, `timer_api`, `FrameScheduler` | (c) | Deterministic virtual clock driven by the session, integer callback ids, hard capacity, 16 ms rAF grid. `HostFuture.delay` is wall-clock and waker-driven; using it would make page timers non-reproducible in tests. |
| JS promise and microtask queue | (c) | ECMAScript ordering (microtask checkpoint, `process.nextTick` precedence, per-interpreter drain limits) and promises addressed by object-store ids. The engine also lives in `nogc_sync_mut`, which must stay importable without a scheduler. |
| Boundary between (c) queues and host work (fetch, file, process) | (a) | Host operations are `HostFuture`s; the script side settles its own promise or callback id when the future is ready (section 6). |

### What "with care" guards, and where it is checked

| Guard | Rule source | How this plan honours it |
|---|---|---|
| Family direction | `gc_boundary_check.spl:279-312` | Arrows go GC to no-GC only; no no-GC file gains a GC import. The model also flags the GC-to-no-GC direction (`gc_imports_nogc_family`), with no mirror exemption. The 11 new shims add 11 such findings to the existing population; whether that is acceptable is D1, and step 1 does not land before D1 is answered or defaulted. |
| Mirror convention | existing GC shims, e.g. `gc_async_mut/io/event_loop.spl` | Every new GC file sits at the identical sub-path, declares no code, and re-exports an explicit name list (no `*`). |
| Resolver disagreement | section 1 item 4 | Every import this plan adds or touches is tier-explicit (`std.nogc_async_mut...`, `std.gc_async_mut...`). No tier-less import is added. |
| MDSOC+ | `doc/04_architecture/compiler/mdsoc/mdsoc_architecture_tobe.md`; `async_infrastructure.md` section 4 | `common` holds value contracts only and imports no runtime; one execution owner per task; app and browser code use the facade, never ring slots or scheduler internals. |
| No `nil`, no `any` outside unsafe | owner rules | Step 4 removes the 15 `nil` hits before GC code depends on the surface. No new signature takes `any`; untyped `generator`/`coroutine` parameters are not mirrored. |
| Lockless default | `concurrency_architecture.md` | No new lock. `thread_safe_queue.spl` and `SSR_RENDER_GATE` need a recorded exception or a replacement (D5). |
| Values crossing GC and no-GC | `async_infrastructure.md` section 5; migration guide | Step 2 pins it. A promise's completion authority is never duplicated by tracing or copying a wrapper; a borrowed arena never outlives its task; cross-task values are copied (GC) or moved (no-GC), never aliased. |
| Cost of indirection | `fixes-must-not-regress` practice | A mirror declares no code, so the call target is the same symbol. Step 2 still measures wall time and max RSS for the same scenario through both paths and records binary identity. |

## 4. The shared-scenario spec

Both trees must be addressable by explicit path, so the mirror is the
mechanism. Two spec files with **identical bodies that differ only in their
import lines**:

- `test/01_unit/lib/nogc_async_mut/async_host_shared_scenarios_spec.spl` —
  imports the names from `std.nogc_async_mut.async_host.*`,
  `std.nogc_async_mut.async_core` and `std.nogc_async_mut.async.cancellation`.
- `test/01_unit/lib/gc_async_mut/async_host_shared_scenarios_spec.spl` —
  the same names from `std.gc_async_mut.*`, plus one identity case: a
  `HostFuture` built through the GC path is accepted by a function typed with
  the no-GC path.

Twin files rather than a shared helper because scenario functions must name
`HostFuture<T>` and `Poll<T>` in their signatures, which forces a tier import
into any helper. A `diff` of the two files that shows anything but import
lines and the identity case is a review failure. (Specs importing `test.*`
helper modules exist, e.g. `test/03_system/compiler/cache/l7_l8_host_abi_spec.spl`,
if a later step needs tier-neutral fixtures.)

Scenario list (each also needs its negative): ready future polls `Ready`;
pending polls `Pending` then `Ready` after `complete`; second `complete`
returns false; `fail` surfaces `AsyncError` through `try_join_result`;
`join_all` order; `race` first-wins; `timeout` yields `Err(Timeout)`;
`cancel` before run and after completion; `CancellationToken.child`
propagation and `release`; `HostJoinSet.try_join_next` drains each task once.

## 5. Migration steps

Each step is one PR against `release/1.0.0`, failing spec first. Rollback for
every step is reverting that PR; none changes a public name.

| # | Step | Files | Call sites | Pinned by | Risk |
|---|---|---|---|---|---|
| 0 | Record the resolver order disagreement as a bug with the table from section 1; no code | 1 bug record | 0 | — | none |
| 1 | GC mirror plus the twin shared-scenario specs, in **one PR** (the GC spec fails with "module not found" before the shims exist; record that red run in the PR). Shims: `gc_async_mut/async_core.spl`, `gc_async_mut/async_host/{__init__,future,promise,handle,runtime,combinators,joinset,unordered,waker}.spl`, `gc_async_mut/async/cancellation.spl`, each a pure `export use std.nogc_async_mut.<same path>.{names}` | 11 new shim files, 2 spec files | 0 migrated. Side effect: tier-less importers of `std.async_core` (17 lines), `std.async_host` (81) and `std.async.cancellation` (19) may start printing the non-fatal ambiguity warning | the twin specs; a new case in `test/01_unit/compiler/module_resolver/tier_ambiguity_warning_spec.spl` asserting the three paths still bind to `nogc_async_mut`; run one existing tier-less importer spec on the deployed `bin/simple` to confirm the seed binds the same way | A spec asserting clean stdout may see the warning: check, and qualify that importer in the same PR. The scenarios may expose real `async_host` defects: file them, do not weaken a scenario. |
| 2 | GC-payload pin: through the GC path, carry (i) an object graph with a cycle, (ii) a closure capturing a GC object, through `HostPromise` to `HostFuture` to `join`, across a forced collection and across a worker hop (`multi_threaded(2)`); assert the value and that a dropped future's payload is reclaimed. Measure wall time and max RSS vs the no-GC path, with binary identity | 1 spec + 1 measurement note in the PR | 0 | itself | **Blocking.** If the payload is not kept alive or is double-freed, the `HostFuture`-family decision drops from (a) to (c) for GC payloads; steps 3, 5 (the mirror conversions), 6 and 7 stop until a rooting design exists, and the step 1 shims are narrowed to `async_core` + `cancellation`. |
| 3 | `message_transfer.spl`: spec the heap-exhaustion and zero-ref cases through both paths (GC red), then replace the GC copy with a mirror | 1 GC file, 2 specs | 1 src import line | new twin `message_transfer_shared_spec` | Behaviour change on the GC path: exhaustion reports `out_of_memory` instead of a fake ref (D3). Same GC-payload crossing as step 2, so it waits for it. |
| 4 | `async_host` `nil` to `None` (15 hits in 6 files) | 6 no-GC files | 0 signature changes | step 1 specs plus the existing `async_host_*` specs | `None == nil` is false in compiled code; every reader of those slots moves to `.is_none()` in the same PR (`check-nil-option-reader-mix.shs`). Independent of step 2. |
| 5 | Identical and superset copies become mirrors: `lazy_val.spl`, `perf.spl`, `atomic.spl`, `types.spl`; `rc.spl` gains `Weak.upgrade_rc` (shape only, body stays GC-local) | 5 GC files | `rc` 1 import line; others reached through `__init__` exports | existing specs for each module + one twin spec for `rc` upgrade | `atomic.spl` and `types.spl` are imported by GC-local `gc.spl` / `runtime_value.spl`; confirm no cycle. One PR per file. After step 4. |
| 6 | Browser pump: one `pump_script_turn(now_micros)` in `web/browser_session_runtime.spl` used by both hand-rolled loops (section 6). No `async_host` import yet | 2 files (`browser_session.spl:3736-3947`, `browser_session_runtime.spl:1713-1760`) | 2 loops; 5 src files call `drain_pending_microtasks` | `test/01_unit/lib/common/web/browser_session_async_spec.spl` (25 cases exist) + a new ordering case | Timer ordering is visible to pages; the `drain_due_timers(0)` call at `browser_session.spl:3947` changes meaning once a real clock is passed. Does not depend on steps 1-5. |
| 7 | Host work behind `HostFuture`, **conditional**: first establish whether `net/fetch_dispatch.spl` or any host call the session makes can actually be pending (the `host_io` wrappers are documented as eager-completing). If nothing is ever pending, stop here and record it; wrapping synchronous work in a future is relabelling, which the architecture doc forbids. If something is, the session holds it as a `HostFuture` keyed by the script-side id and the pump settles the JS promise or callback id on `Ready` | `network_api.spl`, `browser_session.spl`, one adapter | 1 request path | `js_async_fetch_spec.spl` + a cancellation case (navigating away drops the future) | Depends on step 2. |

### Breaking renames (owner decisions, not steps)

| | Rename or change | Affects |
|---|---|---|
| R1 | One priority direction: `async_core.Priority` (lower = urgent) vs `async/task.spl` i32 (higher = urgent) | every `with_priority` caller. **Designed (R5.3):** legacy `Task.with_priority` has no caller at all, specs included (the two spec files that call a `with_priority` define their own local `Task` double); the legacy field goes with `Task` in R5d; red ordering spec on `HostScheduler` (R5.6, step b5) |
| R2 | `Task` / `TaskState` defined twice in `async/` (`task.spl`, `runtime.spl`) | legacy `std.async` importers |
| R3 | Two `Waker` types; two `EventLoop` types (rename the script one, e.g. `ScriptEventLoop`) | 8 src + 4 test files for the script loop. **Done (R3 PR):** script loop renamed `ScriptEventLoop` (8 src + 1 tool + 4 specs + 1 fixture); the io callback `Waker` had no constructor call and was deleted with its 5 re-exports. A third `struct EventLoop` (window handle, `nogc_sync_mut/io/window_sffi.spl`) was not counted here and is left alone |
| R4 | `actor/` vs `actors/` (not copies: two runtimes) | 5 + 3 src files. **Done (R4 PR):** kept `actor/` (Actor/ActorScheduler/spawn, the target of `concurrent/actor_hooks.spl` and the Lean model); ported the 4 `actors/` specs to it (only gap: per-actor log context, added to `ActorScheduler.run_once`); migrated `process_set/manager.spl` (spawn_on + drain + stop, so per-call actors no longer leak); deleted `actors/`. Behaviour change: a full mailbox now rejects the newest message (`actor/` bounded admission) instead of dropping the oldest. Review fixes: `process_set/manager.spl` imports the `actor/` submodules directly, because the facade import gave it a second actor id counter (bug `actor_facade_bare_export_loads_second_module_copy_2026-12-01`); `cast` fails closed when the drain stops with its message queued, and now drives the global scheduler on the caller stack, so it can dispatch other actors' pending messages |
| R5 | Drop the `Host` prefix behind `std.async` (`Future` = `HostFuture`), i.e. retire the legacy `async/` stack | 138 tier-less `std.async.` lines. **R5a done (R5a PR):** `async_core` (both tiers) now re-exports `poll_unwrap`, `poll_is_ready`, `cancellation_token_new` and the two registry counters (`async/poll.spl` gained its missing `export` line: its helpers were private, reachable only from specs through the test private exemption), and 35 caller files (8 src, 27 specs) import `poll` / `cancellation` names from `std.<tier>.async_core`. One registry: `async_core` re-exports the legacy module, pinned by `async_core_reexport_spec` (twin). `std.async` resolves to `nogc_async_mut/async/__init__.spl`; `nogc_async_mut/async.spl` exports nothing. Left on the legacy path on purpose: `src/compiler/**`, compiler specs and fixtures (R5c binding), `src/lib/common/io/{file_view_buffered,read_only_file_view}.spl` (a `common` core-tier file depending on the async tier; `check-core-lib-purity.shs` already flags both at base, unbaselined, and the fix is moving that dependency out of `common`, not respelling it — R5b input), the generated `src/app/cli/p3_groups/group_1.spl`, and `module_import_spec` (path-parsing fixture). R5b-R5e: see "R5 design decisions" below |
| R6 | Collapse the stale `gc_async_mut` and `nogc_async_mut` JS `interpreter_async.spl` copies into mirrors of the `nogc_sync_mut` one | 34 + 22 src import lines. **Done (R6 PR):** all nine `interpreter*.spl` modules in both async tiers are now one-line mirrors of the canonical `nogc_sync_mut` engine (8,856 stale lines deleted, including `impl JsInterpreter` bodies that attached to the canonical class). The three stale-only caps had canonical equivalents with no external users (`JS_TIMER_TASK_LIMIT`, `JS_ASYNC_REQUEST_LIMIT`; the per-drain timer cap is the literal 1000 in canonical `drain_due_timers`). The Buffer guard tripwire now reads the canonical source. Pinned by `engine_tier_mirror_spec` |

R3 follow-up (coordinator, 2026-12-01): a third `struct EventLoop` (the SDL init handle in `nogc_sync_mut/io/window_sffi.spl`) is renamed `SdlEventLoop` (`WindowEventLoop` is already taken by `common/io/window_event.spl`), so after R3 `EventLoop` names only the I/O readiness loop.

## 6. Where the browser scripts and the JS engine sit

> Cross-reference (2026-12-01): the browser-side ownership in this section is
> also governed by `doc/05_design/ui/web/simple_web_shared_execution.md`
> (section 2.2 "async plan", appendix R.4 e and lane L7). That appendix records
> an open question on whether step 6 may start while the step 2 gate is not
> passed; this plan is not changed by it.

Current shape: `BrowserSession` owns a `JsRuntime` (from
`std.nogc_sync_mut.js.engine`, via `gpu/browser_js_host.spl`) and a
`SimpleScriptExecutor`; the two never share a queue and are pumped by two
separate loops with two clocks (JS in ms, script `EventLoop` in micros).
`simple_script.spl` has no await: a "Simple-async script" is stored source
text re-executed when its timer or rAF id fires (`tick(now_micros) -> [text]`).
`script_runner.spl` evaluates synchronously and never drains microtasks.
`browser_script_execute.spl` is a synchronous line matcher and stays out of
this.

Target shape, three layers, no new scheduler:

1. **Script-internal queues stay (c).** JS microtasks and timers in the
   interpreter; Simple-script timers and rAF in `EventLoop`. Both keep integer
   ids, hard caps and a caller-supplied clock.
2. **One pump (step 6).** `pump_script_turn(now_micros)` runs, in this order:
   JS microtasks to empty (bounded by the existing drain limit); at most one
   batch of due JS timers; JS microtasks again; due Simple-script timers;
   rAF callbacks when a frame is due; then reports the earliest next deadline
   from both sides. Both existing loops call it. One clock: micros in, the JS
   side receives `now_micros / 1000`.
3. **Host boundary is `HostFuture` (step 7, conditional).** Anything that
   leaves the page and can really be pending
   (fetch, file, process) is started through the GC mirror of `async_host`
   and held by the session as a `HostFuture` keyed by the script-side id
   (promise id or callback id). The pump polls ready futures and settles the
   script side. Cancellation is `CancellationToken` per navigation, so leaving
   a page drops its in-flight host work. The session, not the script engine,
   imports `async_host`; `nogc_sync_mut/js/engine` gains no async import.

If the Simple-script VM later gets `await`, the awaited value is a
`HostFuture` from the same mirror and its waker enqueues an `EventLoop`
callback id; that is not planned here (no current user).

## 7. Order for the JS async lane

The lane should not wait on the library steps for engine work:

- **J1 (unblocked now):** JS-engine async work (`queueMicrotask`,
  `async`/`await`, which the engine lacks today — the parser mentions `await`
  only in a precedence check, `parser.spl:888`) stays inside the engine's own
  promise queue, decision (c). It needs nothing from this plan. Two
  constraints only: work in the canonical `nogc_sync_mut/js/engine` copy and
  leave the stale `gc_async_mut` / `nogc_async_mut` copies alone (R6 decides
  them); add no `async_host` import to the engine. How `await` is lowered is
  the lane's design, not prescribed here.
- **J2:** step 6 (pump), also independent of the library steps.
- **J3:** step 0, then step 1 once D1 is answered or defaulted.
- **J4:** step 2. Stop and report if it fails.
- **J5:** step 4, then steps 3 and 5.
- **J6:** step 7.

## 8. Owner decisions needed

| | Decision | Default if unanswered |
|---|---|---|
| D1 | Is a GC mirror of a no-GC module the sanctioned way to reuse? The family model reports every such import as `gc_imports_nogc_family` and its docstring calls a GC-crossing mirror a hard violation, yet 617 GC files do it and the hard check has no caller. Either bless mirrors (exempt declaration-free same-path shims) or name another reuse mechanism | Proceed with mirrors as the existing convention; lint untouched; 11 more findings |
| D2 | Pick one tier order for all resolvers (five lists read, at least four distinct orders), or require tier-explicit imports everywhere | Plan uses tier-explicit imports only; resolvers untouched |
| D3 | GC `message_transfer` reporting `out_of_memory` instead of a fake success | Treat as a bug fix (step 3) |
| D4 | R1-R6 above | None done |
| D5 | Locks under the lockless rule: `async_host/thread_safe_queue.spl` (mutex + condvar) and the GC tree's `SSR_RENDER_GATE` (`http_server/ssr_submitter.spl:28`, tier-less `std.concurrent.mutex`). Record an exception with an owner, or replace | Leave both, file the exception requests, make the `ssr_submitter` import tier-explicit |
| D6 | Should GC get channels, actors or generators at all before a GC caller exists? | No |

## 9. Not established by this audit

- Whether `HostRuntime.multi_threaded` really runs work on several threads
  (scheduler body not read in full).
- Who roots a GC payload inside a no-GC container (step 2 exists because of this).
- Whether the stale JS interpreter copies are reachable outside the listed
  importers.
- Importer counts may undercount multi-line imports.

## Owner decisions (2026-12-01)

- **D1:** yes. GC mirror shims that re-export no-GC modules are the sanctioned reuse form. The lint is left as is, and step 2's GC-payload survival check still gates steps 3, 5, 6 and 7.
- **D2:** tier-explicit imports. New and migrated code names its tier; the resolver-order inconsistency is filed as a bug (step 0).
- **D3:** GC `message_transfer` returns `out_of_memory` instead of a fake success, then becomes a mirror.
- **D4:** approved, all of R1–R6: priority direction, the duplicate `Task`/`TaskState`, two `Waker` and two `EventLoop` types, `actor/` vs `actors/`, retiring legacy `async/`, and collapsing the stale JS `interpreter_async` copies.
- **D5, D6:** use the plan's defaults (documented lock exceptions; no GC channels or actors before a caller exists).

## Owner decisions (2026-12-02, R5)

- **D7:** keep the async state-machine generator (`state_enum.spl`, `poll_generator.spl`, `suspension_analysis.spl`, the HIR poll/state checks) and its specs. R5c removes only the `from_generator` emission, which has never had a target (R5.1 item 5); the missing suspension target is filed as a feature request.
- **D8:** keep `async/sync.spl` (`AsyncMutex`, `AsyncSemaphore`, `HostedAsyncMutex`) and `async/resource_pool.spl`, homed under `std.async` (`std.async.sync`, `std.async.resource_pool`), exported by the R5e facade, and converted from legacy `Future` to `HostFuture` in R5b (R5.6, step b4).

## Step status

| # | Status | PR / evidence |
|---|---|---|
| 0 | done — `doc/08_tracking/bug/std_tier_resolver_orders_disagree_2026-12-01.md` (re-read at `151b7911bc9`; adds the loader's `TIER_DIAGNOSTIC_ORDER_V1` list, which section 1 omitted) | #13330 |
| 1 | done — 11 GC mirror shims (`gc_async_mut/async_core.spl`, `async_host/{__init__,future,promise,handle,runtime,combinators,joinset,unordered,waker}.spl`, `async/cancellation.spl`); twin specs `async_host_shared_scenarios_spec.spl` (13 no-GC / 14 GC incl. identity case, green on seed `f43f68c218e`, interpreter) and `async_host_shared_in_development_spec.spl` (2 scenarios red: missing implementations, bugs `async_host_task_result_never_reaches_handle_2026-12-01`, `async_host_joinset_add_task_drops_body_2026-12-01`). The scenarios found and this step fixed: combinators/unordered `poll()` without a `Context`, `Waker.wake` hitting a private `async_sffi` fn, `arr.remove(idx)` reassigned. Tier-less `std.async_core`, `std.async_host.future`, `std.async.cancellation` still bind to `nogc_async_mut` (`tier_ambiguity_warning_spec.spl`); no ambiguity warning on the seed | #13338 |
| 2 | **gate NOT passed — steps 3, 5, 6, 7 held.** Green (seed `f43f68c218e`, interpreter): i64, a cyclic graph and a closure capturing a GC object survive `HostPromise` -> `HostFuture` -> `block_on` through the GC mirror; dropped futures with acyclic payloads are reclaimed (`async_host_gc_payload_spec.spl`). Not established, pinned in `async_host_gc_payload_in_development_spec.spl`: (1) no worker hop — `multi_threaded(2)` runs the task on the caller thread (bug `async_host_multi_threaded_runtime_spawns_no_workers_2026-12-01`); (2) dropped cyclic payloads leak ~2 KiB per cycle, with or without a promise, and no Simple-callable collector exists, so "across a forced collection" cannot be run (bug `gc_payload_cycles_never_reclaimed_2026-12-01`); (3) no compiled run — `--mode=native --native-backend=cranelift --library-mode=gc-async-mut` is refused by the shared test daemon ("does not support pinned native execution") and `--no-session-daemon` refuses compiled lanes. (4) untested whether the mirrors resolve under the GC profile at all: `library_mode_policy_v1("gc-async-mut")` sets `allowed_families: [gc_async_mut, common]`, and the no-GC files the mirrors re-export import `std.async_core`, `std.async_host.*` and `std.thread_sffi` tier-less, which that filter would exclude (bears on D1). Cost: GC path in-runner 441/762/1055/816 ms vs no-GC 910/937/1864/1624 ms (alternating order), max RSS ~330 MB both; mirror adds no measurable cost | #13341 |
| 3, 5, 6, 7 | held by the step 2 gate | — |
| 4 | done — 15 `nil` -> `None` in 6 `async_host` files (`handle` 1, `joinset` 4, `runtime` 5, `scheduler` 1 — `stolen != nil` on an `Option` became `.is_some()`, `task_identity` 1, `unordered` 3). Red first: new twin scenario "reports an empty or unfinished slot as None" failed with "method is_none not found on nil"; green after (no-GC 14/14, GC 15/15). No `== nil` reader of these slots in src/test/examples/tools/scripts; `check-nil-option-reader-mix.shs` PASS, 0 new | #13349 |

### async_host repair (coordinator follow-up, 2026-12-01)

| Item | Status | PR |
|---|---|---|
| Task value never reaches `HostTaskHandle` | fixed: `outcome: HostFuture<T>` result cell completed by the scheduled thunk; `join()` returns it, so `block_on(handle.join())` returns the value; `run_result_task` fails the cell with `JoinError(msg)` | #13358 |
| `HostJoinSet.add_task` drops `f` | fixed: the set owns a single-threaded `HostRuntime`; `try_join_next` runs one scheduler step when nothing has finished | #13358 |
| `multi_threaded` spawns no workers | fixed: each task body runs on an OS worker thread, at most `n` in flight; the owner-thread poll self-wakes until the worker is done, joins it, then publishes into the handle cell (single writer, join as the happens-before edge, no lock). Scheduler work-stealing queues remain unused | (this PR) |
| `multi_threaded` cancel leaks the worker slot (review of #13366) | fixed: spawning registers a task cleanup that detaches the worker and frees the slot on cancel; a failed wake or missing context completes the poll synchronously; waiting polls back off to 1 ms sleeps | #13366 |
| `multi_threaded` follow-up (re-check of #13366) | fixed: detached workers count against `num_threads` until reaped with `free()` (a join would re-raise a panicked cancelled body into the next task); slot freed before `join()`; budget-blocked tasks park and a freed slot wakes one (a parked task cancelled before its poll hands the wake on; any worker-task poll retries waking while a slot is free); one backoff counter per budget (200 x 5 ms on 2 workers 6.6 s -> 1.3 s). Worker-panic case unpinned: `worker_thread_panic_escapes_spec_catch_panic_2026-12-01` | mt2 PR |
| Step-2 gate re-attempt (worker hop) | hop established: a cyclic graph built on a worker thread reaches `block_on(handle.join())` intact (`async_host_gc_payload_spec.spl`). Gate items (2) cyclic reclaim and (3) compiled lane still not established, (4) GC-profile resolution untested, so steps 3, 5, 6, 7 stay held | (this PR) |

## R5 design decisions (2026-12-01)

**Status:** design only; this PR changes no source. D7 and D8 are owner
decisions (2026-12-02, above), not defaults. R5a has landed (#13427) and is
narrower than the R5a first drafted here: it moved callers, not definitions
(R5.0). The definition inversion that the hook module needs is therefore the
first step of R5b. First read at `50de475be92`; re-read after merging
`origin/release/1.0.0` at `32ff8f3d066` (after R4 #13401 and R5a #13427).
Line cites in files R5a or later PRs touched (`async_core.spl`,
`async/cancellation.spl`, `async/poll.spl`, the R1 specs) and every count
marked "at `32ff8f3d066`" were re-taken there; other line cites are from the
first read. Probes ran on seed
`~/.cache/simple-interim-seed/f43f68c218e/simple`, `simple run <file>`, in two
modes: default (JIT) and `SIMPLE_EXECUTION_MODE=interpret`; the first probe
table from `50de475be92`, table B from the `32ff8f3d066` tree. No pure-Simple
compiler binary was run, so every statement about the pure-Simple desugar/HIR
path is from reading source. Counts are import *lines* by `/usr/bin/grep -rnE`
unless they say files. The census handed to this design was re-checked; where
it differs, the numbers below replace it.

### R5.0 Scope: the stack is retired, the `async/` directory is not

`src/lib/nogc_async_mut/async/` stays as the `std.async` package. R5 deletes
the legacy *implementations* inside it and the sibling `async.spl`. Reasons:

- `async_core.spl:13-15` (at `32ff8f3d066`) re-exports `Poll` and its
  helpers, `TaskState`, and `CancellationToken` with its helpers **from**
  `std.async.{poll,task,cancellation}`; the "common" module depends on the
  legacy directory, not the reverse. R5a kept that direction on purpose (one
  registry, pinned by the twin `async_core_reexport_spec.spl`).
- `async_infrastructure.md:64-87` keeps `std.async` as the user vocabulary and
  names `std.async.async_ref` and `std.async.resource` as modules to add.
- `async/cancellation.spl` has a step-1 GC mirror at the same sub-path and
  6 src + 6 test/example/tool import lines left on the legacy spelling at
  `32ff8f3d066` (R5a moved the rest to `async_core`).

Substeps (defined here; the R5 row above only named the goal):

| | Substep | Needs |
|---|---|---|
| R5a | **Done (#13427).** Callers of the `Poll` helpers and of `CancellationToken` import from `std.<tier>.async_core`; one cancellation registry across every import spelling. It moved no definition: `async_core` still re-exports `TaskState` from `async/task.spl`, and `async/cancellation.spl:4-5` still imports legacy `Poll`/`Future` for `guard_future` (`:142-151`) | — |
| R5b | (1) Inversion: `TaskState` defined in `async_core.spl`; `guard_future` leaves `CancellationToken`, so nothing `async_core` loads imports a legacy `Future` (table B shows this is what keeps the hook module inert). (2) Each kept module with no `async_host` counterpart stops depending on legacy `Future` (table R5.2; D8). (3) The `HostScheduler` priority order (R5.3). Steps b1-b5 in R5.6 | R5a |
| R5c | Compiler and seed bind the async wrapper by a constructor hook, not by the name `Future` or its field layout (R5.1). PRs S1, L1, C1 in R5.6 | R5b step b2-b3 (table B); L1 also needs seed S1 deployed |
| R5d | Callers move from legacy `Future`/`Promise`/`Task`/`Executor`/`Scheduler`/`Runtime` to the `Host*` types, tier-explicit; legacy files and `async.spl` are deleted; R1 and R2 fall out | R5b, R5c |
| R5e | `Host` prefix dropped; `std.async` is a declaration-free facade (R5.4) | R5d, seed >= S1 |

### R5.1 R5c: how the compiler and the seed bind the async wrapper

**What binds today (verified):**

| Site | Evidence | Kind |
|---|---|---|
| Desugar return type | `10.frontend/desugar/desugar_async.spl:73` `TypeKind.Named("Future", [T])` | bare name |
| Desugar ready body | `desugar_async.spl:205-206` `MethodCall(Ident("Future"), "from_value", ..)` | bare name |
| Desugar suspension body | `desugar_async.spl:253-254` `Call(Field(Ident("Future"), "from_generator"))`, taken whenever `analysis.suspension_points.len() > 0` (`:132`) | bare name; **`fn from_generator` is defined nowhere** in `src/lib` or `src/compiler`, and this is the `Call(Field(Ident))` shape that the comment at `:199-202` says native MIR rejects as `undefined variable Future` |
| Poll in generated poll fns | `desugar/poll_generator.spl:473-474`, `:492-493` `Ident("Poll")`; `desugar/state_enum.spl:165,225` `make_future_type` | bare name |
| Second desugar copy | `90.tools/desugar_async.spl:161,198` | bare name |
| HIR | `20.hir/hir_lowering/async.spl:68` `symbols.lookup_or_invalid("Future")`; `:45`, `:57` `sym.name == "Future"`; `:90`, `:102` `sym.name == "Poll"`; one error text, `:79` "import std.async.future"; called from `_Items/declaration_lowering.spl:585` | scope lookup + name equality |
| Seed interpreter, call | `compiler_rust/compiler/src/interpreter_call/core/async_support.rs:47-64`, called at `function_exec.rs:1067` with `classes.contains_key("Future")` | name trigger + **fabricated fields** `state: []`, `poll_result: Poll.Ready(v)` |
| Seed interpreter, await | `compiler_rust/compiler/src/interpreter/async_support.rs:10-18`: unwraps `Value::Future` and objects of class `"Promise"` (the seed's own shape, built at `interpreter_call/core/async_support.rs:30`); anything else is returned as-is | name trigger |
| Library, by field | `async/cancellation.spl:146,150` (at `32ff8f3d066`) `Future<bool>(state: [], poll_result: ..)`, inside `guard_future`. The only construction of the legacy class by field in `src` outside `async/` (`/usr/bin/grep -rn 'poll_result *:' src`; `async_ring/future_compat_adapter.spl:16-33` is a field of its own receipt struct) | layout |
| Tests, std class by field read | `test/03_system/plan_acceptance/sffi_universal_admission_next_spec.spl:321-322`: `Future<i64>.from_value(42)`, then `match fut.poll_result:` on the std legacy class. Not in the first census. **R5d** caller: becomes `HostFuture.ready(42)` and `is_ready()` / `poll(cx)`. (`simple_ring_async_base_spec.spl:326` and `simple_ring_future_compat_spec.spl:18,30` read `poll_result` of the `future_compat_adapter` receipt, not of `Future`; they follow that adapter, R5.5) | layout |
| Tests, std class by field | `Future(state: [], poll_result: ..)` on the imported std class: `test/01_unit/lib/nogc_async_mut/io/async_buffer_poll_payload_wa_spec.spl` (9 lines), `.../io/async_buffer_typeparam_wa_spec.spl` (9), `test/fixtures/compiler/read_only_future/typed_constructor.spl` (7). None declares an `async fn`, so R5c does not touch them; they are **R5d** callers: `Poll.Ready(v)` becomes `HostFuture.ready(v)`, `Poll.Pending` becomes `HostFuture.pending()`, and a case that asserts the fields themselves is listed for the owner | layout |
| Tests, own fixture class | 11 compiler specs (`test/01_unit/compiler/50.mir/*` 9, `20.hir/generic_enum_self_match_spec.spl`, `frontend/no_await_future_lowering_spec.spl`) carry the same layout, but on a `class Future` declared inside their own fixture source; they import no std async module and are not legacy callers. Only `no_await_future_lowering_spec.spl` has `async fn` (7) and asserts the desugar's `Future.from_value` shape (`:22-27`): **R5c** rewrites it, red first, to assert the hook call | layout (local) |
| Correction (re-checked at `32ff8f3d066`, and in its history: `git log -S poll_result` on the file is empty) | `test/01_unit/lib/std/async_spec.spl` contains no `poll_result` at all; reports of 15 `poll_result:` uses there are wrong. Its 15 matching lines are `Task.with_priority(` calls, and they call a **local** `Task` double (`:155`, `with_priority` at `:167`): the file imports no `std.async` module (its header, `:16-19`, says so). It is not a legacy layout site and not a legacy priority caller (R5.3). The real second test-side layout site is `sffi_universal_admission_next_spec.spl` (row above) | — |
| Not a binding | `_FlatAstBridge/convert_nodes.spl:443-448`, `10.frontend/core/types.spl:548-552,646-650` map fixed type tags to the spellings `Future`/`Poll`/`Task`; a user-written name round-trips and resolves through the user's own import. Only these lines were read, not their callers | spelling |

The desugar is on the production path (`10.frontend/frontend.spl:333`,
`80.driver/managed_parse_group.spl:139,164`).

**Probes (seed `f43f68c218e`), `async fn f() -> i64: 41 + 1`:**

| Program | Default (JIT) | `SIMPLE_EXECUTION_MODE=interpret` |
|---|---|---|
| no import | `f()` = `42`, `await f()` = `42` | `f()` = `Promise(state: Resolved(42), ..)`, `await` = `42` |
| imports legacy `Future` | `f()` = `42`; `f().is_ready()` fails, "Function 'i64.is_ready' not found" | `f().is_ready()` = true; **`await f()` returns the `Future` object, not 42** |
| declares its own unrelated `class Future` (one `text` field) | `42` | **`f()` = `Future(poll_result: Poll::Ready(42), state: [])`** — the user's class is hijacked |
| imports only `async_host.future.{HostFuture}` | `42` | `f()` = legacy-shaped `Future` (the legacy class is loaded transitively) |
| `use ...async_host.future.{HostFuture as Future}` | `42` | `f()` = legacy-shaped object; **"method `is_ready` not found on type `Future`"** |
| `HostFuture.ready(7).is_ready()` | true | true |

So one seed gives three different results for the same call, `await` does not
unwrap the object the seed itself builds, any class named `Future` captures
the wrapper, and **renaming `HostFuture` to `Future` on this seed breaks every
interpreted `async fn`** (row 5). That last row fixes the landing order.

**Decision: neither (a) nor (b) as posed. One wrapper class, bound through a
reserved constructor hook; no layout in the compiler or the seed; no alias
class.**

1. **The wrapper is `HostFuture<T>` itself** (`async_host/future.spl:9`), the
   same class before and after R5e. No compiler-known `Future` that wraps it:
   a wrapper would be a second result cell, which section 3 rules out. Not (a)
   either: building `state: FutureState<T>`, `wakers`, `deadline`
   (`future.spl:15-17`) in Rust repeats the coupling that row 3 and row 5
   show failing, and every later field change would need a seed rebuild.
2. **Constructor hook in its own module, called by both producers.** A new
   file `nogc_async_mut/async_host/lang_async.spl` holds two functions with
   reserved names:
   `__lang_async_ready<T>(value: T) -> HostFuture<T>` (body: `HostFuture.ready(value)`,
   `future.spl:25`) and `__lang_async_await<T>(f: HostFuture<T>) -> T` (Ready ->
   value; Failed -> the error; Pending -> runtime error, as the seed already
   does for a pending `Promise`). They are the only thing the seed and the
   desugar know: no field name, no class name. They are not a duplicate of
   `ready`; they are the binding point that keeps layout and the R5e rename
   out of Rust. `HostFuture` gains **no** `from_value`: the legacy constructor
   name is rewritten to `ready` at its callers in R5d (`Future.from_value(`:
   111 src lines outside the legacy directory, 104 test/example lines).

   **Why a separate module, and why after the R5b inversion.** The hooks are
   *not* added to `async_host/future.spl`: that file is loaded on legacy paths
   too (`async/sync.spl:113` imports `async_host.scheduler`, and
   `async/__init__.spl` exports `sync`), so "hook registered" would again be a
   side effect of an unrelated import, which is the defect being removed.
   `lang_async.spl` is imported by nothing in `src/lib`: not by
   `async_host/__init__.spl`, not by `async_host.spl`, not by any `async/`
   file. Only the injected import (item 3, and S1's twin of it) loads it. On
   the current seed nothing knows the names `__lang_async_ready` /
   `__lang_async_await`: the seed has no hook lookup until S1, so defining
   them is inert by construction, and table B checks that the *module* is
   inert too.

   **Probe table B** (re-run 2026-12-02 on the `32ff8f3d066` tree, i.e. with
   R5a landed; seed `f43f68c218e`, run from the repo root, each run under
   `systemd-run --user --scope -p MemoryMax=8G`). Program body in every row:
   `async fn f() -> i64: 41 + 1`, then `fn main()` prints `f()` and
   `await f()`. The probe module, copied into
   `src/lib/nogc_async_mut/async_host/lang_async.spl` for the run and deleted
   after (not committed), holds exactly the two hooks over
   `HostFuture`/`FutureState` (`Ready(v)` -> `v`, otherwise `panic`) plus
   `export __lang_async_ready, __lang_async_await`. Without that `export` line
   every importing program fails in both modes ("private fn
   `__lang_async_ready` ... is not visible"), so L1 must export them. Three
   variants per program: file absent; file present but not imported; file
   present and imported.

   | Program | interpret: absent = present, not imported | interpret: imported | JIT (all variants) |
   |---|---|---|---|
   | imports legacy `async.future.{Future}` | `Future(state: [], poll_result: Poll::Ready(42))`; `await` returns the object | same | `42` / `42` |
   | imports `std.async.sync.{AsyncMutex}` | same legacy shape | same | `42` / `42` |
   | imports only `async_host.future.{HostFuture}` | **legacy shape** (the legacy class is loaded transitively) | same | `42` / `42` |
   | no other import | `Promise(state: Resolved(42), ..)`; `await` = 42 | **differs**: legacy shape, `await` returns the object | `42` / `42` |
   | declares its own `__lang_async_ready` / `__lang_async_await` (other signatures, returning `text`), no import | `Promise(..)`; `await` = 42 | n/a | `42` / `42` |
   | calls the hooks directly | n/a | `ready` = true, `await` = 5 | same |
   | **R5b inversion simulated**, rows 1-4 and 6 again | rows 1-2 unchanged; row 3 **`Promise` / 42**; row 4 `Promise` / 42 | row 3 `Promise` / 42; row 4 **`Promise` / 42 (same as not imported)**; row 6 unchanged | all `42` |

   So on this seed: defining the hooks, in the user's module or in an
   unimported std file, changes nothing (rows 1-5, columns 1 and 3). The one
   difference (row 4, imported) is not the hooks: the probe module imports
   `async_host.future`, whose `async_core` import re-exports from
   `async/task.spl` and `async/cancellation.spl`, and both import the legacy
   `Future` (`task.spl:5`, `cancellation.spl:5`); the seed's name trigger then
   fires, exactly as in row 4 of the first table. Row 3 is the same cause
   without any hook module, and is a live defect today. The simulation
   (reverted after the run, `git diff` clean) defined `TaskState` in
   `async_core.spl` in place of its re-export and removed `guard_future` and
   cancellation's two legacy imports; `Poll` stayed in `async/poll.spl`, which
   imports nothing. With it, the module is inert in every program tried and
   importing only `HostFuture` no longer drags in the legacy class. R5a as
   landed did **not** do this (it kept the re-exports), so **R5b steps b2-b3
   land before `lang_async.spl` exists**; after them the module changes
   nothing on a seed without S1, whatever it is loaded beside. The probe
   programs are not committed; their shape is fully given above.
3. **Not rebindable.** The desugar injects, into each module that declares an
   `async fn` **or contains an `await`** (the probes await from a plain
   `fn main`), a hidden tier-explicit import of the hooks from `lang_async`
   and of the wrapper type under a reserved alias (alias imports exist, e.g.
   `gc_async_mut/perf.spl:6`), emits `Call(Ident("__lang_async_ready"), [body])`,
   and types the return as the alias. HIR compares the wrapper by the
   `SymbolId` that import resolved, replacing `lookup_or_invalid("Future")`
   and `sym.name ==`. A user declaration whose name starts with `__lang_` is
   rejected, checked on parsed declarations before the desugar runs (no such
   rule was found; it is new and needs its own spec). The prefix is not
   `__async_`, because the desugar already generates
   `__async_ready_body_<fn>` helpers (`desugar_async.spl:34,110,373`). A
   fully qualified path *expression* was rejected as the mechanism: by
   `desugar_async.spl:199-202` HIR resolves a static call on a type owner only
   through `MethodCall(Ident)`, so a path-shaped callee would need new HIR
   work, while a plain function call through an injected import uses what
   exists. The `:79` error text goes away with the injected import.
4. **Tier-explicit, family-aware (D2).** The injected paths are
   `std.nogc_async_mut.async_host.lang_async` (hooks) and
   `std.nogc_async_mut.async_host.future` (wrapper type) for no-GC library
   modes, and the same sub-paths under `std.gc_async_mut` for `gc-async-mut`
   (the step-1 `future` mirror plus one new declaration-free `lang_async`
   mirror, also imported by nothing). The GC half is **held by
   step-2 gate item (4)** (whether the mirrors resolve under the GC profile is
   untested); R5c lands for the no-GC family and pins the GC selection in an
   in-development spec. Profiles with no `async_host` (noalloc) get a
   diagnostic naming the missing module, not a fallback.
5. **`from_generator`: emission removed; the generator stays (D7, decided).**
   The call it emits has never had a target, so it is not a legacy-stack
   dependency. R5c removes the emission (`:142-155`, `make_generator_call`
   `:217-258`, and the same in `90.tools`) and takes the ready branch for
   every `async fn`, i.e. eager body, which is what the seed does today and
   what `test/01_unit/compiler/interpreter/async_await_eager_value_spec.spl`
   is named for. A real suspension target would add a poll closure to the
   stable `HostFuture` or an ambient-runtime task; neither is designed, and
   no `async fn` with `await` exists in `src/lib`, `src/app`, `src/os` or
   `src/compiler` (7 `async fn`, all in
   `nogc_sync_mut/enterprise_finance/finance_async.spl`, none awaits; the 3
   hits in `src/compiler` are docstrings). 6 test and 3 example files have
   both. The building blocks (`state_enum.spl`, `poll_generator.spl`,
   `suspension_analysis.spl`, HIR `check_poll_function_signature` /
   `check_state_enum_structure`) then have no production caller but are
   pinned by `test/01_unit/compiler/async/{async_state_machine,poll_generator,state_enum,suspension_analysis,async_frame_analysis,async_desugar_integration}_spec.spl`
   and `hir/hir_async*_spec.spl`. **Owner decision D7 (2026-12-02): keep the
   generator and its specs untouched**, and file the missing suspension target
   as a feature request in C1. This does not conflict with removing the
   emission: no spec references `from_generator` or `make_generator_call`
   (`/usr/bin/grep -rln` over `test` and `src/compiler` finds only the two
   desugar files), and the only spec that ever asserted the desugar's
   suspension output, `async_state_machine_spec.spl`, is today a single
   `it "skipped"` placeholder with its old cases commented out.
6. **Lockless / no-GC.** The hooks add no lock, no `nil`, no `any` (generic
   `T`), and no allocation beyond the one `HostFuture.ready` cell; the eager
   cell has a single writer and is never published across threads before it is
   Ready. `HostFuture.wakers` stays a growable array (the sigil hazard of
   section 2 is unchanged, not widened).

**Bootstrap note (exact order).** The seed's async wrapping is *not* on the
self-compile path: `src/compiler` has no real `async fn`, and the 14 legacy
import lines in `80.driver` (12 `Future`, 2 `Poll`, in 12 files; 32
`Future.from_value(`, 6 `Future.pending(`, 5 context-less `.poll()`) are
ordinary library calls. So the bootstrap below deploys binaries; it is not
needed for the compiler to compile itself.

0. **R5b steps b2-b3 first** (library only, no build). They are a
   prerequisite of L1, not just of R5d: probe table B. R5a as landed
   is not enough (table B, row 4 before the simulation).
1. **S1, seed PR (Rust only).** The seed applies the same injection rule as
   the desugar: a module that declares an `async fn` or contains an `await`
   gets the hidden import of `std.<family>.async_host.lang_async`. If that
   module resolves, `wrap_async_result` calls `__lang_async_ready` and
   `await_value` calls `__lang_async_await` on an object whose class is the
   one named by that function's declared return type (read from its
   `FunctionDef`, so no class name is written in Rust); the name trigger and
   the fabricated fields are not consulted. If it does **not** resolve (any
   tree before L1, a library mode that excludes `async_host`), the seed
   behaves exactly as today, legacy fabrication included. So S1 alone changes
   nothing on the tree at this pin: the trigger is the existence of one file
   that nothing else imports, never a transitive load. The seed's private
   `"Promise"` shape is renamed to a reserved class name in the same PR,
   because R5e makes `Promise` a public std class and `await_value` keys on
   that name (not probed; verify). Gate: `cargo check --release --bin simple`.
   Build with `sh scripts/setup/build-seed.shs` (`.claude/rules/bootstrap.md`
   "Seed build script": installs to the gitignored `bin/local/`). A cold
   rebuild of the stages from the new seed is
   `sh scripts/bootstrap/bootstrap-from-scratch.sh --from-seed`; the documented
   deploy is `--full-bootstrap --deploy` (`bootstrap.md:79-80`). Never copy a
   cargo binary over `bin/simple` (`bootstrap.md:105`). The specs in this plan
   ran on an interim seed under `~/.cache/simple-interim-seed/<sha>/`; how
   that directory is populated was not found in the rules read, so the lane
   that owns S1 must state it. Record the new seed sha: it is the
   **minimum seed** for L1 and R5e.
2. **L1, library PR (no build; stdlib is read as source): the flip.** One PR
   adds the no-GC `lang_async.spl` (its GC mirror waits for step-2 gate item
   (4), item 4 above) **and** moves every consumer of an `async fn` *result*
   off the legacy API (`finance_async.spl` callers, and the test and example
   files with `async fn`: 13 test + 3 example at `50de475be92`; 11 + 3 by a
   line-anchored `^\s*(pub )?async fn` grep at `32ff8f3d066`). On an S1 seed, the file's
   existence is what makes `f()` return `HostFuture` and `await f()` return
   `T`, for every interpreted `async fn` at once; code that builds legacy
   futures directly (`Future.from_value` and the field constructions above)
   is not affected, because the hooks touch only `async fn` returns and
   `await` on the wrapper class. On a pre-S1 seed the new file is inert
   (table B) but the migrated consumers are not: they expect `HostFuture` and
   would get the old shapes. **L1 therefore lands only after S1 is the seed
   the test lanes run**, and says so with the seed sha. There is no window in
   which half of this is live: before L1 nothing changes on either seed.
3. **C1, compiler PR (pure Simple).** Desugar + HIR as decided above,
   including the rewrite of `no_await_future_lowering_spec.spl`. It uses
   no new seed feature, so `scripts/bootstrap/bootstrap-from-scratch.sh
   --pure-simple --deploy` is enough. It needs L1 (the injected import must
   resolve) and nothing from S1.
4. **R5e only on seed >= S1** (first probe table, row 5). The R5e PR states the seed sha
   its red and green ran on. The compiler's injected alias names the class,
   so R5e changes that string and needs one more `--pure-simple --deploy`
   before a deployed pure-Simple binary compiles `async fn` again; no seed
   rebuild.
5. The legacy fabrication branch in the seed is removed in a later seed PR,
   after R5d deletes `async/future.spl`; nothing waits on it.

**The seed's fallback library tree.** `src/compiler_rust/lib/std/src` is the
last stdlib root the seed tries (`module_resolver/resolution.rs:794-798`;
`interpreter_module/path_resolution.rs:897-916` calls it "a stale, un-tiered
snapshot" kept "as a final fallback for anything not (yet) present under the
project tree"). Size, at `32ff8f3d066`, counting tracked `.spl` files with a
line matching `^\s*(pub )?async fn`: **44 files under `src/compiler_rust/lib`**
(269 lines), of which **31 are under `std/src`** (233 lines; 20 in `host/`,
3 `gpu/`, 2 each `tooling/`, `net/`, `file/`, 1 each `spec/`, `core/`) and 13
under `std/examples`. A loose `async fn` grep, which also hits comments and
docstrings, gives 51 and 38. The word `await` appears in 38 of the 44 (25 of
the 31). None of the 44 names `Future`, `Promise`, `from_value` or
`poll_result` as a word; the tree has no `class Future` (it has its own
`Promise<T>`, `concurrency/promise.spl:130`, and `Poll<T>`,
`bare/async/waker.spl:80`).

**What R5 does with them: nothing.** No R5 substep edits, migrates, or deletes
a file in this tree, and no R5 gate runs it. Its `async fn`s are not legacy
`std.async` callers (they never name the wrapper), so R5d has nothing to move;
retiring or re-snapshotting the tree is seed maintenance outside this plan.
The only interaction is behavioural, through S1, below. Effect of R5c:

- **C1: none.** The pure-Simple compiler does not read this tree (no `.spl`
  file under `src/compiler` names the path).
- **S1 before L1: none** (no hook module).
- **S1 after L1:** if a run reaches one of these modules, its `async fn`
  returns `HostFuture` instead of the seed `Promise`/legacy shape, and its
  `await` goes through the hook. Since none of the files touches the wrapper
  by name, only code that awaits or passes the value on is involved, and
  `await` then yields `T` in interpret mode, which today it does only when no
  class named `Future` happens to be loaded. JIT is unchanged.
- Reachability, roughly: 3 of the 31 `std/src` files have a same-path module
  under a `src/lib` tier, which wins; 4 of the 31 module names are imported by
  that name somewhere in `src/lib`, `src/app`, `src/compiler`, `test` or
  `examples` (`net.udp`, `net.tcp`, `spec.feature_doc`, all shadowed, and
  `file`, not shadowed by the seven tier directories checked). Whether that
  one import actually binds into this tree was not established.

Red specs before any of it, one file per row of the first probe table, each
run in both seed modes and (when a binary exists) the pure-Simple compiler.
The rows of table B become a permanent spec in R5b step b1 ("loading
`lang_async` beside legacy code, or alone, does not change what `async fn`
returns on a seed without S1"; its `HostFuture`-only row is the red case that
steps b2-b3 turn green; the hook module itself is a spec fixture until L1
adds the real one). A user `class Future` must not change what `async fn`
returns; `await f()` yields `T`. One more, pure-Simple only (the seed does
not enforce it): a user module declaring `__lang_async_ready` is rejected.
"`f()` is the same type in every lane" is **not** a gate: the seed JIT returns
bare `T` (first probe table, every row) and R5c does not fix the seed JIT (the
seed is bootstrap-only). That case is an `@tag:in-development` spec, filed as
a bug with these specs as its repro; the R5c gates are interpret mode on the
seed plus the deployed pure-Simple binary.

### R5.2 R5b: modules with no `async_host` counterpart

Importer columns: lines importing `async.<module>` (with or without `std.` /
`nogc_async_mut.`) in `src` outside the legacy directory, then in
`test` + `examples` + `tools`, re-counted at `32ff8f3d066` (after R5a moved
callers to `async_core`). The reported "9/9/4/5/3/2/1 callers" did not
reproduce under this definition. Spec-only use is **not** a production caller,
but a spec is still a test: no module below is deleted without its scenarios
being re-pointed in the same PR and any dropped case listed for the owner.

| Module (lines) | src / test | Decision | Why |
|---|---|---|---|
| `poll.spl` (37): `Poll`, `poll_is_ready`, `poll_unwrap` — *omitted from the census* | 5 / 19 | **Keep the definition in `async/poll.spl`** through R5d; `async_core` keeps re-exporting it (R5a) | Table B: `poll.spl` imports nothing, so it never drags in the legacy `Future`; moving it buys no inertness. R5a already routed callers through `async_core`. Whether it moves into `async_core.spl` when `async/` keeps only facade files is an R5e detail; either way one definition, one re-export |
| `task.spl`: `TaskState` (`:8-22`) — *omitted* | 2 / 3 | **Move into `async_core.spl` (R5b step b2)**; `task.spl` re-exports it from there until R5d deletes `Task` (`:24`) | Inverts `async_core.spl:14`, which today loads `task.spl` and through `task.spl:5` the legacy `Future` (table B). R2 resolves because `runtime.spl:32` `Task<T>`/`TaskState<T>` go with the legacy runtime |
| `cancellation.spl` (151) — *omitted* | 6 / 6 | **Keep in place.** Remove the method `guard_future` (`:142-151`) and its two imports (`:4-5`); re-home it as a free function `cancellation_guard(token) -> HostFuture<bool>` in `async_host/combinators.spl` (R5b step b3) | Returning `HostFuture` from the token would close a cycle: `async_core.spl:15` -> cancellation -> `async_host.future` -> `async_core` (`future.spl:5`). `Poll` and `Future` are used only inside `guard_future`, so `async_core` <-> cancellation stays acyclic. Callers (none in src): `test/01_unit/lib/async/async_primitives_spec.spl:79-99` (3 cases), `test/01_unit/lib/nogc_async_mut/cancellation_spec.spl:142-150` (1 case), and `test/fixtures/compiler/cancellation_future_receiver/main.spl` (no spec or script names this fixture; it is re-pointed, not deleted, and the orphan is listed in the PR) |
| `sync.spl` (278): `AsyncMutex`, `AsyncMutexLease`, `HostedAsyncMutex`, `AsyncSemaphore` | 1 / 3 | **Keep as `std.async.sync` (D8, decided)**; convert the legacy half to `HostFuture` in R5b step b4 | Half of it is already host-bound (`:112-114`, `HostTaskContext`); the other half imports legacy `Future`/`Poll` (`:7-8`; `acquire() -> Future<()>` `:41`, `:91`; `Future.pending` / `Future.from_value` `:49-52`, `:99`). Its production consumer is the re-export at `concurrent/mutex.spl:23` (48 `concurrent.mutex` import lines; symbol users found only in specs: `async_primitives_spec`, `async_mutex_suspend_spec`, `async_host_handle_cleanup_contract_spec`). Moving it into `async_host/` buys nothing and churns that path |
| `async_ref.spl` (7) | 0 / 4 | **No change.** | It is already a re-export of the owner `async_ring/async_ref.spl`, and is the `std.async.async_ref` facade named at `async_infrastructure.md:86`. The owner's real users (4 files in `80.driver`) import `async_ring` directly |
| `resource_pool.spl` (232) | 0 / 2 | **Keep as `std.async.resource_pool` (D8, decided)**; convert `acquire() -> Future<AsyncResourceLease>` (`:146-159`) to `HostFuture` in R5b step b4 | No counterpart; lock-free (atomics, `:24`); pinned by `async_resource_pool_spec.spl` and the forged-lease regression spec. `RecyclePool<T>` in the architecture table is the intended facade for it |
| `sleep.spl` (78) | 0 / 1 | **Delete in R5d**; re-point `sleep_go_style_spec.spl` at `HostFuture.delay` | Zero production importers (verified). Judged a duplicate of `HostFuture.delay(millis)` (`future.spl:37`) from its signatures and imports; the body was not read. Only other mention is a comment at `runtime.spl:170`, deleted with it |
| `timer.spl` (89): `TimerFuture`, `timer_new`, `timeout_with_deadline(Future<text>, ..)` | 0 / 1 | **Delete in R5d**; re-point the cases in `async_primitives_spec.spl` at `HostFuture.delay` and `async_host/combinators.timeout` | Zero production importers (verified). Judged a text-only duplicate of the generic combinator from signatures; body not read. Not the same code as `nogc_async_mut_noalloc/async/timer.spl` (tick-based, `timer_now`/`timer_after`; the two files differ on 180 diff lines), which stays |
| `promise.spl` (63) | 1 / 2 | **Delete in R5d.** | It *has* a counterpart, `HostPromise` (`async_host/promise.spl:8`), and lacks `fail`. `async_promise_pair_spec.spl` and `..._persistence_spec.spl` move to `HostPromise` |
| `io.spl` (89): `AsyncIO` | 1 / 1 | **Delete in R5d**, no replacement | Zero production importers beyond the two re-export files. It imports the synchronous `file_read_bytes`/`file_write_bytes` (`:17`) and returns `Future`s, which reads as the relabelling step 7 forbids (bodies not read in full); its `sleep` docstring (`:38-45`) says the caller's runtime must signal the waker. Also drop the export in `nogc_async_mut/__init__.spl` |

Nothing is copied: every "keep" is the single existing file, and every
"move" leaves a re-export, not a second definition.

### R5.3 R1: priority direction

- Confirmed: `async_core.Priority.to_i32` is 0..3 with smaller = more urgent
  (`async_core.spl:26-45`); legacy `Task.priority` is `i32`, higher = more
  urgent (`async/task.spl:35`), bucketed at `>= 5` and `< 0`
  (`async/scheduler.spl:41-43`).
- **Legacy `Task.with_priority` has no caller at all, specs included**
  (re-checked at `32ff8f3d066`). The two at `async/scheduler.spl:16-17` are
  inside the class docstring (opens `:9`), and the only write of the field is
  `task.spl:69`. The two spec files that call a `with_priority` call their
  **own** double: `test/01_unit/lib/std/async_spec.spl` (15 lines) declares
  `class Task` at `:155` with `static fn with_priority` at `:167`, and
  `test/01_unit/lib/nogc_async_mut/executor_scheduler_intensive_spec.spl`
  (22 lines) declares `class Task` at `:26`; neither imports any `std.async`
  module (`async_spec.spl:16-19` says the doubles are deliberate). An earlier
  draft of this section treated them as legacy callers to be inverted; that
  was wrong, and R5 does not touch them. The only legacy `Task` users are
  `test/01_unit/lib/nogc_async_mut/owner_thread_queue_behavior_spec.spl:18,48`
  and `test/05_perf/owner_thread_ready_queue_probe.spl:8,17`, which call
  `Task.new` with no priority on the legacy `Executor`: plain R5d callers.
  So nothing is inverted: the surviving direction is `async_core.Priority`,
  and the legacy field and `Scheduler` are deleted with `Task` in R5d.
- **Red ordering spec (R5b step b5, any time before R5d):**
  `HostScheduler.schedule` special-cases only `Critical` (prepend,
  `async_host/scheduler.spl:365-372`); `High`, `Normal` and `Low` share one
  FIFO (`:374`). Spec: schedule `Low`, `Normal`, `High` on one worker, run,
  expect `High, Normal, Low`; today it yields `Low, Normal, High` (probed on
  seed `f43f68c218e`, interpret mode, `HostScheduler.new(1)`). Second
  case: FIFO within one level. It must keep what
  `owner_thread_queue_behavior_spec.spl:68-80` pins (`Critical` ahead of the
  live suffix, LIFO among criticals, `[0, 3, 2, 1]`). Green by one FIFO per
  non-critical level, no lock, `schedule` still amortised O(1); record
  before/after timing with binary identity.

### R5.4 What `std.async` resolves to

- Today the file `nogc_async_mut/async.spl` (75 lines: `use` lines only,
  **no `export`**) sits beside the package `async/__init__.spl` (which
  exports). On the seed interpreter `use std.async.{CancellationToken}` binds
  the *file* and warns that `std.async` "does not provide" the name. The
  pure-Simple interpreter loader documents file-then-package
  (`module_loader_resolve.spl:192`); under `TIER_PRECEDENCE` (section 1) a
  tier-less `std.async` reaches `nogc_async_mut_noalloc/async/__init__.spl`
  first. No file in `src`, `test`, `examples` or `tools` imports bare
  `std.async`; all 138 tier-less lines (64 in `src`) name a submodule at
  `50de475be92`, 114 (57 in `src`) at `32ff8f3d066` after R5a. Re-probed at
  `32ff8f3d066` (seed interpreter): `use std.async.{CancellationToken}` still
  binds the file `async.spl` with the "does not provide" warning, then works
  through a fallback. The R5 row above ("`std.async` resolves to
  `async/__init__.spl`") is therefore not what the seed interpreter does;
  deleting `async.spl` in R5d settles it either way.
- **Decision.** Delete `async.spl` in R5d. After R5e, `std.async` is the
  package `nogc_async_mut/async/__init__.spl`: a declaration-free facade of
  explicit `export use std.nogc_async_mut....{names}` lists (no `*`) over
  `async_host` (`Future`, `Promise`, `TaskHandle`, `Runtime`, `JoinSet`,
  `FuturesUnordered`, `Waker`, `Context`, combinators), `async_core` (`Poll`,
  `AsyncError`, `Priority`, `TaskState`) and the kept modules
  (`cancellation`, `sync`, `resource_pool`, `async_ref`). Sequence for the
  two paths that survive as names: R5d deletes the legacy *bodies* of
  `async/future.spl` and `async/promise.spl` (table R5.2) once no caller
  uses the legacy API; R5e then recreates both paths as one-line re-exports
  of the `async_host` owners, so `std.async.future.Future` resolves again and
  means the host future. Between R5d and R5e those two paths do not exist.
  The classes stay physically in `async_host/`, as the architecture
  table says. The `Host*` names are removed, not aliased.
- Per D2, in-repo code imports `std.nogc_async_mut.async...` or
  `std.gc_async_mut.async...`; the remaining tier-less lines are rewritten as R5d
  touches them. The tier-less spelling remains for users and is pinned by a
  new case in `tier_ambiguity_warning_spec.spl`; its `TIER_PRECEDENCE`
  binding is the step-0 bug, not something R5 hides. The GC tree gets the
  matching `gc_async_mut/async/__init__.spl` mirror only after step-2 item (4).
- The same sibling pattern exists for `async_host.spl` (52 lines, 9 exports)
  beside `async_host/__init__.spl` (353 lines, 12 exports). Same rule: one
  package file. Their export sets were not compared; R5e does that before
  deleting the sibling.

### R5.5 Owner decisions recorded, and what this design did not establish

| | Decision (owner, 2026-12-02: final) |
|---|---|
| D7 | Keep the async state-machine generator and its specs. R5c removes only the `from_generator` emission (R5.1 item 5); the missing suspension target is filed as a feature request |
| D8 | Keep `async/sync.spl` and `async/resource_pool.spl` (specs in 3 and 2 files, no production symbol user; the specs include the forged-lease regression spec and the suspend spec behind the carrier-thread-blocking bug), homed under `std.async` and converted to `HostFuture` in R5b step b4 |

Not established: whether the seed can inject and resolve a hidden import per
module the way S1 assumes, and what loading `async_host` into every program
with an `async fn` costs at startup (measure in S1, with binary identity);
that R5b steps b2-b3 as a real PR behave like the two-file simulation behind
table B (the simulation kept `task.spl`'s own `TaskState` beside the copy in
`async_core`; the real step makes `task.spl` re-export it); the R5e names
against the seed's name-keyed class registry
(`Promise` vs `common/js/builtins/promise.spl:16`, and `Task`-family names vs
`scv/lifecycle/model.spl:153`); how `95.interp/mir_interpreter.spl:704` (`Await`) and the
native backends treat a `HostFuture` operand; whether the generator specs or
the 6 `async fn` + `await` test files pass today, on any lane; whether the
seed can find a function's declared return class the way S1 assumes; whether
the seed's `"Promise"` branch can misfire on a std `Promise` object;
`truthiness.rs:121` and `35.semantics/semantics/truthiness.spl` (both name
`"Future"`; grep hit only); `async_ring/future_compat_adapter.spl:9-10`
(imports legacy `Future`/`Poll`; 2 specs, plus the two `simple_ring` specs
that read its receipt's `poll_result`) is an R5d caller whose target shape
was not designed here; `common/io/async_traits.spl:51` imports legacy
`Future` from the `common` tier (the R5a row's two file views have since moved
to `nogc_sync_mut/io/` and are plain R5d callers); `HostFuture.poll` needs a
`Context`, so the 5 context-less `.poll()` calls in `80.driver` need a
per-site decision in R5d.

### R5.6 Next implementation steps: R5b, then R5c

Each numbered PR is one PR against `release/1.0.0`, red spec committed and run
first (the red run goes in the PR body), then the change, then the gate. All
seed runs record `readlink -f` of the binary and its sha; each run goes under
a memory cap (`systemd-run --user --scope -p MemoryMax=8G`). Nothing here
needs a build except S1 and C1.

**R5b (library only, no build; order b1 -> b2/b3 -> b4; b5 independent):**

| PR | Steps and files | Red first | Gate that proves it |
|---|---|---|---|
| R5b-1 | **b1** red specs, then **b2** `TaskState` (`async/task.spl:8-22`) moves into `nogc_async_mut/async_core.spl`, replacing the `export use std.async.task.{TaskState}` at `:14`; `task.spl` re-exports it from `async_core` until R5d. **b3** `guard_future` (`async/cancellation.spl:142-151`) and its imports `:4-5` deleted; `cancellation_guard(token: CancellationToken) -> HostFuture<bool>` added to `nogc_async_mut/async_host/combinators.spl` and to the name list of its GC mirror `gc_async_mut/async_host/combinators.spl:8`; callers re-pointed: `async_primitives_spec.spl:79-99`, `cancellation_spec.spl:142-150`, `test/fixtures/compiler/cancellation_future_receiver/main.spl` | (1) `test/01_unit/lib/nogc_async_mut/async_fn_host_only_import_spec.spl`: imports only `async_host.future.{HostFuture}`, `async fn f() -> i64: 41 + 1`, expects `await f()` = 42 (table B row 3; red in seed interpret, which returns the legacy object). (2) `async_core_legacy_free_spec.spl`, a source tripwire like R6's: `async_core.spl` and `async/{cancellation,poll}.spl` contain no `use` of `async.future`, `async.task` or `async.promise` (red: `async_core.spl:14`, `cancellation.spl:5`). (3) the 4 re-pointed `guard_future` cases (red: `cancellation_guard` missing). (4) table B as a permanent spec with a fixture hook module, every program `Promise`/42 in interpret | the four new specs green in seed interpret and JIT; unchanged and green: twin `async_core_reexport_spec`, twin `async_host_shared_scenarios_spec`, `async_task_state_spec`, `cancellation_token_spec`, `cancellation_lifetime_spec`, `tier_ambiguity_warning_spec`; `check-nil-option-reader-mix.shs` PASS; table B re-run recorded in the PR body |
| R5b-2 | **b4** (D8) `async/sync.spl`: `acquire() -> HostFuture<()>` (`:41`, `:91`), `Future.pending`/`Future.from_value` (`:49-52`, `:99`) become `HostFuture.pending()`/`HostFuture.ready(())`, imports `:7-8` replaced by `async_host.future`; `async/resource_pool.spl`: `acquire() -> HostFuture<AsyncResourceLease>` (`:146-159`), import `:23` replaced. Paths and names unchanged (`std.async.sync`, `std.async.resource_pool`, `concurrent/mutex.spl:23` re-export untouched) | the acquire cases in `async_primitives_spec.spl`, `async_resource_pool_spec.spl` and `async_resource_pool_forged_lease_regression_spec.spl` assert through a `HostFuture`-only method (`is_terminal()`; legacy `Future` has none), red today; the tripwire of R5b-1 extended to `sync.spl` and `resource_pool.spl` (red) | those specs green in both seed modes; `async_mutex_suspend_spec`, `async_host_handle_cleanup_contract_spec` and the `concurrent/mutex` specs unchanged and green; no `async.future` / `async.poll` import left in either file |
| R5b-3 | **b5** (R1) one FIFO per non-critical level in `nogc_async_mut/async_host/scheduler.spl` (`:365-374`), no lock, `schedule` amortised O(1) | ordering spec of R5.3 (`High, Normal, Low`; FIFO within a level), red today (`Low, Normal, High`) | it and `owner_thread_queue_behavior_spec.spl:68-80` (`[0, 3, 2, 1]`) green; before/after timing of `test/05_perf/owner_thread_ready_queue_probe.spl` with binary identity, alternating run order |

R5c's L1 needs only b2-b3 (the R5c row and R5.1 step 0): the tripwire covers
`async_core`, `cancellation` and `poll`, and table B holds with the hook
fixture. b4 (`sync`, `resource_pool`) and b5 gate R5d, not R5c; R5b as a whole
is done when the tripwire also covers `sync` and `resource_pool`.

**R5c (order S1 -> seed deployed to the test lanes -> L1 -> C1):**

| PR | Files | Red first | Gate that proves it |
|---|---|---|---|
| S1 (seed, Rust) | `src/compiler_rust/compiler/src/interpreter_call/core/async_support.rs:47-64` (`wrap_async_result`: hook call, no fabricated fields), `interpreter/async_support.rs:10-18` (`await_value`: hook call; the private `"Promise"` shape renamed to a reserved name), the `function_exec.rs:1067` trigger, and the module loader's hidden-import injection (its site is not established; the lane names it in the PR). No `.spl` change | in a scratch worktree (never the shared checkout) carrying the exported probe `lang_async.spl` of table B, interpret mode: `f()` answers `is_terminal()` = true and `await f()` = 42 for every program of table B, including the legacy import and a user `class Future`. Red on `f43f68c218e` (table B: legacy shape or `Promise`) | `cargo check --release --bin simple`; seed built with `sh scripts/setup/build-seed.shs`; the scratch-worktree case green; on the real tree (no `lang_async.spl`) every row of both probe tables byte-identical to `f43f68c218e`; startup wall time and max RSS of a one-`async fn` program before/after, with binary identity. The new seed sha is recorded as the minimum seed for L1 and R5e |
| L1 (library) | new `src/lib/nogc_async_mut/async_host/lang_async.spl` (the two hooks, with `export`; imported by nothing); consumers of `async fn` results: `nogc_sync_mut/enterprise_finance/finance_async.spl` callers, the `async fn` test and example files, `async_fn_ready_future_spec.spl`. The GC mirror waits for step-2 gate item (4) | `test/01_unit/lib/nogc_async_mut/async_fn_returns_host_future_spec.spl`: `f()` is a `HostFuture` (`is_terminal()`), `await f()` = `T`, a user `class Future` is not hijacked, a failed future surfaces its error. Red on the S1 seed without the file; the table-B spec's expectations are rewritten to the post-flip shapes in the same PR, red first the same way. The lane-equality case ("same type in every lane") is added `@tag:in-development` with the seed-JIT bug | on the S1 seed, interpret: the new spec, the rewritten table-B spec, every `async fn` test file, `async_await_eager_value_spec.spl` and the R5b specs green; JIT results unchanged; the PR states the seed sha. Lands only after S1 is the seed the test lanes run |
| C1 (compiler, pure Simple) | `src/compiler/10.frontend/desugar/desugar_async.spl` (`:73` return type -> reserved alias; `:205-206` -> `Call(Ident("__lang_async_ready"))`; emission `:142-155` and `make_generator_call` `:217-258` removed), the same in `src/compiler/90.tools/desugar_async.spl` (`:161`, `:198`), hidden tier-explicit import injection for modules with an `async fn` or an `await`, `src/compiler/20.hir/hir_lowering/async.spl` (`:45-102`: compare by the injected `SymbolId`; the `:79` error text goes), `_Items/declaration_lowering.spl:585` caller, and the new `__lang_` reserved-prefix check on parsed declarations. Generator modules and their specs untouched (D7) | `no_await_future_lowering_spec.spl` rewritten to assert the hook call and the alias type (red against today's `Future.from_value` shape, `:22-27`); new `lang_reserved_prefix_spec.spl` (a user `fn __lang_async_ready` is rejected; red, no such rule today); the D7 feature request for a suspension target filed in the same PR | `sh scripts/bootstrap/bootstrap-from-scratch.sh --pure-simple --deploy`, then on the deployed pure-Simple binary: both C1 specs, the L1 spec, `test/01_unit/compiler/async/` and `test/01_unit/compiler/hir/hir_async*` green (no new failure against the pre-C1 run, listed per file) |

After C1, R5d (callers and deletion) and R5e (names and facade, seed >= S1)
follow as described in R5.2-R5.4; they are not detailed here.
