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
| R1 | One priority direction: `async_core.Priority` (lower = urgent) vs `async/task.spl` i32 (higher = urgent) | every `with_priority` caller |
| R2 | `Task` / `TaskState` defined twice in `async/` (`task.spl`, `runtime.spl`) | legacy `std.async` importers |
| R3 | Two `Waker` types; two `EventLoop` types (rename the script one, e.g. `ScriptEventLoop`) | 8 src + 4 test files for the script loop. **Done (R3 PR):** script loop renamed `ScriptEventLoop` (8 src + 1 tool + 4 specs + 1 fixture); the io callback `Waker` had no constructor call and was deleted with its 5 re-exports. A third `struct EventLoop` (window handle, `nogc_sync_mut/io/window_sffi.spl`) was not counted here and is left alone |
| R4 | `actor/` vs `actors/` (not copies: two runtimes) | 5 + 3 src files. **Done (R4 PR):** kept `actor/` (Actor/ActorScheduler/spawn, the target of `concurrent/actor_hooks.spl` and the Lean model); ported the 4 `actors/` specs to it (only gap: per-actor log context, added to `ActorScheduler.run_once`); migrated `process_set/manager.spl` (spawn_on + drain + stop, so per-call actors no longer leak); deleted `actors/`. Behaviour change: a full mailbox now rejects the newest message (`actor/` bounded admission) instead of dropping the oldest. Review fixes: `process_set/manager.spl` imports the `actor/` submodules directly, because the facade import gave it a second actor id counter (bug `actor_facade_bare_export_loads_second_module_copy_2026-12-01`); `cast` fails closed when the drain stops with its message queued, and now drives the global scheduler on the caller stack, so it can dispatch other actors' pending messages |
| R5 | Drop the `Host` prefix behind `std.async` (`Future` = `HostFuture`), i.e. retire the legacy `async/` stack | 138 tier-less `std.async.` lines. **R5a done (R5a PR):** `async_core` (both tiers) now re-exports `poll_unwrap`, `poll_is_ready`, `cancellation_token_new` and the two registry counters (`async/poll.spl` gained its missing `export` line: its helpers were private, reachable only from specs through the test private exemption), and 35 caller files (8 src, 27 specs) import `poll` / `cancellation` names from `std.<tier>.async_core`. One registry: `async_core` re-exports the legacy module, pinned by `async_core_reexport_spec` (twin). `std.async` resolves to `nogc_async_mut/async/__init__.spl`; `nogc_async_mut/async.spl` exports nothing. Left on the legacy path on purpose: `src/compiler/**`, compiler specs and fixtures (R5c binding), `src/lib/common/io/{file_view_buffered,read_only_file_view}.spl` (a `common` core-tier file depending on the async tier; `check-core-lib-purity.shs` already flags both at base, unbaselined, and the fix is moving that dependency out of `common`, not respelling it — R5b input), the generated `src/app/cli/p3_groups/group_1.spl`, and `module_import_spec` (path-parsing fixture). R5b/R5c held for the design decision |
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
