# js_async (JS engine Promise / job queue / async scripting) Feature Expert

## Role

Own process knowledge for asynchronous scripting in the Simple browser's
JS engine: Promise semantics, the microtask (job) queue, timers on the
virtual clock, unhandled-rejection reporting, and (later PRs) async/await,
generators and Simple-language async page scripts.

## Pipeline Links

[research](../../../../.claude/skills/research.md) ·
[design](../../../../.claude/skills/design.md) ·
[impl](../../../../.claude/skills/impl.md) ·
[verify](../../../../.claude/skills/verify.md) ·
[spipe](../../../../.claude/skills/spipe.md)

## Feature Links

- Canonical engine: `src/lib/nogc_sync_mut/js/engine/` (the browser uses
  this copy via `gc_async_mut/gpu/browser_js_host.spl`). The
  `gc_async_mut` / `nogc_async_mut` `interpreter_async` copies are stale —
  do not edit them, and add no `async_host` import to the engine
  (plan `doc/03_plan/language/concurrency/gc_nogc_async_api_unification.md`).
- Job queue: `jobs/async_job_types.spl` (JsAsyncJob, marker task id `-7`),
  `jobs/promise_jobs.spl` (spec resolve function, thenable job,
  queueMicrotask, allSettled/any, unhandled rejections, `run_until_idle`).
- Reactions / timers: `interpreter_async.spl` (`_drain_pending_microtasks_up_to`,
  `drain_due_timers`, `_settle_promise`, `_construct_promise`).
- Spec: `test/01_unit/lib/nogc_sync_mut/js/engine/async/js_promise_job_ordering_spec.spl`
  (expected strings are node 22 output).
- Browser hookup: [browser skill](../browser/skill.md).

## Model (read before editing)

- ONE FIFO: `pending_promise_tasks`. A reaction is `(promise_id, handler_id)`;
  any other microtask is `(JS_ASYNC_JOB_MARKER, index into async_jobs)`.
  Never add a second queue — node/Chrome order depends on a single FIFO.
- Resolving with a thenable queues NewPromiseResolveThenableJob, which costs
  2 extra ticks (`then` returning a promise settles after `b3`, not `b1`).
- [[AlreadyResolved]] = settler generation: executor settlers are natives
  named `__simple_promise_settle:<id>:<gen>`; a stale gen is a no-op.
- Private native ids live in `-900..-999` and dispatch through
  `_dispatch_async_native`.
- A timer callback never runs while microtasks are pending
  (`drain_due_timers` drains first and yields).
- `run_until_idle(max_ms)` never drops work silently: >1,000,000 jobs or
  timers past the virtual-time budget return `Err`.
- Reaction records live ONLY in `promise_handler_registrations`. Do not put
  per-handler props on the promise object: `object_store.remove_property`
  rebuilds the whole slot index, which made every reaction O(all props)
  (a 200-step `.then` chain took 67 s under `simple run`; 1200 steps now
  take 101 s, still super-linear, see the TODO row).
- Page loop: `BrowserSession` flush loop (`browser_session.spl` ~3915) and
  `advance_time` (`browser_session_runtime.spl`) both pump this queue; spec
  `async/js_page_job_ordering_spec.spl`. A body `innerHTML` write from a
  deferred job rolls the script back (bug
  `doc/08_tracking/bug/browser_dom_replace_from_deferred_job_rolls_back_script_2026-12-01.md`,
  in-development spec `async/js_page_dom_after_job_spec.spl`).
- Harness trap: a bare `JsInterpreter.new` has NO globals (`queueMicrotask`,
  `setInterval`, `Error` are missing and fail silently into empty logs).
  Call `setup_globals()` (browser: `node_compat_enabled = false` first).

## Verification

```bash
SEED=~/.cache/simple-interim-seed/f43f68c218e/simple
systemd-run --user --scope -q -p MemoryMax=12G $SEED test \
  test/01_unit/lib/nogc_sync_mut/js/engine/async/js_promise_job_ordering_spec.spl
```

Non-regression set: es5 conformance 47/54, es2015 38/38,
`browser_session_wasm_host` 107/107, `js_parser_depth_spec`,
`js_promise_microtask_limit_spec`.

## Status / Handoff

- PR1 (Promise + job queue): this skill's first version.
- Next: async/await (coroutine executor, `jobs/coroutine*.spl`), generators
  + for-await, Simple-language async page scripts.
