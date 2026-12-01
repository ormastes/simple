# js_async (JS engine Promise / job queue / async scripting) Feature Expert

## Role

Own process knowledge for asynchronous scripting in the Simple browser's
JS engine: Promise semantics, the microtask (job) queue, timers on the
virtual clock, unhandled-rejection reporting, and async/await,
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
  take 101 s, still super-linear, todo 612).
- Page loop: `BrowserSession` flush loop (`browser_session.spl` ~3915) and
  `advance_time` (`browser_session_runtime.spl`) both pump this queue; spec
  `async/js_page_job_ordering_spec.spl`. A body `innerHTML` write (sync or
  from a job) rolls the script back (bug
  `doc/08_tracking/bug/browser_body_innerhtml_replace_rolls_back_script_2026-12-01.md`,
  in-development spec `async/js_page_dom_after_job_spec.spl`).
- Harness trap: a bare `JsInterpreter.new` has NO globals (`queueMicrotask`,
  `setInterval`, `Error` are missing and fail silently into empty logs).
  Call `setup_globals()` (browser: `node_compat_enabled = false` first).

## Coroutines (async / generators / for-await)

- Files: `jobs/coroutine_types.spl` (JsCoroutine, JsCoFrame, body marker),
  `jobs/coroutine.spl` (resumable walker, generator/async-generator objects,
  natives `-904..-909`). Spec: `async/js_async_await_spec.spl` (node 22).
- The parser marks a coroutine body with a leading
  `ExprStmt(Literal("__simple_coroutine:<kind>"))` (`js_coroutine_mark_body`);
  the two call paths (`interpreter_eval.spl` main call,
  `_invoke_function_with_this`) and `_invoke_promise_callback` check
  `js_coroutine_kind(body)` and call `_co_start` instead of running the body.
  A new call path that skips this check runs the body as a plain function.
- `await`, `yield`, `yield*` are `Unary` nodes; `for await (x of y)` is
  `ForOf(x, Unary("for-await", y))`. Outside a coroutine they are errors.
- Suspension: the walker (`_co_list`/`_co_stmt`/...) pushes `JsCoFrame`s on
  the way out (unwound by a sentinel Err, `co_signal`), then on resume walks
  the same statements, popping frames. Inside the suspended statement (a
  leaf) every expression at the leaf's call depth gets a pre-order entry
  index; `_co_memo_eval` records finished subtrees (value, entry span,
  replay entries consumed) and the leaf frame keeps that frontier
  (`memo_*`). A resume returns a recorded node's value without evaluating
  it, so calls, updates and reads before the await/yield run exactly once.
  `await`/`yield` therefore evaluate their operand FIRST, even on a resume
  (it is a memo hit), and only then take the next `replay` entry: taking the
  replay first misaligns indices (`1 + await p * 3` read the operand as `3`).
  Hook: the first lines of `eval_expression` (`co_memo_stack` is -1 outside
  a leaf; `_co_run` saves/restores all `co_memo_*`/`co_rec_*` fields so a
  nested coroutine never disturbs its caller's leaf).
- Add a statement kind to the walker only with its own phases; anything
  unhandled falls back to `exec_statement` and cannot suspend (for-in,
  `switch` once #13317 parses it, labelled continue: todo 614).
- An `await` is `PromiseResolve` + `then(resume_fn, throw_fn)` with no
  derived promise: one tick for a native promise.
- Sync for-of over a non-array uses the iterator protocol
  (`exec_for_of_iterator`); `[...it]` and `Array.from(it)` go through
  `spread_iterable_values`; `var [a, b] = it` takes one value per slot
  (`iterable_values_up_to`) and closes the iterator; `break` calls `return()`.
  Strings iterate by character in the walker (`_co_get_iterator`).
- for-await over a sync source (array, string, sync iterator) is
  AsyncFromSyncIterator: sync `next()`, then `_co_pass_through` (PromiseResolve
  + one pass-through reaction), then await = two ticks per step. Leaving the
  loop early awaits `return()` (phase 4, pending completion saved like
  `_co_try`'s finally). No array fast path under for-await.
- Async generators: `return x` is `return await x`; `return(v)` awaits `v`
  first (`ret_await`), finished or suspended at a `yield`.
- Loops charge one budget step per pass (`_co_loop_pass`); a coroutine that
  exhausts the #13312 step budget returns `SIG_ERROR`, which `_co_try` never
  catches, and `_co_run` rejects its promise with a RangeError. A caller in
  the same task stops too (the budget stays spent); one awaiting from a later
  task sees the rejection. A promise job queued behind a runaway job in the
  same drain gets no budget (#13312's per-drain policy), so it rejects.
- Slots: a finished async coroutine is released at once (`_co_release`,
  `co_free_ids`); a generator is released after `collect_garbage` frees its
  object (`gen_obj_id`; -2 = orphaned but still awaiting, released when idle).
  Resume/throw natives encode the slot id and stay with the slot.
- Engine errors (`_js_error_value`) are real instances of the global error
  type when `setup_globals` ran.
- `var` in a for init binds in the function env; only a lexical init gets the
  loop env. Neither executor gives `let` a per-iteration binding (todo 615).
- Parser: `await`/`typeof`/`void`/`return`/... before `-`/`+` make the sign
  unary (`_js_parser_binary_operator_is_unary`); a leading `+` is unary plus;
  a `*` after the word `function` is the generator star, not a multiply.

## Verification

```bash
SEED=~/.cache/simple-interim-seed/f43f68c218e/simple
systemd-run --user --scope -q -p MemoryMax=12G $SEED test \
  test/01_unit/lib/nogc_sync_mut/js/engine/async/js_promise_job_ordering_spec.spl
```

Non-regression set: es5 conformance 48/54, es2015 38/38,
`browser_session_wasm_host` 107/107, `js_parser_depth_spec`,
`js_promise_microtask_limit_spec`, `js_step_budget_spec` 11/11, `async/js_async_await_spec` 13/13,
`async/js_page_job_ordering_spec` 3/3.

## Status / Handoff

- PR1 (Promise + job queue): this skill's first version.
- PR2 (async/await, generators, async generators, for-await): coroutine section above.
- Next: Simple-language async page scripts (nogc_async_mut async_host/async_core).
