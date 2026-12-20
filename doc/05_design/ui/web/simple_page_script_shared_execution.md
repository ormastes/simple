# Simple page scripts on the shared compiler: design

Status: design, 2026-12-01. Lane `work/web-simple-script-redesign-20261201`.
Sibling lanes: JS execution speed (`doc/05_design/lib/js_engine/js_engine_execution_perf_roadmap.md`, PRs #13312 / #13313) and JS async (`doc/03_plan/language/concurrency/gc_nogc_async_api_unification.md`).

**Relation to the consolidated design.** The owner design "Simple Web: Shared Execution, UTF-8 Text, and Secure GUI Integration" (`doc/05_design/ui/web/simple_web_shared_execution.md`) is authoritative wherever the two differ. This document is the page-Simple detail under it: D04 (ordinary Simple for page scripts through a restricted web entry; retire the separate evaluator after parity and isolation gates) is sections 4 to 6, D08 (typed host operations, stable handles, mutation records) is S2, D10 (authority bound to the execution context; compiling never widens it) is S4, and D14 (executed evidence only) is why sections 2 and 3 list measurements. D02 supersedes an earlier draft of section 1 that had JS emit Simple source.

`<script type="text/simple">` runs today in `SimpleScriptDomVm`, a 3,189-line (before step 1) text-level interpreter that is not the Simple language.
This document replaces it with the real frontend and the in-process Cranelift JIT, and names the pieces the JS engine and Simple page scripts must share so each is built once.

## 1. Shared components (both lanes build ONE of each)

| # | component | module (new unless noted) | owner lane | JS engine use | Simple page script use |
|---|---|---|---|---|---|
| S1 | Execution budget + watchdog | `std.common.script_host.execution_budget` (`ScriptExecutionBudget`) | this lane lands the type; JS lane adopts | replaces the private `execution_step_budget` / `execution_steps_remaining` / `JS_SCOPE_STEP_COST` fields | VM loop/depth caps today; JIT fuel later (S5) |
| S2 | DOM/BOM capability module | `std.gc_async_mut.gpu.browser_engine.script.dom_capability` (grows out of `dom_api.spl` + `event_api.spl`) | this lane | `NATIVE_DOM_*` handlers call it instead of projecting a body copy | bindings call it instead of the VM's private selector/mutation code |
| S3 | Script turn pump | `pump_script_turn(now_micros)` in the session, per async plan §5 step 6 and §6 item 2 | JS async lane | microtasks, timers | Simple timers / rAF ids on the same `EventLoop` |
| S4 | Script admission + origin trust | `std.common.script_host.script_trust` (`ScriptTrust`, `ScriptCapabilitySet`) | this lane | host decides which `NATIVE_*` ids a realm gets | which prelude functions a compiled module may name |
| S5 | Native tier (Cranelift) | seed `rt_jit_*` externs, wrapped once in `std.jit.sandboxed_jit` | this lane defines the wrapper; seed work is TODO 582/583 | roadmap step 8 targets it | the primary execution tier |
| S6 | Cross-language global table | `ScriptSharedGlobals` in the session (name -> tagged scalar/text/DOM handle) | this lane, after S2 | `window.<name>` host property | prelude `global_get` / `global_set` |

Rules that follow from the table:

- **S1 is one type in `src/lib/common/`**, because the JS engine lives in `nogc_sync_mut` and the browser in `gc_async_mut`; `common` is the only tier both import.
  It carries steps, a wall deadline and abstract memory units, one "begin task" reset, and one stop reason text.
  The JS lane's semantics are kept exactly: a full budget per task (script, host callback, microtask drain, timer callback), exhaustion is an `Err` that `try/catch` cannot intercept, nothing is stored after the limit.
  The JS lane's scope cost (20 steps) becomes `charge_memory(1)` once step 5 of its roadmap releases frames.
  Until the JS lane adopts the type, `interpreter.spl` is not edited from this lane (PR #13312 is open on it).
- **S2 is one module, and `dom_api.spl` is its seed.** The tree has three DOM binding surfaces with no shared code: the JS body projection (`browser_session.spl:784-1345`, `web_multi_script_engine.spl:86-201`), the JS-source shim (`script_runner.spl:321-341`, `browser_js_host.spl:43`), and the VM's own selectors/mutation/style/events (`simple_script_vm.spl:206-352, 1535-1728, 1933-2580`). `dom_api.spl` (pure `BeDomNode` functions) is used by `script_host.spl` and re-exported by `script/mod.spl:40`; nothing else calls it.
  The capability module is a table of typed DOM operations (consolidated design D08). Each operation has a numeric id, exact argument and result types, an effect (read or mutate) and an authority requirement checked against a `ScriptCapabilitySet`. Operations take stable node handles (the existing `node_id`), act on the one authoritative `BeDomNode` tree (D07), and append incremental mutation records (node, kind, name) that the session publishes instead of inferring structural change from script source text. Each engine gets a thin binding from its own value type to these operations; engines keep handles, never their own mutable DOM copies.
- **S3 adds no scheduler.** Simple page scripts register timer / rAF callbacks by integer id on the existing script `EventLoop`; `pump_script_turn` runs JS microtasks, JS timers, microtasks, Simple timers, rAF, in that order. Page Simple has no `await`; if it gets one, the awaited value is a `HostFuture` whose waker enqueues an `EventLoop` id (closing paragraph of plan §6). The pump itself is plan §5 step 6 and §6 item 2.
- **S5 has one wrapper for the source entry (target), and only page Simple uses it.** Today `tiered_jit.spl` and the `jit_*_mixed.spl` files also declare `rt_jit_compile_source`; new page-Simple code goes through `std.jit.sandboxed_jit` only. JS and WASM never call the source wrapper: they reach the shared native tier through the IR-based service (TODO 584).

### The execution IR question

Can JS lower to the shared Simple IR, or does it need its own tier? **JS needs its own bytecode tier (roadmap steps 6-7); only the native tier is shared.** Evidence:

1. The only in-process compile entry takes Simple *source text*: `rt_jit_compile_source(handle, source)` (`src/compiler_rust/compiler/src/interpreter_extern/jit_native.rs:128`) runs `Parser -> hir::lower -> lower_to_mir -> compile_module`. There is no extern that accepts HIR or MIR, so a library cannot hand the JIT an IR.
2. The seed has no guard / deoptimisation / side-exit support (`grep -rli 'deopt|side_exit' src/compiler_rust/compiler/src` = 0 files). JS speculation (number and shape guards with fallback) cannot be expressed in today's MIR.
3. Compiled functions are callable only as `(i64) -> i64`, `(i64, i64) -> i64` or `() -> i64` (`rt_jit_call_i64`, `rt_jit_call_i64_i64`, `rt_jit_call_void`), and JIT code cannot call back into an interpreted host function. A JS value (`JsValue`) cannot cross that boundary.
4. `js_transpiler.spl` (JS text -> Simple text, line-level, 670 lines) exists; its transpile function has no production caller (only its type predicates `js_is_javascript` / `js_is_simple` are used, by `script_runner.spl:21` and `web_multi_script_engine.spl:36`). It handles no closures over mutable state, prototypes, coercions or exceptions.

So: JS keeps its tree-walker, then resolved slots, then its register bytecode with JS semantics. What it shares with Simple is the native tier, and it reaches that tier through the IR-based compile service designed in `doc/05_design/compiler/jit/shared_hotspot_execution_service.md` (typed call descriptors and guard exits, TODO 584), never by generating Simple source text (consolidated design D02). The source entry measured here is for page Simple only, where the input already is Simple source (D04); its fib(35) time of 0.059 to 0.090 s shows what the shared backend can do.

## 2. Inventory (verified 2026-12-01 on seed `f43f68c218e`)

Statements in the task brief that the tree contradicts: `SIMPLE_SCRIPT_VM_MAX_DEPTH` is 512, not 32 (`simple_script_vm.spl:27`); the VM is 3,189 lines; TODO 504 is the web-render-speed row, not a self-hosted-binary row; the TODO db on `release/1.0.0` ends at 526.

### 2.1 In-process ways to run Simple source from library code

| entry | callable from `src/lib` | measured | verdict |
|---|---|---|---|
| `rt_jit_create` / `rt_jit_compile_source` / `rt_jit_call_i64` (seed, `jit_native.rs:128`; registered `interpreter_extern/mod.rs:1971-1980`; declared `src/lib/nogc_sync_mut/jit/tiered_jit.spl:12-26`) | yes | compile fib 11.7 ms; fib(35) 0.090 s; text interpolation, lists, lambdas with capture, structs, `match`, module-level `var`, `print` all compile and run | **the route**; unsandboxed today (§2.2) |
| `app.io.jit_sffi.jit_eval` (self-hosted frontend -> HIR -> `InterpreterBackendImpl`, `src/app/io/jit_sffi.spl:810`) | lives in `src/app` | 33.2 s wall and 1.74 GB RSS to import and evaluate one snippet; the eval itself 2.1 s; recursive `fib` fails with `unresolved name: fib` | not usable in a page path |
| `std.pure` parser + evaluator (`src/lib/gc_async_mut/pure/`, ~3k lines) | yes | not run; no importer, no spec | a second toy; do not adopt |
| `interpret_file(path)` (`80.driver/driver_api_interpret.spl:47`) | path only, whole driver | not run | no |
| `rt_cli_run_code`, `simple_repl_runner_execute` | declared | stubs in the seed | no |

The brief's "browser code cannot call the compiler or load JIT code at runtime" is therefore **false for the seed**: `rt_jit_*` works from any `.spl` library. It remains true for a pure-Simple binary until that binary provides the same externs (TODO 585).

### 2.2 Why the JIT cannot take hostile source today

- **Ambient authority.** JIT imports resolve through `dlsym(RTLD_DEFAULT)` (`codegen/jit_dlsym.rs:7`). A page that declares `extern fn rt_env_get(name: text) -> text` and calls it reads the host environment: measured, the probe returned the length of `$HOME`. An *undeclared* `rt_*` call is a compile error (`hir: UnknownVariable`), and `use` of a std module does not resolve inside the JIT module, so the `extern` declaration is one confirmed hole. Implicit builtins (names such as `print` that resolve without an `extern`) were not enumerated; listing them is part of TODO 582, because the allow-list is complete only once they are covered.
- **No step or time budget.** `rt_jit_call_i64` is a synchronous native call; `while true:` never returns. There is no fuel counter, epoch check or interrupt flag in `jit_native.rs` or the Cranelift lowering.
- **No memory budget.** Allocations go to the process heap.
- **i64-only call boundary and no host callbacks.** Compiled code cannot reach the DOM.
- **`print` writes to the process stdout**, not the page console.
- **A trap kills the host process.** Measured through `SandboxedJitModule`: `10 / n` with `n = 0` ends the process with SIGILL (exit 132), and unbounded recursion overflows the native stack and aborts (exit 134). This applies to trusted bundles and to JS code compiled through S5 as well (TODO 588).
- **The JIT entry does not run the type checker.** `rt_jit_compile_source` goes parser, HIR, MIR. Measured: reassigning a `val` compiles and returns the new value, `1 == "1"` compiles and is false, `if n:` on an `i64` compiles and is truthy. A declared-return-type mismatch and an unknown name are refused. So "the same frontend" today means the same parser and lowering, not the same checks (TODO 589).

### 2.3 What `SimpleScriptDomVm` duplicates

| part | lines | duplicates |
|---|---|---|
| expression/statement splitter with plan cache (`_ss_plan_expr` 878-1071, `_ss_plan_stmt` 1076-1155) | ~800 | the parser |
| evaluator (`_eval_expr`, `_exec_block` 2584-3110) | ~670 | the interpreter |
| text / list / map methods | ~150 | std |
| DOM/BOM bindings | ~920 | S2 (third copy) |
| event dispatch (3113-3189) | ~120 | `event_api.spl` |

Two more text-level Simple interpreters exist: the line commands in `browser_session_loading.spl:410-622` (`title`, `body_text`, `timeout`, `simple2d.*`, `simple3d.*`) and the text-only interpreter in `web_multi_script_engine.spl:382-540`. `SimpleScriptExecutor.execute` (`simple_script.spl:177`) calls `run_script`, which always returns the fail-closed denial string, and logs that string as page console output.

### 2.4 Semantics that differ from Simple (correctness hazards)

All verified by reading the VM; line numbers are in `simple_script_vm.spl`. The "real Simple" column is the language rule; the seed JIT entry does not enforce rows 4, 5 and 6 today (§2.2, TODO 589).

| # | page Simple today | real Simple | line |
|---|---|---|---|
| 1 | `not a == b` is `(not a) == b` | `not (a == b)` | 944 before 1013 |
| 2 | `and` / `or` return bool | same, but typed operands required | 2634 |
| 3 | `x / 0` and `x % 0` are 0 | trap | 2696, 2851 |
| 4 | `1 == "1"` is true; `<` on two texts compares 0 with 0 | type error | 2659, 2666 |
| 5 | any value is a condition | `bool` only | 92 |
| 6 | `val` can be reassigned | error | 1477 |
| 7 | unknown name / function / method evaluates to none | compile error | 2610, 1806, 2385 |
| 8 | `val x: i64 = 1` binds a variable named `x: i64`; a parameter `a: i64` is named `a: i64` | annotation | 1101, 2896 |
| 9 | `match`, `class`, `struct`, `use`, `break`, `continue` are evaluated as unknown names; **every arm body runs in order**; `break` does nothing | real constructs | 3077 |
| 10 | `while` / `for` stop silently at 4,096 iterations | run to completion | 3037, 3058 |
| 11 | `'x'` is text | `char` | 1022 |
| 12 | `null`, `undefined`, `===`, `&&`, `!` accepted | not Simple | 1026, 949 |
| 13 | substring deny-list rejects `prefs.x` as filesystem access | n/a | 1163 |

Rows 8-10 mean a page written in real Simple runs wrong without an error. Step 1 makes rows 9 and 10 fail closed.

## 3. Measurements

Binary: `/home/yoon/.cache/simple-interim-seed/f43f68c218e/simple` (Rust seed), shared host, 2026-12-01.

| workload | engine | time |
|---|---|---|
| fib(35), compile | `rt_jit_compile_source` | 11.7 ms |
| fib(35), run | `rt_jit_call_i64` | 0.090 s |
| fib(35) | `simple run` hybrid JIT (brief) | 0.13 s |
| fib(35) | V8 (brief) | 0.10 s |
| one snippet | `jit_eval` import + eval | 33.2 s, 1.74 GB |

### Three-way table (measured on the step 1 branch, PR #13344; the VM and wrapper rows depend on that PR)

Same three functions in each engine, identical results asserted (12000 / 6765 / 5760 and 30000000 / 9227465 / 14400000).
`b1(n)`: `s = s + (i * 2 + 1) % 7` for `n` iterations. `b3(n)`: an `n` by `n` nested loop of `s = s + (a * b) % 5`.
VM: `SimpleScriptDomVm.execute`, first and second run. Compiled: `SandboxedJitModule.call_i64`, best of 50 (large inputs: one run). Node 22.14: best of 200, with the first cold call in brackets.
One run each on a shared host; the seed binary is 56,124,544 bytes, dated 2026-11-27 15:32.

| workload | `SimpleScriptDomVm` | compiled tier | node 22 (V8) | compiled vs VM | compiled vs V8 |
|---|---|---|---|---|---|
| b1(4000) | 35 to 72 ms | 12 µs | 8.0 µs (102 µs) | about 3,000x faster | 1.5x slower |
| fib(20) | 193 to 271 ms | 40 µs | 61 µs (820 µs) | about 4,800x faster | 1.5x faster |
| b3(60) | 36 to 47 ms | 11 µs | 2.8 µs (99 µs) | about 3,300x faster | 3.9x slower |
| b1(10,000,000) | over the step budget | 44.2 ms | 9.2 ms | n/a | 4.8x slower |
| fib(35) | over the step budget | 58.9 ms | 83.9 ms | n/a | 1.4x faster |
| b3(3000) | over the step budget | 32.4 ms | 6.5 ms | n/a | 5.0x slower |

Compiling the three functions took 6.3 ms.
The compiled tier beats V8 on calls and trails it 4x to 5x on tight `%` loops; the loop gap is a Cranelift lowering question, not an architecture one.
The VM costs about 9 µs per loop iteration or script call, so its default budget of 262,144 steps stops `while true:` after 0.91 s (measured); a call-heavy runaway is estimated at 2 to 3 s.

## 4. Target architecture

```
page <script type="text/simple">
   |
   v
ScriptTrust + admission (S4)          token-level, whole identifiers, fail closed
   |
   v
prelude (Simple source) + page source  one JIT module per document realm
   |                                    prelude = the ONLY names that reach the host
   v
std.jit.sandboxed_jit (S5)             same Parser -> HIR -> MIR -> Cranelift as `simple run`
   |        ^
   |        | fuel + deadline + memory units (S1), checked at loop back-edges and calls
   v        |
DOM capability module (S2)  <----  JS engine NATIVE_DOM_* handlers
   |
   v
EventLoop ids -> pump_script_turn (S3);  ScriptSharedGlobals (S6)
```

- **One frontend.** Page source is compiled by the same parser, type checker and lowering as any Simple program. A page gets Simple's errors, not silent `none`.
- **Tiering.** Compile once per script block (11.7 ms for a small function). No interpreter tier for Simple page scripts is needed: compile time is below one frame for small scripts, and a large script is compiled once and cached by the key in §4.1. If compile latency for big scripts proves to matter, the fallback is the seed's own interpreter behind the same wrapper, not a library VM.
- **Sandbox model.**
  - *Capabilities:* the module is compiled with an explicit import allow-list (TODO 582). The prelude declares the allowed externs; page source may not contain `extern`, `unsafe`, `use`, `import`, `asm`, attributes, or any identifier starting `rt_` / `spl_` / `__`. No fs, process, env or net name is reachable except through prelude functions that call S2 or the session's fetch.
  - *Budgets:* S1. Fuel is decremented at loop back-edges and function entry by the compiler (TODO 583); exhaustion unwinds to the host with the S1 stop reason. Deadline is checked every N fuel units. Memory units are charged by the runtime allocator hooks of the JIT module.
  - *No subprocess, no temp file.* Source goes to the JIT as text in memory.
  - *Until 581, 582, 583, 588 and 589 are all in the new seed,* no page path calls the JIT (owner decision 3); every page keeps the transitional VM. 581-583 make the tier reachable and bounded; 588 and 589 are part of the same gate because a divide by zero that kills the browser and a skipped type check are not acceptable on any page.
- **DOM binding.** Prelude functions (`dom_query(sel) -> i64`, `dom_set_text(id, text)`, `on(id, "click", fn)`, `set_timeout(fn, ms) -> i64`) marshal to S2. This needs text and callback marshalling across the JIT boundary (TODO 581); with only i64 available at the `rt_jit_call_*` entry today, compiled code is limited to compute functions called by the host. Compiled code can receive `text` from a native extern, so a process-global `rt_*` queue readable from both sides might carry DOM commands without a seed change; that was not probed.
- **Interop with JS.** Both engines mutate the same `BeDomNode` tree through S2, so DOM state is shared by construction. Named values cross through S6: scalars, text and DOM node ids only; functions cross as `EventLoop` callback ids, never as engine objects.
- **MDSOC+ placement.** S1 and S4 are pure `common` values. S2 is a feature module in the browser engine with a capability check transform at its boundary. The session (ECS business layer) owns realms, budgets and the global table; engines never import the session.
- **Concurrency.** No locks: one realm is driven by one session turn; budgets and globals are plain values owned by the session.


### 4.1 Lifetimes (consolidated design D11)

- **Navigation and document teardown.** The session owns one compiled module per document realm and is the only caller of `SandboxedJitModule.close` (`rt_jit_cleanup`). On navigation or document replacement it, in this order: trips the per-navigation `CancellationToken` from the async plan (§6 item 3), which page Simple uses for its host work exactly as JS does; cancels every timer, rAF and `on(...)` callback id the realm registered on the `EventLoop`; drops the realm's `ScriptSharedGlobals` entries (S6 lives as long as the document, not the session); then closes the module. A callback id that fires after teardown finds no realm and is dropped.
- **Fuel stop or trap in the middle of a callback.** The callback ends at that point with the S1 stop reason (or the trap reason, step 7a). Mutation records already appended by completed S2 operations stay: each operation is atomic, a callback is not a transaction. The realm stays usable; the next task starts with a full budget. A realm that stops N times in a row may be disabled by the session; N is a session policy, not an engine constant.
- **Host-callback reentrancy.** A host operation invoked by a script must not run script synchronously. Anything an S2 operation would trigger (a listener for a dispatched event, a mutation observer) is queued as an `EventLoop` id and runs in a later task with its own budget. So there is one script frame per realm at a time, and the budget of the calling task covers exactly the code that task ran.
- **Node-handle validity.** A handle is the `node_id`. Removing a node does not recycle its id within the document lifetime. An operation on a handle whose node is detached still works on the detached subtree; an operation on a handle from a replaced document fails with a reported error, never a silent none. Event dispatch uses the listener snapshot rules of the existing JS event owner (snapshot at dispatch start, `once` and removal honoured through tombstones); page Simple gets the same rules by using that owner, not a second dispatcher.
- **Compile cache key.** The cache key is (content hash, prelude and capability-set identity, seed identity). Without the capability set, a module compiled for one realm could be served to a narrower one (D10); without the seed identity, code from an older compiler could be reused. The compile-time import allow-list is a defence in depth: the authority check is the per-operation `ScriptCapabilitySet` check in S2 at call time.
## 5. Steps

| step | change | spec | risk | blocked on |
|---|---|---|---|---|
| 1 (PR #13344) | S1 type in `common`, adopted by the VM: one step per loop iteration and per script call, 262,144 per task, replacing the silent 4,096 per-loop cap; VM stops with an error at the seventeen words `match` / `class` / `struct` / `enum` / `impl` / `trait` / `use` / `import` / `break` / `continue` / `pub` / `loop` / `try` / `catch` / `unsafe` / `with` / `defer`, wherever one starts a statement or an expression, and at an inline `if` / `while` / `for` body; S4 admission; `std.jit.sandboxed_jit`, `TrustedBundle` only, with no page caller yet; three-way perf table | `execution_budget_spec`, `script_trust_spec`, `sandboxed_jit_spec`, `simple_script_vm_fail_closed_spec`; existing VM specs unchanged | a page that relied on silent truncation or on a no-op `break` now reports an error; a runaway loop holds the turn for 0.9 s, measured | nothing |
| 2 | S2: move selectors / mutation / style / events out of the VM into `dom_capability`; VM and `script_host` call it. First slice (attribute operations, authority check, mutation records, VM wired) is in the S2 PR; text, tree, style and event operations follow | existing VM + browser specs must stay green | behaviour drift between the three copies surfaces | nothing |
| 3 | JS `NATIVE_DOM_*` handlers call S2; delete the JS-source DOM shim | JS DOM specs | JS lane files; coordinate | step 2, JS lane |
| 4 | JS engine adopts S1 | `js_step_budget_spec` | open PR #13312 | PR #13312 landing |
| 5 | Text / handle / callback marshalling for JIT calls; prelude DOM functions for trusted pages | compiled DOM specs | seed change + redeploy | TODO 581 |
| 6 | Import allow-list at JIT compile | escape spec: `extern fn rt_env_get` must fail to compile | seed change | TODO 582 |
| 7 | Fuel / deadline / memory in JIT code | runaway spec: `while true:` stops with the S1 reason within the deadline | seed change; fuel cost on hot loops (target <= 5 %) | TODO 583 |
| 7a | Recoverable traps in compiled code: divide by zero and stack overflow return an error to the host instead of killing the process | trap spec: `10 / 0` and unbounded recursion each stop with a reported error and the session keeps running | seed change; a stack limit check per call | TODO 588 |
| 7b | The JIT entry runs the type checker | check spec: `val` reassignment, `1 == "1"` and a non-bool condition fail to compile | pages that compiled by accident stop compiling | TODO 589 |
| 8 | Compiled tier becomes the default for all pages; delete `SimpleScriptDomVm`, the `browser_session_loading.spl:410-622` line commands (kept only as prelude functions), the `web_multi_script_engine.spl:382-540` interpreter, `js_transpiler.spl` (after moving its two live predicates `js_is_javascript` / `js_is_simple`, imported by `script_runner.spl:21` and `web_multi_script_engine.spl:36`, to a script-type module), `js_simple_matrix.spl`, and `SimpleScriptExecutor.execute`'s denial logging | every spec in §6 ported to real Simple syntax | pages using JS spellings (`null`, `===`) break by design | steps 5-7b: TODO 581, 582, 583, 588 and 589 all closed in the deployed seed |
| 9 | JS hot functions reach the shared native tier through the IR-based service, not through Simple source | JS perf specs with runtime-varied inputs | needs guard exits and recovery; owned by the hotspot-service lane | JS roadmap step 7; TODO 584 |
| 10 | Same externs in the pure-Simple binary | all of the above on `bin/release/<triple>/simple` | board-runnable: no JIT on a W^X baremetal target; needs an interpreter fallback there | TODO 585 |

## 6. Migration of existing users and specs

Specs that exercise `text/simple` and must not regress in steps 1-7 (run before and after every change):
`simple_script_vm_primitives_spec`, `simple_script_vm_recursion_float_mod_spec`, `simple_script_vm_parse_cache_spec`, `browser_session_simple_script_spec`, `simple_script_spec`, `browser_script_execute_spec`, `browser_script_execution_spec`, `script_dom_bridge_spec`, `js_and_simple_script_primitives_events_spec`, `script_js_and_events_render_parity_spec`, `event_button_dropdown_scroll_window_drag_spec`, `web_multi_script_agent_simple_js_spec`, `browser_session_script_css_animation_spec`, `web_script_engines_perf_spec`.

At step 8 each page-script fixture is rewritten in real Simple against the prelude; fixtures that use JS spellings or untyped mixed comparisons are rewritten, not grandfathered. `simple_script_vm_parse_cache_spec` is deleted with the plan cache. Callers to rewire: `browser_session_loading.spl:397`, `browser_session.spl:2999, 3071`, `browser_session_runtime.spl:79, 2640, 3534`, `browser_script_execute.spl:25`, `simple_web_script_renderer.spl:45`, `web_multi_script_engine.spl:555`, `hosted_browser_render_evidence.spl:23`.

## 7. Performance targets

| workload | today (VM) | target | Chrome / V8 |
|---|---|---|---|
| fib(35) | over the step budget | <= 1.5x V8 with fuel checks (0.7x today, no fuel) | 0.084 s |
| numeric loop, 10^7 iterations | over the step budget | <= 2x V8 (4.8x today) | 9.2 ms |
| DOM-heavy handler (100 `textContent` writes) | not measured | <= 3x Chrome, bounded by S2 marshalling | not measured |
| script block compile | n/a | <= 16 ms for <= 200 lines, cached by (content hash, prelude and capability-set identity, seed identity) | n/a |

## 8. Owner decisions (2026-12-01)

1. **Seed changes and redeploy: approved.** Lane `work/seed-jit-sandbox-20261201` implements the import allow-list (582), fuel checks (583), trap safety (588), type checking in the JIT entry (589) and marshalling (581), and deploys a new seed directory; the old seed stays untouched. Its PR body defines the consumer API that `std.jit.sandboxed_jit` adopts.
2. **Page Simple is exactly Simple.** `null`, `undefined`, `===`, `&&`, `!`, JS truthiness and mixed-type `==` are dropped at the cut-over (step 8). An old page gets a clear error, not a compatibility mode.
3. **No compiled tier before the sandbox, trusted bundles included.** No page path calls the JIT until 581-583 are in the new seed. `SandboxedJitModule` from step 1 stays unwired: it has specs only, and step 5 does not start before the new seed is deployed.
4. **Hosted first.** Baremetal keeps the interpreter fallback tracked by TODO 585. No QEMU-only or board claim is made for the compiled tier.
5. **The 0.9 s runaway bound of the transitional VM is accepted for now.**

## 9. TODO rows

588 traps in compiled code (divide by zero, stack overflow) kill the host process; 589 the JIT entry skips the type checker. 581 text/handle/callback marshalling for `rt_jit_call_*`; 582 import allow-list for `rt_jit_compile_source`; 583 fuel/deadline/memory budget in JIT code; 584 IR-level JIT entry with guard exits for the JS tier; 585 `rt_jit_*` parity in the pure-Simple binary plus a non-JIT fallback; 586 extract S2 `dom_capability` and delete the VM's private DOM code; 587 delete `SimpleScriptDomVm` and the two other text-level interpreters once 581-583 land.
