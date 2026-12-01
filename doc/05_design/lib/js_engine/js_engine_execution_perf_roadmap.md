# JS engine execution speed: measurements and roadmap

Engine: `src/lib/nogc_sync_mut/js/engine/` (`JsInterpreter`, used by the browser session).
Goal set by the owner: at most 2x slower than Chromium V8.
Status 2026-12-01: 150x to 1,700x slower than a cold V8 run on the five micro-benchmarks below, and about 5,000x on a long hot run. Two steps landed; the rest is planned here.

## Where the time goes

The engine is a tree-walking interpreter over `JsStatement` / `JsExpression` enums.
It is written in Simple and the seed JIT-compiles it: a `simple run` of the bench harness prints no `[jit-fallback]` line, and the interpreter sampler (`SIMPLE_INTERP_SAMPLE=1`) records no interpreted frame.
`simple test` runs each spec file as a `simple run <spec>` child, so specs execute in the same mode.
Under `SIMPLE_EXECUTION_MODE=interpret` the same engine is about 45 times slower: 152 µs per empty loop iteration against 3.3 µs, and about 0.4 ms per call. That mode matches the 60 µs per iteration and 0.5 ms per call reported before this work.
Simple code itself is V8-class (fib(35) 0.13 s against 0.1 s in node), so the gap is the engine's execution model.

Costs per operation, measured in one process with `time_now_monotonic_ms` around `execute()`.
Seed `f43f68c218e`, sha256 `f5e6d28ee6bb6585074b52a0df7f78b71a8f5f56245076a87e1403166aad822a`, base `16ac9bee262`, host load 20 to 26.
Each figure is the extra time over an empty `for` loop of the same length, 5,000 iterations (2,000 for calls), two runs.

| operation | cost on base | what it does |
|---|---|---|
| empty `for` iteration (`i < n; i++`) | 3.3 µs | about 7 node visits |
| statement that evaluates a literal | 0.4 µs | `exec_statement` + `eval_expression`; the floor of one node |
| read of a global variable | 1.7 µs | about 20 text comparisons against host and lazy-global names, then two `Dict` lookups |
| `s = s + i` | 5 µs | three identifier reads, a text-keyed operator chain, `set_var` |
| `o.x` | 4.5 µs | identifier read plus a text-keyed property lookup |
| call `g(i)` of `function g(a) { return a; }` | 17 µs | new `Environment`, a fresh `arguments` object with text-keyed slots, `this`, call frame |

Structural costs found by reading the hot paths:

- **Names are text everywhere.** Variables, properties, operators and method names are compared or hashed as text on every visit. `eval_call` walks about 30 `member_method == "..."` tests before it reaches a plain call.
- **Every node returns `JsBrowserResult<JsValue>`** and passes through `_nest_out`, so the floor is about 0.4 µs per node. V8's bytecode interpreter runs a whole loop iteration in 0.024 µs.
- **Every call allocates.** `_invoke_function_with_this` and the inline copy in `eval_call` create an environment frame that is never released (`EnvironmentStack.frames` only grows) and an `arguments` object, used or not.
- **Lazy globals re-register.** Reading `String`, `Number`, `setTimeout` and the others registers a new native function and appends to `global_var_names` on every read. `lookup_global_value` scans that list linearly.
- **Seed trap:** `Dict.get` on a field costs O(dict size) in the seed interpreter (`doc/08_tracking/bug/seed_dict_field_get_linear_in_size_2026-12-01.md`). Index with `d[k]` after `has`, or keep arrays indexed by id.

## Reference numbers

One process each, cold (JIT warm-up included for V8), node v22.14.0 on the same host.

| benchmark | V8 | V8 `--jitless` |
|---|---|---|
| `loop200k`: `for (i < 200000) s = s + i` | 3.1 ms | 4.8 ms |
| `fib20` | 0.85 ms | 0.40 ms |
| `new20k`: 20,000 `new P(i)` plus `o.x` | 3.0 ms | 0.74 ms |
| `id200k`: four reads of a global per iteration | 1.0 ms | 1.0 ms |
| `call50k`: 50,000 calls of `g(i)` | 1.4 ms | 0.96 ms |

V8 `--jitless` is its bytecode interpreter alone. It is the realistic target for an interpreter tier; only a compiling tier can reach the 2x goal.

## Step 1 (landed): the step watchdog no longer stops scripts silently

`MAX_SCRIPT_EXECUTION_STEPS` was 100,000 `eval_expression` steps, and each `for` / `while` / `do-while` had its own 100,000-iteration cap.
A 20,000-iteration `s = s + i` loop ran out of steps; `execute()` returned `Ok` and the statements after the loop never ran.

- The default budget is 20,000,000 steps, about 2,500,000 iterations of `s = s + i`.
- `JsInterpreter.execution_step_budget` holds the budget, so a host or a spec can lower it. Each task (script, host callback, microtask drain, timer callback) starts with a full budget through `_begin_task_budget`.
- At the limit `eval_expression` returns `Err("RangeError: Script execution step limit reached")`, which `execute()` returns. `try/catch` cannot intercept it, and nothing is stored after the limit: the first version kept evaluating with `undefined` and stored `NaN` in 7 of 12 consecutive budgets.
- The per-loop caps are gone; the step budget is the only watchdog.
- Creating a scope costs 20 steps (`JS_SCOPE_STEP_COST`), because environment frames are never released and plain steps did not bound memory.
- A promise callback that runs out of steps rejects its derived promise with the RangeError text. A timer callback's result is ignored by the drain, as before.

What a runaway script costs before it is stopped (`simple run`, `execute()` time, whole-process RSS, about 1.5 GB before the script starts):

| runaway script | 20,000,000 plain steps | final default (scope cost 20) |
|---|---|---|
| `while (true) { }` | 5.4 s, 1.5 GB | 5.6 s, 1.5 GB |
| `while (true) { let x = 1; }` | 15.2 s, 10,000,001 scopes, 6.6 GB | 1.2 s, 909,092 scopes, 1.5 GB |
| `function f() {} while (true) { f(); }` | 74.2 s, 6,666,667 scopes, 14.2 GB | 8.8 s, 869,567 scopes, 2.3 GB |

The scope cost caps a call-heavy task at about 870,000 calls. Step 5 removes the reason for it.

Spec: `test/01_unit/lib/nogc_sync_mut/js/engine/js_step_budget_spec.spl`, 11 cases.
`browser_session_security_boundary_spec.spl` pinned the silent `Ok`; its two hostile-loop cases now lower the budget and expect the error.

## Step 2 (landed): script bindings resolve before the host-name chain

`eval_expression` compared every identifier against about 20 host and lazy-global names before it looked at the scope chain.
`_script_binding` now walks the scope chain first.
Two global-frame cases still take the old path: a binding whose value is `undefined`, and the host object names (`window`, `self`, `document`, `location`, `navigator`, `chrome`, `sessionStorage`, `localStorage`).

This also fixes shadowing: `function f(String) { return String; }` returned the native constructor, and now returns the argument, as in Chromium.

Shadowing exposed a gap the chain had hidden: `this` was `undefined` at the top level and in a plain call, so `var self = this` in a wrapper function read `undefined` once the local `self` won.
`this` now resolves an undefined receiver to the host window when a host is attached (`_sloppy_this`); the engine has no strict mode, so this is Chromium's sloppy-mode rule. On a bare interpreter `this` stays `undefined`.

Spec: `test/01_unit/lib/nogc_sync_mut/js/engine/js_identifier_resolution_spec.spl`, 7 cases, 4 red on base.
Host-attached spec: `test/01_unit/lib/common/web/browser_session_js_this_spec.spl`, 7 cases, 5 red before the `this` fix.

Measured results are in "Results" below.

## Results

Seed `f43f68c218e`, sha256 `f5e6d28ee6bb6585074b52a0df7f78b71a8f5f56245076a87e1403166aad822a`, mode `simple run` (JIT).
"Before" is step 1 alone (`0c374bf0a1d`) in a pinned worktree, "after" adds step 2.
Three runs per side in the order AB, BA, AB, host load about 14. Times are `execute()` only, in ms; the median is in bold.

| benchmark | before | after | change | V8 | after / V8 |
|---|---|---|---|---|---|
| `loop200k` | 2973 2022 1846 (**2022**) | 1477 1393 1225 (**1393**) | -31 % | 3.1 | 449x |
| `fib20` (21,891 calls) | 434 424 393 (**424**) | 394 398 336 (**394**) | -7 % | 0.85 | 464x |
| `new20k` | 591 574 546 (**574**) | 452 462 421 (**452**) | -21 % | 3.0 | 151x |
| `id200k` | 2701 2696 2651 (**2696**) | 1701 1702 1607 (**1701**) | -37 % | 1.0 | 1,701x |
| `call50k` | 1358 1368 1322 (**1358**) | 1161 1132 1081 (**1132**) | -17 % | 1.4 | 809x |
| 100,000 × two reads of `Math`, global scope | 1205 1216 1213 (**1213**) | 941 930 901 (**930**) | -23 % | — | — |
| the same inside a function | 1050 1052 1061 (**1052**) | 904 895 861 (**895**) | -15 % | — | — |

The last two rows read a name the script does not bind, which now pays a scope walk before the old chain; the loop's own variable reads got faster by more than that costs.

Max RSS of the whole process: before 1614 / 1616 / 1500 MB, after 1466 / 1494 / 1523 MB (no measurable change).

On base none of these could run: each needs more than 100,000 steps.

The V8 column is a cold single run, where V8 spends part of its time compiling.
On a long hot run the gap is wider: fib(35) is about 30,000,000 calls, about 540 s at 18 µs per call against 0.1 s in node, about 5,000x.
Today the watchdog would stop it first, at about 870,000 calls.

Conformance, before and after both steps: ES5 47/54 with the same seven failures, ES2015 38/38, `browser_session_wasm_host_spec` 107/107, `js_parser_depth_spec` 42/42, `js_call_depth_spec` 7/7, `js_callback_depth_spec` 13/13.
All 20 spec files under `test/01_unit/lib/nogc_sync_mut/js/engine/` plus the browser script-execution and animation-clock specs were run after step 1: the only failures, `js_vm_reclamation_spec` (0/4) and one case of `browser_script_execution_spec`, fail the same way on base.

`browser_session_security_boundary_spec.spl` does not finish on base: the runner stops it at its 900 s budget with no case reported.
Its two hostile-loop cases, run alone, fail on base and after the change for reasons this work does not touch: do-while is not parsed, and `advance_time(0)` returns 0 for a timer that did run.

## Roadmap

Each step lists what it removes. Gains are estimates until measured, except where a row cites a measurement.

| step | change | removes | expected | blocked on |
|---|---|---|
| 3 | Create `arguments` on first use; give each `CallFrame` its argument values | one object and `n + 1` text-keyed slots per call | part of the 17 µs call | nothing |
| 4 | Register each lazy global once (`String`, `Number`, timers) and index `global_var_names` | a native registration and a list append per read; the linear global scan | reads of builtins | nothing |
| 5 | Release a call's environment frame when no closure captured it | unbounded `frames` growth (fib(35) is 30,000,000 frames) | memory; then the scope step cost can go | escape flag per function |
| 6 | Resolve at parse time: intern names to ids, operators to an enum, and identifiers to (depth, slot) pairs in a side table keyed by node | text comparison and hashing on the hot path | 3x to 10x | a resolved-AST type next to `JsExpression` |
| 7 | Compile function bodies to a register bytecode with resolved slots and a dispatch loop; keep the tree-walker for cold code and unsupported nodes | per-node `Result` boxing and recursion | toward V8 `--jitless`, 100x to 400x off V8 today | step 6 |
| 8 | JS to Simple IR to Cranelift for hot functions, with number and shape guards and a fallback to the bytecode tier | interpretation itself | the only path to the 2x goal | step 7, and a self-hosted compiler that exposes its JIT to library code (TODO 504 prerequisite) |

`src/lib/common/js/engine/` holds an older, separate engine (`bytecode_compiler.spl`, `vm.spl`, `jit*.spl`) with its own AST and value types.
Nothing in the browser path uses it. Step 7 should reuse its opcode set where it fits instead of starting from nothing.

How far each tier can get, stated plainly:

- **Tree-walker tuning (steps 3 to 6)** cannot approach 2x. The floor of 0.4 µs per node is already about 16 times the cost of a whole loop iteration in V8's interpreter.
- **Bytecode (step 7)** can approach V8 `--jitless` to within a small factor, which on these benchmarks is about as fast as V8 cold.
- **A compiling tier (step 8)** is required for the goal on hot loops.

## Open bugs found on the way

- `do { ... } while (cond);` is never parsed as a loop: `doc/08_tracking/bug/js_engine_do_while_not_parsed_2026-12-01.md`.
- `browser_session_security_boundary_spec.spl` never finishes, and two of its cases fail alone: `doc/08_tracking/bug/browser_session_security_boundary_spec_timeout_2026-12-01.md`.
- Loop bodies with `let` / `const` create one environment per iteration and never release it (same growth as step 5).
- Watchdog gaps noted in the review of step 1, not fixed: timer drains have no aggregate budget (20 runaway timers get 20 budgets); a microtask that re-queues itself is quadratic and the step watchdog does not see the queue work; reactions queued behind an exhausted budget are dropped.

## How to measure

Bench harness: one process, `JsParser` + `JsInterpreter.execute`, `time_now_monotonic_ms` around `execute()`.
Run it as `simple run bench.spl` under `systemd-run --user --scope -p MemoryMax=16G`.
Start-up is about 8 to 14 s wall and 1.2 GB RSS on a loaded host and is not part of the figures.
Compare a base worktree pinned to a sha against the change, alternate which side runs first, and record the seed sha256.
Use at least 100,000 iterations: under 100 ms, run-to-run noise on a shared host reaches 2x.
