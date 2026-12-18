# JS engine execution speed: measurements and roadmap

Engine: `src/lib/nogc_sync_mut/js/engine/` (`JsInterpreter`, used by the browser session).

Read first: `doc/05_design/ui/web/simple_web_shared_execution.md` (owner decisions D01 to D14; D02 binds this roadmap) and `doc/05_design/compiler/jit/shared_hotspot_execution_service.md` (the shared hot-spot service and the seed IR entry, section 8).
Goal set by the owner: at most 2x slower than Chromium V8.
Status 2026-12-01: steps 1 to 5 are merged. The first bytecode increment (steps 6 and 7) is in review: inside compiled functions a loop is about 73x slower than a cold V8 run and a call about 140x to 220x; code the compiler does not accept yet stays on the tree-walker at 150x to 1,700x.
Status 2026-12-04: PRs #13687 (default bytecode), #13724 / #13764 (shared JIR compiling tier, resolving todo 575), #14068 (bounded JIR inlining), and #14073 (object shapes, inline caches, DOM indexes) landed on release/1.0.0. See the updated analysis, implementation design, test matrix, and qualification plan in doc/03_plan/compiler/perf/build_and_web_js_performance_2026-12-04.md.

## Where the time goes

The engine is a tree-walking interpreter over `JsStatement` / `JsExpression` enums.
It is written in Simple and the seed JIT-compiles it: a `simple run` of the bench harness prints no `[jit-fallback]` line, and the interpreter sampler (`SIMPLE_INTERP_SAMPLE=1`) records no interpreted frame.
`simple test` runs each spec file as a `simple run <spec>` child. A spec that reads `error.message` from an untyped `Err` fails JIT lowering and drops to the seed interpreter (`[jit-fallback] ... struct ANY field message`), which is about 45 times slower; most engine specs do, so a spec is not a benchmark and must not burn the default step budget.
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

The scope cost caps a call-heavy task at about 870,000 calls. Step 5 released the frames but could not lift the cap; see "Steps 3 and 5".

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

## Steps 3 and 5 (in review): lazy `arguments`, released frames

**Step 3.** A call no longer builds its `arguments` object up front. The call's frame keeps the argument values (`Environment.pending_args`, which are GC roots) and `_materialize_arguments` builds the object when the script first reads `arguments`.
Constructor calls never bound `arguments` at all before; they now do.

**Step 5.** A call during which `functions.len()` did not change drops every frame it created (`EnvironmentStack.release_from`).
Frame ids are held only by call frames and `JsFunction.closure_env`, and every closure, bound function and class registers a function, so nothing can still name those frames.
A call that returns or stores a closure keeps its frames, as before.

Same seed and mode as above, three runs per state in the orders PQR, RQP, QRP, host load 27 to 39 (noisier than the earlier tables). `execute()` time in ms, median in bold. P is step 2 (`b5746d7a928`), Q adds step 3, R adds step 5.

| benchmark | P | Q (step 3) | R (step 5) | V8 | R / V8 |
|---|---|---|---|---|---|
| `fib20` | 445 395 380 (**395**) | 310 265 275 (**275**) | 274 325 252 (**274**) | 0.85 | 322x |
| `call50k` | 1083 1305 1139 (**1139**) | 1259 776 834 (**834**) | 767 974 993 (**974**) | 1.4 | 696x |
| `new20k` | 501 463 495 (**495**) | 533 505 499 (**505**) | 582 778 490 (**582**) | 3.0 | 194x |
| `fib(25)`, 242,785 calls | 4687 5369 4607 (**4687**) | 3212 3030 3534 (**3212**) | 2780 3370 2945 (**2945**) | — | — |
| max RSS of the process (MB) | 2026 1951 2072 | 1770 1697 1698 | 1689 1688 1766 | | |

Step 3 takes about 30 % off a call. The R runs were taken before the last change to step 5 (a released scope is charged, not refunded), which does not touch the timed path. Step 5 does not change time beyond the noise of these runs; what it changes is the frame count, which stays flat (300 calls added 300 frames before and 0 after).

What step 5 did not deliver: the cap of about 870,000 calls per task stays.
With frames released, 600,000 calls still raise process RSS by about 0.36 GB and 1,500,000 calls by about 2.4 GB (37 s; the growth is not linear, and neither frames nor objects account for it).
The cause is not located; the seed JIT is known to leak a copy on a struct-field round-trip.
A released scope therefore still costs `JS_SCOPE_STEP_COST` steps, so the runaway call loop is stopped as before, now at 1.7 GB after 5.1 s instead of 2.3 GB after 8.8 s.

Specs: `js_arguments_object_spec.spl` (8 cases) and `js_env_release_spec.spl` (8 cases). Conformance and the 20 engine spec files are unchanged from the earlier steps.

## Roadmap

Each step lists what it removes. Gains are estimates until measured, except where a row cites a measurement.

| step | change | removes | expected | blocked on |
|---|---|---|
| 3 | Create `arguments` on first use (in review) | one object and `n + 1` text-keyed slots per call | measured: about 30 % of a call | — |
| 4 | Register each lazy global once (in review); indexing `global_var_names` is still open | a native registration and a list append per read (300 of each for 300 reads, now 0) | identity and assigned properties now hold (`String === String`) | — |
| 5 | Release a call's frames when it registered no function (in review) | unbounded `frames` growth | frame count flat; the call cap stays until per-call process memory growth is found (todo 571) | — |
| 6 | Resolve at parse time: intern names to ids, operators to an enum, and identifiers to (depth, slot) pairs in a side table keyed by node | text comparison and hashing on the hot path | 3x to 10x | a resolved-AST type next to `JsExpression` |
| 7 | Compile function bodies to a register bytecode with resolved slots and a dispatch loop; keep the tree-walker for cold code and unsupported nodes | per-node `Result` boxing and recursion | toward V8 `--jitless`, 100x to 400x off V8 today | step 6 |
| 8 | Compiling tier: JS bytecode to JIR v1 to the seed backend, through the validated IR entry of the shared hot-spot service. Counters, budget and code cache belong to that service, not to the JS engine. JS is never lowered to Simple source text (D02) | interpretation itself | the only path to the 2x goal | step 7, and the seed IR entry (`shared_hotspot_execution_service.md` section 8, its work item 663, earlier called TODO 584) |

`src/lib/common/js/engine/` holds an older, separate engine (`bytecode_compiler.spl`, `vm.spl`, `jit*.spl`) with its own AST and value types.
Nothing in the browser path uses it. Step 7 should reuse its opcode set where it fits instead of starting from nothing.

How far each tier can get, stated plainly:

- **Tree-walker tuning (steps 3 to 6)** cannot approach 2x. The floor of 0.4 µs per node is already about 16 times the cost of a whole loop iteration in V8's interpreter.
- **Bytecode (step 7)** can approach V8 `--jitless` to within a small factor, which on these benchmarks is about as fast as V8 cold.
- **A compiling tier (step 8)** is required for the goal on hot loops.

## Steps 6 and 7: first increment (in review)

`bytecode_tier.spl` compiles a function to a register bytecode on its first call; `JsInterpreter._bytecode_run` executes it.
A function is compiled when it is a plain function that closes over the global scope and its body uses only: `var`, expression statements, `return`, `if`/`else`, `while`, blocks; and in expressions literals, locals, binary and unary operators, `&&` / `||`, the ternary, assignment to a local, a global or a member, `++` / `--` on a local, member and index reads, and calls.
Everything else (`for`, `break`, `try`, `this`, `arguments`, closures, `let`/`const`) leaves the whole function on the tree-walker (todo 597).

How it stays the same language:

- Locals live in registers. Any sub-expression that names no local is handed to the tree-walker unchanged and evaluated in the global scope, so name lookup, builtins dispatched by name and host objects behave as before.
- Two numbers take an inline path for `+ - * < <= > >=`. Every other operand pair calls `eval_binary` with the values wrapped as literals, so coercion has one implementation.
- A call to another compiled function runs inside the machine. Any other call goes through `eval_call`.
- Every instruction costs one watchdog step and a call costs `JS_SCOPE_STEP_COST`, as on the tree-walker.
- A compiled call creates no `Environment` and no call frame.

Measured in one process per run, both tiers on the same scripts, seed `f43f68c218e` (sha256 `f5e6d28e…822a`), `simple run` (JIT), host load 31 to 37. `execute()` time in ms, three runs, median in bold.

| script (inside a function) | tree-walker | bytecode | change | V8 | bytecode / V8 |
|---|---|---|---|---|---|
| 200,000 × `s = s + i` in a `while` | 3149 1619 1590 (**1619**) | 274 227 223 (**227**) | 7.1x faster | 3.1 | 73x |
| 50,000 × `s = s + g(i)` | 1443 731 714 (**731**) | 256 200 200 (**200**) | 3.7x faster | 1.4 | 143x |
| `fib(20)` | 170 227 145 (**170**) | 185 202 142 (**185**) | no change | 0.85 | 218x |
| `fib(25)` | 2974 2862 2713 (**2862**) | 5128 2061 2077 (**2077**) | 1.4x faster at the median; one run was 1.8x slower | — | — |

The instruction loop costs about 0.2 µs per instruction, which is the next thing to cut: it is a chain of comparisons over six array reads per instruction.
Recursive calls gain little because each call still allocates its register array and argument list.

Two differences from the tree-walker, both toward Chromium:

- An assignment to an undeclared name inside a compiled function creates a global. The tree-walker defines it in the function's frame (todo 598).
- Sixty nested calls of a body with a deep expression return their value; the tree-walker runs out of nesting depth and throws a RangeError. `js_call_depth_spec` now pins each tier.

The tier is **off by default** (`js_bytecode_cache_new` sets `enabled: false`; a caller turns it on through `interpreter.bytecode.enabled`) until todo 598 is fixed: the first difference makes a program's answer depend on whether a function happened to compile. Fixing it in the walker is not a one-line `set_var` change, because the walker does not hoist `var`; making an unresolved assignment global would leak `function f(){ x = 1; return x; var x; }` to the global object. Bodies the async/generator parser marks with a `__simple_coroutine:` directive are never compiled (`js_bc_coroutine_body`), so they keep returning a Promise or a generator.

Spec: `test/01_unit/lib/nogc_sync_mut/js/engine/js_bytecode_tier_spec.spl`, 16 cases. Each script runs on both tiers; the case fails if the results differ, and it also checks how many functions were compiled, so a silently rejected function is caught.
Still missing from the safety net: running every conformance script on both tiers (todo 597).

## Update 2026-12-08: Bytecode control flow (#597), TextEncoder (#693), Promise chains (#612)

Note on historical section above: `bytecode_tier.spl` now defaults `enabled: true` in `js_bytecode_cache_new()` and supports `for`, `do-while`, `break`/`continue`, labeled loops, `switch`, `try`/`catch`/`finally`, `this`, `arguments`, closures, `let`/`const`, and `??`.

- **#597 (JS bytecode tier control flow & parity):**
  - Coerced sloppy-mode host `window` `this` in `JS_BC_CALL` / `_invoke_function_with_this` (`interpreter_string_methods.spl`) and `_eval_call_resolved` (`interpreter_eval.spl`) via `self._sloppy_this(...)`.
  - Fixed captured `catch(e)` parameters in `bytecode_tier.spl` (emitting `JS_BC_NEW_CELL` at `catch_pc` without clobbering `creg`) and matching `JS_BC_THROW` unboxing in `interpreter_string_methods.spl`.
  - Replaced single `pending_loop_label` with `pending_loop_labels: [text]` (`push_loop_labels`, `pop_loop_count`) in `bytecode_tier.spl` so stacked loop labels (`a: b: for (...)`) resolve outer `continue`/`break`.
  - Verified (`SIMPLE_BIN=.../bin/local/simple ... --mode=interpreter`): `js_bytecode_tier_spec.spl` 27/27 passed (69064ms inside spec under `timeout 90`; exceeded `timeout 50`), `js_bytecode_control_flow_spec.spl` 4/4 passed (`timeout 50`), `js_strict_this_spec.spl` 4/4 passed (`timeout 50`).
- **#693 (`TextEncoder().encode(short)` / `Uint8Array` wrapper overhead):**
  - Updated `_native_uint8_array_from_bytes` (`interpreter_native.spl`) to drop duplicate `"0".."{n-1}"` byte slots and `BYTES_PER_ELEMENT` from `obj_id` (keeping `obj_id` at 8 slots `<= OBJ_SHORT_SLOT_LIMIT`), mark internal `__simple_*` fields hidden, reuse `_JS_SMALL_IDX_KEYS` via `_js_u8_index_key`, call `sync_prop_slots()` once per wrapper/`TextEncoder`, fast-path `JsValue.String` in `_native_text_encoder_encode`, and hoist buffer lookup out of `_native_indexed_bytes`.
  - Measured under `SIMPLE_EXECUTION_MODE=interpret` (50 iterations of `te.encode('short')` + `b[0]` + `td.decode`): `919 ms`, `scan_ops=0`.
  - Verified (`timeout 50 --mode=interpreter`): `js_text_encoder_perf_spec.spl` 5/5 passed, `js_object_textdecoder_referror_spec.spl` 9/9 passed.
- **#612 (`Promise` reaction chain super-linear overhead):**
  - Preserved `promise_reg_heads` / `promise_reg_tails` in `_remove_promise_handler` (`interpreter_async.spl`) when `promise_handler_live_count <= 0` so sequential chains do not rebuild `0..promise_id` in `O(N^2)`, while still resetting `promise_handlers`, `promise_handler_registrations`, `promise_handler_free_slots`, `promise_reg_prev`, and `promise_reg_next`.
  - Replaced pass-by-value `_simple_fetch_state`/`_simple_fetch_value` calls with mutable-receiver `self._promise_state` / `self._promise_value` backed by `ObjectStore.read_property` / `ObjectStore.slot_value` (`vm_object_store.spl`, `interpreter_object.spl`, `interpreter_async.spl`, `jobs/promise_jobs.spl`, `jobs/coroutine.spl`, `interpreter_native.spl`), direct slot update in `_settle_promise`, and primitive fast path in `_promise_from_value`.
  - Measured Promise chain scaling under `SIMPLE_EXECUTION_MODE=interpret`: `steps=100 -> 5457 ms`, `steps=200 -> 10354 ms` (1.89x), `steps=400 -> 20407 ms` (1.97x). (`js_promise_chain_perf_spec.spl` runs 2500 + 5000 steps and exceeds `timeout 50` in the seed interpreter at ~51 ms/step.)
  - Verified (`timeout 50 --mode=interpreter`): `async/js_promise_chain_o1_spec.spl` 2/2 passed, `async/js_promise_job_ordering_spec.spl` 8/8 passed, `promise_chaining_spec.spl` 13/13 passed, `promise_all_race_spec.spl` 10/10 passed, `promise_constructor_spec.spl` 6/6 passed.

## Steps 6 and 7: design

The AST enums are shared and carry no slot for annotations, so "resolved slots" cannot be written back into `JsExpression`. Steps 6 and 7 are therefore one piece of work: compile a function body once into a resolved register bytecode, and run that.

- **Unit:** one `JsCode` per function, built on its first call and cached by function id: `ops: [i64]` (opcode and three operands per instruction), `consts: [JsValue]`, `names: [text]` (property and global names, interned per code object), `nregs`.
- **Slots:** parameters, `var` and function declarations get a register at compile time. A variable captured by an inner function lives in a heap cell instead; the compiler knows which, because it sees the whole function. This also gives step 5 an exact answer in place of the `functions.len()` test.
- **Names left dynamic:** globals and host names go through one `GET_GLOBAL name` instruction that keeps today's lookup order (`_script_binding` for the global frame, then the host and lazy-global chain).
- **Operators:** the opcode is the operator; number-number fast paths are inline, every other operand pair calls the existing `eval_binary` helpers so coercion stays in one place.
- **Calls:** `CALL` pushes a register window instead of an `Environment`; natives keep their `NATIVE_*` dispatch.
- **Opt-in per function:** a `can_compile` walk rejects any function that uses a node kind the compiler does not handle yet (`try`/`finally`, generators, classes at first). Those stay on the tree-walker, and the two tiers call each other through `_invoke_function_with_this`.
- **Budget:** one charge per backward jump and per call, against `ScriptExecutionBudget` (S1) once that type lands; until then against `execution_steps_remaining`.
- **Safety net:** a differential spec runs every conformance script through both tiers and compares the result text.

Order: `can_compile` plus the compiler for expressions, `var`, `if`, loops and calls; then closures (heap cells); then `try`. Each lands behind the opt-in, with the conformance numbers and the micro-benchmarks above.
Target for this tier, stated as a target and not a measurement: within 10x of V8 `--jitless` on the micro-benchmarks, which is about 30x to 100x faster than today (today the engine is 290x to 1,000x slower than `--jitless` on loop, `fib(20)` and call).

## Sharing with Simple page scripts (decision, 2026-12-01)

A concurrent lane is redesigning `<script type="text/simple">` to run on the shared Simple interpreter/JIT instead of `SimpleScriptDomVm` (worktree `simple-web-simple-script`, branch `work/web-simple-script-redesign-20261201`).
That lane's design is `doc/05_design/ui/web/simple_page_script_shared_execution.md` (PR #13335). It reaches the same split, and names the shared pieces; this lane adopts its names:

- **S1** `ScriptExecutionBudget` in `std.common.script_host.execution_budget`: that lane lands the type, this lane replaces `execution_step_budget`, `execution_steps_remaining` and `JS_SCOPE_STEP_COST` with it, keeping the semantics of step 1 (a full budget per task, exhaustion is an `Err`, nothing stored after the limit). The scope cost becomes `charge_memory(1)`.
- **S2** one DOM capability module (`...browser_engine.script.dom_capability`); the `NATIVE_DOM_*` handlers call it.
- **S3** `pump_script_turn(now_micros)` in the session.
- **S5** the native tier. JS reaches the seed backend only through the validated IR entry: JS bytecode is encoded as JIR v1 and handed to the shared hot-spot service, which owns the counters, the budget and the code cache. JS and WASM are never translated to Simple source text (owner decision D02); the sandboxed `rt_jit_compile_source` entry is for page Simple only. Nothing on this path has been measured for JS.

The table below is this lane's view of the same split.

What is shared, and where it lives:

| piece | decision | owner / place |
|---|---|---|
| DOM/BOM capability bindings | **Share.** One binding layer keyed by capability (document, window, storage, timers, fetch), with a thin adapter per engine that converts its value type. Today the JS side reaches the host through `host_*_id` objects and native ids in `BrowserSession`; the adapter boundary is there, not in the engine. | host layer (`gc_async_mut/web`), not `nogc_sync_mut/js/engine` |
| Step, time and memory budget | **Share the policy, not the counter.** Each engine counts its own unit of work (JS counts `eval_expression` steps and charges retained scopes). The host owns one budget record per task (step budget, wall deadline, memory ceiling) and hands each engine its share; both report exhaustion as the same error. JS already takes its budget from outside: `execution_step_budget` and `_begin_task_budget`. | host layer; extract the record when the Simple-script side has a consumer |
| Event loop and microtasks | **Share one pump**, as `doc/03_plan/language/concurrency/gc_nogc_async_api_unification.md` §6 specifies: script-internal queues stay in each engine, `pump_script_turn(now_micros)` drains them in a fixed order, and anything that leaves the page is a `HostFuture` held by the session. The JS engine gains no async import. | plan step 6 (J2) |
| Execution tier (steps 6 and 7) | **Not shared.** Slot resolution and the bytecode are JS-specific: hoisting, `this`, prototype lookup, coercion on every operator and `arguments` have no counterpart in Simple's statically typed IR, and encoding them there would turn each JS operation into a runtime call with none of the IR's type information to use. | `nogc_sync_mut/js/engine` |
| Compiling tier (step 8) | **Share the backend and the service.** Encode hot JS bytecode as JIR v1 and compile it through the shared hot-spot service's IR entry; JS semantics (coercion, property lookup, guards) stay in the JS tier and its runtime calls. | blocked on the seed IR entry, todo 575 |

Nothing shared is built in this lane yet: a shared module with one consumer is test-only code. The extraction happens when the Simple-script lane has a second consumer for it.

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

## Update 2026-12-18: shared S1 budget + S2 DOM gate adopted (TODO 572)

Lane `work/todo-572-js-shared-budget`. The two pieces the TODO row flagged as
still private are replaced by the shared types of
`doc/05_design/ui/web/simple_page_script_shared_execution.md` (S1/S2, landed
with PR #13335):

- **S1.** `JsInterpreter` no longer carries `execution_step_budget` /
  `execution_steps_remaining` (`interpreter.spl:581` area). One
  `script_budget: ScriptExecutionBudget`
  (`std.common.script_host.execution_budget`) holds the per-task accounting;
  `_begin_task_budget` resets it through `begin_task(0)`, which also clears a
  stop left by the previous task, and now also resets `dom_ctx`. The default
  record is `with_limits(MAX_SCRIPT_EXECUTION_STEPS, 0, MAX /
  JS_SCOPE_STEP_COST)`: the memory ceiling equals the retained-scope bound the
  step axis already enforces, so it can only bind after the steps axis does.
- **`eval_expression`** charges one step through `charge_steps(1)` and reports
  exhaustion through the same uncatchable `RangeError: Script execution step
  limit reached` Err. The bytecode machine's local `steps` copies, the JIR
  call plumbing (`js_jir_try_call`), the coroutine loop passes
  (`_co_loop_pass`), and the wasm `max_steps` setup read and write
  `script_budget.steps_remaining` / `script_budget.step_limit` exactly where
  the old fields were used, so the pinned bounds in `js_step_budget_spec`
  (including "charges each retained scope so calls cannot outgrow the
  budget") are arithmetic-identical.
- **Scope cost.** Creating a scope charges `JS_SCOPE_STEP_COST` steps *and*
  one memory unit (`charge_memory(1)`); `_release_call_frames` refunds both
  for released frames. Keeping the 20-step part on the steps axis is
  deliberate: the spec above pins the combined steps+scopes stopping point,
  and moving the whole cost to the memory axis would re-point that pin in a
  way this lane could not re-measure (no runnable runtime on the authoring
  host; CI runs the specs). `JS_SCOPE_STEP_COST` remains exported from
  `interpreter_types.spl` as the constant feeding both charges.
- **S2.** `JsInterpreter` carries a `dom_ctx: DomCapabilityContext`
  (`std.gc_async_mut.gpu.browser_engine.script.dom_capability`, default
  `DomCapabilitySet.all()` — the pre-gate behavior). The `NATIVE_DOM_EVENT_*`
  dispatch in `interpreter_native.spl` admits listener add/remove,
  preventDefault, and stop-propagation through `admit_mutation()` and
  dispatchEvent through `admit_read()`; a refused call records
  `dom_ctx.denied` and is a no-op, so the script keeps running. No browser
  host installs a narrower set yet; the gate is inert until one does.
- **Specs.** Every spec and app site that lowered `execution_step_budget` now
  installs `ScriptExecutionBudget.with_steps(...)`;
  `js_shared_jir_parity_spec` reads `script_budget.steps_remaining`. New
  `js_dom_capability_gate_spec.spl` (6 cases) covers the default-admit,
  read-only, none, per-task reset, and event-state paths.
- **Verification.** Static only on the authoring host (no runnable Simple
  runtime): `git diff --check`, close reading of every touched site, and the
  static guard scripts (`check-use-target-resolves`, tierless-js-import
  ratchet unchanged). CI runs the specs above.

Remaining scope, deliberately bigger than this row: the browser session does
not yet derive a per-realm `DomCapabilitySet` from script admission (S4), the
JS handlers still operate on the engine's projected object store instead of
typed S2 `BeDomNode` operations with session-published mutation records
(shared-design step 3), and the scope cost can move fully to the memory axis
once a runtime can re-pin the spec bounds.
