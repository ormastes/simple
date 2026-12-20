# WebAssembly engine: performance roadmap toward Chromium

Date: 2026-12-01. Lane: `work/wasm-perf-20261201` (base `16ac9bee262`, `release/1.0.0`).
Goal set by the owner: Simple-browser WebAssembly at most 2x slower than Chrome.
This document states how far each step gets, with measurements.

## Where WebAssembly lived before this lane

`src/lib/nogc_sync_mut/js/engine/interpreter_native.spl` (~1150 lines,
`_native_webassembly_function_body_i32_result_with_args_for_module`) executed a
function body by walking the module's **hex text**:

- every opcode/immediate byte was `hex.slice()`'d and mapped through a 16-arm
  `if ch == "0"` chain, and the code section was re-scanned on every call;
- `block`/`if` scanned forward for the matching `end`/`else` at run time;
- linear memory was two parallel lists (`memory_addrs`, `memory_bytes`)
  searched linearly per byte, rebuilt empty on every call;
- i32 only, a hard **10,000-step cap**, **self-recursion rejected**, at most one
  function import, traps returned as strings.

None of the four benchmark kernels below could run on it (all returned the
`-1` "unsupported" sentinel).

## What this lane built (PR 1)

New directory `src/lib/nogc_sync_mut/js/wasm/`:

| file | role |
|---|---|
| `wasm_module.spl` | module model (types, imports, funcs, tables, memory, globals, elem/data, customs) |
| `wasm_decode.spl` | binary decoder + one-pass body compiler to flat `[i64]` code |
| `wasm_exec.spl` | instance, explicit frame stack run loop, bulk-memory/table ops |
| `wasm_numeric.spl` | i32/i64/f32/f64 helpers (bit casts, RNE f64->f32, u64 div, trunc/sat) |
| `wasm_numeric_ops.spl` | cold-path numeric opcodes (floats, conversions, rare int ops) |
| `wasm_engine_store.spl` | per-interpreter instance cache + JS<->slot value conversion |

Design points that carry the speedup:

1. **Decode once.** Bodies compile to `[op, imm...]` arrays. Branches are
   resolved at compile time to `(target pc, arity, frame-relative height)`, so
   `br`/`br_if`/`br_table` are O(arity) with no scanning; `block`/`loop`/`end`
   emit nothing.
2. **One loop, no host recursion.** Calls push `(func, return pc, fp)` on
   frame arrays; locals live in the shared value stack. The stack, code array,
   `pc`, `sp`, `fp` are locals of the loop, written back only on exit.
3. **Uniform i64 slots.** i32 is kept sign-extended, f32/f64 as IEEE bits,
   refs as function index / `-1`. No boxing, no `JsValue` inside the loop.
4. **Dense `[u8]` linear memory**, bounds-checked once per access.
5. **Hot ops inline, cold ops out of line** (`wasm_numeric_ops.spl`) so the
   run loop stays JIT-compilable (the seed JIT rejects oversized functions and
   then demotes the WHOLE program to the tree-walking interpreter — measured
   ~1000x slower; see "Traps" below).

Wired into the JS host with one hook: `_native_webassembly_engine_call` in
`interpreter_native.spl` runs every export through the engine and only falls
back to the legacy walker for modules the engine declines (today: modules with
more than one function import, or any table/memory/global import, which need
the JS-API Instance work of PR 2).

## Measurements

Host: shared x86_64 Linux box. Seed `/home/yoon/.cache/simple-interim-seed/f43f68c218e/simple`,
sha256 `f5e6d28ee6bb6585...`. `simple run` (Cranelift JIT). Kernels: `bench.c`
built with **clang-18** `--target=wasm32 -O2 -nostdlib` (clang-23 on this host
has no wasm32 target). Oracle: node v22.14.0 (V8, the engine inside Chromium).
"ops" = compiled engine ops actually executed (counted with an instrumented
build; `block`/`loop`/`end`/`nop` are not ops).

| kernel | ops/call | Simple engine best of 3 | ns/op | V8 warm best of 20 | V8 cold (1st call) | Simple / V8 warm | Simple / V8 cold |
|---|---|---|---|---|---|---|---|
| fib(25) recursive | 3.31 M | 91.0 ms | 27.5 | 0.31 ms | 9.8 ms | 292x | 9.3x |
| loop_sum(1e6) | 10.5 M | 113.9 ms | 10.8 | 0.51 ms | 1.15 ms | 222x | 99x |
| memcopy(100) 4 KiB x100 | 1.37 M | 14.1 ms | 10.3 | 0.03 ms | 0.30 ms | 466x | 47x |
| matmul(64) i32 | 4.86 M | 53.4 ms | 11.0 | 0.08 ms | 0.29 ms | 693x | 182x |
| loop(1e6) hand-written | 9.0 M | 111.4 ms | 12.4 | 0.26 ms | 1.76 ms | 434x | 63x |

Legacy walker on the same seed, JIT mode, `loop` module (it only fits the
10,000-step cap up to n~1100): n=1000 -> 9,002 ops in 5.23 ms = **~580 ns/op**;
interpreted mode ~58,000 ns/op. fib/loop_sum/memcopy/matmul: **not runnable**
(every call returned the unsupported sentinel).

### Before/after through the JS host path

Same seed (sha256 `f5e6d28ee6bb6585...`), same script calling
`_native_webassembly_module_function_export_i32_result_with_args_at`, base
worktree pinned at `16ac9bee262` vs this lane, run order base,new,new,base:

| call | base (legacy walker) | new (engine) |
|---|---|---|
| loop(1000) | 4.97 ms / 2.19 ms -> 500500 | 0.168 / 0.170 ms -> 500500 |
| loop(1e6) | `-1` (step cap) | 156.0 / 156.1 ms -> 1784293664 |
| fib(25) | `-1` (recursion rejected) | 48.1 / 89.6 ms -> 75025 |
| loop_sum(1e6) | `-1` | 104.4 / 104.5 ms -> -1912149411 |
| memcopy(100) | `-1` | 12.5 / 12.5 ms -> 4950 |
| matmul(64) | `-1` | 48.0 / 48.1 ms -> 1120 |
| max RSS (whole run) | 1.43 / 1.48 GB | 1.52 / 1.52 GB |

All new results equal node's. Spec wall time: `browser_session_wasm_host`
19.5 s -> 12.5 s (107/107 both).

Step 1 therefore moves the per-op cost from ~580 ns to ~10-28 ns (~20-55x) and
makes real compiled C kernels run at all. It is **not** near 2x of Chrome:
V8's optimizing tier runs these loops at 0.02-0.1 ns/op (vectorised /
register-allocated native code). Even V8's baseline tier (Liftoff, the
"cold" column) is 9-180x ahead.

Decode cost: the 1.3 KB bench module decodes + compiles in 0.5 ms.

## Roadmap (with what each step can realistically reach)

| step | what | expected effect | status |
|---|---|---|---|
| 1 | decode-once flat code, frame stack, i64 slots, dense memory | ~580 -> ~11 ns/op; kernels run | **done (PR 1)** |
| 2 | superinstructions + register-ish operands: fuse `local.get a; local.get b; i32.add; local.set c`, `i32.const; i32.add`, compare+`br_if`; cache `local.get` targets | ~2-3x fewer dispatches -> ~4-6 ns/op | todo 723 |
| 3 | word-sized memory: `[i64]` 8-byte cells or native byte buffer extern for aligned i32/i64 load/store (today 4 `to_i64` + shifts per i32 load) | memory kernels ~2x | todo 724 |
| 4 | wasm -> Simple MIR -> Cranelift JIT per function (the seed already JITs Simple via Cranelift); keep the interpreter as tier 0 | the only route into the 1-5x band of V8 Liftoff/TurboFan; needs a runtime code-load API from library code | todo 716 (blocked: no in-process JIT entry for library code) |
| 5 | engine memory as the JS `ArrayBuffer` backing store (today bytes are mirrored per write into a property-keyed JS object) | removes O(bytes written) mirroring per call | todo 717 (JS lane owns ArrayBuffer) |
| 6 | BigInt i64 boundary | correctness, not speed | todo 718 (blocked: `JsValue` has no BigInt variant) |

Honest bottom line: the 2x-of-Chrome target is reachable only with step 4
(native code). Steps 2-3 are expected to bring the interpreter to ~4-6 ns/op,
still ~50-200x behind optimised V8 on tight loops and ~5-30x behind Liftoff.

## Feature coverage (JS API PR 2)

| area | state | spec |
|---|---|---|
| MVP i32/i64/f32/f64, control, calls, call_indirect, memory, tables | done (engine) | `wasm_engine_core_spec` 12/12 |
| multi-value, sign-ext, sat trunc, bulk memory, reference types, mutable globals | done (engine) | core spec |
| several function imports + imported globals (number or `WebAssembly.Global`) | done (PR 2) | `wasm_js_api_spec` 5/5 |
| traps as `WebAssembly.RuntimeError`, CompileError/LinkError classes, `validate` of invalid bytes, `Module.customSections` | open (old contract returns `"wasm-trap:<slug>"` strings, 107-test host spec depends on it) | `wasm_js_api_pending_spec` (in-development) |
| BigInt i64 boundary | blocked, todo 718 | pending spec |
| SIMD128, tail calls, exceptions | not implemented (decoder rejects `0xFD`) | pending spec |
| table/memory imports, per-Instance state | open (per-Instance state: todo 722) | — |

## Traps

- **Whole-program JIT demotion.** If ANY function fails Cranelift compile (e.g.
  "Code for function is too large", triggered by a `[0u8; 65536]` repeat
  literal) or a script has more than one top-level statement, `simple run`
  falls back to the interpreter for the whole program. Benchmarks must print
  no `[engine-demotion]` line. The executor therefore keeps cold ops out of
  `_wasm_run`, and memory is grown with `push`, never a repeat literal.
- **Array value semantics in the interpreter.** `var x = obj.field; x[i] = v`
  mutates a copy under the interpreter (`simple test`), while the JIT aliases.
  Every aliased array in the engine is written back (`inst.memory = mem`).
- `Dict.get` on a class field is O(dict size) on this seed — the engine store
  uses a list with a last-hit cache instead.
