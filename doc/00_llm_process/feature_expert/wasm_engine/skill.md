# wasm_engine (WebAssembly in the Simple browser) Feature Expert

## Role

Own process knowledge for the WebAssembly engine used by the Simple browser's
JS runtime: decoding, compiling and executing `.wasm` modules and bridging them
to the `WebAssembly.*` JS API. Use when work touches
`src/lib/nogc_sync_mut/js/wasm/` or the `_native_webassembly_*` methods in
`src/lib/nogc_sync_mut/js/engine/interpreter_native.spl`.

## Feature Links

- Engine: [`src/lib/nogc_sync_mut/js/wasm/`](../../../../src/lib/nogc_sync_mut/js/wasm/)
  — `wasm_decode` (binary -> flat `[i64]` code with resolved branches),
  `wasm_exec` (frame-stack run loop, status protocol OK/TRAP/HOST_CALL),
  `wasm_numeric*` (i64-slot value semantics, f32 RNE rounding),
  `wasm_engine_store` (per-interpreter cache, JS<->slot conversion),
  `wasm_jir_lower` + `wasm_jir_tier` (hot functions to native through JIR;
  design: `doc/05_design/compiler/jit/shared_hotspot_execution_service.md` §8.7).
- JS bridge hook: `_native_webassembly_engine_call` in `interpreter_native.spl`;
  the legacy hex walker (`_native_webassembly_legacy_i32_result_with_args_at`)
  only runs for modules the engine declines.
- Design + measured roadmap: [`doc/05_design/lib/web/wasm_engine_performance_roadmap.md`](../../../05_design/lib/web/wasm_engine_performance_roadmap.md)
- Specs: `test/01_unit/lib/nogc_sync_mut/js/wasm/wasm_engine_core_spec.spl`
  (V8-oracled), `test/01_unit/lib/common/web/browser_session_wasm_host_spec.spl`
  (JS host surface, must stay 107/107),
  `test/03_system/app/browser/feature/webgpu_js_wasm_simple_spec.spl`.

## Measurements (2026-12-01, seed f43f68c218e sha256 f5e6d28e..., `simple run` JIT)

- Engine: 10-28 ns per executed op (fib 27.5, loops ~11). Legacy walker ~580 ns/op
  and could not run recursion or >10,000 steps at all.
- V8 (node 22) warm: 0.02-0.1 ns/op -> engine is 220-700x slower than optimised
  V8, 9-180x slower than V8's first (Liftoff) call. The 2x target needs native
  code (roadmap step 4).

## Traps (learned the hard way)

- **Oracle with node, not by hand.** Author WAT, assemble with the `wabt` npm
  package in a scratch dir (never commit node scripts), run in node, record the
  results in slot encoding. clang-23 here has no wasm32 target; clang-18
  (`/usr/lib/llvm-18/bin/clang -fuse-ld=/usr/lib/llvm-18/bin/wasm-ld`) does.
- **Whole-program JIT demotion.** One oversized function (`[0u8; 65536]` repeat
  literal -> "Code for function is too large") or a second top-level statement
  makes `simple run` interpret EVERYTHING (~1000x slower). Check for
  `[engine-demotion]` before trusting any timing. Keep cold ops out of `_wasm_run`.
- **Arrays are copied on `var x = obj.field` under the interpreter** (`simple
  test`) but aliased under the JIT. Write every aliased array back
  (`inst.memory = mem`) or specs and benches disagree.
- JS `Number` i64 args/results are lossy until `JsValue` grows a BigInt variant.
- Engine state is keyed by the JS *module* object (legacy contract: tests read
  `runtimeMemoryPages` / `runtimeGlobalValue{n}` on the module); the imports
  object is stored there too (`__simple_wasm_imports`), so a second Instance of
  the same Module shares state. Per-Instance state is still open.
- Imports: `wasm_engine_decode` -> bind imported globals (JS number or a
  `WebAssembly.Global`'s `value`) -> `wasm_engine_link`. Function imports are
  resolved per call by module/field (`wasm_import_of_kind`). Modules with >1
  import are link-checked by the engine decoder; table/memory imports still fail.
- `BrowserSession` specs under `simple test` need
  `use std.gc_async_mut.web.browser_session_loading.*` and
  `..._runtime.*`, or every eval dies with
  `method '_prune_admitted_image_sources_to_resources' not found`.
- JS-API coverage: `wasm_js_api_spec.spl` (green, V8-oracled) and
  `wasm_js_api_pending_spec.spl` (`@tag:in-development`: trap-as-RuntimeError,
  BigInt, SIMD, tail calls, customSections, error classes, validate).
- Native tier: `inst.*` stays the state of record. Anything that writes guest
  memory outside `_wasm_run` must call `mark_dirty` (or `mark_tier_dirty`), or
  native code reads a stale copy. `WasmJirTier.refusal(func)` says why a
  function is still interpreted; `native_entries(func)` counts real entries.
- Native compiling is paid from `WasmCompileBudget`, one per `BrowserSession`
  and never refilled (`wasm-jir-page-budget`). In the seed's `run`, memory is
  never reclaimed, so lowering and encoding must append in place
  (`mut bytes: [u8]`) and keep the operand stack in plain words.
- The tier is closed when the host is interpreted, which includes `simple test`.
  A spec that needs native code uses `WasmJirTier.create(true)` or resets
  `tiers[slot].closed` itself.
- Seeds built before 2027-01-02 read an unbound `spl_bits_to_f64(..)` result as
  an integer under `run` (0.5 + 1.5 gave bits 4886401197650477056).
  `wasm_numeric.spl` binds it to an `f64` first and is right on those seeds too.
