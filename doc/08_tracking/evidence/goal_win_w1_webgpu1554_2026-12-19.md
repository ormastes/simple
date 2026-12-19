# Goal Win W1 WebGPU / WASM Perf Evidence (`TODO 1554`, 2026-12-19)

- **Lane:** Windows SPipe `/goal` Wave 1 Worker W1-3 (`windows_x86_64`)
- **Todo ID:** `1554`
- **Bug Shard:** `doc/08_tracking/bug/db/webgpu_js_wasm_simple_spec_timeout_regression_2026-12-17.sdn`
- **Related Perf Bug:** `doc/08_tracking/bug/db/browser_webgpu_js_wasm_spec_perf_2026-06-14.sdn` (`execution=native` + `blk_c1_queue_upload_load`, kept `blocked`)
- **Base Commit (`origin/release/1.0.0`):** `d483661683e`
- **Code Commit (`source_sha`):** `cff2987f5207f3d238c969f7685658ee673686e1`
- **Worktree:** `C:\dev\wt-goal-w1-webgpu1554` (`branch: work/goal-win-w1-webgpu1554-20261219`, `SIMPLE_LIB=C:\dev\wt-goal-w1-webgpu1554\src`)
- **Seed Binary:** `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe` (`SHA-256: F9E2A738355CA9EE96F1258F79BC14E3DD7F00A6B8C2A263C7E11F3269FE6273`, `--mode=interpreter`)

## Baseline vs Post-Optimization Measurements (`--mode=interpreter`)

| Spec | Baseline (`origin/release/1.0.0`) | After (`cff2987f5207f3d238c969f7685658ee673686e1`) | Outcome |
|---|---|---|---|
| `test/03_system/app/browser/feature/webgpu_js_wasm_simple_spec.spl` | `213842 ms` (`213.842 s` Win T5) / `316 s` (parallel load) | `88312 ms` (`88.312 s`) via `simple.exe test` | `127/127 PASS` (`exit=0`, `< 180 s`, `< 130.5 s`) |
| `test/01_unit/lib/common/web/browser_session_wasm_fetch_bridge_spec.spl` | `54353 ms` direct / `104182 ms` test runner (`120 s` qsw-w3 timeout) / `118.265 s` (parallel load) | `23882 ms` (`23.882 s`) via `simple.exe test` | `2/2 PASS` (`exit=0`, `<< 120 s`) |
| `test/01_unit/lib/common/web/browser_dom_content_loaded_spec.spl` | `7/7` upstream | `78426 ms` (`78.426 s`) via `simple.exe test` | `8/8 PASS` (`exit=0`, incl. lazy-hydration listener preservation test) |

## Summary of Semantics-Preserving Changes (`cff2987f5207f3d238c969f7685658ee673686e1`)

1. **JS Engine Hot Paths (`src/lib/nogc_sync_mut/js/engine/`):**
   - `vm_object_store.spl`: raised `find_prop_slot` per-object slot-list backward scan cap from `8` to `64` (`OBJ_SHORT_SLOT_LIMIT = 8` preserved for `prop_slot_index` promotion).
   - `interpreter.spl`, `interpreter_object.spl`: O(1) `has_frozen_objects` short-circuit in `_is_object_frozen`; ASCII digit guard (`48..57`) before `key.parse_int()` inside `if self.has_buffer_views:` in `set_object_property`/`get_object_property`.
   - `parser.spl`: fast byte checks (`b == 96 or b == 47`) before `_js_parser_skip_literal_end_d` and `_js_parser_matching_close_d`, `_js_has_rel_keyword` pre-check, skipped `parse_float()` on non-numeric identifiers, removed duplicate `_js_parser_find_function_body_start_d`.
   - `interpreter_native.spl`: direct `hex.byte_at` ASCII arithmetic in `_native_webassembly_hex_byte_at`; clean `[0-9a-f]` fast path and `[text]` `.join("")` in `_native_webassembly_normalize_hex` / `_native_webassembly_payload_hex_from_indexed`; single-pass WASM section/import/export scanner with batched `append_slot` + single `sync_prop_slots()` in `_native_webassembly_attach_section_metadata`, `_native_webassembly_create_module_object`, and `_native_webassembly_memory_from_pages`.
   - `interpreter_eval_member.spl`, `runtime.spl`: added `define_method_on_function` / `_define_method_on_fn` (resolving `_fn_prop_id(fn_id, true)`) and updated `WebAssembly.Module.exports` / `WebAssembly.Module.imports` binding in `browser_session.spl` (fixed 29 pre-existing `WebAssembly.Module.exports`/`imports` failures in `browser_session_fetch_wasm_chain_spec.spl`).

2. **Lazy BrowserSession Hydration & Storage/GPU Template Reuse (`src/lib/gc_async_mut/web/`):**
   - `browser_session.spl`, `browser_session_runtime.spl`: split `_BrowserRuntimeTemplate` (`full_bootstrap`), pre-allocated template `gpu_id` and empty `session_storage_id`/`local_storage_id`, deferred heavy polyfills (`BROWSER_DOM_BOOTSTRAP_STATIC_JS`, `install_storage_worker_api`, `BROWSER_URL_SEARCH_PARAMS_JS`) and `_bind_dom_node` / `BROWSER_DOM_LINK_TREE_JS` behind package-internal `_browser_dom_needs_eager_bind`, `_browser_source_needs_worker_api`, and `_browser_source_needs_dom_bridge` (covering layout readback & `transitionend`/`animationend`, 0 public primitives added).
   - Preserved `dom_callable_listeners` across same-document lazy DOM hydration (`hydrating_same_doc`) without retiring DOM objects or resetting `host_dom_mutation_dirty`, resolved listener `target_route`s, and rebuilt listener buckets.
   - Drained `dom_callable_listener_ops()` in `_dispatch_dom_event_route_full` before deciding whether to hydrate DOM, skipping hydration for events with 0 listeners and no default DOM mutation/focus behavior (such as `DOMContentLoaded` with 0 listeners); ensured `BrowserDomEventExecutor` lazily installs worker APIs for inline `on*` handlers via `_ensure_runtime_worker_api`.
   - Added regression test `"preserves a DOMContentLoaded listener registered before lazy DOM hydration"` in `test/01_unit/lib/common/web/browser_dom_content_loaded_spec.spl`.

## Prior Pre-Rebase Regression Suite (`25261f845adf530bea25edbd1708235e606b54d2`)

Executed prior to the P0-1/P0-2 rebase adjustments on `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe test <spec> --mode=interpreter`:
- `test/01_unit/lib/nogc_sync_mut/js/engine/async/js_promise_chain_perf_spec.spl`: `5/5 PASS` (`113052 ms`)
- `test/02_integration/rendering/browser_session_event_retention_spec.spl`: `1/1 PASS` (`51638 ms`)
- `test/03_system/app/browser/feature/browser_csp_css_animation_clock_spec.spl`: `1/1 PASS` (`31534 ms`)
- `test/01_unit/lib/common/web/browser_session_loading_url_search_params_spec.spl`: `1/1 PASS` (`43895 ms`)
- `test/01_unit/lib/common/web/browser_session_data_transfer_spec.spl`: `2/2 PASS` (`98285 ms`)
- `test/01_unit/lib/common/web/browser_session_dom_append_and_simple_script_spec.spl`: `1/1 PASS` (`144078 ms`)

## Pre-Existing Unrelated Behavior Checked

- `Uint8Array.prototype.some.call(b, (v, i, arr) => ...)` in `browser_session_fetch_wasm_chain_spec.spl` produced identical `arr === b -> false` / `typeof arr.at -> "undefined"` on untouched `origin/release/1.0.0` (`C:\dev\simple\src`).

## Closure Disposition

- `webgpu_js_wasm_simple_spec_timeout_regression_2026-12-17.sdn`: `status` transitioned `verification_pending` -> `closed`, `disposition=fixed`, `blk_win_x86_64_perf_threshold` resolved and removed, `backend, none` removed from `bug_scope_selectors`, `crit_win64_wasm_fetch_bridge` added (`route_ref=win64_seed_interp`), prior `fail` receipt (`qsw_w3_20261218_wasm_fetch_timeout`) superseded and replaced by current-SHA passing receipts `rcpt_win64_webgpu_js_wasm_20261219` (`127/127 PASS`, `88312 ms`) and `rcpt_win64_wasm_fetch_bridge_20261219` (`2/2 PASS`, `23882 ms`).
- `browser_webgpu_js_wasm_spec_perf_2026-06-14.sdn`: kept `status=blocked` (`execution=native` + `blk_c1_queue_upload_load`), investigation log `994` added noting seed interpreter speedup.
