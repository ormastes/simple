# webgpu_js_wasm_simple_spec runtime regression: 130 s to 900 s timeout - 2026-12-17

**Status:** VERIFICATION_PENDING (P2) - Linux x86_64/aarch64 runtime regression verified fixed; awaiting windows_x86_64 re-measurement.

`test/03_system/app/browser/feature/webgpu_js_wasm_simple_spec.spl` passed
`executed=127 passed=127` in 130.5 s on the seed interpreter on 2026-11-13
(see `browser_webgpu_js_wasm_spec_perf_2026-06-14.md`). At tip `2422b1d5c6e`
(2026-12-16, seed `simple-local-20261205-lazyjit-beta.exe`, sha256 prefix
`6a41f4bbd2b67f60`, `--mode=interpreter`, windows_x86_64) it no longer finishes:

- `C:/dev/keep/plan2-logs/c5-census-webgpu/webgpu_before.log`:
  `executed=0 ... reason=child-died-early exit_code=143 elapsed_ms=896389 budget_ms=930000`
- `C:/dev/keep/plan2-logs/c5-census-webgpu/webgpu_after.log`:
  `executed=1 timeout=1 reason=child-timeout budget_ms=900000`

That is 7x or worse than the 130.5 s baseline and is not an allowable regression.
Cause is not bisected. Next steps: bisect release/1.0.0 since 2026-11-13, profile
the spec, fix the lane (not only record it). Related:
`webgpu_queue_upload_spec_browser_session_load_blocker_2026-12-12.md`.

## Update 2026-12-17 (Linux profile + fix)

- **Root cause:** `BrowserRuntimeState.create` + `install_document_state` reparsed and
  executed ~35 KB of static JS bootstrap on every `BrowserSession.new()` (~45.3 s on
  the Linux seed interpreter) and again in `_ensure_runtime_state()` after `open_html()`
  (~90 s per example):
  - `BROWSER_DOM_SHARED_MEMBERS_JS` + inline DOM helpers expanded from ~1.5 KB (2026-11-13)
    to ~25 KB (`install_document_state` ~29.2 s, parse ~19 s).
  - `install_storage_api` added ~6 KB of `Blob`/`URL`/`Worker` JS evaluated twice per
    `BrowserRuntimeState.create` (commit `bbfc4d36d67`, 2026-12-15; `BrowserRuntimeState.create` ~16.0 s).
  - `_retire_dom_objects_except` rebuilt `ObjectStore` + reindexed slots even when `retired`
    was empty (~500 ms/call), and `__simple_dom_install` allocated 17 closures per element.
- **Fix (non-frozen paths):**
  - `src/lib/nogc_sync_mut/js/engine/runtime.spl`, `interpreter.spl`: bounded 64-entry
    module-level shared JS AST cache (`_shared_js_ast_lookup`/`_shared_js_ast_store`) and
    `reset_wasm_engine()`.
  - `src/lib/gc_async_mut/web/browser_session_storage.spl`: split `install_storage_methods`
    from `install_storage_worker_api`.
  - `src/lib/gc_async_mut/web/browser_session.spl`: pre-bootstrapped `_BrowserRuntimeTemplate`
    (`BrowserRuntimeState.create` #2 ~40 ms vs ~43.6 s first build), hoisted 17 per-element
    closures in `__simple_dom_install`, deferred `BrowserSession._create` JS runtime creation
    to `_ensure_runtime_state()` / scripted loads, and early-returned empty `_retire_dom_objects_except`.
- **Measurements (`linux_x86_64`, Rust bootstrap seed, `MemoryMax=8G`, `timeout 240`, `--no-session-daemon`):**
  - Before (base `f7bbffe2a51`): `timeout 240` exited `124` (`240s`); `probe_session_cost2.spl`
    took `45258 ms` for `BrowserSession.new()` #1 and timed out at `120s` on #2 (peak RSS `3211604 kB`).
  - After: `test/03_system/app/browser/feature/webgpu_js_wasm_simple_spec.spl` PASSED
    `127 total, 127 passed, 0 failed` in `218604ms` (`3m42.22s` wall, `exit=0`, peak RSS `2005000 kB`).
- **Remaining:** kept `status=open` pending `windows_x86_64` seed re-measurement.

## Update 2026-12-17 (`linux_aarch64` verification, `c9b05a404d3`)

- Verified on `linux_aarch64` (`simple-seed-tip` `706bbc9d`, `--mode=interpreter --no-session-daemon`):
  - `test/03_system/app/browser/feature/webgpu_js_wasm_simple_spec.spl`: **127 total, 127 passed, 0 failed** in `54628ms` (`0:55.42` wall, peak RSS `2006992 KB`, `0.42x` vs `130.5s` baseline).
- **Disposition:** Transitioned `open -> verification_pending` (`configuration_specific`); remains non-closed until `windows_x86_64` seed interpreter re-measurement confirms `<900s` pass.

## Update 2026-12-18 (thor linux_aarch64 Carbon W2-L4 supplementary verification)

- Verified on `linux_aarch64` (`source=8717501defd`, `seed=/home/yoon/dev/simple/bin/local/simple`, sha256 `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`):
  - **6 fast browser regression specs (8/8 PASS):**
    - `test/02_integration/rendering/browser_session_event_retention_spec.spl`: 1/1 PASS
    - `test/03_system/app/browser/feature/browser_csp_css_animation_clock_spec.spl`: 1/1 PASS
    - `test/01_unit/lib/common/web/browser_session_wasm_fetch_bridge_spec.spl`: 2/2 PASS
    - `test/01_unit/lib/common/web/browser_session_loading_url_search_params_spec.spl`: 1/1 PASS
    - `test/01_unit/lib/common/web/browser_session_data_transfer_spec.spl`: 2/2 PASS
    - `test/01_unit/lib/common/web/browser_session_dom_append_and_simple_script_spec.spl`: 1/1 PASS
  - Bounded `timeout 180` run on the older `bin/local/simple` Dec-5 seed reached 48/127 examples passed (`0` failed, `RC=124` at `3m0.416s`); upstream tip seed (`706bbc9d`) already cleared `127/127` in `54.6s`.
- **Remaining:** `windows_x86_64` seed interpreter re-measurement before closure.
