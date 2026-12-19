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

## Update 2026-12-18 (windows_x86_64 Lane T5 re-measurement)

- **Source:** `d0816f32fa730b03851892c56c85e3d73c30720b` (`origin/release/1.0.0`) with `SIMPLE_LIB=C:\dev\wt-wintodo-t5-webgpu\src`.
- **Stale `bin/simple.exe` (2026-12-05 seed):**
  - Binary: `C:\dev\simple\bin\simple.exe` (`build-commit: 1343b77bbaa783bb426683cbf50eb8654bed251d`, SHA256 `A2E9DD36D0E0F6C2E452FE645C52DA140C3F0EE0725AB19227CF80A027BCA39A`).
  - Failed before running tests: `src/app/test_runner_new/test_runner_client.spl:9:1: unknown decorator @representation_boundary on function cli_arg_count`, and on direct file execution failed at `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer.spl:248:5`.
- **Dec-10 bootstrap seed (`target/bootstrap/simple.exe`):**
  - Binary: `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe` (`build-commit: 3643a5c531ad38988479da82b235f8fcdf310e7d`, SHA256 `F9E2A738355CA9EE96F1258F79BC14E3DD7F00A6B8C2A263C7E11F3269FE6273`).
  - `test/03_system/app/browser/feature/webgpu_js_wasm_simple_spec.spl --mode=interpreter`: **127 total, 127 passed, 0 failed** in **213.842 s (`213842 ms`)** (well below the 300 s cap and 900 s timeout, and matching `linux_x86_64` at `218.604 s`).
  - `test/01_unit/lib/common/web/browser_session_wasm_fetch_bridge_spec.spl --mode=interpreter`: **2 total, 2 passed, 0 failed** (`54353 ms` direct, `104182 ms` via `bin/release/x86_64-pc-windows-msvc/simple_test_runner.exe`).
- **Diagnosis:** The 900 s timeout regression is eliminated on `windows_x86_64`, but `213.842 s` remains above the `<= 180 s` lane threshold and `+64%` over the `130.5 s` baseline (`~54.4 s` Rust seed module-graph loading for `browser_session` + `skia` + `compiler.backend.wasm_codegen_adapter`, plus `~159.5 s` AST-interpreter execution across 127 examples). Kept `status=verification_pending` (`NOT_CLOSABLE_YET` against the `<= 180 s` threshold; `blk_win_x86_64_seed` `<900 s` requirement is satisfied if deferred to `todo:1309` for warmed-binary perf). See `doc/08_tracking/evidence/win_todo_t5_webgpu_2026-12-18.md`.

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`).
- Bounded `120s` run of `test/01_unit/lib/common/web/browser_session_wasm_fetch_bridge_spec.spl` via `simple_test_runner.exe --mode=interpreter` on unoptimized debug tip Rust seed (`f42cbb8e6bfcac00`) hit `TIMEOUT` (`120000 ms`), consistent with the >180s / +64% runtime blocker (`blk_win_x86_64_perf_threshold`). Kept `verification_pending`.

## 2026-12-19 Windows x86_64 Performance Optimization & Closure (`goal-win-w1-webgpu1554`)

- **Code Commit (`source_sha`):** `cff2987f5207f3d238c969f7685658ee673686e1`
- **Seed Binary:** `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe` (`SHA-256: F9E2A738355CA9EE96F1258F79BC14E3DD7F00A6B8C2A263C7E11F3269FE6273`, `--mode=interpreter`)
- **Measurements:**
  - `test/03_system/app/browser/feature/webgpu_js_wasm_simple_spec.spl`: `127/127 PASS` in `88312 ms` (`88.312 s < 180 s`, down from `213.842 s` Win T5 / `316 s` loaded baseline).
  - `test/01_unit/lib/common/web/browser_session_wasm_fetch_bridge_spec.spl`: `2/2 PASS` in `23882 ms` (`23.882 s << 120 s`, down from `54.353 s` direct / `104.182 s` test runner / `120 s` qsw-w3 timeout).
  - `test/01_unit/lib/common/web/browser_dom_content_loaded_spec.spl`: `8/8 PASS` in `78426 ms` (includes same-doc lazy listener preservation test).
- **Evidence:** `doc/08_tracking/evidence/goal_win_w1_webgpu1554_2026-12-19.md`
- **Disposition:** `fixed` (`status: closed`, `blk_win_x86_64_perf_threshold` cleared).
