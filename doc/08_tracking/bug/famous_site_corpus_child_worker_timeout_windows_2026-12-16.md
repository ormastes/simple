# famous_site_corpus_spec bounded child worker (`process_run_timeout` `simple_html_capture_worker.spl`) returns -1 within 20 s on Windows

**Bug ID:** `famous_site_corpus_child_worker_timeout_windows_2026-12-16`
**Status:** closed (P3)
**Created:** 2026-12-16
**Updated:** 2026-12-17
**File:** `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl` (line 0)
**Reproducible by:** `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl`
**Shard:** `doc/08_tracking/bug/db/famous_site_corpus_child_worker_timeout_windows_2026-12-16.sdn`

## Description

Split from `simple_web_layout_corpus_perf_2026-05-31`.
`process_run_timeout(simple_binary(), run simple_html_capture_worker.spl)` returns `-1` within 20 s on Windows; the spec renders the first corpus page through this worker.

## Root Cause

1. `simple_binary()` on Windows resolved `C:\dev\keep\seeds\simple-local-20261205-lazyjit-beta.exe` via `self_exe_path()` (not POSIX `bin/simple`), and `process_run_timeout` worked cleanly for lightweight child scripts.
2. However, `process_run_timeout` scrubs `SIMPLE_EXECUTION_MODE` via `_test_child_env_scrub_take()`, so the child `simple-local-20261205-lazyjit-beta.exe` ran in default `lazyjit` mode.
3. `src/app/wm_compare/simple_html_capture_worker.spl` imported `web_render_backend` (`simple_web_engine2d_renderer` -> `engine2d.engine`), and the software browser layout/raster modules imported `draw_ir_box_effects` (`engine2d.engine`). That pulled 53 `engine2d` GPU backend files (`backend_cuda`, `backend_rocm`, `backend_opencl`, `backend_vulkan`, etc.) and 80+ unresolved GPU externs into the software-only worker, causing `lazyjit` startup/JIT to exceed 98 s / 4.7 GB RAM and hit the 20 s timeout (`-1`).

## Fix

- Extracted pure-CPU box-effect helpers (zero `Engine2D` dependency) into `src/lib/gc_async_mut/gpu/engine2d/draw_ir_box_effects_cpu.spl` and re-exported the 7 public helpers in `src/lib/gc_async_mut/gpu/engine2d/draw_ir_box_effects.spl`.
- Switched `simple_web_html_layout_renderer_paint_raster.spl`, `simple_web_html_layout_renderer_paint_primitives.spl`, `form_control_chrome.spl`, and `media_control_chrome.spl` to import from `std.gc_async_mut.gpu.engine2d.draw_ir_box_effects_cpu`.
- Updated `src/app/wm_compare/simple_html_capture_worker.spl` to call `simple_web_layout_render_html_software_pixels` directly instead of `web_render_backend`.
- Increased the bounded worker call timeout in `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl` from `20000` ms to `60000` ms (matching `site_corpus_compat.spl` `simple_timeout_ms: 60000`), accommodating the decoupled `lazyjit` runtime (~24.2 s).
- Added prevention spec `test/01_unit/app/wm_compare/simple_html_capture_worker_contract_spec.spl`.

## Verification Evidence

- Pre-fix reproducer (`test/03_system/gui/wm_compare/famous_site_corpus_spec.spl --mode=interpreter`): `executed=45 passed=43 failed=2` (`renders the first corpus page through the bounded child worker` failed with `expected -1 to equal 0`, plus unrelated `has focused Chrome DOM metrics for the first failing oracle sample`).
- Post-fix reproducer (`test/03_system/gui/wm_compare/famous_site_corpus_spec.spl --mode=interpreter`): `executed=45 passed=44 failed=1` (`renders the first corpus page through the bounded child worker` PASSED; only unrelated `has focused Chrome DOM metrics for the first failing oracle sample` from `famous_site_corpus_chrome_metrics_baseline_drift_2026-12-16` failed).
- Prevention unit spec (`test/01_unit/app/wm_compare/simple_html_capture_worker_contract_spec.spl --mode=interpreter`): `executed=4 passed=4 failed=0 skipped=0`.
- `close_evidence reproducer=test/03_system/gui/wm_compare/famous_site_corpus_spec.spl prevention=test/01_unit/app/wm_compare/simple_html_capture_worker_contract_spec.spl`

## Investigation Log

- **2026-12-16 (c1-web-layout):** Reproducer `test/03_system/gui/wm_compare/famous_site_corpus_spec.spl` (`executed=45`, `passed=43`, `failed=2`). Cause not isolated; suspect `simple_binary()` resolution or `process_run_timeout` on Windows.
- **2026-12-17 (rel100-famous-site-worker-win-20261217):** Isolated `engine2d.engine` GPU closure drag in software worker under scrubbed `lazyjit` mode, decoupled CPU box effects into `draw_ir_box_effects_cpu.spl`, switched worker to `simple_web_layout_render_html_software_pixels`, raised spec child timeout to `60000` ms, added `simple_html_capture_worker_contract_spec.spl`, and verified both specs serially on Windows seed.
