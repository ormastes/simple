# Win TODO T5 WebGPU Perf Evidence (2026-12-18)

- **Lane:** Win TODO T5 WebGPU Perf (`windows_x86_64`)
- **Todo ID:** `1554` (`webgpu_js_wasm_simple_spec_timeout_regression_2026-12-17`)
- **Base Commit (`origin/release/1.0.0`):** `d0816f32fa730b03851892c56c85e3d73c30720b`
- **Worktree:** `C:\dev\wt-wintodo-t5-webgpu` (`SIMPLE_LIB=C:\dev\wt-wintodo-t5-webgpu\src`)

## Measured Binaries

| Binary | Build Commit | SHA-256 | Result |
|---|---|---|---|
| `C:\dev\simple\bin\simple.exe` | `1343b77bbaa783bb426683cbf50eb8654bed251d` (2026-12-05) | `A2E9DD36D0E0F6C2E452FE645C52DA140C3F0EE0725AB19227CF80A027BCA39A` | Parse/semantic fail before running specs (`@representation_boundary` in `src/app/test_runner_new/test_runner_client.spl:9:1`, struct `@allow` in `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer.spl:248:5`) |
| `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe` | `3643a5c531ad38988479da82b235f8fcdf310e7d` (2026-12-10) | `F9E2A738355CA9EE96F1258F79BC14E3DD7F00A6B8C2A263C7E11F3269FE6273` | Executed and passed both specs cleanly |

## Spec Runs (`target/bootstrap/simple.exe`)

1. **`test/03_system/app/browser/feature/webgpu_js_wasm_simple_spec.spl --mode=interpreter`** (300 s timeout cap via `[Diagnostics.Stopwatch]::StartNew()`)
   - **Verdict:** `outcome=OK declared>=127 executed=127 passed=127 failed=0 skipped=0 blocked=0 dropped=0`
   - **Exit Code:** `0` (`WEBGPU_TIMED_OUT=false`)
   - **Elapsed:** `213842 ms` (`213.842 s`)
   - **Receipt:** `rcpt_win64_webgpu_js_wasm_20261218` (`crit_win64_seed`)

2. **`test/01_unit/lib/common/web/browser_session_wasm_fetch_bridge_spec.spl --mode=interpreter`**
   - **Direct `simple.exe <spec>`:** `2 total, 2 passed, 0 failed` in `54353 ms` (`54.353 s`, exit `0`)
   - **`simple_test_runner.exe` (`SIMPLE_BINARY=target/bootstrap/simple.exe`):** `2 total, 2 passed, 0 failed` in `99306 ms` test / `104182 ms` total (exit `0`)
   - **`simple.exe test ... --mode=interpreter`:** `2 total, 2 passed, 0 failed` (exit `0`)

## Root Cause Diagnosis for Remaining Time (`213.842 s` vs `130.5 s` / `<= 180 s`)

- The 900 s timeout regression fixed by PR #18142 (`075ada8fc11`) is confirmed eliminated on `windows_x86_64` (`213.842 s` vs `218.604 s` on `linux_x86_64`).
- Even the 2-test unit spec (`browser_session_wasm_fetch_bridge_spec.spl`) takes `54.353 s` directly in `target/bootstrap/simple.exe`, showing `~54.4 s` of fixed Rust bootstrap seed module-graph loading/compilation overhead (`browser_session`, `skia`, `js`, `wasm`, `compiler.backend.wasm_codegen_adapter`).
- The remaining `~159.5 s` (`~1.25 s` per example across 127 examples, ~113 `BrowserSession` lifecycles + JS/WASM eval) is AST-interpreter execution speed matching `linux_x86_64` (`218.604 s`).
- No surgical browser/WebGPU change can safely drop `213.842 s` below `180 s` without compiler/runtime/warmed-binary speedups (tracked under `todo:1309` / `browser_webgpu_js_wasm_spec_perf_2026-06-14`) or updating the `bin/simple.exe` seed.
- **Closure Disposition:** `NOT_CLOSABLE_YET` against the `<= 180 s` lane threshold (`closable: NO`; `bugs.status` kept `verification_pending`), while `rcpt_win64_webgpu_js_wasm_20261218` (`127/127 PASS`, `213.842 s < 900 s`) is recorded and resealed.
