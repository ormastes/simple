# Local Research — Simple Browser Production & Web Compatibility (Carbon Audit)

**Date:** 2026-12-08 (KST)
**Audited Base:** `origin/release/1.0.0` at `4c18dc23bdb810be53741108371de651e0ec125f`
**Proposal Under Audit:** [simple_browser_production_and_web_compatibility_plan_2026-12-08.md](../../03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_plan_2026-12-08.md)

---

## 1. Existing Browser Shell, Session, Engine, and Service Owners

| Layer / Module | Verified Path on `release/1.0.0` | Verified Capability & Constraints |
|---|---|---|
| Browser App Shell | `src/app/browser/` (`main.spl`, `gui_window.spl`, `navigation_controller.spl`, `interactive_shell.spl`, `render_adapter.spl`, `render_lane.spl`, `page_loader.spl`, `subresource_pump.spl`, `bookmark_store.spl`, `https_credential_guard.spl`, `sandbox_*.spl`, `vulkan_cpu_chrome_bench.spl`) | `gui_window.spl` is strictly isolated from `browser_engine` / `web` imports to prevent whole-module JIT lowering fallback (`gui_window_caller_frame_silent_interp_fallback_2026-08-06.md`). `bookmark_store.spl` uses atomic temp+rename SDN persistence with fail-closed corruption checks. |
| Browser Service Broker (Dec 7-8) | `src/app/browser/service/` (`broker.spl`, `ipc_auth.spl`, `transport.spl`, `session_adapter.spl`, `cli_access.spl`, `cli_dispatch.spl`, `types.spl`, `mod.spl`) | Already implements `BrowserProfilePartition`, `BrowserTabState`, `BrowserGrant`, `BrowserControlLease`, `BrowserViewAttachment`, `BrowserActionReceipt` (`applied`/`rejected`/`uncertain`), and `common.ui.access_browser` redaction/semantic diff. |
| Browser Session & DOM State | `src/lib/gc_async_mut/web/` (`browser_session.spl`, `browser_session_url.spl`, `browser_session_context.spl`, `browser_session_cookies.spl`, `browser_session_form.spl`, `browser_session_html.spl`, `browser_session_limits.spl`, `browser_session_loading.spl`, `browser_session_modules.spl`, `browser_session_runtime.spl`, `browser_session_storage.spl`, `browser_session_ui_access.spl`, `simple_browser_page.spl`) | Owns tab/navigation state, strict URL scheme allowlist (`simple://home`, `http://`, `https://`), transaction rollback on CSP/script failure, and `UiAccessSnapshot` emission. |
| Browser Engine & Rendering | `src/lib/gc_async_mut/gpu/browser_engine/` (`simple_web_html_layout_renderer*.spl`, `simple_web_html_layout_renderer_paint_tiles.spl`, `simple_web_html_layout_renderer_paint_tiles_gpu.spl`, `dom_identity_index.spl`, `net/tls.spl`, `net/fetch.spl`, `origin_policy.spl`, `cookie_policy.spl`, `cors.spl`, `permission_policy.spl`, `script/`) | `PERF-Q5C` (`#15148`) landed fixed 256px `TileGrid` / CSR `TileBins`, backward `tile_occluder_slot`, retained `TileLanePlan` + `TileLaneFrame` (`readback_frame=false`), and honest `device_readback` provenance. `tls.spl` enforces `verify_peer == true` and `Tls12`/`Tls13` (`enable_x25519_mlkem768`). `dom_identity_index.spl` supports incremental duplicate-ID promotion and independent topology/attr/text/style revisions. |
| JS & Shared Execution | `src/lib/nogc_sync_mut/js/engine/` (`js_jir_lower.spl`, `interpreter.spl`, `vm_object_store.spl`, `runtime.spl`), `src/lib/common/exec_contract/` (7 files) | `vm_object_store.spl` implements hidden-class shapes and 2-way/4-way PIC (`#14156`), while `js_jir_lower.spl` still rejects object opcodes and `uses_this`. `runtime.spl` carries a 109-line `_eval_browser_host_fast_path` literal shortcut trap (`simple_web_shared_execution` `D14`). `exec_contract/` is capped at `<= 10` files and pins `D01-D14`, `TODO 581-584` (sandboxed JIT & IR entry), and `TODO 660-666`. |

---

## 2. Existing Chrome Comparison, Compositing, and Qualification Harnesses

- **Static Catalog Differ:** `scripts/check/check-chrome-catalog-pixel-diff.shs` drives Chrome `--headless=new` (`--disable-prefer-compositing-to-lcd-text`) vs `examples/06_io/ui/web_render_page_ppm.spl` with per-host baseline ratchets (`+max(0.02, 5% of row)`).
- **Event & Animation SSpec:** `test/03_system/app/simple_web/feature/chrome_event_animation_gpu_compare_spec.spl` drives Electron/Blink at `0, 150, 300, 500 ms` (`Web Animations pause + seek`) across `software`, `vulkan`, and `cuda` lanes (`device_readback` + `0 px` vs software oracle + `near12` baseline). Requires Electron + X display (`DISPLAY`).
- **Compositing Diagnostics (`tools/composite_diff/CONTRACT.md`):** Documents two structural gaps on `release/1.0.0`:
  1. `no-layerization`: `src/lib/cc/entity/layer.spl` (`Layer` / `LayerTreeHost`) exists but is unwired in `browser_engine/**`; `DrawIrComposition` emits a single `html-layout-0` batch.
  2. `trigger-property-absent`: `transform`, `position`, `opacity`, and `overflow-x/y` do not reach Simple's DrawIR `triggers` output.
- **132-Site Corpus Compat Gate (`doc/03_plan/ui/web_browser/simple_web_renderer_chrome_compat_corpus.md`):** `verify_famous_site_corpus_completion.js` checks 132 fixture-oracle passes, while `--production-renderer` explicitly diverges (`site_0_google` `differentPixels: 2717`) and must remain separated from production compatibility claims.
- **4-Tier 4K Tile Qualification (`doc/09_report/perf/web_render_4tier_vs_chrome_2026-12-07.md`):** Native ARM64 NEON (`1.409-2.980 ms` p50) and GB10 CUDA offloaded retained (`0.411-0.720 ms` p50, `0/135` and `0/210` FNV-1a tile mismatches) qualify raw DrawIR tile rasterization at `3840x2160`, while noting layout+DrawIR interpreter costs (`16.3-62.1 ms`) and missing SVG/gradient/shadow/backdrop-filter parity.

---

## 3. Carbon Structural & Policy Constraints on `release/1.0.0`

1. **Carbon 16-Pack Graph (`config/build/carbon_lib_packs.sdn`):** Browser engine and session live in `simple_gc_async_mut` (`1.2.0`), JS engine in `simple_nogc_sync_mut` (`1.7.0`), shared contracts in `simple_common` (`1.9.0`). Body-only refactors keep `RELINK_ONLY` (`build-carbon-libs.shs --check-versions`); public signature additions in `src/lib/*` require a semver bump.
2. **Shipped Compute Policy (`config/tools/compute_policy_tools.sdn` & `spm_org_app_simd_gpu_policy_acceptance_spec.spl`):** All 23 cataloged tools default to `simd_default: true`, `gpu_offload_default: false`, `gpu_first_select_prompt: true` (`0 ms` non-blocking in non-TTY / `CI=true`). Scenario 1 of `spm_org_app_simd_gpu_policy_acceptance_spec.spl` asserts `count == 23`; therefore adding `simple_browser` (#24) must happen in lockstep with that spec during `BPWC-W1` packaging.
3. **Slim-Core Closure Ratchet (`test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`):** `CLI_MAIN_CLOSURE_CEILING = 1669` on `src/app/cli/main.spl`. Browser qualification harnesses (`WPT`, `Test262`, `WARC`, `CDP`, `Speedometer`) must stay outside `src/app/cli/main.spl` closure (`0` closure growth).
4. **Repository Tree-Size Gate (`scripts/check/check-tree-size-push.shs`):** Enforces a `±0.15%` per-push file-count band and `90,000..175,000` absolute repo floor/ceiling (`CFG_ABS_MIN=90000`, `CFG_ABS_MAX=175000`; `156,579` tracked entries at base `4c18dc23bdb`). Storing 30,000 WARC/PNG artifacts in git is impossible and must route through external content-addressed CAS storage with sealed in-repo SDN index manifests.
5. **Nominal API & Env/Runtime Guards:** `scripts/check/check-primitive-api-added.shs` blocks unannotated bare primitives in new `pub` APIs under `src/**/*.spl`; `scripts/audit/direct-env-runtime-guard.shs` forbids direct `rt_env_*` / `rt_process_*` calls outside allowlisted owners.
