# Architecture — Simple Browser Vulkan Production, Pure-Simple Studio UI & Agent CLI

**Status:** Wave 3 SPipe Architecture
**MDSOC Alignment:** Preserves B1 (Browser Shell & Studio Chrome), B2 (Simple Web Navigation Controller, DOM & Text Search), and B3 (Engine2D Vulkan / Software Compositor & Font Rasterizer), plus isolated `browser_qual` qualification harness.

## 1. Module Graph

```
src/app/cli/browser.spl ──(process_run_timeout: simple run src/app/browser/main.spl run-steps)──> src/app/browser/main.spl
                                                                                                           │
                                                                                                           ▼
src/lib/common/encoding/{sfnt,text_search_bmh}.spl ◄── src/lib/nogc_sync_mut/ui/studio_*.spl ◄── src/app/browser/interactive_shell.spl
                                                                                                           │
                                                                                                           ▼
src/app/browser_qual/vulkan_live_qual_gate.spl ──► config/ui/browser_vulkan_*.sdn             src/app/browser/navigation_controller.spl
```

## 2. Single-Truth Ownership

1. **Chrome Bounds & Input Routing (`browser_tabs_and_find.spl`, `interactive_shell.spl`):** One `BrowserChromeLayout` drives both painted Studio geometry and pointer hit-testing.
2. **History State (`navigation_controller.spl`):** `BrowserSession` remains the DOM/history owner while `BrowserNavigationController` snapshots departing scroll offsets (`history_scroll_*`) and form edits (`history_form_*`) keyed by `(history_index, url)` and restores them on `go_back` / `go_forward`.
3. **Offscreen Agent Automation (`service/agent_steps_runner.spl`):** Drives `BrowserShellSession` headlessly (`presentation_mode: "headless_offscreen"`, `counts_toward_window_release: false`), enforces challenge-DOM `EXTERNAL_BLOCK` halts, and scrubs secrets to `[REDACTED]`.
4. **Qualification Provenance (`browser_qual/vulkan_live_qual_gate.spl`, `paired_chrome_rank_and_render_credit.spl`):** Separates Dec-14 15-market / 1,600-slot / 4-tier GPU hardware qualification, alternating Chrome scheduling, and DrawIR render-credit verification cleanly from Dec-08 `*_v1.sdn` policy specs.
5. **Parallel Streams A/E/F Modular Boundaries:** `browser_shell_panels.spl`, `vulkan_delivery_telemetry.spl`, and `resource_loading_and_storage.spl` live purely under `src/app/browser/` with zero `src/lib/*` edits and zero `src/app/cli/main.spl` closure additions.
6. **Wave 5 Runtime & Sibling App Integration:** `LiveBrowserRuntimeCoordinator` coordinates shell panels, Vulkan recovery/damage, and cache/storage inside `src/app/browser/` (wired into `navigation_controller.spl` and `agent_steps_runner.spl`); CSS invalidation, JS event-loop/input conformance, and Aqua contact-sheet audits stay isolated under `src/app/browser_qual/`, while `src/app/liquid_showcase/theme_scale_matrix.spl` extends sibling `liquid_showcase/main.spl` to 7 Studio themes and 10-point icon catalog checks.
7. **Wave 6 Shell Wiring, Bounded Cache, PNG Proofs & Phase 3 Screener:** `BrowserShellSession` in `interactive_shell.spl` directly owns `runtime_coord: LiveBrowserRuntimeCoordinator`; `bounded_byte_lru_cache.spl` serves both browser caching and `liquid_showcase` BMH catalog lookup; `rendered_theme_and_icon_proof.spl` produces inspectable PNG artifacts under `doc/06_spec/image/...`; and `phase_three_backlog_screener.spl` enforces §9/§10 closure gates read-only without mutating `doc/08_tracking/*`.
8. **Wave 7 Aqua Capsule Compliance, Physical Vulkan + Live Chrome 159 & WPT/ECMA/15-Market Qual:** `studio_chrome_primitives.spl` and `compare_view.spl` receive signature-preserving body-only fixes (`version_bump_required: 0` across all 16 Carbon packs); `interactive_shell.spl` accounts `bytes_readback` accurately; `vulkan_cpu_chrome_bench.spl` and `physical_vulkan_and_chrome_live_qual.spl` pair physical `NVIDIA GB10` Vulkan `device_readback` against headless Chrome 159; and `wpt_ecma_and_country_suite.spl` drives executable WPT/ECMA/15-country suites with explicit `unsupported` accounting.
9. **Wave 8 Tier-4 Direct Present, Persistent Agent Sessions, Jailed Workers & Chrome 159 CDP/M1 Pilot Closure:** `vulkan_direct_present_lane.spl` owns zero-readback `gpu_paint_direct_present` (`engine2d_draw_ir_adv_composition_owner_device_resident_with_images` + `finalize_compute_frame_no_readback()`, `G2` `browser_detect_execution_mode`) while `config/ui/browser_vulkan_live_site_qual_policy.sdn` updates `aqua_*` decor to `satin_capsules`; `cli/browser.spl` unifies with `browser/main.spl` (`0` new `use` imports) and delegates to `persistent_agent_session.spl` + `origin_worker_jail_bridge.spl` (`session`, `attach-window`, cross-origin PID jail, `1500 ms` hang respawn, resize/200%-DPI/device-loss form draft preservation); `browser_session_storage.spl` adds body-only `Blob`/`URL.createObjectURL`/`Worker` (`version_bump_required: 0` vs base); and `src/app/browser_qual/` stays quarantined (`chrome_cdp_perf_and_pilot_ledger.spl`, `carbon_multidpi_contact_sheet_proof.spl`, `wpt_ecma_and_country_suite.spl` `<iframe>` `srcdoc`).
