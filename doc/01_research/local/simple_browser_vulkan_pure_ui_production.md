# Local Research — Simple Browser Vulkan Production, Pure-Simple Studio UI & Headless Agent CLI

**Branch:** `release/1.0.0`
**Related Plans:**
- `doc/03_plan/ui/web_browser/simple_browser_vulkan_production_and_live_site_qual_plan_2026-12-14.md`
- `doc/03_plan/ui/web_browser/simple_browser_phase3_bug_and_verification_todo_closure_plan_2026-12-14.md`

## 1. Inspected Entrypoints & Modules

| Module | Owner Scope | Verified Behavior / Gap Closed in Waves 1-3 |
|---|---|---|
| `src/lib/common/encoding/sfnt.spl` | Shared font parser | Zero-copy `.ttc` TrueType Collection unpacking + OpenType CFF (`OTTO`/`CFF `) Type-2 charstring Hangul glyph decoder (`SFNT_KIND_TTC`, `SFNT_KIND_CFF`). |
| `src/lib/common/encoding/text_search_bmh.spl` | Shared UTF-8 search | Boyer-Moore-Horspool UTF-8 search used by `Ctrl+F` find bar (`browser_tabs_and_find.spl`). |
| `src/lib/nogc_sync_mut/ui/studio_chrome_primitives.spl` | Pure-Simple Studio UI | Patent-clean geometric `─ □ ×` window capsules across BOTH Aqua (`r=7` + satin border) and Liquid (`r=10` glass) families, tabs, address bar, find bar, bookmark pill pixel elision, and `liquid_showcase` reuse. |
| `src/lib/nogc_sync_mut/ui/studio_icon_renderer.spl` | Shared Studio Vector Icons | Crisp 1px geometric vector icon family (`back`, `forward`, `reload`, `stop`, `home`, `lock`, `star`, `plus`, `close`, `search`, `globe`, `chevron_*`). |
| `src/lib/nogc_sync_mut/ui/studio_font_kit.spl` | Studio Multi-Script Fonts | Resolves `NotoSansCJK-Bold.ttc` / `NotoSansCJK-Regular.ttc` for CJK/Hangul labels and fallback glyphs. |
| `src/app/browser/navigation_controller.spl` | B1/B2 Controller | Enforces `simple://home|http://|https://`, TLS credential guard, plus history `scroll_y` and per-index form value preservation across `go_back` / `go_forward`. |
| `src/app/browser/interactive_shell.spl` | B1 Shell Compositor | Composits Studio chrome + scrolled Engine2D Vulkan/CPU page with 4-tier provenance (`software`, `cpu_paint_vulkan_present`, `gpu_paint_diag_readback`, `gpu_paint_direct_present`) and `BrowserChromeLayout` single truth for paint and hit-testing. |
| `src/app/browser/service/agent_steps_runner.spl` | Headless Agent CLI | `simple browser run-steps` executes SDN action scripts headlessly with SDN default output, `--format=json`, `[REDACTED]` scrubbing, and `EXTERNAL_BLOCK` challenge halts. |
| `src/app/browser_qual/vulkan_live_qual_gate.spl` | Qualification Gate | Enforces Dec-14 15-market 1,600-slot ledger, 25-fixture SHA-256 CAS pilot manifest, hardware Vulkan 4-tier release rules, and all 9 Section 6.5 negative controls. |
| `src/app/browser/browser_shell_panels.spl` | Stream A Panels | Address autocomplete, UTF-8 history ledger SDN, download manager with traversal sanitization & SHA-256 check, 6-category error classifier, and tab crash recovery SDN. |
| `src/app/browser/vulkan_delivery_telemetry.spl` | Stream E Vulkan Telemetry | 4K bandwidth & paint/upload/readback telemetry, `64x64` dirty tile damage grid, UHD 60/120 Hz & monotonicity gate (TODO 1436), and swapchain/device-loss epoch recovery. |
| `src/app/browser/resource_loading_and_storage.spl` | Stream F Loading & Storage | Subresource milestone graph (`nosniff`, SRI, classic/defer/module ordering), HTTP cache/ETag/offline/epoch cancellation, and origin-partitioned cookie & Web Storage vault. |
| `src/app/browser_qual/paired_chrome_rank_and_render_credit.spl` | Stream G & B6 Credit | 1,600-slot ranking importer (rejects DNS substitution/tail fabrication), alternating Chrome `(region, origin)` sharder, §6 evidence scrubber/reducer, and DrawIR render-credit oracle (TODO 1340). |
| `src/app/browser/live_runtime_coordinator.spl` | W5 Runtime Coordinator | Wires `browser_shell_panels`, `vulkan_delivery_telemetry`, and `resource_loading_and_storage`, hardens XSS-safe `browser_error_page_html`, and exposes 8 runtime verbs in `agent_steps_runner`. |
| `src/app/browser_qual/css_layout_invalidation_and_geometry.spl` | W5 CSS Invalidation | Style write batching + observable-read flush (TODO 715), live `render_html_to_pixel_array` parity & negative `z-index` pixels, `<= 1px` box/hit-target gate, and 7-script SFNT widths. |
| `src/app/browser_qual/js_event_loop_and_input_conformance.spl` | W5 JS Loop & Input | Task/Microtask/MO/rAF/Paint scheduling + starvation guard, transformed hit routing, Shadow DOM dispatch, Hangul IME composition guard, live JS checks, and 5 §5 repo/framework family proofs. |
| `src/app/browser_qual/aqua_contact_sheet_and_a11y_audit.spl` + `src/app/liquid_showcase/theme_scale_matrix.spl` | W5 Aqua & Showcase | `100/125/150/200%` DPI chrome/hit parity, 8x5 WCAG 2.1 matrix, i18n RTL/CJK/DE checks, 11-scene Engine2D contact sheets, 7-theme showcase cycling, and 46-app/17-action icon catalog audit. |
| `src/app/browser/interactive_shell.spl` + `src/app/browser/bounded_byte_lru_cache.spl` | W6 Live Wiring & Cache | Embeds `LiveBrowserRuntimeCoordinator` inside `BrowserShellSession` (autocomplete, history visit, crash recovery SDN, Vulkan frame telemetry binding) and shares `BoundedByteLruCache` BMH catalog search with `liquid_showcase`. |
| `src/app/browser_qual/rendered_theme_and_icon_proof.spl` + `phase_three_backlog_screener.spl` | W6/W7 Visual PNGs & Screener | Renders 7 Pure-Simple PNG proofs (`aqua_light`, `aqua_dark`, `liquid_light`, `liquid_dark`, `liquid_dark_vulkan` at `640x400`, `browser_studio_icons_ladder.png` at `640x240`, plus `browser_vulkan_cpu_chrome_compare.png`), fixes `aqua_*` window capsules in `studio_chrome_primitives.spl`, and codifies the 41+2+47 Phase 3 backlog screener & §9/§10 tracking closure gate. |
| `src/lib/common/ui/compare_view.spl` + `src/app/browser/vulkan_cpu_chrome_bench.spl` + `src/app/browser_qual/physical_vulkan_and_chrome_live_qual.spl` | W7 Physical Vulkan & Chrome 159 | Fixes `Length.value` `to_i32()` narrowing in `compare_view.spl` (restoring `scripts/check/browser_vulkan_evidence.spl`), auto-discovers Chrome 159 on Linux/macOS/Windows, computes honest `bytes_readback` in `interactive_shell.spl`, and runs live `NVIDIA GB10` physical Vulkan vs CPU vs Chrome 159 paired parity checks. |
| `src/app/browser_qual/wpt_ecma_and_country_suite.spl` | W7 WPT, ECMA & 15-Country Suite | Executes 8 pinned WPT cases (with honest `unsupported` feature accounting for `Worker`), 8 ECMA/event-loop/IME cases, the 15-market 25-fixture SHA-256 CAS corpus, 5 §5 repo families, and the Korean vertical search + `go_back()` milestone on `BrowserShellSession`. |

## 2. Boundary Constraints

1. **`CLI_MAIN_CLOSURE_CEILING = 1669` (`slim_core_closure_ratchet_spec.spl`):** `src/app/cli/browser.spl` MUST NOT import `BrowserSession` or `agent_steps_runner`; it delegates `run-steps` to `src/app/browser/main.spl` through `app.io.process_ops.{process_run_timeout}`.
2. **Offscreen vs OS Window Honesty:** Headless `run-steps` reports `presentation_mode: "headless_offscreen"` and `counts_toward_window_release: false`.
3. **Dec-08 Preservation:** `config/ui/browser_production_compat_policy_v1.sdn` and `config/ui/browser_m0_corpus_manifest_v1.sdn` remain unchanged.
