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
| `src/lib/nogc_sync_mut/ui/studio_chrome_primitives.spl` | Pure-Simple Studio UI | Aqua macOS traffic lights vs Liquid glass capsules, tabs, address bar, find bar, bookmark pill pixel elision, and `liquid_showcase` reuse. |
| `src/lib/nogc_sync_mut/ui/studio_icon_renderer.spl` | Shared Studio Vector Icons | Crisp 1px geometric vector icon family (`back`, `forward`, `reload`, `stop`, `home`, `lock`, `star`, `plus`, `close`, `search`, `globe`, `chevron_*`). |
| `src/lib/nogc_sync_mut/ui/studio_font_kit.spl` | Studio Multi-Script Fonts | Resolves `NotoSansCJK-Bold.ttc` / `NotoSansCJK-Regular.ttc` for CJK/Hangul labels and fallback glyphs. |
| `src/app/browser/navigation_controller.spl` | B1/B2 Controller | Enforces `simple://home|http://|https://`, TLS credential guard, plus history `scroll_y` and per-index form value preservation across `go_back` / `go_forward`. |
| `src/app/browser/interactive_shell.spl` | B1 Shell Compositor | Composits Studio chrome + scrolled Engine2D Vulkan/CPU page with 4-tier provenance (`software`, `cpu_paint_vulkan_present`, `gpu_paint_diag_readback`, `gpu_paint_direct_present`) and `BrowserChromeLayout` single truth for paint and hit-testing. |
| `src/app/browser/service/agent_steps_runner.spl` | Headless Agent CLI | `simple browser run-steps` executes SDN action scripts headlessly with SDN default output, `--format=json`, `[REDACTED]` scrubbing, and `EXTERNAL_BLOCK` challenge halts. |
| `src/app/browser_qual/vulkan_live_qual_gate.spl` | Qualification Gate | Enforces Dec-14 15-market 1,600-slot ledger, 25-fixture SHA-256 CAS pilot manifest, hardware Vulkan 4-tier release rules, and all 9 Section 6.5 negative controls. |

## 2. Boundary Constraints

1. **`CLI_MAIN_CLOSURE_CEILING = 1669` (`slim_core_closure_ratchet_spec.spl`):** `src/app/cli/browser.spl` MUST NOT import `BrowserSession` or `agent_steps_runner`; it delegates `run-steps` to `src/app/browser/main.spl` through `app.io.process_ops.{process_run_timeout}`.
2. **Offscreen vs OS Window Honesty:** Headless `run-steps` reports `presentation_mode: "headless_offscreen"` and `counts_toward_window_release: false`.
3. **Dec-08 Preservation:** `config/ui/browser_production_compat_policy_v1.sdn` and `config/ui/browser_m0_corpus_manifest_v1.sdn` remain unchanged.
