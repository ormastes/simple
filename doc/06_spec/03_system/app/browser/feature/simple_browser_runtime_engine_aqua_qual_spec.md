# Simple Browser Wave 5 Runtime Coordinator, CSS/JS Conformance, Aqua Contact Sheets & Showcase — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [simple_browser_runtime_engine_aqua_qual_spec.spl](../../../../../test/03_system/app/browser/feature/simple_browser_runtime_engine_aqua_qual_spec.spl))
**Source SHA-256:** `136f2ff36978aa8e9cdc7d0befd200c76224b2f47ce33aa9ba7c9355e781ffe0`
**Requirements Covered:** `REQ-SBVP-013`, `REQ-SBVP-014`, `REQ-SBVP-015`, `REQ-SBVP-016`
**Research, Plan, Architecture & Design:** [simple_browser_vulkan_pure_ui_production.md](../../../../01_research/local/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../03_plan/sys_test/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../04_architecture/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../05_design/simple_browser_vulkan_pure_ui_production.md)

## Purpose

Documents and verifies Simple Browser Wave 5 end-to-end: `LiveBrowserRuntimeCoordinator` wiring across shell panels, Vulkan damage/recovery, and loading/storage with XSS-escaped error surfaces and `agent_steps_runner` runtime verbs (`REQ-SBVP-013`); CSS style batching vs observable layout flushes, live pixel parity, `<= 1px` geometry/hit-target gates, and live negative `z-index` + 7-script SFNT probes (`REQ-SBVP-014`); deterministic event-loop scheduling with starvation and navigation-epoch abort guards, transformed hit routing, Shadow DOM dispatch, Hangul IME composition guards, live JS checks, and 5 Section 5 repo/framework family proofs (`REQ-SBVP-015`); and Aqua multi-scale DPI chrome/hit parity, 8x5 WCAG 2.1 contrast/a11y, i18n RTL/CJK/DE checks, 11-scene Engine2D contact sheets, plus `liquid_showcase` 7-theme cycling and 46-app/17-action icon catalog verification (`REQ-SBVP-016`).

## Audience

Browser shell (`B1`), Simple Web (`B2`), Engine2D Vulkan & Studio theme/icon (`B3`), and browser qualification maintainers (`B6/G`) on `release/1.0.0`.

## Scope

Covers requirements `REQ-SBVP-013` through `REQ-SBVP-016` alongside [simple_web_browser_fable_guide.md](../../../../07_guide/app/simple_web_browser_fable_guide.md).

## Assumptions and Preconditions

- All 4 Wave 5 modules pass their unit specifications and repo primitive/mutation/env guards.

## Primary Workflow

1. Run `SIMPLE_LIB=src bin/simple test test/03_system/app/browser/feature/simple_browser_runtime_engine_aqua_qual_spec.spl --mode=interpreter`.
2. Verify `LiveBrowserRuntimeCoordinator`, XSS-safe `browser_error_page_html`, and all 8 `agent_steps_runner` runtime verbs with `[REDACTED]` scrubbing (`verify_w5_live_runtime_coordinator()`).
3. Verify `CssLayoutInvalidationTracker` deferred batching vs `getBoundingClientRect` flush, live `render_html_to_pixel_array` parity, `<= 1px` box & hit-target rejection, negative `z-index` stacking pixels, and 7-script SFNT widths (`verify_w5_css_layout_invalidation()`).
4. Verify `BrowserEventLoopScheduler` causal phase ordering, transformed hit routing, Shadow DOM event retargeting, Hangul IME Enter suppression, live JS execution, and all 5 Section 5 repo/framework family proofs (`verify_w5_js_event_loop_and_input()`).
5. Verify Aqua `100/125/150/200%` DPI chrome/hit parity, 40 WCAG 2.1 cells, `ko-KR`/`ar-SA`/`ja-JP`/`de-DE` checks, 11 non-blank Engine2D contact sheet scenes, 7 `liquid_showcase` themes, and 46-app + 17-core-action 10-point icon catalog verification (`verify_w5_aqua_and_showcase()`).

## Unsupported and Limitations

- Live physical Vulkan swapchains and external 1,600-slot public network sweeps remain separate host-runner passes outside deterministic headless specs.

## Scenarios

- **`REQ-SBVP-013` Live Runtime Coordinator & Agent Verbs:** Advances navigation epoch (`1 -> 2`), enforces SRI/nosniff and classic-before-defer script order (`cls_1,def_1`), charges `16,384` bytes for a single `64x64` dirty tile upload, escapes XSS `<script>` in `browser_error_page_html`, and executes all 8 runtime verbs through `agent_steps_runner` with `[REDACTED]` secret scrubbing.
- **`REQ-SBVP-014` CSS Invalidation & <=1px Geometry:** Records `0` flushes for non-layout `dataset` reads vs `1` flush for `getBoundingClientRect`, passes exact `render_html_to_pixel_array` pixel parity, rejects masked hit targets (`FAIL_HIT_TARGET_MISMATCH`), passes live negative `z-index` pixel checks, and confirms positive SFNT widths across all 7 scripts.
- **`REQ-SBVP-015` JS Event Loop, Hit/Shadow Dispatch, IME & 5 Families:** Drains 2 microtasks FIFO (`m_1`, `m_1_nested`), routes transformed pointer coordinates to `translated_btn`, retargets Shadow DOM click to `host`, suppresses Enter during `"하"` composition and commits `"한국어"` once, evaluates `LiveProofTimer:42` in live JS, and passes all 5 Section 5 family proofs with `Worker`/`iframe` gaps reported explicitly.
- **`REQ-SBVP-016` Aqua Contact Sheets & Showcase 7-Theme/Icon Catalog:** Achieves `0px` chrome-vs-hit delta across 4 DPI scales, passes all `40` WCAG cells (`>= 4500` milli text contrast), renders all `11` Engine2D contact sheets with `0` traffic lights, supports `7` showcase themes, and verifies `46` apps + `17` core actions (`0` banned motifs).

## Evidence Captures

```text
protocol_text captures verified per scenario:
- epoch=2, nav=3686400B then partial=16384B upload, cls_1+def_1 executed, XSS escaped, 8/8 runtime verbs redacted
- 0 non-layout flushes, 1 layout flush, PASS:PASS:FAIL_HIT_TARGET_MISMATCH, 7/7 scripts positive
- 2 microtasks drained, PASS:PASS:translated_btn:host, LiveProofTimer:42, 5 families verified
- mismatch=0px, 40 WCAG cells, 11 contact sheets, 7 themes, 46 apps + 17 actions, 0 banned motifs
```

## Verification and Troubleshooting

- Run `SIMPLE_SEED=bin/simple sh scripts/check/sspec-score-seed-lane.shs test/03_system/app/browser/feature/simple_browser_runtime_engine_aqua_qual_spec.spl` and verify `GATE >= 95`, `SCAN >= 95`, and `0` blockers.
- Regenerate `Source SHA-256` from `sha256sum test/03_system/app/browser/feature/simple_browser_runtime_engine_aqua_qual_spec.spl` whenever the `.spl` spec changes.

## Generation History
