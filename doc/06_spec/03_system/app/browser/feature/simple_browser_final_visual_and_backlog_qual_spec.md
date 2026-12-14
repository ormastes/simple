# Simple Browser Wave 6 Interactive Shell Hooks, Bounded Cache, Visual PNG Proofs & Backlog Screener — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [simple_browser_final_visual_and_backlog_qual_spec.spl](../../../../../test/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec.spl))
**Source SHA-256:** `2971607ad71833c3ba9b67e8839d42da58977aec4b325c419ec75d16b8546e53`
**Requirements Covered:** `REQ-SBVP-017`, `REQ-SBVP-018`, `REQ-SBVP-019`, `REQ-SBVP-020`
**Screenshots:** [browser_aqua_light_rendered.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_aqua_light_rendered.png) · [browser_aqua_dark_rendered.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_aqua_dark_rendered.png) · [browser_liquid_light_rendered.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_liquid_light_rendered.png) · [browser_liquid_dark_rendered.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_liquid_dark_rendered.png) · [browser_studio_icons_ladder.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_studio_icons_ladder.png)
**Research, Plan, Architecture & Design:** [simple_browser_vulkan_pure_ui_production.md](../../../../01_research/local/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../03_plan/sys_test/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../04_architecture/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../05_design/simple_browser_vulkan_pure_ui_production.md)

## Purpose

Documents and verifies Simple Browser Wave 6 end-to-end: direct `LiveBrowserRuntimeCoordinator` wiring inside `BrowserShellSession` (`REQ-SBVP-017`), the shared `BoundedByteLruCache` algorithm powering cached BMH catalog lookups in both Browser and `liquid_showcase` (`REQ-SBVP-018`), Pure-Simple rendered browser theme + Studio icon ladder PNG proofs (`REQ-SBVP-019`), and the fail-closed Phase 3 41+2+47 backlog screener and §9/§10 tracking v2 closure gate (`REQ-SBVP-020`).

## Audience

Browser shell (`B1`), `liquid_showcase` UI maintainers, Engine2D Studio theme/icon (`B3`), and Phase 3 release/tracking maintainers (`B6/B7`).

## Scope

Covers requirements `REQ-SBVP-017` through `REQ-SBVP-020` alongside [simple_web_browser_fable_guide.md](../../../../07_guide/app/simple_web_browser_fable_guide.md) and [simple_browser_phase_three_backlog_and_vulkan_status.md](../../../../09_report/browser/simple_browser_phase_three_backlog_and_vulkan_status.md).

## Assumptions and Preconditions

- All 5 Wave 6 PNG visual proof artifacts exist under `doc/06_spec/image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/` and pass header/dimension checks.
- Wave 6 originally surfaced an upstream `studio_draw_window_capsules` traffic-light bug on `aqua_*`; Wave 7 (`REQ-SBVP-021`, [simple_browser_physical_vulkan_chrome_wpt_qual_spec.md](simple_browser_physical_vulkan_chrome_wpt_qual_spec.md)) replaced those dots with geometric `─ □ ×` satin capsules and re-rendered `aqua_light`/`aqua_dark` alongside physical Vulkan + Chrome 159 PNGs.

## Primary Workflow

1. Run `SIMPLE_LIB=src bin/simple test test/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec.spl --mode=interpreter`.
2. Verify `BrowserShellSession` Hangul `address_completions`, `export/restore_crash_recovery_sdn`, and `latest_vulkan_telemetry_record` frame binding (`verify_w6_interactive_shell_wiring()`).
3. Verify `BoundedByteLruCache` eviction, `RejectedOversize`, SDN telemetry, and shared `search_studio_catalog_cached` (`verify_w6_bounded_cache_and_showcase_search()`).
4. Render live `liquid_dark` Browser (`640x400`) + Studio Icon Ladder (`640x240`) and verify all 5 committed PNG signatures and IHDR bounds (`verify_w6_visual_png_proofs()`).
5. Verify the 41 browser bug candidates, 2 shared dependency bugs, 47 TODOs, and fail-closed tracking v2 closure gate (`verify_w6_phase_three_backlog_screener()`).

## Unsupported and Limitations

- Visual inspection confirms crisp Studio chrome, Hangul SFNT text, opaque content wells, and geometric `─ □ ×` capsules in `liquid_light`/`liquid_dark` plus clean icons across `64/48/32/24/20/16 px`, while flagging an upstream `src/lib/nogc_sync_mut/ui/studio_chrome_primitives.spl` bug that renders colored dots on `aqua_*` themes.
- Physical hardware Vulkan, SimpleOS guest, and M1–M4 public crawls remain external runner gates.

## Scenarios

- **`REQ-SBVP-017` Interactive Shell Live Wiring:** Ranks bookmarked Hangul URL `"https://docs.simple-lang.org/ko"` first, preserves `scroll_y = 240` across crash-recovery SDN, and binds `VulkanFrameTelemetryRecord` (`1,228,800` B at `640x480`) to `compositor.last_frame_binding`.
- **`REQ-SBVP-018` Bounded-Byte LRU Cache & Studio Search:** Evicts `k1` (`40` B) so `40+40+30` settles at `70 <= 100` bytes, rejects oversize `200`-byte inserts (`RejectedOversize`), and hits on repeated `"browser"` catalog lookup.
- **`REQ-SBVP-019` Rendered Theme & Icon Ladder PNG Proofs:** Validates all 5 committed PNG files (`640x400` and `640x240` IHDRs) alongside live `liquid_dark` chrome separation and 15 Studio app/action glyphs.
- **`REQ-SBVP-020` Phase 3 Backlog Screener:** Enforces `41` browser bugs (`16 open + 25 verification_pending`), `2` shared dependency bugs, `47` TODOs (`20 blocked + 27 open`), and blocks `bootstrap_seed` and `llvmpipe` closures while admitting valid reviewed `p3_native_host` receipts.

## Evidence Captures

```text
protocol_text captures verified per scenario:
- https://docs.simple-lang.org/ko, restored=1, scroll=240, 1228800B, epoch_bound=true
- current_bytes=70, evictions+hits=2, RejectedOversize=true, catalog miss->hit parity
- 5/5 valid PNG IHDRs, 256000 live 640x400 px, 4 app + 11 action = 15 ladder glyphs
- 41 bugs (16 open + 25 pending), 2 shared deps, 47 TODOs, seed/llvmpipe blocked
```

## Verification and Troubleshooting

- Run `SIMPLE_SEED=bin/simple sh scripts/check/sspec-score-seed-lane.shs test/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec.spl` and verify `GATE >= 95`, `SCAN >= 95`, and `0` blockers.
- Regenerate `Source SHA-256` from `sha256sum test/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec.spl` whenever the `.spl` spec changes.

## Generation History
