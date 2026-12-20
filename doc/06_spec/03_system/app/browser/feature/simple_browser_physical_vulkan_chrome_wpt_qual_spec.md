# Simple Browser Wave 7 Aqua Capsules, Physical Vulkan + Chrome Parity & WPT/ECMA/15-Country Qual — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [simple_browser_physical_vulkan_chrome_wpt_qual_spec.spl](../../../../../test/03_system/app/browser/feature/simple_browser_physical_vulkan_chrome_wpt_qual_spec.spl))
**Source SHA-256:** `71107dc46481419a49fb62276e7d182b2d21a0614f857d565a84c81acbe1b442`
**Requirements Covered:** `REQ-SBVP-021`, `REQ-SBVP-022`, `REQ-SBVP-023`, `REQ-SBVP-024`
**Screenshots:** [browser_aqua_light_rendered.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_aqua_light_rendered.png) · [browser_aqua_dark_rendered.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_aqua_dark_rendered.png) · [browser_liquid_light_rendered.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_liquid_light_rendered.png) · [browser_liquid_dark_rendered.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_liquid_dark_rendered.png) · [browser_studio_icons_ladder.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_studio_icons_ladder.png) · [browser_liquid_dark_vulkan_rendered.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_liquid_dark_vulkan_rendered.png) · [browser_vulkan_cpu_chrome_compare.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_vulkan_cpu_chrome_compare.png)
**Research, Plan, Architecture & Design:** [simple_browser_vulkan_pure_ui_production.md](../../../../01_research/local/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../03_plan/sys_test/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../04_architecture/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../05_design/simple_browser_vulkan_pure_ui_production.md)

## Purpose

Verifies and documents Simple Browser Wave 7 end-to-end: patent-clean geometric `─ □ ×` window capsules on `aqua_light` / `aqua_dark` plus `compare_view` narrowing (`REQ-SBVP-021`), physical `NVIDIA GB10` Vulkan `device_readback` with honest `bytes_readback` and Agent `--render=vulkan` execution (`REQ-SBVP-022`), live headless Chrome parity comparison (`REQ-SBVP-023`), and executable WPT / ECMA / 15-market Korean milestone qualification (`REQ-SBVP-024`).

## Audience

Browser shell (`B1`), Studio UI primitive owners (`src/lib/nogc_sync_mut/ui`), Engine2D Vulkan (`B3`), and web conformance/qualification owners (`B4/B6`).

## Scope

Covers requirements `REQ-SBVP-021` through `REQ-SBVP-024` alongside [simple_web_browser_fable_guide.md](../../../../07_guide/app/simple_web_browser_fable_guide.md) and [simple_browser_phase_three_backlog_and_vulkan_status.md](../../../../09_report/browser/simple_browser_phase_three_backlog_and_vulkan_status.md).

## Assumptions and Preconditions

- A physical Vulkan GPU (`NVIDIA GB10`) with compute support and `vulkaninfo` is available on the Linux host, alongside Playwright Chromium (`159.0.8154.6`) discovered via `discover_chrome_executable()`.
- All 7 visual PNG proofs exist under `doc/06_spec/image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/` and pass PNG signature and IHDR bound checks.

## Primary Workflow

1. Run `SIMPLE_LIB=src bin/simple test test/03_system/app/browser/feature/simple_browser_physical_vulkan_chrome_wpt_qual_spec.spl --mode=interpreter`.
2. Confirm `studio_draw_window_capsules` renders geometric `─ □ ×` satin capsules on `aqua_light` with zero traffic-light pixels and validates all 7 PNG headers (`verify_w7_aqua_capsules_and_seven_pngs()`).
3. Run live physical `NVIDIA GB10` Vulkan `device_readback` paired with headless Chrome, `BrowserShellSession` (`bytes_readback == 256000`), and `agent_steps_runner` `--render=vulkan` (`verify_w7_physical_vulkan_and_chrome()`).
4. Execute the 10 pinned WPT cases (real `Worker` postMessage + `<iframe srcdoc>` CPU/Vulkan embed passing, `SharedWorker` honestly reported as `unsupported`) and 8 ECMA/event-loop/IME cases (`verify_w7_wpt_and_ecma_suites()`).
5. Verify the 15-market 25-fixture CAS corpus, 5 §5 repo/framework families, and Korean vertical search + `go_back()` milestone on `BrowserShellSession` (`verify_w7_fifteen_market_and_korean_milestone()`).

## Unsupported and Limitations

- Shared Web Workers (`SharedWorker`) remain explicitly classified `unsupported` in `wpt_ecma_and_country_suite.spl` (`1` WPT case) and are never masked or skipped.
- Current Vulkan shell renders use `gpu_paint_diag_readback` (`bytes_readback = width * height * 4`); native `gpu_paint_direct_present` swapchain paths, SimpleOS guest targets, admitted P3 native benchmarks, and live M1–M4 public site crawls remain separate release gates.

## Scenarios

- **`REQ-SBVP-021` Patent-Clean Aqua Capsules & 7 PNG Proofs:** Verifies 0 traffic-light yellow/green/red dot pixels in `aqua_light` window capsules, validates `compare_view_plan_diff` side-by-side planning, and checks all 7 committed PNG IHDRs.
- **`REQ-SBVP-022` & `REQ-SBVP-023` Physical `NVIDIA GB10` Vulkan & Live Chrome Parity:** Executes real hardware `device_readback` (`device_identity >= 1`), live headless Chrome `64000`-pixel capture with PSNR/RMSE metrics, `BrowserShellSession` `bytes_readback = 256000`, and `agent_steps_runner` `backend = "vulkan"` (`counts_toward_window_release = false`).
- **`REQ-SBVP-024` Pinned WPT & ECMA / Event-Loop / IME Release Suites:** Passes `9` WPT layout/DOM/Vulkan/Worker/iframe cases while honestly reporting `1` unsupported (`SharedWorker`), plus `8/8` ECMA, 5-phase event-loop, and Hangul IME composition cases with `0` failures.
- **`REQ-SBVP-024` 15-Market CAS Corpus, Korean Vertical Milestone & §5 Families:** Qualifies `15` markets (`1,600` core slots), `25` SHA-256 CAS twin fixtures (`20 dev / 5 holdout`), `5/5` §5 repo/framework families, and Korean `"한국어"` search -> `"한국어 검색 결과"` Vulkan frame -> `go_back()` restoration.

## Evidence Captures

```text
protocol_text captures verified per scenario:
- aqua_traffic_light_dots=0, side_by_side=true, png_proofs=7/7
- gpu=NVIDIA GB10, readback=device_readback, chrome_px=64000, shell_rb=256000B, agent=vulkan
- wpt=9/10+1_unsupported(SharedWorker), ecma=8/8, failures=0
- markets=15, cas_fixtures=25, repo_families=5/5, korean_roundtrip=true, backend=vulkan
```

## Verification and Troubleshooting

- Run `SIMPLE_SEED=bin/simple sh scripts/check/sspec-score-seed-lane.shs test/03_system/app/browser/feature/simple_browser_physical_vulkan_chrome_wpt_qual_spec.spl` and verify `GATE >= 95`, `SCAN >= 95`, `0` blockers, and `mirror=current`.
- Regenerate `Source SHA-256` from `sha256sum test/03_system/app/browser/feature/simple_browser_physical_vulkan_chrome_wpt_qual_spec.spl` whenever the `.spl` spec changes.

## Generation History

- **2026-12-15:** Authored manual for Wave 7 (`REQ-SBVP-021`..`024`) covering patent-clean Aqua window capsules, `compare_view` narrowing, physical `NVIDIA GB10` Vulkan + Chrome 159 parity, and WPT/ECMA/15-country conformance suites.
