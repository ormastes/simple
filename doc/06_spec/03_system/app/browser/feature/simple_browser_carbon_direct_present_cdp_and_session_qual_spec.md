# Simple Browser Wave 8 Carbon Direct-Present, Agent Session, Chrome 159 CDP & M1 85-Slot Qual — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [simple_browser_carbon_direct_present_cdp_and_session_qual_spec.spl](../../../../../test/03_system/app/browser/feature/simple_browser_carbon_direct_present_cdp_and_session_qual_spec.spl))
**Source SHA-256:** `9b14c361399924b9cc3e64f76ea86e9fb28eaf540e63f31257fec60669b24a42`
**Requirements Covered:** `REQ-SBVP-025`, `REQ-SBVP-026`, `REQ-SBVP-027`, `REQ-SBVP-028`
**Screenshots:** [browser_carbon_multidpi_contact_sheet.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_carbon_multidpi_contact_sheet.png) · [browser_aqua_light_rendered.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_aqua_light_rendered.png) · [browser_aqua_dark_rendered.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_aqua_dark_rendered.png) · [browser_liquid_light_rendered.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_liquid_light_rendered.png) · [browser_liquid_dark_rendered.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_liquid_dark_rendered.png) · [browser_studio_icons_ladder.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_studio_icons_ladder.png) · [browser_liquid_dark_vulkan_rendered.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_liquid_dark_vulkan_rendered.png) · [browser_vulkan_cpu_chrome_compare.png](../../../image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/browser_vulkan_cpu_chrome_compare.png)
**Research, Plan, Architecture & Design:** [simple_browser_vulkan_pure_ui_production.md](../../../../01_research/local/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../03_plan/sys_test/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../04_architecture/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../05_design/simple_browser_vulkan_pure_ui_production.md)

## Purpose

Verifies and documents Simple Browser Wave 8 Carbon Plan closure across four integrated streams on Linux `aarch64` (`NVIDIA GB10` + Chrome `159.0.8154.6`): Tier-4 zero-readback Vulkan `gpu_paint_direct_present` at `scroll_y=0` and `scroll_y=64` plus `G2` execution-mode detection (`REQ-SBVP-025`), persistent headless agent CLI sessions + `attach-window` + cross-origin jailed `RenderSurfaceLeaseV1` worker recovery + Web `Worker` & `<iframe> srcdoc` parity (`REQ-SBVP-026`), standalone Chrome 159 DOM/pixel pairing + 30-block AB/BA Speedometer TodoMVC + Section 3a Nyquist motion + M1 85-slot / 100-journey CAS pilot ledger (`REQ-SBVP-027`), and the 800×520 multi-DPI international Studio Chrome contact sheet audit (`REQ-SBVP-028`).

## Audience

Browser shell (`B1`), Engine2D Vulkan (`B3`), agent session & isolation (`B4`), and release qualification (`B6/B7`) engineers.

## Scope

Covers requirements `REQ-SBVP-025` through `REQ-SBVP-028` alongside [simple_browser_vulkan_beauty_hardening_agent_cli_carbon_replan_2026-12-14.md](../../../../03_plan/ui/web_browser/simple_browser_vulkan_beauty_hardening_agent_cli_carbon_replan_2026-12-14.md) and [simple_web_browser_fable_guide.md](../../../../07_guide/app/simple_web_browser_fable_guide.md).

## Assumptions and Preconditions

- Physical Vulkan GPU (`NVIDIA GB10`) with compute support and `vulkaninfo` under `$HOME/.local/bin/vulkaninfo`, plus headless Playwright Chrome `159.0.8154.6`.
- All 8 committed visual PNG proofs exist under `doc/06_spec/image/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec/` with valid PNG signatures and expected IHDR bounds (`800x520` for `browser_carbon_multidpi_contact_sheet.png`).

## Primary Workflow

1. Run `SIMPLE_LIB=src bin/simple test test/03_system/app/browser/feature/simple_browser_carbon_direct_present_cdp_and_session_qual_spec.spl --mode=interpreter`.
2. Verify Tier-4 `gpu_paint_direct_present` (`no_readback == true`, `readback_bytes == 0`) at `scroll_y=0` and `scroll_y=64` on `NVIDIA GB10`, fail-closed `llvmpipe` rejection, 60 Hz pacing with out-of-band `1080` B 135-tile canary, `G2` `browser_detect_execution_mode`, and `satin_capsules` policy (`verify_w8_direct_present_and_mode_gate()`).
3. Exercise `session start -> act -> attach-window -> close`, CAPTCHA `EXTERNAL_BLOCK`, `OriginJailedWorkerPool` hang (`CRASH_WORKER_HUNG`) & 200%-DPI/device-loss draft preservation, and `9` passed WPT cases (`Worker` + `<iframe> srcdoc`) with `SharedWorker` reported `unsupported` (`verify_w8_session_jail_worker_and_iframe()`).
4. Execute standalone Chrome 159 `--dump-dom` + pixel pairing (`80/80` match), 30-block AB/BA (`15/15`) Speedometer TodoMVC (`whole_index_rebuilds=0`, `PASS|joint_milli=`), Section 3a 7-checkpoint + 4x Nyquist Vulkan motion, and M1 85-slot / 100-journey ledger (`verify_w8_chrome_speedometer_motion_and_m1()`).
5. Validate zero forbidden traffic-light pixels and all 8 visual PNG IHDRs (`verify_w8_multidpi_sheet_and_all_eight_pngs()`).

## Unsupported and Limitations

- `SharedWorker` stays honestly classified as `unsupported` in `wpt_ecma_and_country_suite.spl`.
- In Q2 (`ar-SA RTL`) of `browser_carbon_multidpi_contact_sheet.png`, chrome controls (`─ □ ×`, tab pill, navigation buttons, and `"RTL"` pill) mirror right-to-left cleanly, while `studio_font_kit` renders raw Arabic glyph codepoints visually reversed without HarfBuzz contextual shaping; raw synthesized `ar-SA` Arabic HTML under interpreter mode also hits `rt_text_count_codepoints_cached: expected string argument` (`m0_micro_fixture_payload_v1("ar_sa_rtl_bidi_caret")` renders cleanly).
- Multi-OS desktop qualification (Windows `x86_64`, macOS `arm64` MoltenVK) and external 400/1,600-slot live-network sweeps + 24h soak remain outside single-host Linux CI.

## Scenarios

- **`REQ-SBVP-025` Tier-4 Zero-Readback Vulkan Direct Present & `G2` Execution Mode:** Confirms `gpu_paint_direct_present` (`readback_bytes = 0`, `routine_readback = 0`) at `scroll_y = 0` and `scroll_y = 64` on `NVIDIA GB10`, out-of-band `1080` B 135-tile canary, `llvmpipe` software rejection, `G2` mode gating, and `satin_capsules` policy.
- **`REQ-SBVP-026` Persistent Agent Session, Origin Worker Jail, Web `Worker` & `<iframe>` Parity:** Confirms secret redaction, `attach-window` draft handoff, CAPTCHA `EXTERNAL_BLOCK`, cross-origin worker PID isolation, `CRASH_WORKER_HUNG` recovery, `"한국어 검색 초안"` preservation across 200% DPI + device loss, and `9` WPT passes (`Worker` + `<iframe>`) with `1` `SharedWorker` unsupported.
- **`REQ-SBVP-027` Standalone Chrome 159 CDP/DOM Pair, 30-Block Speedometer, Nyquist Motion & M1 85-Slot Ledger:** Confirms `80/80` Chrome/Vulkan region parity, `30` AB/BA Speedometer blocks (`whole_index_rebuilds=0`, `PASS|joint_milli=`), Section 3a 4x Nyquist Vulkan motion, and `M1` `85` core slots across `15` countries + `100` journeys.
- **`REQ-SBVP-028` Multi-DPI International Studio Chrome Contact Sheet & Visual PNG Proof:** Confirms `0` traffic-light pixels and all `8` valid PNG proofs on disk including `800x520` `browser_carbon_multidpi_contact_sheet.png`.

## Evidence Captures

```text
protocol_text captures verified per scenario:
- tier=gpu_paint_direct_present, readback_bytes=0, routine_readback=0, canary_tile_bytes=1080
- sess_ok=true, jail_ok=true, wpt=9_passed+1_unsupported(SharedWorker), hang=CRASH_WORKER_HUNG
- chrome_pair=80/80, blocks=30, m1_slots=85, journeys=100, verdict=PASS|joint_milli=
- forbidden_dots=0, valid_pngs=8/8, multidpi_sheet=800x520
```

## Verification and Troubleshooting

- Run `SIMPLE_SEED=bin/simple sh scripts/check/sspec-score-seed-lane.shs test/03_system/app/browser/feature/simple_browser_carbon_direct_present_cdp_and_session_qual_spec.spl` and confirm `GATE >= 95`, `SCAN >= 95`, `0` blockers, and `mirror=current`.
- Regenerate `Source SHA-256` from `sha256sum test/03_system/app/browser/feature/simple_browser_carbon_direct_present_cdp_and_session_qual_spec.spl` whenever the `.spl` spec changes.

## Generation History

| Date | Wave | Action |
|---|---|---|
| 2026-12-15 | Wave 8 (`REQ-SBVP-025`..`028`) | Authored initial manual mirror alongside `simple_browser_carbon_direct_present_cdp_and_session_qual_spec.spl`. |
