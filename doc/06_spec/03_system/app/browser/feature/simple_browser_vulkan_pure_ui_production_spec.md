# Simple Browser Vulkan Production, Pure-Simple Studio UI & Headless Agent CLI — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [simple_browser_vulkan_pure_ui_production_spec.spl](../../../../../test/03_system/app/browser/feature/simple_browser_vulkan_pure_ui_production_spec.spl))
**Source SHA-256:** `a38925386f633b81ea7a5644aac40318aa44998e18a372ed90bb475ad8394133`
**Requirements Covered:** `REQ-SBVP-001`, `REQ-SBVP-002`, `REQ-SBVP-003`, `REQ-SBVP-004`, `REQ-SBVP-005`, `REQ-SBVP-006`, `REQ-SBVP-007`, `REQ-SBVP-008`
**Research, Plan, Architecture & Design:** [simple_browser_vulkan_pure_ui_production.md](../../../../01_research/local/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../03_plan/sys_test/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../04_architecture/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../05_design/simple_browser_vulkan_pure_ui_production.md)

## Purpose

Documents and verifies the Pure-Simple Studio UI chrome layer (50-tab strip, narrow overflow protection, 7 Aqua/Liquid/Fluid/Aetheric themes, `.ttc` + OpenType CFF Hangul font metrics, BMH UTF-8 `Ctrl+F`), History scroll & form input restoration across `Back`/`Forward`, the Headless LLM Agent `run-steps` CLI (SDN default, `--format=json`, `[REDACTED]` scrubbing, `headless_offscreen` honesty, and immediate `EXTERNAL_BLOCK` halt on challenge DOMs), and the Dec-14 15-market 1,600-slot / 25-fixture SHA-256 CAS / 4-tier hardware Vulkan qualification gates.

## Audience

Browser shell (`B1`), Simple Web (`B2`), Engine2D Vulkan renderer & font kit (`B3`), shared `common.encoding` maintainers, agent CLI operators, and release qualification owners on `release/1.0.0`.

## Scope

Covers all 8 requirements (`REQ-SBVP-001` through `REQ-SBVP-008`) across Studio layout/theme/font/search parity, the Korean IME search-scroll-back/forward pilot flow, secret redaction and anti-CAPTCHA safety guarantees, and Dec-14 qualification gate enforcement (`vulkan_live_qual_gate.spl` + `browser_vulkan_*.sdn`).

## Assumptions and Preconditions

- [browser_vulkan_live_site_qual_policy.sdn](../../../../../config/ui/browser_vulkan_live_site_qual_policy.sdn) and [browser_vulkan_pilot_corpus_manifest.sdn](../../../../../config/ui/browser_vulkan_pilot_corpus_manifest.sdn) are present on disk and unmodified.
- Bundled CJK/Hangul `.ttc` system fonts resolve cleanly via `studio_resolve_multiscript_fonts()`, or fallback studio fonts measure non-zero advance cleanly.

## Primary Workflow

1. Run `SIMPLE_LIB=src bin/simple test test/03_system/app/browser/feature/simple_browser_vulkan_pure_ui_production_spec.spl --mode=interpreter`.
2. Verify Studio UI 50-tab strip, `>= 180px` narrow overflow address bar, 7 themes, Hangul glyphs, and UTF-8 BMH search (`verify_studio_ui_tabs_themes_and_fonts()`).
3. Execute the Dec-14 Korean IME vertical pilot with `execute_agent_step_script` (`run_korean_pilot_vertical_journey()`) asserting `commit_count == 1`, `submit_count == 1`, restored scroll `240`, restored input `"한국어"`, and `find_matches >= 1`.
4. Verify secret redaction, `headless_offscreen` non-window flag, and Turnstile `EXTERNAL_BLOCK` halt (`verify_agent_cli_security_and_redaction()`).
5. Verify Dec-14 15-market / 1,600-slot ledger, 25-fixture SHA-256 CAS digests, 4-tier hardware Vulkan gate, and all 9 Section 6.5 negative controls (`verify_dec14_vulkan_qualification_suite()`).

## Unsupported and Limitations

- Multi-OS physical GPU native window runs and live external 1,600-slot network crawls remain external runner responsibilities; offscreen headless CLI renders explicitly mark `counts_toward_window_release: false`.

## Scenarios

- **Studio UI Chrome, 7 Themes, CFF/.ttc Fonts & BMH Search (`REQ-SBVP-001`, `REQ-SBVP-002`):** Validates 50-tab placement, narrow-viewport address bar reservation (`>= 180px`), resolution of all 7 Aqua/Liquid/Fluid/Aetheric themes, non-zero Hangul width, and exact 2-hit UTF-8 BMH search (`"한국어"`).
- **Dec-14 Korean IME Pilot & History Restoration (`REQ-SBVP-003`, `REQ-SBVP-004`):** Composes `"한국"`, commits `"한국어"` once, submits via Enter, scrolls to `240px` on tall results, follows result link, restores `240px` scroll on first `back`, restores `"한국어"` input value on second `back`, restores `240px` scroll on `forward`, and locates `"한국어"` via BMH find.
- **Agent CLI Security, Offscreen Provenance & CAPTCHA Halt (`REQ-SBVP-005`):** Confirms sensitive query tokens and `type="password"` inputs scrub to `[REDACTED]` in both SDN and JSON outputs, `presentation_mode` stays `"headless_offscreen"`, and encountering `cf-turnstile` halts immediately at step 2 with `EXTERNAL_BLOCK`.
- **Dec-14 15-Market 1,600-Slot Ledger, CAS Pilot Corpus & 4-Tier Vulkan Gate (`REQ-SBVP-006`, `REQ-SBVP-007`, `REQ-SBVP-008`):** Validates 15 ranked panel markets, 25 SHA-256 verified twin fixtures (`20 dev / 5 holdout`), 1,600-slot qualifying ledger (`98%` global / `97%` worst country), hardware `gpu_paint_direct_present` acceptance vs `llvmpipe` rejection, and all 9 Section 6.5 negative controls (`blank_frame`, `missing_stylesheet`, `skipped_script`, `swallowed_click`, `duplicate_handler`, `stale_frame`, `cpu_upload`, `fabricated_readiness`, `renderer_crash`).

## Evidence Captures

```text
protocol_text captures verified per scenario:
- 50 tabs laid out, >=180px narrow address field, 7/7 themes, non-zero Hangul width, 2 BMH matches
- PASS|commits=1|submits=1|scroll=240|find=1
- token=[REDACTED], password scrubbed to [REDACTED], headless_offscreen, EXTERNAL_BLOCK:2
- simple.browser-vulkan-live-qual-policy:15:1600, CAS PASS, hw PASS, FAIL_SOFTWARE_VULKAN_ICD, 1600 slots, PASS:PASS
```

## Verification and Troubleshooting

- Run `SIMPLE_SEED=bin/simple sh scripts/check/sspec-score-seed-lane.shs test/03_system/app/browser/feature/simple_browser_vulkan_pure_ui_production_spec.spl` and verify `GATE >= 95`, `SCAN >= 95`, and `0` blockers.
- Regenerate `Source SHA-256` from `sha256sum test/03_system/app/browser/feature/simple_browser_vulkan_pure_ui_production_spec.spl` whenever the `.spl` spec changes.

## Generation History

- `2026-12-14`: Authored initial scenario manual for Wave 3 Pure-Simple Studio UI, Headless Agent `run-steps` CLI, and Dec-14 Vulkan qualification gates.
