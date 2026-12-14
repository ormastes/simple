# Simple Browser Parallel Delivery Streams A, E, F, G/B6 — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [simple_browser_parallel_streams_qual_spec.spl](../../../../../test/03_system/app/browser/feature/simple_browser_parallel_streams_qual_spec.spl))
**Source SHA-256:** `4d65b4e64fdcd8deaabe1cb97b4adfdbb35a9b4ded8f71770599cbfdc0f28032`
**Requirements Covered:** `REQ-SBVP-009`, `REQ-SBVP-010`, `REQ-SBVP-011`, `REQ-SBVP-012`
**Research, Plan, Architecture & Design:** [simple_browser_vulkan_pure_ui_production.md](../../../../01_research/local/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../03_plan/sys_test/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../04_architecture/simple_browser_vulkan_pure_ui_production.md) · [simple_browser_vulkan_pure_ui_production.md](../../../../05_design/simple_browser_vulkan_pure_ui_production.md)

## Purpose

Documents and verifies the four parallel Simple Browser delivery lanes for `release/1.0.0`: Stream A Shell Panels (`browser_shell_panels.spl`), Stream E Vulkan Delivery Telemetry & Swapchain Recovery (`vulkan_delivery_telemetry.spl`), Stream F Resource Loading, HTTP Cache & Origin-Partitioned Storage (`resource_loading_and_storage.spl`), and Stream G/B6 1,600-Slot Ranking Importer, Chrome Paired Scheduler, Section 6 Token Scrubber, Earliest-Divergence Reducer, and Per-Feature DrawIR Render-Credit Oracle (`paired_chrome_rank_and_render_credit.spl`).

## Audience

Browser shell (`B1`), Engine2D Vulkan graphics (`B3`), loading & origin storage (`B2/F`), and browser qualification/CI (`B6/G`) owners on `release/1.0.0`.

## Scope

Covers requirements `REQ-SBVP-009` through `REQ-SBVP-012` alongside [simple_web_browser_fable_guide.md](../../../../07_guide/app/simple_web_browser_fable_guide.md) and the Dec-14 Phase 3 backlog/TODO closure plan.

## Assumptions and Preconditions

- All four module implementations (`browser_shell_panels.spl`, `vulkan_delivery_telemetry.spl`, `resource_loading_and_storage.spl`, `paired_chrome_rank_and_render_credit.spl`) pass their respective unit specs and repo primitive/mutation/env guards.

## Primary Workflow

1. Run `SIMPLE_LIB=src bin/simple test test/03_system/app/browser/feature/simple_browser_parallel_streams_qual_spec.spl --mode=interpreter`.
2. Verify Stream A Hangul autocomplete ranking, history range clear, SHA-256 download gating, untrusted error surface badging, and pinned-first recovery SDN (`verify_stream_a_shell_panels()`).
3. Verify Stream E exact 4K RGBA8 byte count (`33,177,600`), 64x64 dirty tile damage savings (`>99%`), UHD 60/120 Hz resolution monotonicity rejection (`FAIL_NON_MONOTONIC_RESOLUTION_COST`), and swapchain/device-loss restoration preserving uncommitted form edits (`verify_stream_e_vulkan_telemetry()`).
4. Verify Stream F `nosniff` MIME blocking, SRI verification, classic-before-defer script ordering, `no-store`/`304`/`offline`/epoch cancellation in HTTP cache, cross-port origin isolation, `HttpOnly`/`Secure` cookie enforcement, and signed-out profile reset (`verify_stream_f_loading_and_storage()`).
5. Verify Stream G/B6 incomplete-list acceptance without fabricated tails, single-writer `(region, registrable_domain)` Chrome/Simple paired scheduling, replay-preserves-live-failure immutability with `[REDACTED]` scrubbing, earliest-stage divergence grouping, and `observed_rendered` vs `structural_only` DrawIR render credit (`verify_stream_g_rank_scrubber_and_render_credit()`).

## Unsupported and Limitations

- Live 1,600-slot public network traversal and multi-OS physical Vulkan device swapchain captures remain external runner responsibilities outside deterministic headless specs.

## Scenarios

- **Stream A Shell Panels (`REQ-SBVP-009`):** Ranks bookmark `"한국어 뉴스"` first while stripping `javascript:`, clears visited URLs inside `[900, 1500]`, verifies SHA-256 download completion vs tamper rejection, classifies `tls_cert_invalid` with retry disabled, and round-trips tab recovery SDN.
- **Stream E Vulkan Delivery Telemetry (`REQ-SBVP-010`):** Computes `33,177,600` RGBA8 bytes at 3840x2160, achieves `>9900` bps transfer savings for a 128x128 dirty rect, rejects non-monotonic 1080p>4K frame timings, and recovers from swapchain resize and `VK_ERROR_DEVICE_LOST` with `uncommitted_form_edits = On` and stale frame dropping.
- **Stream F Loading & Origin Storage (`REQ-SBVP-011`):** Rejects `text/plain` ES modules under `nosniff`, executes verified classic script before deferred script, refuses `no-store` caching, refreshes via `304`, cancels stale epoch-1 requests, rejects `Secure` cookies over non-loopback `http://`, hides `HttpOnly` cookies from `document.cookie`, and wipes state on signed-out reset.
- **Stream G/B6 Ranking, Chrome Scheduler & DrawIR Render Credit (`REQ-SBVP-012`):** Imports explicit `incomplete` manifests, builds serialized cold/warm paired runs, preserves live `PRODUCT_FAIL` even when replay passes, scrubs tokens/cookies/Bearer auth, clusters 2 regions at earliest stage `style_layout`, and separates `observed_rendered` from `structural_only`.

## Evidence Captures

```text
protocol_text captures verified per scenario:
- https://news.example.kr/, Completed:Failed:app.tar.zst:download.bin, tls_cert_invalid:https://expired.example.test:retry=off
- 33177600 bytes, PASS:FAIL_NON_MONOTONIC_RESOLUTION_COST:Restored:On, dropped_stale=1
- BlockedMimeNosniff+Executed, cancelled=1, Miss:NeedsRevalidation:WarmHit304, cookie/port isolation + reset
- INCOMPLETE_LIST:2:On, PRODUCT_FAIL + scrubbed tokens, 1 group at style_layout across 2 regions, observed_rendered:structural_only
```

## Verification and Troubleshooting

- Run `SIMPLE_SEED=bin/simple sh scripts/check/sspec-score-seed-lane.shs test/03_system/app/browser/feature/simple_browser_parallel_streams_qual_spec.spl` and verify `GATE >= 95`, `SCAN >= 95`, and `0` blockers.
- Regenerate `Source SHA-256` from `sha256sum test/03_system/app/browser/feature/simple_browser_parallel_streams_qual_spec.spl` whenever the `.spl` spec changes.

## Generation History
