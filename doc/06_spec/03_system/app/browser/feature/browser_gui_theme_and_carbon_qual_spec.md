# Simple Browser Unified GUI Theme & BPWC-W1..W4 Carbon Qualification — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [browser_gui_theme_and_carbon_qual_spec.spl](../../../../../test/03_system/app/browser/feature/browser_gui_theme_and_carbon_qual_spec.spl); full Stage-4 `spipe-docgen` is not deployed on this host)
**Source SHA-256:** `eca201008bdc02fb97dc8d1dec7657f623b22e839a866fe9467e12109f221e6f`
**Requirements Covered:** `REQ-BPWC-003`, `REQ-BPWC-004`, `REQ-BPWC-005`, `REQ-BPWC-006`, `REQ-BPWC-008`, `REQ-BPWC-009`, `REQ-BPWC-010`
**Plan, Architecture & Design:** [simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md](../../../../03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md) · [simple_browser_production_web_compatibility_carbon_v1.md](../../../../04_architecture/simple_browser_production_web_compatibility_carbon_v1.md) · [simple_browser_gui_theme_carbon_design_2026-12-08.md](../../../../05_design/ui/web/simple_browser_gui_theme_carbon_design_2026-12-08.md)

## Purpose

Documents end-to-end verification of Simple Browser's unified GUI theme authority ([gui_theme_v1.spl](../../../../../src/app/browser/gui_theme_v1.spl)), live CSS Media Queries Level 5 `@media (prefers-color-scheme)` & `(prefers-reduced-motion)` pixel cascade, hosted worker theme wire handshake, and the pure-Simple `BPWC-W1..W4` qualification modules.

## Audience

Browser shell, UI theme compiler, browser_engine, Engine2D, and qualification engineers working on `release/1.0.0`.

## Scope

Covers real interactive-shell frame painting across light/dark themes, themed `render_adapter` HTML output, small-viewport engine pixel diffs under media queries, worker crash/respawn leases, 10-market 80/20 SHA-256 CAS verification, 135-tile visual signatures, SoA motion promotion, and 30-block AB/BA paired performance receipts.

## Assumptions and Preconditions

- [browser_m0_corpus_manifest_v1.sdn](../../../../../config/ui/browser_m0_corpus_manifest_v1.sdn) is present with 20 deterministic fixtures across 10 launch markets.
- `browser_engine` media preferences default to `"light|no-preference"` and restore after theme test switches.

## Primary Workflow

1. Run `SIMPLE_LIB=src bin/simple test test/03_system/app/browser/feature/browser_gui_theme_and_carbon_qual_spec.spl --mode=interpreter`.
2. Switch shell compositor themes (`fluid_light` vs `aetheric_dark`) and inspect `@media` pixel output.
3. Run `BPWC-W1..W4` harnesses (`verify_w1_supervisor_recovery_and_m0_probes`, `verify_w2_corpus_cas_and_tile_signatures`, `verify_w3_motion_and_w4_paired_perf_campaign`).

## Unsupported and Limitations

- Uses lightweight 160x100 / 24x16 / 30x18 deterministic fixtures in interpreter CI rather than launching live 1,500-site external WARC crawls or external Chromium binaries (`BPWC-W2-OPS..W8`).

## Scenarios

- **Unified GUI Theme & `@media prefers-*` Pixels (`REQ-BPWC-009`, `REQ-BPWC-010`):** Verify `fluid_light` vs `aetheric_dark` toolbar pixel changes, `aqua_light` HTML `data-wm-theme` attrs + metadata, and live `render_html_to_pixel_array` pixel flips under `@media (prefers-color-scheme: dark)` and `@media (prefers-reduced-motion: reduce)`.
- **`BPWC-W1` Worker Supervisor & M0 Probes (`REQ-BPWC-003`, `REQ-BPWC-006`, `REQ-BPWC-009`):** Detect `1500 ms` missed-heartbeat `CRASH_WORKER_HUNG`, kill/respawn crashed worker tab preserving sibling tabs, broker, and worker theme handshake, and verify `pixel_region_oracle` / `action_postcondition_oracle` negative controls.
- **`BPWC-W2` 10-Market CAS & 135-Tile Signatures (`REQ-BPWC-002`, `REQ-BPWC-008`):** Verify 20/20 SHA-256 fixture payloads across 10 markets, `80/20` dev/holdout split `PASS`, and `1,080`-byte (`135 x u64`) tile diff detection.
- **`BPWC-W3` Composited Motion & `BPWC-W4` Paired Perf (`REQ-BPWC-004`, `REQ-BPWC-005`, `REQ-BPWC-008`):** Promote animated transform+opacity tracks while skipping static `z-index`, confirm `lost_capture_frames > 0` yields `INCONCLUSIVE_TIMING`, and evaluate 30 balanced AB/BA blocks with zero whole-index DOM rebuilds.

## Evidence Captures

```text
protocol_text captures retained per scenario:
- chrome_diff=true;html_ok=true;scheme_flip=true;motion_flip=true
- hung=CRASH_WORKER_HUNG;recover=PASS;siblings=1;wrong=pixel_region_oracle;click=action_postcondition_oracle
- split=PASS;markets=10;cas=20/20;bytes=1080;diff_bps=74
- promoted=1;motion_ok=PASS;motion_lost=INCONCLUSIVE_TIMING;perf=PASS|joint_milli=...;rebuilds=0
```

## Verification and Troubleshooting

- Verify the mirror score with `sh scripts/check/sspec-score-seed-lane.shs test/03_system/app/browser/feature/browser_gui_theme_and_carbon_qual_spec.spl`.

## Generation History

- `2026-12-08`: Authored initial operator manual covering unified GUI theme parity and `BPWC-W1..W4` (`AUTHORED`, awaiting Stage-4 `spipe-docgen` deployment).
