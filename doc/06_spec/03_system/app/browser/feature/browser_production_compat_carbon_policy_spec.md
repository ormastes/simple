# Simple Browser Production & Web Compatibility Carbon Policy — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [browser_production_compat_carbon_policy_spec.spl](../../../../../test/03_system/app/browser/feature/browser_production_compat_carbon_policy_spec.spl); full Stage-4 `spipe-docgen` is not deployed on this host)
**Source SHA-256:** `1d93a0aee7264e083cad99221cda5b76745c5a9207b7c0875bcbb6e8fe8e6d61`
**Requirements Covered:** `REQ-BPWC-001`, `REQ-BPWC-002`, `REQ-BPWC-003`, `REQ-BPWC-004`, `REQ-BPWC-005`, `REQ-BPWC-006`, `REQ-BPWC-007`, `REQ-BPWC-008`, `REQ-BPWC-009`, `REQ-BPWC-010`
**Plan, Architecture & Design:** [simple_browser_production_and_web_compatibility_plan_2026-12-08.md](../../../../03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_plan_2026-12-08.md) · [simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md](../../../../03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md) · [simple_browser_production_web_compatibility_carbon_v1.md](../../../../04_architecture/simple_browser_production_web_compatibility_carbon_v1.md) · [simple_browser_production_web_compatibility_carbon_design_2026-12-08.md](../../../../05_design/ui/web/simple_browser_production_web_compatibility_carbon_design_2026-12-08.md)

## Purpose

Documents the fail-closed operator policy, M0 baseline harness, Section 3a Chrome motion comparison oracle, Section 4 paired `perf_joint_compare_v1` statistical gate, and Section 5 frozen-denominator release gates enforced by [browser_production_compat_policy_v1.sdn](../../../../../config/ui/browser_production_compat_policy_v1.sdn) and [qual_policy_v1.spl](../../../../../src/app/browser/qual_policy_v1.spl).

## Audience

Browser app shell, browser engine, Engine2D, JS/SimpleScript, qualification runner, and release engineering maintainers qualifying Simple Browser releases on `release/1.0.0`.

## Scope

Covers `BPWC-W0` policy parsing and deterministic gate evaluation across 8 P0/P1 owner domains, 10 launch markets, milestones `M0..M4`, 8 run verdict classes, Section 3a motion rules, Section 4 paired time+RSS bounds, and Section 5 frozen-denominator release rules.

## Assumptions and Preconditions

- [browser_production_compat_policy_v1.sdn](../../../../../config/ui/browser_production_compat_policy_v1.sdn) is present on disk and uses `schema: "simple.browser-prod-compat-policy/v1"`.
- Qualification runs distinguish self-hosted Stage-4 binaries (`producer_is_self_hosted: true`) from Rust seed diagnostic runs (`DIAGNOSTIC_SEED_ONLY`).

## Primary Workflow

1. Run `SIMPLE_LIB=src bin/simple test test/03_system/app/browser/feature/browser_production_compat_carbon_policy_spec.spl --mode=interpreter`.
2. Load `config/ui/browser_production_compat_policy_v1.sdn` via `inspect_browser_prod_compat_policy_catalog()`.
3. Execute M0 negative controls (`verify_m0_negative_controls_and_crash_recovery`), Section 3a motion checks (`verify_chrome_motion_comparison_oracle`), and combined Section 4 paired perf blocks + Section 5 frozen-denominator cohort checks (`verify_release_cohort_and_perf_joint_gates`).

## Unsupported and Limitations

- Live multi-process `browser_renderer_worker` IPC (`BPWC-W1`), external CAS WARC replay (`BPWC-W2`), `CompositedTrackTableV1` + standalone Chrome CDP sweeps (`BPWC-W3`), and 30-block live Chromium/Bun/Clang runs (`BPWC-W4`) are scheduled for subsequent Carbon waves and are not claimed as executed here.

## Scenarios

- **Policy Manifest & Ownership Validation (`REQ-BPWC-001`, `REQ-BPWC-002`, `REQ-BPWC-007`, `REQ-BPWC-008`):** Load `config/ui/browser_production_compat_policy_v1.sdn` and assert 8 owners, 10 launch markets (1 RTL `ar-SA`), 5 milestones (`M0..M4`), 8 run verdicts, `1500` sites / `30000` pages / `3000` journeys, `16.7 ms` (`167` tenths) 4K p95 budget, `4` GUI themes, and `4500` milli WCAG AA floor.
- **M0 Reproducible Baseline & Negative Controls (`REQ-BPWC-003`, `REQ-BPWC-006`):** Assert self-hosted M0 passes with 64-hex digest, wrong screenshot failing `pixel_region_oracle`, broken click failing `action_postcondition_oracle`, and killed renderer recovering with live broker; reject swapped oracles (`FAIL_WRONG_SCREENSHOT_ORACLE`), failed recovery (`FAIL_CRASH_RECOVERY`), and seed-only binaries (`DIAGNOSTIC_SEED_ONLY`).
- **Section 3a Chrome Motion Comparison (`REQ-BPWC-004`):** Pass finite checkpoints and valid 3-period opaque loops; reject frozen motion (`FAIL_FROZEN_MOTION`), primary-content dynamic masks (`DISQUALIFIED_PRIMARY_MASKED`), undersampled loops (`INCONCLUSIVE_UNDERSAMPLED`), period drift (`FAIL_PERIOD_DRIFT`), and lost capture frames (`INCONCLUSIVE_TIMING`).
- **Section 4 `perf_joint_compare_v1` & Section 5 Frozen-Denominator Release Gates (`REQ-BPWC-005`, `REQ-BPWC-006`, `REQ-BPWC-008`):** Pass `>= 30` paired blocks with upward-rounded fixed-point ratios satisfying `ratio_p95 + ratio_rss < 2.0` whenever either regresses, `9850 bps` overall (`comparable_bps=9900`), `>= 9500 bps` worst-market pages/journeys, `>= 10000` navigations, `2` consecutive RC runs, and exercised rollback; reject `< 30` blocks, single-run RC / missing rollback (`FAIL_CANDIDATE_OR_ROLLBACK`), and `min_loop_periods < 3`.
- **Unified GUI Theme Parity & CSS Media Preference Gate (`REQ-BPWC-009`, `REQ-BPWC-010`):** Validate `evaluate_gui_theme_parity_gate_v1` passes with `4` themes, `>= 4500` contrast, `@media` pixel flips, worker theme wire handshake, and `0` hardcoded chrome bypasses; reject bypasses (`FAIL_HARDCODED_CHROME_BYPASS`) and seed-only binaries (`DIAGNOSTIC_SEED_ONLY`).

## Evidence Captures

```text
protocol_text captures retained per scenario:
- BrowserProdCompatPolicySummaryV1 schema, 8 owners, 10 markets, 5 milestones, 8 verdicts
- M0 PASS and FAIL_WRONG_SCREENSHOT_ORACLE / FAIL_CRASH_RECOVERY / DIAGNOSTIC_SEED_ONLY diagnostics
- Section 3a PASS, FAIL_FROZEN_MOTION, DISQUALIFIED_PRIMARY_MASKED, INCONCLUSIVE_UNDERSAMPLED, FAIL_PERIOD_DRIFT, INCONCLUSIVE_TIMING
- Section 4/5 perf=PASS|joint_milli= and release=PASS|overall_bps=9850|comparable_bps=9900, plus fail-closed adverse verdicts
```

## Verification and Troubleshooting

- Verify the mirror score with `sh scripts/check/sspec-score-seed-lane.shs test/03_system/app/browser/feature/browser_production_compat_carbon_policy_spec.spl` (setting `SIMPLE_SEED=bin/simple` on bootstrap-seed-only hosts).
- If `parse_browser_prod_compat_policy_sdn_v1` returns `ok=false`, inspect `summary.error` for schema mismatch, malformed table row arity, duplicate keys/IDs, unknown keys, tampered verdicts, or relaxed thresholds.

## Generation History

- `2026-12-08`: Authored initial operator manual alongside `BPWC-W0` (`AUTHORED`, awaiting Stage-4 `spipe-docgen` deployment for automated regeneration).
