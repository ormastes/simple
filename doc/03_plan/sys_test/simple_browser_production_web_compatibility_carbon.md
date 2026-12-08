# System Test Plan — Simple Browser Production & Web Compatibility (Carbon)

**Date:** 2026-12-08 (KST)
**Proposal:** [simple_browser_production_and_web_compatibility_plan_2026-12-08.md](../ui/web_browser/simple_browser_production_and_web_compatibility_plan_2026-12-08.md)
**Policy Manifest:** [browser_production_compat_policy_v1.sdn](../../../config/ui/browser_production_compat_policy_v1.sdn)

---

## 1. Test Scope & Built-in Matcher Rules

All SSpec tests use SPipe built-in matchers only (`to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`), `step("...")` manual steps, `# @req` + `# @capture(...)` tags inside each `it` block, and zero `pass_todo` or tautological assertions.

## 2. Qualification Test Matrix (`BPWC-W0` Policy Gates + `BPWC-W1..W6` Live Lanes)

| Suite / Gate | Positive Scenarios | Negative / Adverse Controls | Built Status |
|---|---|---|---|
| **Policy Manifest (`qual_policy_v1_spec.spl` & `browser_production_compat_carbon_policy_spec.spl`)** | Loads `browser_production_compat_policy_v1.sdn` (`8` owners, `10` markets, `5` milestones, `8` verdicts, `16.7 ms` 4K budget). | Rejects wrong schema, malformed row arity, duplicate IDs, `primary_content_mask_allowed=true`, `min_loop_periods < 3`, and `paired_perf_blocks_min < 30`. | Active (`BPWC-W0`) |
| **M0 Baseline Harness (`evaluate_m0_baseline_harness_gate_v1`)** | Self-hosted binary, 64-hex manifest, wrong screenshot caught by `pixel_region_oracle`, broken click caught by `action_postcondition_oracle`, killed renderer recovered, broker alive -> `PASS`. | Rejects `seed` (`DIAGNOSTIC_SEED_ONLY`), swapped oracle attribution, unrecovered renderer crash, or dropped broker. | Active (`BPWC-W0`) |
| **Section 3a Motion Oracle (`evaluate_motion_comparison_gate_v1`)** | Matched finite checkpoints within tolerance; valid 3-period opaque loop with ordered intermediate states and bounded drift -> `PASS`. | Frozen Simple vs moving Chrome -> `FAIL_FROZEN_MOTION`; primary content masked -> `DISQUALIFIED_PRIMARY_MASKED`; `< 3` periods -> `INCONCLUSIVE_UNDERSAMPLED`; 2x period drift -> `FAIL_PERIOD_DRIFT`; lost frame -> `INCONCLUSIVE_TIMING`. | Active (`BPWC-W0`) |
| **Section 4 Joint Perf (`evaluate_perf_joint_gate_v1`)** | Self-hosted `>= 30` paired blocks within hard budgets and `ratio_p95 + ratio_rss < 2.0` -> `PASS`. | Rejects seed (`DIAGNOSTIC_SEED_ONLY`), `< 30` paired blocks, hard-budget breach, and `ratio_p95 + ratio_rss >= 2.0`. | Active (`BPWC-W0`) |
| **Section 5 Release Cohort (`evaluate_release_cohort_gate_v1`)** | `>= 98%` overall, `>= 95%` worst-market pages & journeys, `>= 10,000` navigations, `0` P0 blockers, `>= 2` qualifying runs, rollback exercised -> `PASS`. | Counts `ENV_BLOCKED` against demonstrated frozen denominator; rejects `< 98%` overall, `< 95%` market, failed critical journey, expired waiver, single RC run, or missing rollback drill. | Active (`BPWC-W0`) |
| **Live Browser Multi-Process, CDP & 1,500-Site Cohort** | Real `browser_renderer_worker` IPC, loopback CAS WARC replay, standalone Chrome CDP motion strips, 50/300/1,500-site sweeps. | Real `kill -9 <worker_pid>` recovery, deliberate bad PNG, deliberate broken click, lost frame capture injection. | Core owners active (`BPWC-W1..W4`); live hardware sweeps scheduled (`M1..M4`) |
| **GUI Theme & CSS Media Preference Parity (`REQ-BPWC-009`, `NFR-BPWC-007`)** | Resolves `fluid_light`, `fluid_dark`, `aetheric_dark`, `aqua_light`; proves `BrowserChromePaletteV1` contrast `>= 4500` milli, `data-wm-theme-*`, `hosted-theme-ready-v1` wire match, and real engine pixel differences on `@media (prefers-color-scheme)` & `(prefers-reduced-motion)`. | Rejects invalid 64-hex digests, contrast `< 4500`, CSS media color-scheme mismatch, WM stamp mismatch, worker handshake failure, and ignored `prefers-reduced-motion`. | Active (`BPWC-W1`) |
| **Carbon Waves W1–W4 Qualification Cores (`REQ-BPWC-010`)** | `RenderSurfaceLeaseV1` heartbeat + crash respawn preserving sibling tabs; `browser_m0_corpus_manifest_v1.sdn` (`<= 25` M0 fixtures, 80/20 split, CAS SHA-256, 135-tile FNV-1a vector); `CompositedTrackTableV1` SoA promotion + 3-period Nyquist loop; `>= 30` AB/BA paired blocks + DOM rebuild=0 + SDN receipt. | `3` missed heartbeats -> `CRASH_WORKER_HUNG`; wrong screenshot -> `pixel_region_oracle`; broken click -> `action_postcondition_oracle`; static `z-index`/`opacity` unpromoted; lost capture frame -> `INCONCLUSIVE_TIMING`; DOM `whole_index_rebuilds > 0` rejected. | Active (`BPWC-W1..W4`) |
