# Carbon Agent Tasks — Simple Browser Production & Web Compatibility

**Date:** 2026-12-08 (KST)
**Proposal:** [simple_browser_production_and_web_compatibility_plan_2026-12-08.md](../ui/web_browser/simple_browser_production_and_web_compatibility_plan_2026-12-08.md)
**Carbon Review & Replan:** [simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md](../ui/web_browser/simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md)
**Carbon Architecture v1:** [simple_browser_production_web_compatibility_carbon_v1.md](../../04_architecture/simple_browser_production_web_compatibility_carbon_v1.md)

---

## 1. Wave Execution Tracker

- [x] `BPWC-W0` (`2026-12-08` — This PR): Save Dec 8 proposal, Carbon Review/Replan (`C1-C7`), Carbon Architecture v1, Detail Design, Research, Requirements/NFR, Sys-Test Plan, `config/ui/browser_production_compat_policy_v1.sdn`, `src/app/browser/qual_policy_v1.spl`, Unit + System Modern SSpecs, Authored Manual, and Guide/LLM Wiki updates (`0` Carbon pack ABI bumps, `0` CLI closure growth).
- [ ] `BPWC-W1` (`M0-C` Baseline Harness): Split `browser_renderer_worker` from `BrowserServiceBroker` (`RenderSurfaceLeaseV1`), register `simple_browser` (#24) in `compute_policy_tools.sdn` in lockstep with `spm` SSpec, prove `kill -9` recovery + M0 negative controls (`pixel_region_oracle`, `action_postcondition_oracle`).
- [ ] `BPWC-W2` (`M1-C` 50-Site Pilot & CAS Replay): Stand up `src/app/browser_qual/` (outside `cli/main.spl` closure), acquire 10-market corpus + external SHA-256 CAS WARC shards, wire WPT + Test262 pinned adapters, run 50 sites / 500 pages / 100 journeys, fix top 3 failure clusters.
- [ ] `BPWC-W3` (`3a` Composited Motion & Paint Parity): Wire `CompositedTrackTableV1` over `TileLanePlan`, close `tools/composite_diff` triggers, implement pure-Simple standalone Chrome CDP adapter + 3-period Nyquist loop check, enforce `--production-renderer` with radial-gradient/blur/SVG/`backdrop-filter` parity.
- [ ] `BPWC-W4` (`4` JS/SS/WASM/DOM Perf): Remove `_eval_browser_host_fast_path` bias (`D14`), finish `TODO 581-583` (`D10`), add shape-guarded JIR constructor/getter lowering (`TODO 584`), benchmark `DomIdentityIndex` (`128/1024/10k`) and 30-block `perf_joint_compare_v1` vs Chromium/Bun/Clang.
- [ ] `BPWC-W5` (`M2-C` 300-Site Beta): 300 sites / 6,000 pages / 600 journeys across Linux, macOS, Windows; region-aware masks; native IME + AX tree; 8h soak & low-memory profile; native-reader review.
- [ ] `BPWC-W6` (`M3-C` 1,500-Site RC): 1,500 sites / 30,000 pages / 3,000 journeys (`80/20` held-out), `>= 10,000` navigations/platform, physical GPU + IME, security/sandbox audit, signed update + exercised rollback drill, 2 consecutive passing RC runs.
- [ ] `BPWC-W7..W8` (`M4-C` Sustained Ops): Live regional drift canaries, weekly full replay + Speedometer 3.1/Bun/Clang benchmarks, monthly discovery refresh, consented crash/hang monitoring, optional 2,000-site expansion.

---

## 2. Cooperative Review Governance (`BPWC-W0`)

- **Sidecar Lanes:** `N/A` (single cohesive policy/architecture/SSpec lane; no sharded lower-model edit workers).
- **Merge Owner:** `work/browser-prod-compat-carbon-20261208` PR author (`--base release/1.0.0`).
- **Final Reviewer:** Independent `pro` (`research`) subagent (`Carbon Architecture & PR Reviewer`) + exact-head PR review comment before `--admin --merge`.

---

## 3. SSpec Acceptance Mapping

| Requirement | Executable SSpec (`test/`) | Manual (`doc/06_spec/`) | Wave |
|---|---|---|---|
| `REQ-BPWC-001`, `REQ-BPWC-008` | `test/01_unit/app/browser/qual_policy_v1_spec.spl` | Unit spec (policy parser & gates) | `BPWC-W0` |
| `REQ-BPWC-001..008`, `NFR-BPWC-001..004` | `test/03_system/app/browser/feature/browser_production_compat_carbon_policy_spec.spl` | `doc/06_spec/03_system/app/browser/feature/browser_production_compat_carbon_policy_spec.md` | `BPWC-W0` |
| `REQ-BPWC-004` (existing regression anchor) | `test/03_system/app/simple_web/feature/chrome_event_animation_gpu_compare_spec.spl` | `doc/06_spec/03_system/app/simple_web/feature/chrome_event_animation_gpu_compare_spec.md` | `BPWC-W3` |
| `NFR-BPWC-001` (4K tile anchor) | `test/05_perf/qualification/web_render_4tier_chrome_spec.spl` | `doc/06_spec/05_perf/qualification/web_render_4tier_chrome_spec.md` | `BPWC-W3/W4` |
