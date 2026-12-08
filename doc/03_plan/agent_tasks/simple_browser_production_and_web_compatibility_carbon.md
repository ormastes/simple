# Carbon Agent Tasks — Simple Browser Production & Web Compatibility

**Date:** 2026-12-08 (KST)
**Proposal:** [simple_browser_production_and_web_compatibility_plan_2026-12-08.md](../ui/web_browser/simple_browser_production_and_web_compatibility_plan_2026-12-08.md)
**Carbon Review & Replan:** [simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md](../ui/web_browser/simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md)
**Carbon Architecture v1:** [simple_browser_production_web_compatibility_carbon_v1.md](../../04_architecture/simple_browser_production_web_compatibility_carbon_v1.md)

---

## 1. Wave Execution Tracker

- [x] `BPWC-W0` (`2026-12-08` — `#15384`): Save Dec 8 proposal, Carbon Review/Replan (`C1-C7`), Carbon Architecture v1, Detail Design, Research, Requirements/NFR, Sys-Test Plan, `config/ui/browser_production_compat_policy_v1.sdn`, `src/app/browser/qual_policy_v1.spl`, Unit + System Modern SSpecs, Authored Manual, and Guide/LLM Wiki updates.
- [x] `BPWC-W1` (`M0-C` Harness & Unified GUI Theme `C8` — Pure-Simple Owners): Unify `gui_theme_v1.spl` (`fluid_light`, `fluid_dark`, `aetheric_dark`, `aqua_light`) across `main.spl`, `interactive_shell.spl`, and `render_adapter.spl`; implement CSS `@media (prefers-color-scheme)` & `(prefers-reduced-motion)` (`simple_gc_async_mut` `1.3.0`); register `simple_browser` (#24) in `compute_policy_tools.sdn` & `error_report_tools.sdn`; implement `render_surface_lease_v1.spl` (`RenderSurfaceLeaseV1`, `500 ms` heartbeat recovery, M0 negative controls) & `evaluate_gui_theme_parity_gate_v1`. *(Physical multi-OS Stage-4 `kill -9` soak stays gated on hosted CI runner deployment.)*
- [x] `BPWC-W2..W4` (`M1-C`, `3a`, `4` — Pure-Simple Qualification Owners in `src/app/browser_qual/`): Ship `corpus_cas_v1.spl` + `config/ui/browser_m0_corpus_manifest_v1.sdn` (10-market manifest, `<= 25` M0 fixtures, SHA-256 CAS check, 135-tile FNV-1a vector), `composited_motion_oracle_v1.spl` (`CompositedTrackTableV1` SoA promotion + 3-period Nyquist loop + 5 negative controls), and `perf_paired_runner_v1.spl` (`>= 30` AB/BA blocks + DOM leaf-edit rebuild=0 + SDN receipt). *(External 50-site WARC crawls, standalone Chrome CDP sweeps, and 30-block Chromium/Bun/Clang live hardware runs remain scheduled operational campaigns.)*
- [ ] `BPWC-W2-OPS` (`M1-C` Live Crawl): Execute 50-site / 500-page / 100-journey CAS WARC replay + WPT/Test262 pinned suites; fix top 3 user-visible failure clusters.
- [ ] `BPWC-W3-OPS` (`3a` Live CDP): Execute standalone Chrome CDP `Animation` + `LayerTree` sweeps against `--production-renderer` with radial-gradient/blur/SVG/`backdrop-filter` parity.
- [ ] `BPWC-W4-OPS` (`4` Live Perf): Finish `TODO 581-584`, remove `_eval_browser_host_fast_path` (`D14`), run 30-block hardware comparisons vs Chromium/Bun/Clang.
- [ ] `BPWC-W5` (`M2-C` 300-Site Beta): 300 sites / 6,000 pages / 600 journeys across Linux, macOS, Windows; region-aware masks; native IME + AX tree; 8h soak & low-memory profile; native-reader review.
- [ ] `BPWC-W6` (`M3-C` 1,500-Site RC): 1,500 sites / 30,000 pages / 3,000 journeys (`80/20` held-out), `>= 10,000` navigations/platform, physical GPU + IME, security/sandbox audit, signed update + exercised rollback drill, 2 consecutive passing RC runs.
- [ ] `BPWC-W7..W8` (`M4-C` Sustained Ops): Live regional drift canaries, weekly full replay + Speedometer 3.1/Bun/Clang benchmarks, monthly discovery refresh, consented crash/hang monitoring, optional 2,000-site expansion.

---

## 2. Cooperative Review Governance (`BPWC-W0..W4` & `C8`)

- **Sidecar Lanes:** `N/A` (single cohesive browser GUI theme & Carbon qualification-owner lane without sharded lower-model workers).
- **Merge Owner:** `work/browser-gui-theme-carbon-20261208` PR author (`--base release/1.0.0`).
- **Final Reviewer:** Independent `research` subagent + exact-head PR review comment before `--admin --merge`.

---

## 3. SSpec Acceptance Mapping

| Requirement | Executable SSpec (`test/`) | Manual (`doc/06_spec/`) | Wave |
|---|---|---|---|
| `REQ-BPWC-001`, `REQ-BPWC-008`, `REQ-BPWC-009` | `test/01_unit/app/browser/qual_policy_v1_spec.spl` | Unit spec (policy parser, GUI theme & gates) | `BPWC-W0/W1` |
| `REQ-BPWC-009`, `NFR-BPWC-007` | `test/01_unit/app/browser/browser_gui_theme_media_spec.spl` | Unit spec (GUI chrome theme + `@media prefers-*` pixel diff) | `BPWC-W1` |
| `REQ-BPWC-002..005`, `REQ-BPWC-010` | `test/01_unit/app/browser_qual/browser_qual_carbon_waves_spec.spl` | Unit spec (`W1..W4` lease, CAS, motion, paired perf) | `BPWC-W1..W4` |
| `REQ-BPWC-001..008`, `NFR-BPWC-001..004` | `test/03_system/app/browser/feature/browser_production_compat_carbon_policy_spec.spl` | `doc/06_spec/03_system/app/browser/feature/browser_production_compat_carbon_policy_spec.md` | `BPWC-W0` |
| `REQ-BPWC-001..010`, `NFR-BPWC-001..007` | `test/03_system/app/browser/feature/browser_gui_theme_and_carbon_qual_spec.spl` | `doc/06_spec/03_system/app/browser/feature/browser_gui_theme_and_carbon_qual_spec.md` | `BPWC-W1..W4` |
| `REQ-BPWC-004` (existing regression anchor) | `test/03_system/app/simple_web/feature/chrome_event_animation_gpu_compare_spec.spl` | `doc/06_spec/03_system/app/simple_web/feature/chrome_event_animation_gpu_compare_spec.md` | `BPWC-W3` |
| `NFR-BPWC-001` (4K tile anchor) | `test/05_perf/qualification/web_render_4tier_chrome_spec.spl` | `doc/06_spec/05_perf/qualification/web_render_4tier_chrome_spec.md` | `BPWC-W3/W4` |
