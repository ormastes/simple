# SPipe State — Simple Browser Production & Web Compatibility (Carbon)

## Task Type

feature

## Refined Goal

Save the December 8, 2026 Simple Browser production and web compatibility decision proposal on `release/1.0.0`, complete a Carbon architectural review, replan, and MDSOC/DOD redesign across process isolation, out-of-repo CAS corpus storage, composited motion tracks, shared-IR script execution, and M0-M4 qualification gates, and enforce the contract with a canonical SDN policy manifest, pure-Simple gate evaluator, Modern SSpec suite, and refreshed guides and LLM wiki entries.

## Acceptance Criteria

- **AC-1 (Source Proposal Reconstruction):** Save `doc/03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_plan_2026-12-08.md` preserving 100% of Sections 1-5 and restoring all four `<=` (`\u2264`) cells in Section 4.
- **AC-2 (Carbon Review & Replan):** Deliver `doc/03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md` with live `origin/release/1.0.0` (`4c18dc23bdb`) audit, zero-duplication ledger, findings `C1-C7`, replanned waves `BPWC-W0..W8` (`M0-C..M4-C`), 30-block `perf_joint_compare_v1` protocol, and independent Carbon review receipt.
- **AC-3 (Carbon Architecture v1 & Detail Redesign):** Deliver `doc/04_architecture/simple_browser_production_web_compatibility_carbon_v1.md` and `doc/05_design/ui/web/simple_browser_production_web_compatibility_carbon_design_2026-12-08.md` defining Carbon 16-pack ownership, broker vs `browser_renderer_worker` isolation (`RenderSurfaceLeaseV1`), `CompositedTrackTableV1` SoA track/layer graph over `TileLanePlan`, out-of-repo CAS WARC + FNV-1a tile-signature storage, pure-Simple CDP Chrome motion oracle, and frozen v1 SDN schemas.
- **AC-4 (SPipe Research, Requirements, Agent Tasks & Sys-Test Plan):** Deliver `doc/01_research/local/simple_browser_production_web_compatibility_carbon.md`, `doc/01_research/domain/simple_browser_production_web_compatibility_carbon.md`, `doc/02_requirements/feature/simple_browser_production_web_compatibility_carbon.md`, `doc/02_requirements/nfr/simple_browser_production_web_compatibility_carbon.md`, `doc/03_plan/agent_tasks/simple_browser_production_and_web_compatibility_carbon.md`, and `doc/03_plan/sys_test/simple_browser_production_web_compatibility_carbon.md` with zero lingering `*_options.md` files.
- **AC-5 (Canonical SDN Policy & Pure-Simple Gate Evaluator):** Ship `config/ui/browser_production_compat_policy_v1.sdn` and `src/app/browser/qual_policy_v1.spl` (`0` direct `rt_*` calls, `0` `Option == nil` mixes, `0` `src/app/cli/main.spl` closure growth, `0` Carbon pack ABI version bumps).
- **AC-6 (Modern SSpec Suite & Authored Manual):** Ship `test/01_unit/app/browser/qual_policy_v1_spec.spl`, `test/03_system/app/browser/feature/browser_production_compat_carbon_policy_spec.spl`, and `doc/06_spec/03_system/app/browser/feature/browser_production_compat_carbon_policy_spec.md` (`AUTHORED` provenance), achieving `GATE >= 95` (`0` blockers) and `SCAN >= 95` (`0` blockers) via `sh scripts/check/sspec-score-seed-lane.shs`, diagnostic execution pass, and deliberate-red calibration.
- **AC-7 (Independent Pro Review & Local Audits):** Pass independent high-capability subagent review (`0` unresolved P0/P1/P2 findings) and all repository audits (`build-carbon-libs.shs --check-versions`, `direct-env-runtime-guard.shs`, `compiler-sync-io-audit.shs`, `check-primitive-api-added.shs`, `check-nil-option-reader-mix.shs`, `doc/06_spec` `*_spec.spl == 0`).
- **AC-8 (Knowledge Update):** Refresh:
  - `doc/07_guide/app/simple_web_browser_fable_guide.md` (append Dec 8 Carbon Production & Web Compatibility contract + honest M0 vs `BPWC-W1..W8` scope)
  - `doc/07_guide/testing/gui_beauty_theme_check_guide.md`
  - `.claude/skills/simple_browser.md`
  - `doc/00_llm_process/feature_expert/browser/skill.md`
  - `doc/00_llm_process/layer_expert/browser_engine/skill.md`
  - `doc/00_llm_process/feature_expert/simple_web_shared_execution/skill.md`
  - `doc/08_tracking/bug/`: `N/A` (no new unfixed defects opened in this lane; existing bugs linked directly)
  - Must-check ledger v3 rows: `N/A` (no bootstrap ledger v3 rows added or altered)
- **AC-9 (Unified GUI Theme & CSS Media Preference Parity — `C8`):** Ship `src/app/browser/gui_theme_v1.spl`, wire `--theme` / `--reduced-motion` across `main.spl`, `interactive_shell.spl`, and `render_adapter.spl`, implement `@media (prefers-color-scheme)` & `(prefers-reduced-motion)` in `simple_web_html_layout_renderer_core_css_rules.spl` (`simple_gc_async_mut` `1.2.0 -> 1.3.0`), register `simple_browser` (#24) in `compute_policy_tools.sdn` & `error_report_tools.sdn` (lockstep with `spm` specs), and enforce via `evaluate_gui_theme_parity_gate_v1`.
- **AC-10 (Carbon Waves W1–W4 Pure-Simple Qualification Owners):** Ship `src/app/browser/render_surface_lease_v1.spl`, `config/ui/browser_m0_corpus_manifest_v1.sdn`, `src/app/browser_qual/corpus_cas_v1.spl`, `src/app/browser_qual/composited_motion_oracle_v1.spl`, and `src/app/browser_qual/perf_paired_runner_v1.spl` (`0` CLI closure growth) with unit + system SSpecs (`GATE >= 95`, `SCAN >= 95`).

## Cooperative Review

- **Lower-model sidecars:** `N/A` — single cohesive architectural, policy-schema, and gate-evaluator lane (`BPWC-W0`) executed directly without sharding.
- **Merge owner:** `work/browser-prod-compat-carbon-20261208` PR author targeting `release/1.0.0`.
- **Final reviewer:** Independent `pro` (`research` type) subagent (`Carbon Architecture & PR Reviewer`) + exact-head `gh pr review --comment` before `--admin --merge`.
- **Shared interface & SSpec helper names (frozen prior to implementation):**
  - Module: `app.browser.qual_policy_v1` (`BrowserProdCompatPolicySummaryV1`, `parse_browser_prod_compat_policy_sdn_v1`, `load_browser_prod_compat_policy_v1`, `evaluate_m0_baseline_harness_gate_v1`, `evaluate_motion_comparison_gate_v1`, `evaluate_release_cohort_gate_v1`, `evaluate_perf_joint_gate_v1`)
  - Manual `step("...")` helpers in `browser_production_compat_carbon_policy_spec.spl`: `inspect_browser_prod_compat_policy_catalog`, `verify_m0_negative_controls_and_crash_recovery`, `verify_chrome_motion_comparison_oracle`, `verify_release_cohort_and_perf_joint_gates`
  - Fail-fast placeholders: `N/A` (all 6 evaluator functions are implemented and executed directly in `BPWC-W0`)
  - Generated-manual review owner: Independent `pro` subagent + PR author (marked `AUTHORED` until Stage-4 `spipe-docgen` is deployed).

## Phase

verify-done

## Verification & Review Log (`2026-12-08`)

- **SSpec Modern Scorer (`sspec-score-seed-lane.shs`):**
  - `test/01_unit/app/browser/qual_policy_v1_spec.spl`: `GATE SCORE 100`, `SCAN SCORE 97`, `0` blockers (`46` real_asserts)
  - `test/03_system/app/browser/feature/browser_production_compat_carbon_policy_spec.spl`: `GATE SCORE 100`, `SCAN SCORE 100`, `0` blockers, `mirror=current` (`31` real_asserts)
- **Diagnostic Execution (`SIMPLE_LIB=src bin/simple test ... --mode=interpreter`):**
  - `qual_policy_v1_spec.spl`: `3 total, 3 passed, 0 failed`
  - `browser_production_compat_carbon_policy_spec.spl`: `7 total, 7 passed, 0 failed`
  - Deliberate-red calibration probe: `1 total, 0 passed, 1 failed` (`RC=1`)
- **Independent High-Capability Review (`df7245fa-6bd7-4f91-a9f3-27a9c3088a91`):** All 6 P1 and 5 P2 initial findings resolved and re-verified, plus final Detail Design Section 2 doc sync applied (`0` P0, `0` P1, `0` P2).
