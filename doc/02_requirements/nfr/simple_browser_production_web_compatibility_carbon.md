# Non-Functional Requirements — Simple Browser Production & Web Compatibility (Carbon)

**Date:** 2026-12-08 (KST)
**Status:** Active
**Feature Requirements:** [simple_browser_production_web_compatibility_carbon.md](../feature/simple_browser_production_web_compatibility_carbon.md)

---

## Measurable Non-Functional Targets & Verification Gates

| ID | Category | Target / Budget | Verification Mechanism |
|---|---|---|---|
| **NFR-BPWC-001** | **60 Hz 4K Steady-Frame Latency** | `p95 <= 16.7 ms` (`167` tenths of ms) for named `3840x2160` steady-frame fixtures on qualified reference hardware; measure `input -> script -> style -> layout -> DrawIR -> upload -> composite -> present` including queueing separately from out-of-band readback. | `web_render_4tier_chrome_spec.spl`, `browser_production_compat_carbon_policy_spec.spl`, `config/ui/browser_production_compat_policy_v1.sdn` |
| **NFR-BPWC-002** | **Statistical Parity & Resource Joint Bound** | `>= 30` alternating paired candidate/baseline blocks (`perf_joint_compare_v1`): `candidate_p95 / baseline_p95 + candidate_rss / baseline_rss < 2.0` (`< 2000` milli), plus JS object corpus `<= 2.0x` Chromium, large array/map `<= 1.0x` Bun with lower RSS, and dense AOT kernels `<= 1.2x` Clang. | `evaluate_perf_joint_gate_v1` in `src/app/browser/qual_policy_v1.spl` |
| **NFR-BPWC-003** | **Release Coverage & Stability Floor** | Overall usable pages `>= 98.00%` (`9800` bps), every market `>= 95.00%` (`9500` bps), every market journeys `>= 95.00%` (`9500` bps), `0` failed critical journeys, `0` open P0 security/data-loss/crash defects, `>= 10,000` measured navigations per platform, `>= 2` consecutive qualifying candidate runs + exercised rollback. | `evaluate_release_cohort_gate_v1` in `src/app/browser/qual_policy_v1.spl` |
| **NFR-BPWC-004** | **Motion Verification Fidelity** | `>= 3` complete periods observed for opaque loops, dynamic mask area `<= 15%`, `primary_content_mask_allowed = false`, `0` lost capture frames for valid timing verdicts (`INCONCLUSIVE_TIMING` otherwise). | `evaluate_motion_comparison_gate_v1` in `src/app/browser/qual_policy_v1.spl` |
| **NFR-BPWC-005** | **Repo Tree & Capture Storage Hygiene** | `0` bulk WARC/PNG corpus files committed inside git (`check-tree-size-push.shs` `±0.15%` band); passing 4K sweep evidence uses compact per-tile FNV-1a vectors (`<= 1,080 B` per 4K frame, `< 500 MB` per 120k-execution sweep) with full PNGs retained on failures/canaries only. | `scripts/check/check-tree-size-push.shs`, CAS manifest SHA-256 verification |
| **NFR-BPWC-006** | **Carbon Build, Closure & Guard Hygiene** | `0` Carbon pack ABI breaks (`build-carbon-libs.shs --check-versions`), `0` `src/app/cli/main.spl` closure growth (`<= 1669`), `0` direct `rt_env_*`/`rt_process_*` calls, `0` added bare-primitive public API violations, `0` `Option == nil` mixes, and `0` `*_spec.spl` files under `doc/06_spec/`. | Mandatory local & CI checks (`versioning-local-check`) |
| **NFR-BPWC-007** | **GUI Theme Contrast & Deterministic Snapshot Parity** | Active browser GUI theme contrast `>= 4500` milli (`>= 4.5:1`), deterministic 64-hex `source_manifest_sha256` and `material_sha256`, matching `WmContentFrame.theme_id` and `hosted-theme-ready-v1` identity, and `0` unattributed hardcoded palette overrides bypassing `gui_theme_v1.spl`. | `evaluate_gui_theme_parity_gate_v1`, `browser_gui_theme_media_spec.spl`, `browser_gui_theme_and_carbon_qual_spec.spl` |
