# Detail Design — Simple Browser Production & Web Compatibility (Carbon)

**Date:** 2026-12-08 (KST)
**Architecture:** [simple_browser_production_web_compatibility_carbon_v1.md](../../../04_architecture/simple_browser_production_web_compatibility_carbon_v1.md)
**Carbon Review & Replan:** [simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md](../../../03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md)

---

## 1. Canonical SDN Policy & Record Schemas (v1)

All policy, corpus, run, motion, and failure artifacts default to SDN (`std.common.sdn`) with optional explicit `--json` export (`std.common.json`).

### 1.1 `config/ui/browser_production_compat_policy_v1.sdn` (`simple.browser-prod-compat-policy/v1`)
- **Top-level scalar keys:** `schema`, `proposal_date`, `release_line`, `planned_sites_target` (`1500`), `planned_pages_target` (`30000`), `planned_journeys_target` (`3000`), `frame_4k_p95_budget_ms_tenths` (`167` = `16.7 ms`), `paired_perf_blocks_min` (`30`), `perf_joint_sum_ceiling_milli` (`2000`), `min_loop_periods` (`3`), `max_dynamic_mask_pct` (`15`), `primary_content_mask_allowed` (`false`), `overall_usable_min_bps` (`9800`), `market_usable_min_bps` (`9500`), `market_journey_min_bps` (`9500`), `soak_navigations_min` (`10000`), `qualifying_consecutive_runs_min` (`2`).
- **Tables:**
  - `feature_owners |domain_id, priority, carbon_pack, source_owner, req_id|` (8 rows)
  - `launch_markets |market_id, country, primary_locale, script_direction, min_sites|` (10 rows; `SA` = `rtl`, others = `ltr`)
  - `milestones |milestone_id, sites, pages, journeys, gate_mode|` (`M0..M4`)
  - `run_verdicts |verdict_code, counts_as_pass, counts_in_planned_denominator, counts_in_comparable_denominator|` (`PASS`, `ENGINE_FAIL`, `CRASH`, `TIMEOUT`, `REFERENCE_DISAGREEMENT`, `ENV_BLOCKED`, `LIVE_ACCESS_RESTRICTED`, `EXPECTED_UNSUPPORTED`)

### 1.2 Frozen Execution & Triage Schemas (`BPWC-W1..W4`)
- `simple.browser-corpus-manifest/v1`: `corpus_id`, `site_family`, `registrable_domain`, `rank_source`, `rank_date`, `country`, `rank_position`, `supplement_status`, `observed_locale`, `route_template`, `warc_sha256`, `rights_retention`, `critical_selectors`, `viewport_bundle`.
- `simple.browser-qual-run/v1`: `run_id`, `binary_sha256`, `producer_kind` (`self_hosted` | `seed_diagnostic`), `git_commit`, `os_arch`, `gpu_driver`, `engine_kind`, `actual_backend`, `fallback_reason`, `paired_blocks`, `cache_state`, `result_digest`, `cold_nav_ms`, `warm_p50_ms`, `warm_p95_ms`, `peak_rss_kib`, `vram_kib`, `verdict`.
- `simple.browser-motion-compare/v1`: `track_id`, `clock_domain` (`document_timeline` | `image_frame` | `media_time` | `scroll_offset` | `app_tick`), `trigger_unix_us`, `capture_boundary`, `lost_frames`, `playback_rate_milli`, `iteration`, `geometry_x`, `geometry_y`, `geometry_w`, `geometry_h`, `mask_area_pct`, `primary_content_masked`, `frame_fnv1a_digest`, `comparison_status`.
- `simple.browser-failure-record/v1`: `failure_id`, `template_or_action_id`, `last_completed_step`, `redacted_redirect_chain`, `diff_strip_cas_sha256`, `geometry_delta_px`, `console_trace_digest`, `crash_dump_id`, `replay_cmd`, `waiver_owner`, `waiver_issue`, `waiver_expiry`.

---

## 2. Pure-Simple Policy Gate Evaluator (`src/app/browser/qual_policy_v1.spl`)

Implements fail-closed policy parsing and evaluation in `app.browser.qual_policy_v1` with zero direct `rt_*` calls (delegates file reads to `std.nogc_sync_mut.io.file_ops.file_read_regular_no_follow_bounded`):

1. **`parse_browser_prod_compat_policy_sdn_v1(raw: text) -> BrowserProdCompatPolicySummaryV1`** and **`load_browser_prod_compat_policy_v1(path: text) -> BrowserProdCompatPolicySummaryV1`:**
   - Validates `schema == "simple.browser-prod-compat-policy/v1"`, exact 4 table header signatures, strict row arity (`5`, `5`, `5`, `4` columns), `_verdict_semantics_valid` on all 8 `run_verdicts` codes, duplicate/unknown scalar key rejection, indented-outside-table rejection, duplicate-free table IDs, `planned_sites/pages/journeys >= 1500/30000/3000`, `1 <= frame_4k_p95_budget_ms_tenths <= 167`, `paired_perf_blocks_min >= 30`, `min_loop_periods >= 3`, `1 <= max_dynamic_mask_pct <= 15`, `primary_content_mask_allowed == false`, `overall_usable_min_bps` in `[9800, 10000]`, `market_usable_min_bps` and `market_journey_min_bps` in `[9500, 10000]`, `p0_owner_count >= 1`, `rtl_market_count >= 1`, `milestone_count >= 5`, and `verdict_count >= 8`.
2. **`evaluate_m0_baseline_harness_gate_v1(...) -> text`:**
   - Rejects seed-only runs (`DIAGNOSTIC_SEED_ONLY`), requires 64-hex manifest digest (`FAIL_INVALID_MANIFEST_DIGEST`), verifies intentional wrong screenshot fails `pixel_region_oracle` (`FAIL_WRONG_SCREENSHOT_ORACLE`), verifies broken click fails `action_postcondition_oracle` (`FAIL_BROKEN_CLICK_ORACLE`), and requires both `killed_renderer_recovered` and `broker_survived` (`FAIL_CRASH_RECOVERY`).
3. **`evaluate_motion_comparison_gate_v1(...) -> text`:**
   - Enforces Section `3a` fail-closed precedence:
     1. Missing clock provenance or `lost_capture_frames != 0` -> `"INCONCLUSIVE_TIMING"`
     2. `primary_content_masked == true` -> `"DISQUALIFIED_PRIMARY_MASKED"`
     3. `max_dynamic_mask_pct` outside `(0, 15]` or `dynamic_mask_pct` outside `[0, max_dynamic_mask_pct]` -> `"FAIL_MASK_BUDGET_EXCEEDED"`
     4. `chrome_motion_px < 0`, `simple_motion_px < 0`, `chrome_motion_px > 0 and simple_motion_px <= 0`, or loop mode with `chrome_motion_px <= 0 or simple_motion_px <= 0` -> `"FAIL_FROZEN_MOTION"`
     5. Loop mode with `observed_periods < 3` or `ordered_intermediate_states < 3` -> `"INCONCLUSIVE_UNDERSAMPLED"`
     6. Loop mode with `period_ambiguous == true` -> `"INCONCLUSIVE_AMBIGUOUS_PERIOD"`
     7. Loop mode with negative tolerance or `period_drift_ms` outside `[0, period_tolerance_ms]` -> `"FAIL_PERIOD_DRIFT"`
     8. `checkpoint_tolerance_bps` outside `[0, 10000]` or `max_checkpoint_diff_bps` outside `[0, checkpoint_tolerance_bps]` -> `"FAIL_CHECKPOINT_DIVERGENCE"`
     9. Otherwise -> `"PASS"`.
4. **`evaluate_release_cohort_gate_v1(...) -> text`:**
   - Uses frozen `planned_pages` (`<= 900000000000000`) as the demonstrated denominator (`ENV_BLOCKED` counts against `overall_bps` and `market_bps`), enforces `0 <= worst_market_passed_pages <= worst_market_planned_pages <= planned_pages` (`<= passed_pages`) and `0 <= worst_market_passed_journeys <= worst_market_planned_journeys`, computes `comparable_bps` separately, and blocks on `< 9800` bps overall, `< 9500` bps worst-market pages/journeys, `critical_journeys_failed != 0`, `open_p0_blockers != 0`, `measured_navigations < 10000`, `invalid_waivers != 0`, `consecutive_qualifying_runs < 2`, or `!rollback_exercised`.
5. **`evaluate_perf_joint_gate_v1(...) -> text`:**
   - Requires `producer_is_self_hosted == true` (`DIAGNOSTIC_SEED_ONLY` otherwise), `paired_blocks >= 30` (`FAIL_INSUFFICIENT_PAIRED_BLOCKS`), bounded positive inputs (`1..9000000000000`), `candidate_p95_us <= hard_budget_p95_us` (`FAIL_HARD_BUDGET_P95`), `candidate_rss_kib <= hard_budget_rss_kib` (`FAIL_HARD_BUDGET_RSS`), upward-rounding fixed-point ratios matching `simulation_profile.spl`, and when either regresses (`candidate_p95_us > baseline_p95_us` or `candidate_rss_kib > baseline_rss_kib`), verifies `ratio_p95_milli + ratio_rss_milli < 2000` (`FAIL_JOINT_TRADEOFF_EXCEEDED`; equal `candidate == baseline` yields `joint_milli == 2000` with zero regression).

---

## 3. Planned Subsystems (`BPWC-W1` - `BPWC-W4`)

### 3.1 Process Isolation (`RenderSurfaceLeaseV1`, `BPWC-W1`)
- `BrowserServiceBroker` spawns `browser_renderer_worker` per `(profile_id, site_origin_key)`.
- `RenderSurfaceLeaseV1` tracks `(tab_id, document_generation, width, height, shm_fd_token, frame_epoch, dirty_rect_count)`.
- Heartbeat watchdog (`500 ms` probe, `3` missed beats -> `CRASH_WORKER_HUNG`) triggers worker termination, lease revocation, sibling-tab preservation, and restorable navigation reload without dropping `BrowserServiceBroker` or `gui_window.spl`.

### 3.2 `CompositedTrackTableV1` SoA Layer/Clock Graph (`BPWC-W3`)
- Parallel flat arrays (`track_id: [i32]`, `parent_track: [i32]`, `clock_domain: [i32]`, `layer_reason_mask: [u32]`, `bounds_x/y/w/h: [i32]`, `opacity_milli: [i32]`, `transform_slot: [i32]`, `tile_plan_slot: [i32]`) populate `DrawIrComposition.batches` and close `tools/composite_diff` `no-layerization` and `trigger-property-absent`.
- Opaque-loop analyzer computes normalized circular autocorrelation at `>= 4x` Nyquist sampling over `(bounds_x, bounds_y, opacity_milli, tile_fnv1a_checksum)` and verifies `>= 3` complete periods with zero sub-harmonic ambiguity.

### 3.3 `ObjectStore` Shape-Guarded JIR & `DomIdentityIndex` Benchmarks (`BPWC-W4`)
- Extend `js_jir_lower.spl` to admit simple shaped constructors and property getters (`vm_object_store.spl` shape ID guard -> `TRAP_DEOPT` on prototype mutation, setter, `delete`, or freeze).
- **Keep `DomIdentityIndex` (`dom_identity_index.spl`) zero-whole-document-rebuild on leaf edits across `128`, `1,024`, and `10,000` nodes, counting nodes copied, index rebuilds, wrapper allocations, and dirty ancestors separately.**

### 3.4 Unified Browser GUI Theme & CSS Media Preference Authority (`C8`, `BPWC-W1`)
- Full detail design: [simple_browser_gui_theme_carbon_design_2026-12-08.md](simple_browser_gui_theme_carbon_design_2026-12-08.md).
- `src/app/browser/gui_theme_v1.spl` maps `fluid_light`, `fluid_dark`, `aetheric_dark`, and `aqua_light` snapshots into `BrowserChromePaletteV1` + `data-wm-theme-*` + `hosted-theme-init-v1` wire verification, while `simple_web_configure_media_preferences` drives CSS Media Queries Level 5 `@media (prefers-color-scheme)` and `@media (prefers-reduced-motion)` inside `simple_gc_async_mut` (`1.3.0`).
