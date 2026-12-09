# Carbon Detail Design — Unified Browser GUI Theme & Waves W1–W4 Qualification Owners

**Date:** 2026-12-08 (KST)
**Architecture:** [simple_browser_production_web_compatibility_carbon_v1.md](../../../04_architecture/simple_browser_production_web_compatibility_carbon_v1.md)
**Carbon Review & Replan:** [simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md](../../../03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md)
**GUI & TUI Mockups:** [simple_browser_production_web_compatibility_carbon_gui.md](../../simple_browser_production_web_compatibility_carbon_gui.md) · [simple_browser_production_web_compatibility_carbon_tui.md](../../simple_browser_production_web_compatibility_carbon_tui.md)

---

## 1. Unified GUI Theme & CSS Media Preference Authority (`C8`)

### 1.1 Single-Truth Theme Resolution (`src/app/browser/gui_theme_v1.spl`)
- **Problem Closed:** `interactive_shell.spl` previously painted 16 hardcoded dark hex constants (`CHROME_BG`, `CHROME_ADDR_BG`, etc.), `render_adapter.spl` hardcoded `#0d1117`/`#ffffff`, `main.spl` had no `--theme` / `--reduced-motion` flags, and `simple_web_html_layout_renderer_core_css_rules.spl` evaluated `@media (prefers-color-scheme: ...)` and `(prefers-reduced-motion: ...)` as unknown (`false`).
- **Canonical Theme Profiles:**
  - `fluid_light` (`color_scheme = "light"`, `material_mode = "glass"`, `contrast_milli = 8125`, `fluid_light_theme_render_snapshot()`)
  - `fluid_dark` (`color_scheme = "dark"`, `material_mode = "glass"`, `contrast_milli >= 6400`, `fluid_dark_theme_render_snapshot()`)
  - `aetheric_dark` (`color_scheme = "dark"`, `material_mode = "glass"`, `contrast_milli = 6416`, `aetheric_dark_theme_render_snapshot()`)
  - `aqua_light` (`color_scheme = "light"`, `material_mode = "glass"`, `contrast_milli >= 6800`, derived from `wm_chrome_theme_defaults()` Aqua palette + deterministic 64-hex SHA-256)
  - Aliases: `light` -> `fluid_light`, `glass_light` -> `fluid_light`, `dark` / `glass_dark` / `obsidian_dark` -> `aetheric_dark`, `auto` -> active WM snapshot if installed (`active_wm_theme_snapshot_present()`), else `aetheric_dark`.
- **JIT Demotion Quarantine:** `browser_types.spl` and `gui_window.spl` import **zero** `browser_engine` or `std.gc_async_mut.web` modules; `gui_theme_v1.spl` is called from `main.spl`, `interactive_shell.spl`, and `render_adapter.spl`.

### 1.2 CSS Media Queries Level 5 (`simple_web_html_layout_renderer_core_css_rules.spl`)
- Module state uses the single-element list sentinel `var _web_media_pref_state: [text] = []` (`"light|no-preference"` default).
- Public text-only API (`0` primitive API violations; `simple_gc_async_mut` bumped `1.2.0 -> 1.3.0`):
  - `simple_web_configure_media_preferences(color_scheme: text, reduced_motion: text) -> text`
  - `simple_web_current_media_preferences() -> text`
- Cache Safety: `_css_extract_cache` lookup/store keys (`media_pref_tag`), `_web_document_cache_key` (`simple_web_layout_engine2d_fast.spl`), and `SimpleWebRenderSession.media_pref_tag` (`simple_web_render_session.spl`) all include `simple_web_current_media_preferences()` so switching `"light"` <-> `"dark"` or `"no-preference"` <-> `"reduce"` on identical HTML bytes never returns stale cached rules or DrawIR frames.

### 1.3 Hosted Worker Wire & Policy Parity Gate
- `verify_browser_worker_theme_wire_v1(revision, profile)` drives `theme_package_install_wire_v1_encode` -> `hosted_theme_init_encode` -> `hosted_theme_ready_encode` -> `hosted_theme_ready_payload_matches` fail-closed.
- `evaluate_gui_theme_parity_gate_v1(...)` in `src/app/browser/qual_policy_v1.spl` rejects seed-only binaries (`DIAGNOSTIC_SEED_ONLY`), missing themes (`FAIL_THEME_COUNT`), contrast `< floor` (`>= 4500`, `FAIL_CONTRAST_FLOOR`), CSS media `color-scheme` mismatches (`FAIL_MEDIA_COLOR_SCHEME`), ignored `prefers-reduced-motion` (`FAIL_MEDIA_REDUCED_MOTION`), worker ready-wire failures (`FAIL_WORKER_THEME_WIRE`), and hardcoded chrome color bypasses (`FAIL_HARDCODED_CHROME_BYPASS`).

---

## 2. Carbon Wave `W1`–`W4` Pure-Simple Owners (`0` CLI Closure Growth)

1. **Wave `W1` (`src/app/browser/render_surface_lease_v1.spl`):**
   - `RenderSurfaceLeaseV1` + `BrowserRendererSupervisorV1` assign one worker lease (`lease_id`, `tab_id`) with explicit `front_generation` / `back_generation` double-buffer tags.
   - Heartbeat watchdog (`500 ms` interval, `3` missed beats = `1500 ms` -> `CRASH_WORKER_HUNG`) revokes the dead lease, spawns a fresh worker bound to the active `theme_id`, and leaves sibling tabs and broker intact (`kill_and_respawn_tab`).
   - Provides deterministic negative-control oracles (`probe_m0_wrong_screenshot_oracle_v1` -> `"pixel_region_oracle"` and `probe_m0_broken_click_oracle_v1` -> `"action_postcondition_oracle"`) feeding `evaluate_m0_baseline_harness_gate_v1`.
2. **Wave `W2` (`src/app/browser_qual/corpus_cas_v1.spl` + `config/ui/browser_m0_corpus_manifest_v1.sdn`):**
   - Parses `simple.browser-m0-corpus-manifest/v1`, checks 10-market coverage (`KR..US`, `SA=rtl`), enforces git micro-fixture ceiling (`<= 25`), enforces deterministic 80/20 `dev`/`holdout` split (`evaluate_cohort_split_v1`), verifies 64-hex SHA-256 CAS payload digests (`verify_cas_entry_digest_v1`), and packs 135 4K 256px tile FNV-1a checksums into `<= 1,080 B` signatures (`C7`).
3. **Wave `W3` (`src/app/browser_qual/composited_motion_oracle_v1.spl`):**
   - SoA `CompositedTrackTableV1` classifies CSS promotion triggers (`will-change`, `transform`, `position: fixed|sticky`, `overflow: scroll|auto`, animated `opacity`, `backdrop-filter`) while holding negative controls (`z-index` alone, static `opacity` alone) unpromoted (`tools/composite_diff/CONTRACT.md`).
   - Normalized circular autocorrelation over `>= 4x` Nyquist-sampled frame signatures checks `>= 3` complete periods, `>= 3` ordered intermediate states, sub-harmonic ambiguity, and period drift, plus 5 negative controls (`wrong_midpoint`, `double_speed`, `frozen_child`, `wrong_z_order`, `lost_capture_frames` -> `"INCONCLUSIVE_TIMING"`).
4. **Wave `W4` (`src/app/browser_qual/perf_paired_runner_v1.spl`):**
   - Aggregates `>= 30` alternating AB/BA paired blocks (`p50_us`, `p95_us`, post-drain `rss_kib`, paired median delta), validates zero whole-document index rebuilds on sparse leaf DOM edits (`DomSparseEditCounterV1`), runs `evaluate_perf_joint_gate_v1`, and emits canonical `simple.browser-qual-run-receipt/v1` SDN.
