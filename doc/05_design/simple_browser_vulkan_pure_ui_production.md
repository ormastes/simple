# Detail Design — Simple Browser Vulkan Production, Pure-Simple Studio UI & Agent CLI

## 1. History Scroll & Form State Restoration

`BrowserNavigationController` maintains parallel indexed tables keyed by `(history_index, url)`:
- `history_scroll_indices: [i64]`, `history_scroll_urls: [text]`, `history_scroll_offsets: [BrowserScrollOffset]`
- `history_form_indices: [i64]`, `history_form_urls: [text]`, `history_form_ids: [text]`, `history_form_values: [text]`

Transitions:
- `_save_current_history_view_state()` runs before `commit_fixture_html`, `navigate_to`, `_open_home_document`, `go_back`, and `go_forward`.
- `_restore_current_history_view_state()` restores `current_scroll_y` and replays stored form values onto active DOM controls after `BrowserSession.go_back()` / `go_forward()` restore `persisted_html`.
- `BrowserShellSession` syncs `self.scroll_y` on wheel/keyboard clamp and reads `self.controller.current_scroll_offset()` before calling `_refresh_page_html()` after back/forward navigation.

## 2. Headless Agent Runner (`run-steps`)

- Parses SDN step commands (`register_fixture`, `open`, `focus`, `ime_compose`, `ime_commit`, `type`, `press`, `click`, `scroll`, `back`, `forward`, `reload`, `find`, `snapshot`, `capture`, `assert_url`, `assert_text`, `assert_value`, `assert_commit_count`).
- Resolves page controls by exact `canonical_id`/`widget_id`, `#id`/`name`, or visible anchor/button text.
- Detects `cf-turnstile`, `g-recaptcha`, `h-captcha`, `altcha`, and anti-bot challenge DOMs after every document commit and halts immediately with `EXTERNAL_BLOCK`.
- Redacts password fields, `Bearer ` / `Cookie:` / `Set-Cookie:` / `Authorization:` strings, and sensitive URL query params (`token`, `secret`, `password`, `api_key`, `key`, `auth`, `session`, `sid`, `sig`, `cookie`).

## 3. Dec-14 Qualification Gate & CAS Corpus

- `parse_vulkan_live_qual_policy_sdn` verifies `total_core_slots == global_top_slots + ranked_country_count * country_top_slots` (`100 + 15 * 100 = 1600`), 15 panel markets, 4 Vulkan delivery tiers, 8 verdict classes, 9 negative controls, and 7 studio themes.
- `verify_vulkan_pilot_corpus_digests` verifies 25 local twin fixtures across all 15 markets (`20 dev / 5 holdout` = `80% / 20%`) against real SHA-256 digests (`sha256_text`).
- `evaluate_vulkan_hardware_release_gate` rejects `headless_offscreen`, software ICDs, `cpu_paint_vulkan_present`, routine readback, GPU toolbar over CPU page (`document_gpu_draw_calls <= 0`), and nonzero `fallback_area_px`.

## 4. Parallel Streams A / E / F / G Contracts

- **Stream A (`browser_shell_panels.spl`):** `suggest_address_completions` ranks bookmarks > history > search fallback while dropping unsafe schemes; `BrowserHistoryLedger` and `format_tab_recovery_sdn` round-trip canonical SDN; `BrowserDownloadManager` sanitizes paths (`download.bin`) and checks `sha256_text`.
- **Stream E (`vulkan_delivery_telemetry.spl`):** `DirtyTileDamageGrid` (`64x64`) tracks deduplicated tile uploads against 4K `33,177,600`-byte full copies; `evaluate_uhd_frame_budget_and_monotonicity` enforces `16,700 us` (60 Hz) / `8,333 us` (120 Hz) budgets and resolution cost monotonicity; `VulkanSurfaceRecoveryMachine` drops stale epochs without clearing uncommitted form edit flags.
- **Stream F (`resource_loading_and_storage.spl`):** `DocumentResourceGraph` enforces `nosniff`, `sha256` SRI, and classic->defer->`DOMContentLoaded` ordering; `BrowserHttpCache` handles `no-store`, `max-age`, `304`, offline hits, and epoch cancellation; `OriginStorageVault` partitions cookies (`HttpOnly`/`Secure`) and Web Storage per canonical origin.
- **Stream G/B6 (`paired_chrome_rank_and_render_credit.spl`):** `validate_and_import_rank_manifest_sdn` blocks DNS substitution and fabricated tail ranks while preserving inaccessible slots; `build_paired_run_schedule` alternates Simple/Chrome and serializes `(region, origin)`; `evaluate_feature_draw_ir_render_credit` denies credit (`structural_only`) to comment/attribute/zero-ink decoys.

## 5. Wave 5 Live Runtime, CSS/JS Oracles & Aqua/Showcase Design

- **Live Runtime Coordinator (`live_runtime_coordinator.spl`):** Binds navigation epochs across `BrowserHttpCache`, `VulkanSurfaceRecoveryMachine`, `DocumentResourceGraph`, `DirtyTileDamageGrid`, `BrowserHistoryLedger`, `BrowserDownloadManager`, and `OriginStorageVault`; hardens `browser_error_page_html` via `html_escape_core` + `classify_browser_error_surface`; handles 8 runtime verbs in `agent_steps_runner.spl`.
- **CSS Invalidation & Geometry (`css_layout_invalidation_and_geometry.spl`):** Batches dirty writes without flushing until observable layout properties (`getBoundingClientRect`, `offsetWidth`, etc.) are queried; checks pixel parity against `render_html_to_pixel_array`, enforces `<= 1px` box & hit-target parity, and probes negative `z-index` pixels plus 7-script SFNT widths.
- **JS Loop & Input Conformance (`js_event_loop_and_input_conformance.spl`):** Enforces `Task -> MicrotaskCheckpoint -> MutationObserverBatch -> AnimationFrameBatch -> PaintCommit` with runaway starvation caps and epoch cancellation, transformed hit routing, Shadow DOM retargeting, IME Enter suppression, live JS execution, and 5 §5 repo/framework family checks.
- **Aqua Contact Sheet & `liquid_showcase` Upgrade (`aqua_contact_sheet_and_a11y_audit.spl`, `theme_scale_matrix.spl`):** Audits `100/125/150/200%` DPI chrome/hit parity, 8x5 WCAG 2.1 contrast/a11y matrix, `ko-KR`/`ar-SA`/`ja-JP`/`de-DE` layout, 11-scene Engine2D contact sheets, 7-theme `liquid_showcase` cycling, and 46-app + 17-action icon catalog metrics.

## 6. Wave 6 Shell Hooks, Bounded-Byte LRU Cache, PNG Visual Proofs & Phase 3 Backlog Screener

- **Interactive Shell Live Hooks (`interactive_shell.spl`):** `BrowserShellSession` owns `runtime_coord`, propagating resize/scale changes to `damage_grid`, auto-recording safe URLs in `open_fixture_html`, ranking Hangul `address_completions`, round-tripping pinned-order `export/restore_crash_recovery_sdn`, and exporting `latest_vulkan_telemetry_record`.
- **Shared Bounded-Byte LRU Cache (`bounded_byte_lru_cache.spl`):** Enforces `max_entries` and `max_total_bytes` (`RejectedOversize` when larger than total budget, MRU promotion on `get`, LRU eviction loop, `hit_rate_bps` + SDN telemetry) and powers `search_studio_catalog_cached` in `liquid_showcase/theme_scale_matrix.spl`.
- **Visual PNG Proofs (`rendered_theme_and_icon_proof.spl`):** Renders 4 `BrowserShellSession` canvases (`aqua_light`, `aqua_dark`, `liquid_light`, `liquid_dark` at `640x400`) + `browser_studio_icons_ladder.png` (`640x240`) with FNV-1a checksum uniqueness and PNG output under `doc/06_spec/image/...`.
- **Phase 3 Backlog Screener (`phase_three_backlog_screener.spl`):** Validates uniqueness and route mapping across 41 browser bug candidates, 2 shared dependency bugs, and 47 TODOs while blocking tracking closure when `producer_kind == "bootstrap_seed"`, software Vulkan, or host-only guest runs are supplied.

## 7. Wave 7 Aqua Capsules, Physical Vulkan + Chrome 159 Paired Qual & WPT/ECMA/15-Country Design

- **Patent-Clean Aqua Capsules & `compare_view` Fix (`studio_chrome_primitives.spl`, `compare_view.spl`):** Unifies `studio_draw_window_capsules` so both `liquid_*` and `aqua_*` draw geometric `─ □ ×` glyphs inside rounded capsules (`aqua` adds a `1px` satin outline at `r=7`, semantic red hover on `×`), and narrows `Length.value.to_i32()` in `compare_view_plan_diff` / `compare_view_html_diff` while keeping all `src/lib/**` public signatures intact.
- **Physical Vulkan + Chrome 159 Live Parity (`interactive_shell.spl`, `vulkan_cpu_chrome_bench.spl`, `physical_vulkan_and_chrome_live_qual.spl`):** Accounts `bytes_readback = width * height * 4` on `gpu_paint_diag_readback` and `cpu_paint_vulkan_present`, discovers Chrome across OS/Playwright locations with headless sandbox flags, verifies `vulkaninfo` GPU0 `device_readback` + `BrowserShellSession` + `agent_steps_runner --render=vulkan`, and renders both `browser_liquid_dark_vulkan_rendered.png` and `browser_vulkan_cpu_chrome_compare.png`.
- **WPT, ECMA & 15-Market Conformance (`wpt_ecma_and_country_suite.spl`):** Executes 8 WPT cases (box/flex/z-index/scroll/form/DOM/Vulkan reftest + explicit `Worker` unsupported count), 8 ECMA/event-loop/IME cases, the 15-market 25-fixture CAS corpus, 5 §5 repo families, and the Korean vertical search + `go_back()` milestone on `BrowserShellSession`.

## 8. Wave 8 Tier-4 Direct Present, Persistent Sessions/Jail, Chrome 159 CDP/Speedometer/M1 Ledger & Multi-DPI Proof

- **Tier-4 Direct Present & `G2` (`vulkan_direct_present_lane.spl`, `config/ui/browser_vulkan_live_site_qual_policy.sdn`):** Executes device-retained Vulkan composition via `engine2d_draw_ir_adv_composition_owner_device_resident_with_images` + `finalize_compute_frame_no_readback()` (`no_readback=true`, `readback_bytes=0`, `present_mode="device-retained"`) at `scroll_y=0` and `scroll_y=64` on `NVIDIA GB10`, runs 60 Hz pacing + 135-tile `1,080` B FNV-1a out-of-band canary, detects interpreter demotion via `browser_detect_execution_mode`, and updates policy decor from `mac_traffic_lights` to `satin_capsules`.
- **Unified Agent CLI, Socket Sessions, Cross-Origin Jail & `Blob`/`Worker`/`srcdoc` (`cli/browser.spl`, `persistent_agent_session.spl`, `origin_worker_jail_bridge.spl`, `browser_session_storage.spl`, `wpt_ecma_and_country_suite.spl`):** Unifies `cli/browser.spl` and `browser/main.spl` with `0` new `use` imports (zero closure growth over base `1736`), implements `session start|act|status|close` and `attach-window` with CAPTCHA `EXTERNAL_BLOCK` and password/token redaction, enforces cross-origin PID isolation + `1500 ms` hang kill/respawn preserving sibling tabs and form drafts across resize/200%-DPI/device-loss, adds body-only `Blob`/`URL.createObjectURL`/`Worker` (`version_bump_required: 0` vs base), and verifies `<iframe>` `srcdoc` Vulkan parity (`9` passed, `1` `SharedWorker` unsupported, `0` failed).
- **Standalone Chrome 159 CDP/DOM Pair, 30-Block Speedometer, Motion & `M1` 85-Slot Ledger (`chrome_cdp_perf_and_pilot_ledger.spl`):** Pairs standalone Chrome `159.0.8154.6` `--headless=new --virtual-time-budget=200 --dump-dom` (`569 ms`) with `BrowserSession` + `NVIDIA GB10` Vulkan (`64,000` px, `59,200` nonblank, `80/80` layout match), runs 30 balanced AB/BA (`15/15`) Speedometer TodoMVC blocks (`whole_index_rebuilds=0`, `candidate_p50_us=185431`, `candidate_p95_us=187530`, `candidate_peak_rss_kib=2133648`, `PASS|joint_milli=1713` vs `DIAGNOSTIC_SEED_ONLY`), verifies Section 3a 7-checkpoint + 4x Nyquist (`4` periods x `4` samples) Vulkan motion (`promoted_track_count=2`, `static_z_excluded=true`), and aggregates the `M1` 85-slot (`10 GLOBAL + 5 x 15 World Bank countries`, `84` evaluable, `84` passed, `1` `EXTERNAL_BLOCK`) + 100-journey ledger with `85` CAS SHA-256 digests and `17` 135-tile `1,080` B FNV-1a signatures.
- **Multi-DPI Contact Sheet & Wave 8 SPipe (`carbon_multidpi_contact_sheet_proof.spl`, `simple_browser_carbon_direct_present_cdp_and_session_qual_spec.spl`):** Renders `browser_carbon_multidpi_contact_sheet.png` (`800x520` `100%/125%/150%/200%` multi-DPI/international sheet) and drives the Carbon 30/30 visual audit and Wave 8 SPipe system spec.
