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
