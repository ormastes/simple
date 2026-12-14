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
