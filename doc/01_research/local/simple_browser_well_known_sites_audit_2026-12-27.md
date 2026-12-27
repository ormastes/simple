# Simple Browser Well-Known Sites Qualification Audit (2026-12-27)

- **Lane:** `W-BROWSER-SITES` (Windows x86_64, `DESKTOP-VMF96U6`)
- **Worktree:** `C:\dev\wt-win-browser-sites`
- **Branch:** `work/win-browser-sites-css-js-events-20261227` (base `5b4d6c01bd7`, `origin/release/1.0.0`)
- **Runtime:** `SEED_EXE` (`56e6b9de0c2` `stage2-runtime-authority\simple.exe`) with `SIMPLE_LIB=C:\dev\wt-win-browser-sites\src`

## 1. Existing 8 Browser Qualification Specs (Baseline)

| Spec | Outcome | Declared | Executed | Passed | Failed | Elapsed ms | Notes |
|---|---|---:|---:|---:|---:|---:|---|
| `test/01_unit/app/browser_qual/wpt_ecma_and_country_suite_spec.spl` | PASS | 4 | 4 | 4 | 0 | 221653 | Exit 0 |
| `test/01_unit/app/browser_qual/js_event_loop_and_input_conformance_spec.spl` | PASS | 8 | 8 | 8 | 0 | 85038 | Exit 0 |
| `test/01_unit/app/browser_qual/css_layout_invalidation_and_geometry_spec.spl` | PASS | 4 | 4 | 4 | 0 | 21078 | Exit 0 |
| `test/01_unit/app/browser/browser_shell_page_interaction_spec.spl` | ERROR | >=4 | 0 | 0 | 0 | 22171 | `[E-IMPORT-UNLISTED] BROWSER_RENDERER_MAX_PAYLOAD_BYTES` from `src/lib/common/web/browser_renderer_protocol.spl` |
| `test/01_unit/app/browser/browser_interactive_shell_perf_anim_spec.spl` | PASS | 5 | 5 | 5 | 0 | 67859 | Exit 0 |
| `test/01_unit/app/browser/browser_navigation_bookmark_spec.spl` | ERROR | >=11 | 0 | 0 | 0 | 14397 | `[E-IMPORT-UNLISTED] BROWSER_DOM_SHARED_MEMBERS_JS` from `src/lib/gc_async_mut/web/browser_session.spl` |
| `test/01_unit/app/browser/browser_page_loader_spec.spl` | PASS | 3 | 3 | 3 | 0 | 4730 | Exit 0 |
| `test/01_unit/app/browser/omnibox_find_textfield_ime_spec.spl` | ERROR | >=10 | 0 | 0 | 0 | 14707 | `[E-IMPORT-UNLISTED] BROWSER_HOME_PNG_DATA_URI` from `src/app/browser/navigation_controller.spl` |

## 2. Live Well-Known Website Probe Metrics

Probed with `browser_load_page_with_headers`, `html_tree_builder_build`, `extract_style_blocks`/`parse_css_rules`, `BrowserSession.open_html`, `render_html_to_pixel_array` (`640x480` = `307200` pixels), and `simple_web_layout_render_html_draw_ir_result_with_overlay_at_scroll_time` hit-index node scan. No raw HTML was logged.

| Site | Status | HTTP | Final URL | Bytes | Elements | `<style>` | Inline CSS Rules | Linked CSS | `<script>` | `open_html` | Warns | Pending | Non-BG px (/307200) | Colors (cap 64) | Hit `<a>`/`<in>`/`<btn>` | DOM `<a>`/`<in>` | Fetch ms | Parse ms | JS ms | Render ms | Total ms |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---|---|---:|---:|---:|---:|---:|
| `https://example.com` | Loaded | 200 | `https://example.com` | 577 | 10 | 1 | 2 | 0 | 1 | `ok:true` | 0 | 1 | 7098 | 64 | 0/0/0 | 0/0 | 749 | 0 | 106 | 103 | 958 |
| `https://news.ycombinator.com` | Loaded | 200 | `https://news.ycombinator.com` | 32835 | 785 | 0 | 0 | 1 | 1 | `ok:true` | 0 | 1 | 25364 | 48 | 198/1/0 | 198/1 | 749 | 25 | 1491 | 424 | 2689 |
| `https://en.wikipedia.org/wiki/Web_browser` | Loaded | 200 | `https://en.wikipedia.org/wiki/Web_browser` | 418176 | 4061 | 11 | 169 | 2 | 5 | `ok:true` | 0 | 1 | 16132 | 64 | 1221/12/14 | 1221/12 | 927 | 183 | 10732 | 21397 | 33239 |
| `https://github.com` | Loaded | 200 | `https://github.com` | 532047 | 2121 | 1 | 3 | 38 | 13 | `ok:true` | 0 | 1 | 7370 | 56 | 147/4/24 | 147/4 | 127 | 217 | 7242 | 4113 | 11699 |
| `https://developer.mozilla.org` | Loaded | 200 | `https://developer.mozilla.org/en-US/` | 122356 | 853 | 17 | 119 | 20 | 6 | `ok:true` | 0 | 1 | 14866 | 64 | 171/0/14 | 172/1 | 417 | 99 | 2600 | 1595 | 4711 |
| `https://www.google.com` | Loaded | 200 | `https://www.google.com` | 91044 | 85 | 1 | 276 | 1 | 11 | `ok:true` | 0 | 1 | 14909 | 64 | 11/10/0 | 11/10 | 1199 | 11 | 1090 | 3157 | 5457 |

All 6 sites succeeded with HTTP 200 (including redirect following on MDN to `/en-US/`) and produced non-blank `640x480` frames with 48–64+ sampled colors.

## 3. Concrete Bugs Fixed (Owned Files)

1. **CSS `@layer` statement form corrupted subsequent rules** — `src/lib/gc_async_mut/gpu/browser_engine/style_block_parse.spl:393-425`
   - *Before:* `flatten_layer_blocks` searched for `{` after `@layer` without checking for `;`. Modern stylesheets using layer-order statements (e.g. `@layer reset, base, utilities; body { margin: 0; }`) had everything from `@layer` through the next rule's `{...}` stripped, dropping the selector and corrupting declarations.
   - *Fix:* When `;` appears before `{`, drop the `@layer ...;` statement up to `semi + 1` and continue parsing.
2. **CSS custom property `:root` lookup violated last-wins and `!important`** — `src/lib/gc_async_mut/gpu/browser_engine/style_block_parse.spl:571-587`
   - *Before:* `_lookup_css_var` scanned `vars` forward and returned the first matching declaration, ignoring later `:root` / `html` overrides and ignoring `decl.important`.
   - *Fix:* Scan all matching entries keeping the last `!important` value if present, otherwise the last normal value.
3. **Relative URL resolution broke protocol-relative, query-only, and query-containing URLs** — `src/app/browser/window_state.spl:190-226`
   - *Before:* `browser_resolve_relative_url` treated `//upload.wikimedia.org/logo.png` as an origin-root path (`https://en.wikipedia.org//upload.wikimedia.org/logo.png`), leaked `/` inside `?query` / `#fragment` into `last_index_of("/")`, and misresolved `?q=new` against the directory path.
   - *Fix:* Inherit base scheme for `//...`, strip `#...` before `#` resolution, strip `?...` before `?` resolution and directory-relative resolution.

## 4. Documented Architectural & Toolchain Gaps (Not Hidden)

1. **Seed interpreter `[E-IMPORT-UNLISTED]` on module-global `val`s** (blocks 3 existing specs under `--mode=interpreter`):
   - `browser_shell_page_interaction_spec.spl`: `BROWSER_RENDERER_MAX_PAYLOAD_BYTES` (`src/lib/common/web/browser_renderer_protocol.spl:38`) referenced inside `src/lib/gc_async_mut/web/browser_session.spl:1332,1362,1384`.
   - `browser_navigation_bookmark_spec.spl`: `BROWSER_DOM_SHARED_MEMBERS_JS` (`src/lib/gc_async_mut/web/browser_session.spl:162`) referenced at line 487.
   - `omnibox_find_textfield_ime_spec.spl`: `BROWSER_HOME_PNG_DATA_URI` (`src/app/browser/navigation_controller.spl:54`) referenced at line 111.
   - *Root cause:* Selective `use mod.{...}` imports trigger the seed interpreter's `E-IMPORT-UNLISTED` check against private/other module-level `val` bindings used inside `mod` or sibling `impl` files. Spec files are outside this lane's ownership, and modifying the seed interpreter is out of scope.
2. **Parser-blocking subresource suspension in `BrowserSession.open_html`** — `src/lib/gc_async_mut/web/browser_session_loading.spl:1126-1142`
   - On every live site probed, `pending=1` and `warns=0` because `_advance_stylesheet_loading` (or `_advance_script_loading` when no external CSS precedes it) pushes the first un-cached external resource onto `pending_requests` and returns immediately. Inline `<script>` execution and subsequent stylesheets only proceed once a host pump (`LiveBrowserRuntimeCoordinator` / `SubresourcePump`) commits responses.
3. **MDN DOM vs. hit-index count delta** (`dom_a=172` vs `hit_a=171`, `dom_in=1` vs `hit_in=0`):
   - One `<a>` and one `<input>` present in the parsed DOM were excluded from the layout hit index (likely inside a non-rendered or stripped element during render serialization/layout).
4. **SFNT LCD subpixel CJK glyph rasterizer out-of-bounds crash** — `src/lib/common/encoding/sfnt_glyf.spl:5024:9`
   - Rendering Korean/Japanese/Chinese text (`검색 検索 搜索`) via `render_html_to_pixel_array_at_scroll(html, 320, 180, 0)` crashed with:
     `semantic: src/lib/common/encoding/sfnt_glyf.spl:5024:9: array index out of bounds: index is 1529 but length is 1513`
     at `while lo < hi0 and mask[row + lo] == 0:`.
   - `sfnt_glyf.spl` is outside this lane's strict file ownership and is documented here without modification.
5. **Missing bundled CJK fallback font asset on Wikipedia probe:**
   - Warning emitted: `bundled font file not found, text uses a substitute face: assets/fonts/google-fonts/ofl/notoserifsc/NotoSerifSC[wght].ttf (asset root: SIMPLE_ASSET_ROOT)`.
6. **CSS selector gaps in `style_block_resolve.spl`** — `src/lib/gc_async_mut/gpu/browser_engine/style_block_resolve.spl:88-120`
   - `sb_simple_token_matches` does not match `:first-of-type`, `:last-of-type`, `:nth-last-child`, `:nth-of-type`, `:checked`, `:disabled`, `:focus`, or `:hover`.
   - `nth_child_argument_matches` delegates to `css_nth_matches` without handling the `of S` selector filter, even though `sb_simple_selector_specificity` (lines 402-406) already computes `:nth-child(... of S)` specificity.
7. **Large real-world page latency under `SEED_EXE` (hybrid interpreter):**
   - Wikipedia (418 KB, 4,061 elements): `js_ms=10732`, `render_ms=21397`, `total_ms=33239`.
   - GitHub (532 KB, 2,121 elements): `js_ms=7242`, `render_ms=4113`, `total_ms=11699`.
   - Pure-Simple compiled binaries and `simple_web_*` fast-path optimizations are required for interactive frame budgets on large production pages.
8. **`browser_script_execute.spl` fallback runner is intentionally minimal:**
   - `src/lib/gc_async_mut/gpu/browser_engine/browser_script_execute.spl:240-299` denies external `<script src=...>` and skips unknown JS constructs; real DOM/JS execution goes through `BrowserSession` (`JsRuntime`).

## 5. New Deterministic 5-Archetype Spec

- **Path:** `test/01_unit/app/browser/browser_well_known_sites_css_js_events_spec.spl`
- **Result:** `PASS` — `6 total, 6 passed, 0 failed` (`outcome=OK`, exit `0`, `217399 ms` on `SEED_EXE --mode=interpreter`)
  1. Archetype 1 (Example.com minimal page): inline script DOM mutation, relative link hit-test, click navigation, non-blank card — **PASS**
  2. Archetype 2 (Wikipedia article): `@layer` statement stripping without eating following rules, `:root` custom property last-wins + `!important`, selector specificity ordering, protocol-relative `//...` URL resolution, distinct sidebar vs. article regions — **PASS**
  3. Archetype 3 (Hacker News table/list): table layout render + JS upvote click counter (`1 point` -> `2 points` -> `3 points`) — **PASS**
  4. Archetype 4 (GitHub-style repo header/tabs): flex tabs, `position: absolute`, `z-index: 10`, `display: none` toggling via JS click + rendered pixel diff — **PASS**
  5. Archetype 5a (Search homepage JS/async/storage/scroll): `querySelector` + UTF-8/CJK readback, `localStorage`/`sessionStorage`, `Promise` microtask -> `setTimeout` -> `rAF` ordering, `input`/`submit` DOM updates, ASCII scroll offset pixel delta — **PASS**
  6. Archetype 5b (Shell navigation & IME): omnibox navigation, Back/Forward history restoration, Korean Hangul IME preedit/flush — **PASS**
