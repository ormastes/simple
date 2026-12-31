(numbers pending: re-measured against Chrome 159 — see the baseline file)
# Web Render CSS Parity Feature Expert

**Script, VM, JIT or web-text work is out of scope here — read first:** [simple_web_shared_execution](../simple_web_shared_execution/skill.md).

## Role

Own feature-specific process knowledge for pushing the pure-Simple Web software
layout/paint engine toward pixel parity with real Chromium/Electron on the
themed widget shells (glass-vibrancy WM CSS from `generate_css`). The active
target is the cross-engine widget-shell gate:
`scripts/check/check-widget-shells-crossengine-evidence.shs`, whose pass bar is
Simple-vs-real non-text agreement >= 80% (per-channel tol 8, glyph pixels
excluded via the Chrome DOM text mask). This is a *visual-fidelity* feature area
distinct from the WM-drawing regression gate (`wm_gui_window_drawing`), which is
a consumer of the same renderer.

## Pipeline Links

- [research](../../skill_command/skills/pipe/research/skill.md)
- [design](../../skill_command/skills/pipe/design/skill.md)
- [impl](../../skill_command/skills/pipe/impl/skill.md)
- [verify](../../skill_command/skills/pipe/verify/skill.md)
- [release](../../skill_command/skills/pipe/release/skill.md)

## Feature Links

- Renderer (owned by the browser_engine layer, consumed here):
  [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer.spl](../../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer.spl)
  — `parse_html` -> `extract_css`/`compute_styles` (CSS cascade) -> `layout`
  (block/flex) -> `paint` (boxes+gradients+borders+shadow+text) ->
  `simple_web_layout_render_html_software_pixels`.
- Layer expert: [doc/00_llm_process/layer_expert/browser_engine/skill.md](../../layer_expert/browser_engine/skill.md)
- CSS under test (the exact glass tokens the fixtures embed):
  `generate_css(theme)` in [src/app/ui.web/html.spl](../../../../src/app/ui.web/html.spl)
  (light theme: bg `#ffffff`, panel `#f5f5f5`, accent `#0066cc`; `.widget-panel`
  = translucent linear-gradient over `#f5f5f5` + 6-layer soft box-shadow +
  `backdrop-filter: blur(20px) saturate(180%) brightness(1.1)`; `body` =
  3 radial-gradients + a linear-gradient; taskbar-root pill = `.widget-panel`
  with 20px radius).
- Fixture builder: [src/app/wm_compare/production_gui_window_taskbar_widget_shells.spl](../../../../src/app/wm_compare/production_gui_window_taskbar_widget_shells.spl)
  — `gui_window_widget_html()` (320x200: column[title label, panel[status,
  Run, Save]]) and `taskbar_shell_widget_html()` (480x64: root pill ->
  panel-content -> {pinned, running, tray} nested `.widget-panel`s -> buttons).
- Gate script: [scripts/check/check-widget-shells-crossengine-evidence.shs](../../../../scripts/check/check-widget-shells-crossengine-evidence.shs)
- Comparator (OFF-LIMITS for weakening): [scripts/check/compare-widget-crossengine.js](../../../../scripts/check/compare-widget-crossengine.js)
  — loads 3 ARGB-u32 JSONs + Chrome DOM geometry, builds the text mask, and
  emits non-text agreement %, theme color counts, and pixel-derived panel band
  top/bottom. Only emits metrics; the `.shs` applies thresholds.
- Inner-loop artifacts: `build/widget_shells_crossengine/` — saved
  `chrome_*`/`electron_*` captures + `*-argb.json`, plus
  `simple_widget_crossengine_driver.spl` (renders both Simple lanes) and
  `simple_taskbar_only_driver.spl` (taskbar only, faster).
- Bug/residual tracker: [doc/08_tracking/bug/simple_web_widget_css_divergence_vs_chromium_2026-07-03.md](../../../../doc/08_tracking/bug/simple_web_widget_css_divergence_vs_chromium_2026-07-03.md)

## Measured Residual Analysis (2026-07-03, per-region, tol 8)

Current gate: window Simple/Chrome = **62.40%**, taskbar = **30.37%** (need >= 80%).
Chrome<->Electron ~99.9% (the HTML/CSS is valid; the gap is Simple's paint).
Per-pixel disagreement was mapped by masking the Chrome DOM text rects and
histogramming Simple-vs-Chrome mismatches by row band and color:

- **Window (320x200), 12214/32486 non-text px disagree.** Dominant bands:
  - Top body band y0-13 (~4100 px, full-width): Simple paints a symmetric
    dark-in-middle ramp (~218-240) that is ~10 units too dark and NEUTRAL;
    Chrome is brighter (230-247) with a BLUE tint on the top-right (accent
    radial-gradient). Missing: radial-gradient body tint (residual #2).
  - Internal band y62-71 (~2500 px): Simple ~11 too dark + no blue tint (nested
    panel / divider region).
  - Nested content interior y~100: Simple pure white 255 vs Chrome 246 (diff 9,
    just over tol) — the translucent-gradient + backdrop-filter panel tint
    (residual #1) is not applied to this nested box.
  - Bottom y168-171: 4px panel-band offset (Simple stretches panel to y167,
    Chrome content-sizes to y171) + a SPURIOUS wide light-blue (106,164,223)
    bar at y169 where Chrome is gray 239 (accent overpaint mis-placement).
  - Window is already near its measured flat ceiling (~63%); further gains need
    the soft/gradient/backdrop tones.
- **Taskbar (480x64), 11535/16565 non-text px disagree (the anomaly).** Bands:
  - Top body band y0-13 (~6000 px = 36% of non-text): same as window — Simple
    ramp ~10-15 too dark + neutral; Chrome bright + blue top-right. THIS is the
    single biggest lever; fixing the body tint could roughly halve the taskbar
    gap.
  - Pill-top y16-30: Simple grays ~12 too dark.
  - Button pills y46-63: Simple accent (106,164,223) is far too light; Chrome
    (41,126,212). The white gradient-over-accent composites ~2x too much white
    (accent count Simple 556 vs Chrome 72 on the taskbar). A localized,
    high-value fidelity fix.

## Constraints / Gotchas (READ before editing)

- **Render cost: the O(n^2) CSS-parse blocker is FIXED (2026-07-03).** A window
  320x200 render dropped from ~40 min to **~85 s** on `gui/debug/simple` (28x);
  see the browser_engine layer skill for the root cause (`char_at`/`substring`
  are O(n) in the interpreter, so `find_from`/`css_matching_close` and the nested
  `count_css_rules`/`extract_css` scan were O(n^2), traversing the ~290 KB sheet
  ~85x). Fix = native `index_of`-based `find_from` + a one-time `css.bytes()`
  array scanned by a SINGLE brace-depth pass. Node bitmap lane stayed bit-exact.
  Inner loop is now practical on the seed. NOTE: the FULL gate uses self-hosted
  `bin/simple`, where extract_css is ~3x the seed (~168 s/render); a full
  window+taskbar gate run is ~355 s isolated (< the 600 s per-render timeout) but
  will TIME OUT if another agent is saturating the host (seen once). Run the gate
  when the box is quiet, or profile via the seed for the inner loop.
- **HARD compat: node bitmap lane must stay bit-exact.** After every renderer
  edit run `JS_RENDER_RUNTIME=node sh scripts/check/check-simple-web-engine2d-js-bitmap-evidence.shs`
  (`mismatch_count=0`). The pinned node scenes use NO backdrop-filter and NO
  radial-gradient, so any NEW paint path gated on `background contains
  "radial-gradient("` or on a `backdrop-filter` declaration is safe BY
  CONSTRUCTION — it never executes for the pinned scenes. Prefer such gated
  additive paths over touching shared gradient/shadow compositing (which the
  pinned scenes DO exercise and would regress).
- Also run `scripts/check/check-engine2d-cpu-metal-parity-evidence.shs` and
  `scripts/check/check-engine2d-nomirror-fast-render-evidence.shs` at the end.
- **Inner loop:** render just the Simple lane and run the comparator directly
  against the saved `chrome/electron` captures in
  `build/widget_shells_crossengine/`; only run the full gate for final
  confirmation. Env: `SIMPLE_EXECUTION_MODE=interpret SIMPLE_EXECUTION_LIMIT=0
  OSTYPE=darwin SIMPLE_ONE_CALL_READBACK=1`; driver binary
  `src/compiler_rust/target/gui/debug/simple`.
- **Concurrent-session clobbering is real.** The renderer file is edited by
  multiple agent sessions; back up every edit and re-verify content survived
  (a mid-session reconcile silently reverted `parse_font_shorthand_size_px`
  once during this work). Never leave the file mid-edit before a render.
- **Body background is skipped when a widget-panel is present.** In `paint`,
  `skip_widget_page_bg = has_widget_panel and (tag==html or body)`, so the
  `<body>`'s radial+linear gradient is NOT painted for these fixtures. Any
  radial-gradient body-tint fix must account for this (paint the tint on the
  page/root fill, or lift the skip for the top/bottom body bands) or it will
  have no effect.

## Update Rule

After research, requirements, architecture, design, implementation,
verification, or release work changes this feature area, add or refresh the
links and residual metrics here BEFORE committing, so the next agent starts from
the current measured state.

Template: `.spipe/spipe/doc/00_llm_process/template/feature_skill.md`

## 2026-09-05: Vulkan 4K showcase hardening is active

The active lane is `.spipe/web_renderer_vulkan_4k_showcase_hardening/state.md`.
The canonical source runner and seven-tab page are being repaired above the
existing HTML/CSS -> Draw IR -> Engine2D contract. Two hot-path fixes are in
scope: linear preallocated tile-op construction and bounded Draw IR route-cache
keys. Do not promote current lexical HTML/CSS fixture occurrence as production
renderability, or synthetic Chrome timing as comparison evidence. The current
admitted compiler lacks a full `test`/`check` CLI and its unscoped compile path
hit ~1.69 GiB RSS; use only bounded explicit entry-closure commands and retain
the compiler blocker separately from runtime 4K measurements.

## 2026-07-05: window fixture 97.11% — the ceiling was a byte/char slice bug

- **Always suspect infrastructure before compositing math.** The documented
  54-58% "flat ceiling" was an artifact: one multi-byte char (`content: '✓'`)
  shifted every char-indexed `substring` slice after it in `extract_css`'s
  byte-offset scanner, killing ~1400/1595 rules (all WM chrome + every @media
  block). Byte scanners in this renderer must mirror byte positions with char
  positions (continuation bytes 128..191 don't advance the char counter); see
  `_cb_chars_between` and the chp mirror in `extract_css_vw`.
- `extract_css_vw(html, viewport_w)` evaluates @media (min/max-width; unknown
  feature terms fail closed, matching Chrome headless). The mobile
  `@media (max-width: 599px)` block is load-bearing for 320px fixtures.
- Interaction pseudo-classes (`:hover`, `:disabled`, ...) must never match in
  a static render — `_is_interaction_state_pseudo` in `simple_match`.
- Soft shadows: `fb_soft_box_shadow` uses per-axis gaussian CDF (`_phi256`,
  sigma=blur/2) — the exact separable model for a gaussian-blurred rect.
- Body radial tints: `Style.bg_layers_raw` + `fb_background_radial_stack_clip`.
- Iteration loop: seed `gui/debug/simple` + traced entry
  (`simple_web_layout_render_html_software_pixels_traced` prints per-stage ms)
  + PPM dump (JSON pixel dumps via interpreted StringBuilder are O(n^2)-slow);
  compare against saved Chrome ARGB with scratchpad an3.js. Full loop ~2.5 min.
- Minimal-doc bisect beats full-sheet debugging — but slice whole top-level
  blocks; truncated CSS chunks swallow appended probe rules (depth desync)
  and produce false positives.

## 2026-07-05 (final): GATE GREEN — window 97.17%, taskbar 92.37%
`check-widget-shells-crossengine-evidence.shs` passes end-to-end (exit 0,
comparator and thresholds untouched, metal backend both fixtures, panel bands
within 1px of Chrome). Closing fixes after the UTF-8/media/pseudo/shadow set:
flex min-content floor (min-width:auto), explicit CSS min-width floor on all
flex sizing branches (sections' min-width:180px overflow the row like
Chromium), and per-row gradient painting that carries the full rect geometry
so border-radius corners on gradient backgrounds render round (square accent
corners were the last panel-band-bottom miss). Remaining residuals are glyph
metrics (bitmap vs Inter), excluded by design via the Chrome DOM text mask.

## 2026-07-07: backend-isolation Gap B landed — `--web-engine` facade selector

`BrowserBackend.create(w, h, backend, web_engine = "pure_simple")` and
`cli_browser` now accept `--web-engine <name>` / `--web-engine=<name>`
(space and equals forms both parsed), threading engine selection through
`web_render_backend(name, w, h)` — the shared facade this parity work
already exercises via `simple_web_render_html_to_pixels_with_engine2d_backend`.
Default (`pure_simple`) keeps the cache-first `WebRenderPixelArtifactCache`
path byte-identical (perf anchor unaffected); `chromium` tags provenance as
`compatibility_renderer`/`chromium` and never silently substitutes
`pure_simple` pixels; unknown names loud-fail (`Err`) at construction.

**Caveat (interpret mode):** the `chromium` lane's first render call crashes
with `error[E1002] function 'web_backend_env_get' not found` under
`SIMPLE_EXECUTION_MODE=interpret` — a pre-existing interpreter module-alias
resolution gap (`mod_stub -> env_ops` re-export chain), reproduced
facade-only with zero browser code. Chromium rendering is native/compiled-
mode only until that alias-resolution gap is fixed. See
`doc/08_tracking/bug/web_backend_env_get_alias_unresolved_interpret_2026-07-07.md`
and the honest-contract pin at
`test/03_system/gui/ui_browser/backend_isolation_chromium_env_get_gap_b_spec.spl`.

## 2026-07-07: `parse_html` rewritten to a linear native-split event scanner (24x @3000)

`parse_html` no longer drives per-position `text.substring(pos, ...)` (O(offset) runtime cost →
quadratic parse, see `doc/08_tracking/bug/text_substring_o_offset_parse_html_quadratic_2026-07-07.md`);
it now builds one event stream via a single native `html.split("<")` (`_html_scan_events`) and
consumes it in a two-pass `parse_html`. 27.3s→1.1s at N=3000 (~24x), confirmed linear
(2.02–2.03x per doubling) to N=6000, 23/23 semantic fixtures byte-identical (opus-reviewed).
**Idiom lesson:** a byte-array (`[i64]`/`[u8]`) rewrite of the same function was measured **~10x
worse** under the interpreter — per-element array-index reads dominate there. Prefer one native
`split()`/`find()` call over short segments, not a byte-array walk, for interpreted hot loops in
this codebase (see also the now-dead `css_bytes_*` helpers,
`doc/08_tracking/bug/css_bytes_helpers_dead_code_2026-07-07.md`, which embody the losing idiom).
`compute_styles`'s own residual superlinearity is unrelated and still open (selector-match chain,
not parse-side).

## 2026-08-08: negative vertical margins were silently zeroed, and collapsing used plain max()

Two compounding defects in adjacent-sibling vertical margin handling
(`simple_web_html_layout_renderer_layout.spl` /
`simple_web_html_layout_renderer_foundation.spl`):

1. `margin_token_vh_px()` fed the raw CSS token straight into `parse_int()`,
   which only accumulates decimal digits and silently drops a leading `-`
   (`"-10px"` parsed as `10`). `resolve_vertical_margin_px()` then additionally
   clamped any surviving negative value in the `-999..-1` range to `0` — that
   range only looked like dead space because `parse_int()` could never itself
   produce a negative number, so nothing there distinguished "unset" from "a
   genuine negative px margin". Net effect: `margin-top: -10px` / `margin-bottom:
   -10px` behaved as `0` end-to-end.
2. Even with the sign preserved, the block-flow collapse at three call sites
   inlined a plain `max()` (`if a > b: a else: b`) instead of CSS 2.2 §8.3.1's
   `max(positive margins) + min(negative margins)`. A correct, already-written
   but until-now-unused pure helper existed for this exact formula:
   `collapse_margins_signed()` in `layout_m14_types.spl` — now wired in at all
   three sites (`display:contents` children, the main block-flow loop, and the
   `body`-top-margin special case).

Regression spec: `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_margin_collapse_negative_spec.spl`.

**Verification gotcha:** `simple_web_layout_debug_layout_by_id` must be
imported via `use std.gc_async_mut.gpu.browser_engine....` — the `use
lib.gc_async_mut...` alias path (used by the pre-existing
`simple_web_flex_grow_weighted_spec.spl`) currently fails under both `bin/simple
test` and `bin/simple run` with `semantic: variable '_web_budget_clock' not
found` (a module-level `var` initializer not resolving through that import
alias in the deployed seed binary). Reproduced standalone with zero browser
code via a one-line probe; not something this change caused or could fix
(interpreter/module-loading issue, out of CSS/layout scope). File a bug if this
blocks other browser_engine spec work: the `lib.` alias path is otherwise
documented as preferred for app code, but for this module tree `std.` is the
only alias that currently loads cleanly.

## Round 3 (2026-09-12) — grid `repeat()`/`minmax()`, flex-wrap grow, inline content area

Three layout defects closed against a Chrome oracle, each with a pinned spec and
a sabotage triple. Read the bug records before touching the same code:

- `doc/08_tracking/bug/web_grid_repeat_minmax_track_list_falls_through_to_block_2026-09-12.md`
  — a track list that fails to parse does NOT degrade the grid, it disables it:
  layout gates on `grid_columns.len() > 0` and falls through to block. Any future
  track-list syntax gap has this same silent shape.
- `doc/08_tracking/bug/web_flex_wrap_line_never_distributes_flex_grow_2026-09-12.md`
  — the WRAP branch of row flex is a separate implementation from the nowrap
  branch and has repeatedly been the one missing a rule. Check it explicitly.
- `doc/08_tracking/bug/web_inline_box_takes_line_height_not_content_area_2026-09-12.md`
  — `line-height` sizes the LINE box; the inline box is the font content area,
  half-leaded. Wrapped runs are excluded because this renderer still models a
  wrapped `#text` as one tall box rather than N line boxes.

**Measurement gotchas that cost a whole pass here:**

1. Run `check-chrome-layout-geometry-diff.shs` with `GEOM_DIFF_HEIGHT=20000`.
   At the default 760 px the Draw IR viewport clip means the differ only sees
   ~6 % of a long page (158 elements across 8 pages, against 1257), and any
   ranking derived from it is unrepresentative.
2. In a git worktree, `check-chrome-catalog-pixel-diff.shs` needs an explicit
   `SIMPLE_BIN=` — a worktree carries no `build/` and it answers
   `ERROR — nothing was checked` otherwise.
3. The differ's own key scheme was wrong (it numbered `::marker` boxes as
   elements). After fixing it, mismatch counts are NOT comparable across the
   change; the round-3 metrics table carries a third column measured with the
   corrected differ over the OLD layout code for exactly this reason.
4. On long pages the mismatch COUNT saturates near 97 % because one early
   block-flow error cascades through every sibling below and the `inherited`
   filter only catches parent-repeat. Track the sum of `|dx|+|dy|+|dw|+|dh|`
   over root rows instead; that is what moves.

Current metrics: `doc/10_metrics/ui/chrome_vs_simple_catalog_diff_macos_2026-09-12.md`
§ Round 3. Largest remaining defect: block auto-height inside `<li>` (an inline
run before a nested `<p>` takes 2-3 line-heights where Chrome takes 1).

## Round 6B (2026-09-13) — bottom-margin collapse-through

`LayoutResult.trailing_margin_b` carries the margin that CSS 2.2 §8.3.1 lets
escape a block whose last in-flow child's bottom margin has nothing to collapse
against (`block_bottom_margin_collapses_through`,
`simple_web_html_layout_renderer_layout.spl`). The block's height loses it; the
parent puts it back between the block and the next sibling. Chrome's `<li>` in
the round-4 probe goes 80 -> 64 px, `<ul>` to Chrome's 104.

Three exclusions were NOT obvious and each cost a probe:
- **flex and grid ITEMS** are independent formatting contexts — check the
  PARENT's `display`, not the item's own, via `nodes[i].parent`. Letting the
  margin escape also shrinks the containing flex row by the same 16 px, and no
  catalog page catches it.
- a **self-collapsing** child must still forward its own trailing margin; the
  self-collapsing branch folded only the child's declared margins.
- **table cells need no guard** — `display: table-cell` already fails the
  display test. A cell branch was written, proved dead by sabotage, and
  deleted. Sabotage every guard you add; two of six were dead or wrong.

**Symmetric TOP-margin case is still open** and is the next real lever:
`doc/08_tracking/bug/web_first_child_top_margin_never_collapses_through_2026-09-13.md`.
It cannot use this shape — the parent is placed before the first child is
measured — so it needs `offset_layout_subtree` re-placement or a pre-pass.

**5th measurement gotcha:** the geometry differ's nth-paths desync on `html`
after `path:0/0/4/3` because Simple attributes `<li>` boxes to the `<section>`
rather than the `<ul>`; the 247/79/492 mismatch counts are one structural
divergence cascading, not hundreds of defects. Rank pages with the PIXEL
differ and trust the geometry report only above the first desync.
`doc/08_tracking/bug/web_geometry_differ_li_reparented_desyncs_nth_paths_2026-09-13.md`

## Round 7 (2026-09-13) — the TOP half landed; the shape that made it possible

The symmetric top-margin case above is now CLOSED, and it did **not** need the
pre-pass the round-6 note predicted. `LayoutResult` gained `leading_margin_t`
(the exact mirror of `trailing_margin_b`) and the block child loop does a
**two-phase correction** with the `offset_layout_subtree` that was already in
the file: place the child from its DECLARED margin-top, then re-offset the whole
child subtree by the difference against its EFFECTIVE one,
`collapse(declared, child.leading_margin_t)`. The effective value is only
knowable after the child is laid out, which is exactly the objection — the
answer is to move the box afterwards, not to measure it beforehand.

Three things that cost a probe each, all now pinned as AC in
`test/01_unit/browser_engine/first_child_top_margin_collapse_spec.spl`:
- **`<li>` is the case the catalog actually exercises** (the feature-inventory
  pages carry ~100 each) and it has a `::marker` as its FIRST node. Check that
  the marker does not consume `child_count == 0` before the escape test, or the
  fix silently does nothing on every list. AC-9.
- **Out-of-flow first children** must not donate a margin to the block. AC-10.
- **Nesting must yield ONE margin, not one per level** — the recursion is in
  returning the escaped margin upward, not in adding it at each level. AC-8.

The exclusion set was deliberately copied from
`block_bottom_margin_collapses_through` INCLUDING the height clamps, even though
CSS does let a top margin escape a fixed-height block. Widening it would move
boxes the trailing half still holds; the remaining case is recorded, not guessed.

**`::marker` bites the key scheme too, in a second place.** The 2026-09-12 fix
corrected the geometry differ's `_layout_tag`; the renderer's own
`_simple_web_layout_element` still counted markers, so every hit-test and
animation target key inside an `<li>` was off by one ordinal. All three copies
of the scheme (Chrome walker, differ, renderer) now exclude `::`-prefixed tags.
If you touch one, grep for the other two.

**6th measurement gotcha (macOS):** the PIXEL differ is impractically slow here
— one `html` page did not finish rendering the Simple side in 20 minutes, and
Chrome itself hits the 90 s screenshot alarm on every page. Budget the geometry
differ instead, and never A/B across two trees: check the two
`browser_engine/*.spl` files out at `HEAD~1` in the SAME worktree for the before
side (`.claude/rules/testing.md` § Measurement traps).

**Selector matching is pre-parsed now (round 9, 2026-09-13).** Every selector
part is parsed ONCE into a `ParsedSel` record on `RuleBuckets.parsed_groups`,
where `build_rule_buckets` runs; the per-node path
(`simple_match_parsed` / `_pseudo_ctx_matches_parsed` /
`selector_group_matches_node_parsed`) never touches selector TEXT. The text
functions (`simple_match`, `_pseudo_ctx_matches`,
`selector_group_matches_node_parts`) are retained and are exercised ONLY by the
equivalence oracle — **if you change selector semantics you must change BOTH
sides**, or
`test/01_unit/browser_engine/web_selector_parsed_equivalence_spec.spl` fails.
That spec is the contract: 177,949 comparisons over the 8 catalog pages plus an
adversarial fixture, both paths, per node.

**The trap that spec exists for:** the catalog stylesheets contain only **25
distinct selectors**, so catalog-only coverage proves almost nothing about
selector semantics. The adversarial fixture caught a real behaviour change on
its first run — `:disabled` never matches in the text path on EITHER branch
(both the `_is_interaction_state_pseudo` arm and the catch-all arm return
false), so "fixing" it to match a disabled element is a semantic change, not a
refactor. Add new selector shapes to the adversarial fixture, not to a catalog
page. Measurements: `doc/10_metrics/ui/web_perf_round9_2026-09-13.md`.

## Font faces: the generic families are resolved by the HOST (round 11)

The catalog declares nothing but `font: 16px/1.5 sans-serif` plus the UA
monospace for `<code>`, and `lang="en"`. Chrome therefore resolved those
generics with the host's own defaults — on macOS **Helvetica** and **Menlo** —
so any advance-width comparison against the bundled Noto faces is comparing two
different typefaces. Ground truth at 16 px: Menlo `M` = 1233/2048 em =
**9.633 px** (exactly Chrome's measured 9.63), Helvetica regular-to-bold
`abcdefg` = **+4.4 px** (exactly Chrome's +4).

Three traps, all of which cost a round each:

1. **`FontRasterizer.load_selected` is a PATH ALLOWLIST, not a format check**
   (`spl_fonts.spl`). A path with no entry in the pinned registry is refused
   before the file is opened. Round 9 read that rejection as "macOS TTFs are
   malformed"; nothing about the file was ever inspected. The unmanaged lane
   beside it (`load_unmanaged`) is the way in — and it must REFUSE a
   registry-owned path, or it becomes a bypass for asset-root enforcement.
2. **`ttcf` is a real format gap.** `parse_offset_table` admits `1.0`, `OTTO`,
   `true` and `typ1` — never `ttcf` — and Menlo/Helvetica ship only as
   collections. A collection face's table offsets are absolute from the FILE
   start, so slicing produces garbage; `sfnt_ttc_extract_face` repacks a face
   into a standalone blob instead, which is why glyf/cmap/hmtx and the atlas
   composite needed no change at all.
3. **The language/category coverage matrix silently replaces the family.**
   Under any `lang` other than `und` it substitutes its witness family and the
   bundled lookup then answers with that asset ALONE — which discards both an
   explicit `@font-face` source and the platform face. Face routing that works
   under `und` can be completely dead on every real page. Always probe with the
   page's actual `lang`.

Also: `resolved_font_advances` is `[i32]`, one integer per codepoint, so a
per-char 9.633 rounds to 10 and eight of them give 80 where Chrome accumulates
fractionally to 77. A face swap cannot fix that; the contained fix is to emit
`round(cum[i+1]) − round(cum[i])` from milli-px advances inside
`measure_text_advances`. Measurements:
`doc/10_metrics/ui/web_chrome_parity_round11_2026-09-13.md`.
## Round 13 (2026-09-13) — batched glyph advances, and the first layout profile

`sfnt_glyph_advance_into` re-parsed the sfnt offset table plus three
`find_table` directory scans **per glyph** (228 calls, ~1.09 ms each). It is
replaced on the hot path by `sfnt_blob_glyph_advances_into`, which does that
setup once for a whole glyph-id array, and by an `_advw` warm table in
`font_renderer.spl` keyed `(loaded-face identity, font_size)` — the same key
granularity the per-glyph path uses, because an advance is size-dependent.
Measured 228/228 batch hits, `gadv_sfnt` 351 ms -> 0, `gadv_batch` ~27 ms.
**The exactness argument is structural, not empirical**: the batch reproduces
every guard of the per-glyph function, including `_hmtx`'s left-side-bearing
bounds test that neither function reads — drop it and the batch would answer a
number where the per-glyph path answered "fail", changing glyph positions.
Oracle: `test/01_unit/lib/common/encoding/sfnt_batch_glyph_advances_equivalence_spec.spl`
(sabotage-checked).

`layout()` now has timers for the first time — `web_layout_counters_report()`,
nine buckets, same `SIMPLE_WEB_STYLE_COUNTERS=1` gate. **They are INCLUSIVE and
are not a partition**: `lay_cps` nests inside `lay_inline`; wrap/flex/table
contain `lay_measure`.

**The landmine this round added to the index:** `inline_text_advance_width`
spends 60% of its time in one `text_codepoints` decode, which *looks* exactly
like a repeat-computation. It is not — a two-entry exact memo measured **3 hits
/ 1,454 misses** on the real catalog. Do not "obviously" cache it; the 1,457
calls are 1,454 distinct strings. The real fix is to avoid building the array
when only its LENGTH is used, which needs a malformed-UTF-8 equivalence fixture
first. Measurements: `doc/10_metrics/ui/web_perf_round13_2026-09-13.md`.

**Round 13 addendum — the landmine the round itself stepped on.** The parity
lane's sub-pixel change gave `sfnt_glyph_advance_into` TWO advance fields:
`meta[2]` (rounded pixels) and `meta[18]` (milli-pixels), and the renderer's
index lane prefers `meta[18]`. They are rounded INDEPENDENTLY from the
unrounded scale, so `meta[18] / 1000 != meta[2]`. A batch replacement that
carried only `meta[2]` passed a `meta[2]`-only equivalence spec, reported zero
mismatches under a live per-call probe, and still moved all eight catalog
digests — because it was right about the field nobody reads. **If you touch an
advance path, check BOTH fields; a one-lane oracle for a two-lane function is
not an oracle.** Only the Draw IR digest gate caught it.

## Round 13 (2026-09-14): the differ was fail-open, and kerning was never read

Two independent findings. Read both before trusting ANY compared/mismatched
number recorded in rounds 11-13.

### 1. The measurement lane could report a page it never laid out

The runner binary (`build/cargo-r2/release/simple`, built Sep 12) predated
commit `08770cc5025` (Sep 14), which added the extern
`rt_engine2d_blend_cov_span_u32` — declaration in
`simple_web_html_layout_renderer_paint_primitives.spl` AND registration in
`interpreter_extern/simd.rs`, same commit. An unregistered extern answers
**silent nil**, so the layout module emitted 432 boxes on `html` of which
**432 were (0,0,0,0)** — every KEY still present, `missing_in_simple` 0, and
the differ reporting 430 "mismatches" whose delta is **Chrome's own (x,y,w,h)
verbatim**, because it is subtracting from zero.

On the tree before that commit the same differ over the same Chrome harvest
gives **html 329** with ordinary small deltas. **There was never a layout
regression to bisect**; round 12's "host/Chrome variance" (html 338 vs 430,
same commit) is the same artifact. Env vars were ruled OUT, not in — the
all-zero count is identical with and without
`SIMPLE_EXECUTION_MODE=interpreter` / `SIMPLE_TIMEOUT_SECONDS=0`.

Fixed where it can be: the differ refuses to diff an all-zero Simple side
(`all_boxes_degenerate`, fifth fatal selftest fixture, `--selftest` now
`PASS — 5 fixture(s) checked`), and caught this live on first contact.
Record: `doc/08_tracking/bug/web_html_page_zero_geometry_boxes_2026-09-13.md`.

**Two lessons to carry.** (a) A differ that compares two element lists cannot
tell "everything is wrong" from "one side never ran" — give any such tool a
non-vacuity check on the side it does not own. (b) **Always check the runner
binary's mtime against the tree you are measuring** before believing a parity
number; `src/lib` is read as source every run, but the EXTERNS it declares are
baked into the binary.

### 2. `path:(body)` is benign — it is NOT a key desync

Every page reports `missing in Chrome (Simple-only boxes): 1 — path:(body)`.
Simple emits a box for `<body>` (key `path:`); Chrome's `--dump-dom` harvest
carries no `|body|` row. Keys are matched by STRING, not by position, so one
extra box cannot shift any nth-path. `overview` proves it: 18 compared, 5
mismatched, every neighbour exact. Do not spend a round on it.

### 3. Kerning: `kern` is now read on the unmanaged lane

`FontRasterizer.load_unmanaged` builds the rasterizer with `kern_fp: 0`, so
`horizontal_kern` answered **0 for every pair on every macOS system face**,
while Chrome kerns by default. `sfnt_ttc_extract_face` copies every table when
it repacks a collection face, so the data was in `selected_blob` the whole time
and nothing read it.

New: `src/lib/common/encoding/sfnt_kern.spl` — legacy `kern`, both header
shapes (Apple 0x00010000 32-bit and MS 0x0000 16-bit), horizontal
non-cross-stream **format 0** only, binary search on the `(left<<16)|right`
key, values in MILLI-pixels so they fold into round 12's cumulative pen instead
of being rounded per pair. Measured on this host:

| face | table | `AV` | `To` |
|---|---|---|---|
| Helvetica.ttc#0 | `kern` 656 B, no GPOS | -151 units = **-1180** milli-px @16 | -227 = **-1773** |
| Menlo.ttc#0 | no `kern`, no GPOS | 0 | 0 |

**GPOS `PairPos` is deliberately NOT implemented** — neither face ships GPOS, so
it would be dead code. A face that kerns only through GPOS answers 0 from here,
exactly as before.

Two traps for the next round:
- **Do not assert "the pair at 2x size is 2x the value".** -151/2048 em is
  -1179.6875 milli-px at 16 and -2359.375 at 32; rounding each exact product
  gives -1180 and **-2359**, not -2360. Doubling a rounded number reintroduces
  the sum-of-rounded-parts error round 12 removed.
- **Kerning is ASCII-only** on this lane: the glyph-id table `_gid_lookup`
  covers 32..126, so a non-ASCII pair gets no kern. Stated, not hidden.

`render_text` still kerns at whole-pixel through `horizontal_kern`;
`measure_text_advances` is the milli-px path and is what layout and
`paint_layout_advance_parity` (2/2, green) consume.

Measurements: `doc/10_metrics/ui/web_chrome_parity_round13_2026-09-14.md`.

## Round 16 (2026-09-14): the text API is BYTE/CODEPOINT mixed — check the index kind first

`css-layout` and `css-paint` had not moved in nine rounds because the candidate
list (flex/grid sizing, `gap`, `box-sizing`, percentage widths) was the wrong
list. The whole cluster was ONE character: an `&mdash;`.

Read this before touching any wrap, measure or paint loop:

| call | indexed in |
|---|---|
| `text.len()`, `text.substring(a,b)`, `text.bytes()` | **BYTES** |
| `text.char_code_at(i)`, `text.char_at(i)` | **CODEPOINTS** |
| `resolved_font_advances` | one entry per **CODEPOINT** |
| `style_run_byte_advances(st, s)` | one entry per **BYTE** (0 on continuation) |

Every wrap offset in this renderer is a BYTE offset, because it is cut on with
`substring`. Two live defects came from mixing the two, and both were invisible
on ASCII:

- an arity guard comparing `resolved_font_advances.len()` (codepoints) with
  `txt.len()` (bytes) sent every non-ASCII run to the flat cells-per-line
  estimate — 12 px/char against a real ~7.8, so it wrapped ~50 % too early;
- `style_run_byte_advances` tried to spot UTF-8 continuation bytes with
  `char_code_at`, which DECODES and never answers 128..191, so the helper
  returned an empty table and was dead on exactly the runs it exists for.

`css-paint` 516 → 9 mismatched; `css-layout`'s root `dy` maximum 697 → 169 px.

Three traps this cost:
- **A count can rise while geometry improves.** `css-layout` went 337 → 378
  because the over-wide estimate had been compensating for a second defect in
  the opposite direction. Report the `dy` histogram, not just the count.
- **Fixing the guard alone changes nothing** — the helper behind it was also
  broken. If a fix provably reaches the right code path and moves no pixels,
  suspect its dependency, don't re-diagnose the symptom.
- **Isolate by CHARACTER, not by element.** The first four fixtures blamed
  `<code>`; swapping `—` for `xx` in the same run, with everything else held,
  was what actually named it.

Also measured and recorded rather than fixed: the `<body>` margin-collapse item
carried into round 16 was **not real on these pages** — Chrome's own numbers
have `body` at y=16 with the child flush to it, and every catalog page's `body`
row is `dy=0`. Verify a handed-down premise against run A before editing.

Measurements: `doc/10_metrics/ui/web_chrome_parity_round16_2026-09-14.md`;
record: `doc/08_tracking/bug/web_non_ascii_run_wrap_falls_back_to_flat_estimate_2026-09-14.md`.

## 2026-09-14 (round 17) — the handed-down cause was wrong; it was ONE space

Round 16 left "a `#text` node starting at a non-zero pen x wraps against the
FULL container width" as the dominant `css-layout` cluster. **That premise is
false, and this is the second round running in which a handed-down cause did not
survive contact with a probe** (round 16 falsified the `<body>` collapse item the
same way). The pen offset was already applied — an instrumented run of the real
page prints

```
R17INL|iw=728|inline_x=96|inline_w=635|avail=632
R17TEXT|node_w=632|full_adv=631|lines=1|txt=— partial; values=keyword-nu
```

`avail = iw − inline_x` is right there. The entire 24 px per `<li>` was the ONE
collapsible space between `</code>` and the text, which `text_trimmed` removes
unconditionally: ~4 px, deciding a 631 px run against a 632 px remainder.

The measurement that named it — and the one to copy — is a **Chrome-side
sabotage**: build the fixture three ways and let Chrome vote.

| `<li>` content | Chrome | Simple before | after |
|---|---|---|---|
| `<code>align-self</code>` + SPACE + `— partial; …` | 88 | 64 | 88 |
| same, space DELETED from the markup | **64** | 64 | 64 |
| the text alone, i.e. the space at pen 0 | 64 | 64 | 64 |

Row 2 is what proves it: delete the space and **Chrome itself** drops to 64. No
amount of reasoning about advance precision or the `<code>` element can survive
that. Row 3 is the control that stops the naive fix — at the start of a line the
space IS dropped, so it must not be charged everywhere.

Result: `css-layout` 378 → **5** mismatched. Fix is four lines in the inline
formatting path (`…_layout.spl`, before the `avail_inline` clamp): if a `#text`
child sits at a non-zero pen and its RAW `text_data` starts with white space,
advance the pen by one `resolved_space_advance` first.

Traps worth carrying forward:
- **Make the fixture faithful before trusting it.** The first attempt gave
  `<code>` a `sans-serif` family and no `<p>` child; it measured 0 mismatched and
  would have "disproved" a real defect. The real page leaves `<code>` at the UA
  monospace default (125 px, not 92).
- **Instrument the REAL page, not a reduction.** One `print` of
  `iw`/`inline_x`/`avail`/`lines` on `css-layout` answered in one run what four
  fixtures had not.
- **Let Chrome sabotage the hypothesis.** Change one character in the markup and
  re-measure the ORACLE. If Chrome doesn't move, your mechanism is wrong.

Next cluster, with the row that names it: a non-replaced `display:inline`
element is given the CONTAINER width, not its content width — `html`
`path:0/0/4/2/8/1/0` `<bdi>` is 86 px wide in Chrome and 728 in Simple
(`dw=642`), with `dh=6` alongside (line box 24 vs content area 18). Ten such
root rows on `html`, plus their inherited children.

Round 17 measurements: `doc/10_metrics/ui/web_chrome_parity_round17_2026-09-14.md`.

## Round 18 (2026-09-14) — the UA tables, not the layout algorithms

Three items, and all three root causes were **missing UA-stylesheet knowledge**,
not defective layout code. In every case the layout path that should have run
was already correct and already tested; the element simply never reached it.
That is the transferable lesson of this round.

1. **Non-replaced inline width** (`html` root rows for `bdi bdo cite data del
   dfn ins q s u`). The inline branch of `layout_with_style` already
   shrink-wraps (`intrinsic_text_width`, which adds the element's own padding
   and border) and already clamps the content area to the font height
   (`inline_content_area_height`). Ten tags were simply absent from
   `is_inline_tag` (`…_style.spl`), so they resolved to `display:block`, took
   the container width (728 against Chrome's 86) and a line box's height. Fix:
   twelve tags added to the UA table. **Derive that list from the measured
   Chrome `display=inline` set of the catalog, not from the HTML spec** — one
   `grep` over the harvested `*.geom.txt` gives it exactly.
2. **Replaced default box** (`animation` `audio`/`video`/`canvas`). Only
   `<iframe>` had the CSS 2.1 §10.3.2/§10.6.2 fallback; the rest had no sizing
   branch. Generalised the iframe branch behind `replaced_default_box_w/h`
   (300x150; `<audio controls>` 300x54 measured, not assumed).
3. **Form controls are widgets** (`forms-media`). `<input>` charged NO padding
   or border on its height (15 where 33 belongs — `box-sizing` reinterprets a
   *specified* height, so an auto-height control is content+pad+border either
   way), and `<select>`/`<textarea>` had no branch at all: the block path
   recursed into a select's `<option>`s and stacked them 153 px tall, where
   Chrome reports every option as 0x0.

### Traps and method notes

- **A failed sabotage is not a disproof until you check the sabotage applied.**
  The first `is_inline_tag` sabotage looked like the premise was false — the
  spec stayed 8/8. The `sed` pattern had simply not matched (the entry sits on
  a continuation line). `grep -c SABOTAGED` before re-running, every time.
- **Twins move together.** `layout.spl:_m14_is_inline_tag` is a second hardcoded
  inline-tag list for the M14 public API. Widening only one of the two would
  have left the twin architecture inconsistent; both carry the set now.
- **A size fix can make a ladder worse and still be right.** Giving
  `audio`/`video` their true 54/150 heights grew `animation`'s inherited `code`
  ladder from `dy=30` (Run A) to `dy=126` (Run B), because Simple stacks these as BLOCK boxes
  where Chrome puts them on one inline line box. Per-element geometry is now
  correct; the ladder is the next defect, not a regression of this one. Report
  both numbers rather than hiding either.
- **`intrinsic_text_width` is inline-only.** For a `<select>` it never reaches
  the `<option>` labels (option is `display:block`); `flex_item_max_content_width`
  does, and already includes the element's own padding and border.

### Round 19 — replaced MEDIA made inline-level (428 -> 429 count, animation Σ -86%)

Round 18's "next cluster" (below, now CLOSED) was real. `is_inline_tag` carried
no replaced tag at all, so every one fell through to the block path. Adding
`img svg video audio canvas iframe embed object` to it and to the M14 twin,
plus CSS 2.1 §10.8.1's bottom-margin-edge baseline, took `animation`'s Σ down
86% (3405 -> 481; `video dx=549 -> 9`, the `code` ladder `dy=126 -> 18`). SEVEN
of eight pages stayed **byte-identical**; the count went UP by one (a new row
with an identified mechanism, item 3 of "what is left").

**The headline number is deliberately not the best one produced.** An
intermediate state scored **347** — `forms-media` 100 -> 18 — and was REJECTED
as a compensating error; see the landmine below. Read
`doc/10_metrics/ui/web_chrome_parity_round19_2026-09-14.md` before quoting any
round-19 figure.

Landmines this round added to the index:

- **A better oracle number is not automatically a better tree, and the oracle
  cannot tell you.** Scoping the §10.8.1 bottom-edge rule by
  `grid_item_is_replaced` reached form controls (that predicate contains them,
  and this engine gives `input`/`select` `display:inline`) and moved 82
  `forms-media` rows. It was two wrongs cancelling: across the runs the text
  input's 6 px did not vanish, it MOVED from the `input` row to the `label` row,
  same magnitude opposite sign. The oracle preferred it; a UNIT SPEC caught it
  (`form_control_widget_box_spec` AC-6, 33 -> 39). **Run the neighbours before
  believing a large win**, and ask what the rule physically claims: bottom-edge
  puts the control's bottom on the baseline and still adds the strut descent,
  where Chrome puts the control's INNER TEXT baseline there.
- **A predicate's existing scope is not a licence to reuse it.**
  `grid_item_is_replaced` reads like the right set for a replaced-element rule.
  Use `replaced_media_bottom_edge_tag` for baseline questions.

- **Check the hand-off's premises against the oracle BEFORE reading code.**
  Three were checked, two were false. "`input` is `display:inline` in Chrome" is
  wrong twice over — Chrome reports `input`/`select`/`textarea`/`button` as
  **`inline-block`** (census: `awk -F'|' '{print $3, $8}' *.geom.txt`), and this
  engine already gives `input`/`select` `display:inline`
  (`…_declarations.spl:1394`), i.e. wrong the opposite way. And the eight-page
  catalog has **no `<img>` and no `<iframe>`** to measure a default box against.
  The census also turned up `svg` (display=inline, dx=124), which no brief named.
- **`grid_item_is_replaced` is NOT the right scope for a baseline rule.** It
  contains form controls, and because `select` is also `display:inline` here, an
  unscoped "inline replaced -> bottom margin edge" predicate silently took
  `form_control_widget_box_spec` AC-6 from 33 px to 39. Scope the §10.8.1 rule
  to replaced MEDIA (`replaced_media_bottom_edge_tag`); a form control's
  baseline is its inner text baseline.
- **The Σ metric has been lying for at least two rounds.** ONE `<wbr>` root row
  carries Σ=9963 of `html`'s 12496 — Chrome reports a boxless element as
  `0,0,0,0`, so the differ compares a real position against a reporting
  convention. `html`'s real Σ is 2533 and its real top cluster is `li` (49 of 77
  root rows, root defect at `/39`, an `hr`-in-`div`). Report Σ with and without
  `wbr`. Fixing it belongs in the differ, not in layout.
- **Control widths are measured on the 8 px bitmap cell.**
  `style_char_w -> char_w(fs) = 6 * glyph_scale(fs)`, `glyph_scale(13)=1`, so
  `size=20` yields 6 px/char where Chrome's 13.33 px UA form font gives 7.25.
  Real metrics DO resolve at 13 px (`resolve_font_metrics_with_language` -> avg
  6.57 over an alnum sample), so the gap is not a missing font — Chrome uses the
  face's OS/2 `avgCharWidth`, which this metrics surface does not expose. Expose
  it; do not multiply the cell by a constant that happens to land on 163.

### Previous cluster (round 18) — CLOSED by round 19

**Replaced elements are block-level here and inline-level in Chrome.** On
`animation`, Chrome has `canvas` y=295 h=40, `audio` y=281 h=54, `video` y=185
h=150 — three bottoms all at 335, i.e. one line box with the boxes on the
baseline. Simple stacked them, so `dx`/`dy` stayed wrong once `dw`/`dh` were
right (`audio dx=249`, `video dy=134`). `img` was not in `is_inline_tag`
either, so the `grid_item_is_replaced` exclusion in the inline height clamp was
unreachable — the machinery existed and had never run.

Round 18 measurements: `doc/10_metrics/ui/web_chrome_parity_round18_2026-09-14.md`.
Round 19 measurements: `doc/10_metrics/ui/web_chrome_parity_round19_2026-09-14.md`.

### Round 20 — the `wbr`/Σ item above is CLOSED; two hand-off premises were FALSE

**Boxless elements now compare as "no box" (`chrome_reports_no_box`,
`layout_geometry_diff.spl:95`).** Chrome's all-zero rect means *no box*, not
*position 0,0*. Rule: Chrome-boxless + Simple-boxless-or-absent = agreement;
Chrome-boxless + Simple-real-box = one `extra_box` mismatch with **deltas
zeroed**, so Σ weighs the defect, not coordinates Chrome never claimed. The
reverse directions (Simple all-zero, or Simple absent, where Chrome has a real
box) stay full-Σ mismatch / `missing_in_simple` — pinned by two control
fixtures. Landed: 429 → 428, `html` Σ 12496 → **2533**, and 5 of 8 pages
byte-identical.

- **The boxless set is a CENSUS, not a tag list — and `<br>` is NOT in it.**
  Five elements, three causes: `wbr` (html), two `<span>` fallback children of
  `<audio>`/`<video>` (animation), two `<option>` in a closed `<select>`
  (forms-media). Only `wbr` is boxless as a property of its tag. `<br>` has a
  real Chrome rect — the round-19 guess "likely br, template, head children"
  would have regressed it.
- **Round 19's reason for deferring the layout half was FALSE.** "Emitting no
  box shifts the differ's path ordinals" — it does not. The key comes from
  `_simple_web_node_target_key` → `_simple_web_element_child_ordinal`, a DOM
  sibling walk that never reads the emitted rows. Keep `wbr` in
  `_simple_web_layout_element` (ordinals — Chrome's walker counts WBR too) and
  exclude it in the NEW `_simple_web_generates_no_box` (geometry). Two
  predicates, two jobs.
- **Residual, stated:** `<wbr>` still advances the inline pen 1 px (Chrome: 0).
  Sub-tolerance, so no catalog page sees it.
- **Form-control HEIGHTS are already correct** (round 21 measurement): `input
  dh=0`, `textarea dh=0`, checkbox/radio already take the UA 13×13 box. Only
  `select` is 2 px short. The "three height arms" hand-off was aimed at a
  defect that is not there. What IS wrong is control POSITION (input `dy=6`,
  button `dy=17`, output `dx=7 dy=24`) — and checkbox/radio are **not
  vertically centred**: 4 px above / 4 px below on an 18 px inline box, which
  is `margin: 3px 3px 3px 4px` + `vertical-align: baseline`. Do not hardcode a
  centring offset; it fits one font size and no other.
- **The control-width gap is NEITHER a face gap NOR an OS/2 gap — both stories
  are dead.** Measured round 21: Chrome's computed `fontFamily` for a control
  is literally **`Arial`** (not `-apple-system`, and `SFNSText.ttf` does not
  exist on this host). **Arial's `xAvgCharWidth` is 904/2048 — the SAME as
  Helvetica's**, because Arial is metric-compatible with Helvetica by design
  (`measureText('0')` = 7.4135 in both). So Simple ALREADY loads a metrically
  identical face. `xAvgCharWidth` is not the quantity either: it gives 5.885
  where the measured slope is 7.0. **Add no OS/2 parser** — it would be unused
  code computing a number Chrome does not use.
- **The 7.25 was an artifact of dividing ONE width by its `size`**, which folds
  Chrome's fixed font-derived INTERCEPT into the slope. Fit a LINE:
  `input` content = `N*7 + 5`, `textarea` content = `N*8 + 17` (separate arms —
  different UA fonts, and textarea reserves a ~15 px scrollbar gutter). Verified
  content-box on two pages with different author padding. For `<input>` the
  slope is **font-INDEPENDENT** (Arial/Times/SF Pro all 7.0 despite different
  `'0'` advances); monospace controls DO track their `'0'` advance. Landed in
  round 21 as four constants at `…_renderer_layout.spl:699-702`.
- **Rank root rows by Σ before choosing a target.** Round 21's Σ sort found
  `css-layout`'s single positioned `span` at **Σ 1467 (26% of the whole
  catalog)** and `forms-media`'s `<p>` in a closed `<details>` at **Σ 864** —
  41% of all catalog error in two rows, neither of which any brief had named.

- **`width:auto` on a `position:absolute` box is SHRINK-TO-FIT, not "fill the
  containing block"** (CSS 2.1 §10.3.7). Filling is only for the case where BOTH
  `left` and `right` are given. `absolute_outer_width` fell through to
  `containing_w` and produced `w=810` against Chrome's 77 on the catalog's one
  absolute box — and because `absolute_child_x` resolves `right` as
  `padding_box − OUTER_WIDTH − right`, the wrong width also dragged x to 35
  against 769. **One defect, two of the four deltas.** Fixed round 22 at
  `…_renderer_layout.spl:1626`, reusing `flex_item_max_content_width` (the
  measurement `<select>` already uses — no new surface). `available` for the
  clamp is the padding box **minus whichever offset is specified**: Chrome
  clamps an overflowing box to 890 in a 900 px block, not 900. Only an
  overflowing fixture can see that, so measure it rather than assume it.
- **`dy=0, dh=0` on a huge-Σ row means the feature IS implemented** and one arm
  of the width/x resolution is missing. Read which deltas are ZERO before
  concluding a feature is absent — that is what turned "absolute positioning is
  broken" (three rounds of not looking) into a one-arm fix.
- **Chrome's `getBoundingClientRect()` is NOT a truth oracle for "is this
  rendered".** Blink force-lays-out a `content-visibility: hidden` subtree when
  script measures a descendant, so a NOT-rendered element returns a fully
  non-zero **phantom** rect where it would sit if rendered. `forms-media`'s
  closed `<details>` reported `45,405,810,24` for its `<p>` — Σ 864, 15% of the
  catalog — while the `<details>` was summary-height and the rect **overlapped
  the following sibling** (the cheap tell: no real in-flow box can do that).
  **Simple's zero-size box was correct**; the differ was wrong. Use
  `el.checkVisibility()` as the ground truth — it is false for `display:none`
  and content-visibility-hidden subtrees and stays **TRUE** for
  `visibility:hidden` and `opacity:0`, which occupy layout and must keep being
  compared. Round 22 emits `rendered=` per element in the walker and routes it
  into the round-20 boxless arm. **Never drop rows from the walk** — the
  nth-path key is an ordinal, so removing one shifts every later sibling.
- **Count the blast radius before writing a layout fix.** `position=absolute`
  occurs **once** in all 1583 catalog elements; one grep proved the shrink-to-fit
  change could not regress the catalog and moved the burden of proof onto the
  spec, where it belongs.
- **`right: auto` is NOT honoured** (890 vs Chrome's 77) — a separate
  offset-keyword parsing defect, filed
  `doc/08_tracking/bug/absolute_right_auto_not_honoured_2026-09-14.md`, 0 Σ on
  the catalog. Do not fold it into a width change: it would alter the
  both-offsets stretch arm's `st.right_px >= 0` test.
- **After round 22 the catalog's error is no longer concentrated.** `html` is
  **76% of remaining Σ (2533 of 3312)** with its top row at only Σ 224 (8.8%).
  Rank `html` by FEATURE CLUSTER, not by single row — the round-21 "find the one
  big row" method is now exhausted.

Round 20 measurements: `doc/10_metrics/ui/web_chrome_parity_round20_2026-09-14.md`.
Round 21 measurements: `doc/10_metrics/ui/web_chrome_parity_round21_2026-09-14.md`.
Round 22 measurements: `doc/10_metrics/ui/web_chrome_parity_round22_2026-09-14.md`.

## Round 23 (2026-09-14) — rank the ORIGINATING deltas, not the raw Σ

- **Raw root-row Σ over-weights cascade.** Clustering round 23's baseline put
  `html/block-flow/li` on top at Σ 1597 across 49 rows — almost all of it `dy`
  inherited from a height error in an EARLIER sibling. Re-rank on
  `|dx| + |dw| + |dh|` only (drop the pure-`dy` followers), then attribute each
  shift to the rows downstream of it: `shift x downstream_root_rows`. That moved
  the `<pre>` row (dh 24, 44 rows below it, ~1150 attributed) above the `<wbr>`
  row (dh 168 but only 2 rows below it, ~1000). Check the arithmetic against
  `<body>`'s own `dh` — the signed originating shifts must sum to it exactly.
- **Σ can fall 42% with the mismatch COUNT unmoved, and that is not a failure.**
  Shortening a cascade leaves every downstream row non-zero but small, and the
  differ's threshold is 1 px. The count falls only when a cascade is removed.
- **`white-space: pre` is not `nowrap`.** They had shared one `Style` flag;
  `pre` PRESERVES newlines, `nowrap` COLLAPSES them. The discriminator is
  `<div style="white-space:pre">A\nB</div>` — if it fails identically to
  `<pre>`, the newline reaches layout and layout throws it away, so it is NOT a
  missing UA rule. Two HTML rules must be harvested, not recalled: a newline
  immediately after `<pre>` is dropped, and a trailing newline opens no line.
- **`overflow-wrap: normal` forbids breaking inside a word.** A word wider than
  the line overflows. The worst case is a run that STARTS mid-line, where
  `max_width` is a pen remainder of a few pixels and the old `endv == start` arm
  emitted one codepoint per line (9 lines for "BreakHere"). Keep intra-word
  breaking reachable for `break-word`/`anywhere`/`break-all` — that control is
  what makes the rule statable.
- **`<wbr>` is boxless AND a break opportunity; only the first is implemented.**
  The control that proves the fix must be tag-scoped: `LongWord<i></i>BreakHere`
  is ONE line in both engines, so a run boundary alone is correctly not a break.
  Filed `doc/08_tracking/bug/wbr_not_a_soft_break_opportunity_2026-09-14.md`.
- **A fix that is right in two contexts and wrong in a third is a compensating
  error — back it out.** Seeding the line box from the container's strut (CSS
  2.1 10.8.1) fixes `<sub>` in the catalog and under no author CSS, and is
  contradicted under `font: 16px/1.5`, where Chrome measures 20 for a div whose
  strut would be 24. Round 23 reverted it rather than land the catalog green on
  an unstatable rule:
  `doc/08_tracking/bug/sub_sup_line_box_strut_contradiction_2026-09-14.md`.
- **From a detached worktree the freshness gate fails closed** on a missing
  `build/cargo-r2/release/simple`, and `simple test <dir>` additionally needs
  `bin/simple` to exist. Symlink both to the main tree's artifact and RECORD
  that the check path differs from prior rounds.

Round 23 measurements: `doc/10_metrics/ui/web_chrome_parity_round23_2026-09-14.md`.

## Round 24 — one defect, two top-ranked roots

- **Rank on ATTRIBUTED Σ and the ranking changes under you.** The standing
  "`<wbr>` ~1000" lead was stale the moment round 23 landed: that row is now
  +24 over 4 rows, ~96 attributed. Re-derive the ranking from run A every
  round; do not inherit last round's list.
- **Pin the sign convention from a row whose two absolute values you know.**
  `li` 86 is Chrome 48 / Simple 24 and prints `dh=+24`, so `dh = Chrome −
  Simple` and a positive `dh` means Simple is SHORT. Round 23's prose has this
  backwards in one sentence.
- **Two differently-shaped symptoms on two pages were ONE defect.** An `<hr>`
  demo box 8 px short on `html.html` and a 16 px page-wide shift on
  `animation.html` were both "a block's bottom margin is dropped in front of an
  anonymous inline run". Before opening two investigations, check whether the
  lost distance equals the preceding block's `margin-bottom`.
- **A root at the TOP of a page is worth far more than the same root two thirds
  down.** Fixing the animation head removed 62 mismatches; fixing `<hr>` removed
  zero, because its cascade rows only shrank from 6 to −2 and the differ's
  threshold is 1 px. Predict count and Σ separately.
- **Predict, then record the misses.** Round 24 predicted `forms-media`
  unchanged; it improved 189 → 117, because the same defect sat in its `<form>`
  and the ranking had only diagnosed the top two pages. Under-scoping a
  diagnosis to the pages you ranked is the recurring miss.

Round 24 measurements: `doc/10_metrics/ui/web_chrome_parity_round24_2026-09-14.md`.

## Round 25 — `<wbr>`, and the value of a prediction that MISSES

- **Pin the Σ DEFINITION before ranking, not after.** Σ in every round of this
  series is `|dx|+|dy|+|dw|+|dh|` summed over `inherited: false` rows ONLY.
  Summing all rows on this baseline gives 3223 against the reported 1258 — a
  2.6× discrepancy that would silently invalidate every before/after table.
  Resolve it against a small page's own `.geometry_diff.md` root table
  (`css-layout`: 9 + 8 + 1 = 18) before touching any code.
- **The biggest root is not always the one to take.** `<sub>`/`<sup>` is ~380
  attributed here, three times the next root, and is filed as a measured
  contradiction. Rank by attributed Σ, then take the largest ACTIONABLE row and
  say in writing which rows you skipped and why.
- **A prediction that misses is worth more than one that hits.**
  `Long<wbr>Word<wbr>BreakHere` in an 80 px box was predicted 72 and measured
  **48**: Chrome's line breaker is GREEDY, taking only the opportunity it needs,
  so the first `<wbr>` is passed over. The eager implementation would have
  matched the catalog's single `li` 86 perfectly and been wrong. Always harvest a
  MULTI-opportunity case, not only the one the catalog shows you.
- **Measure the first WORD, not the whole run.** A soft-break arm that tests the
  following run's full advance breaks at opportunities Chrome passes over. The
  helper is `first_word_advance_width` — everything up to the first collapsible
  space.
- **Two sabotage arms must fail DIFFERENT AC sets.** Disabling the arm fails
  AC-1/AC-2; inverting the fit test fails AC-2/AC-4/AC-5. Same failing set from
  both arms means one of them is not testing what you think.
- **A `<br>` `dx` row is not a `<br>` placement bug.** Simple already places
  `<br>` at `ix + inline_x`, which is Chrome's rule, so css-paint's `dx`
  49/24/8 says the PEN is short at those points — a text-advance
  under-measurement on the preceding runs. Discriminate the `<br>` rect from the
  following run's rect in the fixture before editing anything.
- **`strong`/`b` `dw` deficits look like ONE root: bold metrics.** `overview` is
  29 of 34 Σ this shape (a `strong` 6 px narrow, then four siblings each `dx`
  +6 behind it); `html` shows `strong` +9 and `b` +4. `<q>` +10 is a different
  root in the same rows — Chrome's UA quotation marks, which Simple never emits.

Round 25 measurements: `doc/10_metrics/ui/web_chrome_parity_round25_2026-09-14.md`.

## Linux aarch64 pixel round — 2026-11-14 (Chromium 131, Playwright)

Gate: `scripts/check/check-chrome-catalog-pixel-diff.shs`; ratchet rows in
`scripts/check/chrome_catalog_pixel_diff_baseline.Linux-aarch64.txt`.

| page | before | after |
|---|---|---|
| overview | 6.45 | 2.03 |
| html | 26.94 | 15.77 |
| css-layout | 17.19 | 5.89 |
| css-paint | 18.26 | 7.46 |
| forms-media | 18.76 | 8.64 |
| animation | 33.89 | 23.98 |
| evidence | 2.31 | 1.63 |
| tab-bar | 0.61 | 0.61 |

Oracle trap: playwright 1.49 pins Chromium 131, which still shrinks
`section h1`; Chrome 159 does not. A sectioning-h1 rule added from the 131
oracle was reverted the same day. Use the NEWEST Chromium the host has.

Roots fixed, each pinned by a spec: Linux generic faces (Liberation Sans /
DejaVu Sans Mono + real bold/italic faces — Linux used Noto Sans SC's wght=100
master and reused the regular face for bold), list
markers and link underlines never painted in Draw IR, staged glyph pen drifting
from the measured advances (last glyph clipped), bare `#text` runs missing
their half-leading.

Traps measured this round:
- **No Chrome on linux-arm64.** `npx playwright install chromium` is the no-root
  path; the gate finds `~/.cache/ms-playwright/chromium-*/chrome-linux/chrome`
  or takes `CHROME_BIN`. AppArmor-restricted userns hosts need
  `CHROME_NO_SANDBOX=1`.
- **`--headless=new --window-size=W,H` is a WINDOW size.** The viewport was
  900x673 for 900x760 (87 rows of browser UI) and the screenshot pads below it,
  so any page taller than 673 px compared Simple content against padding. The
  gate probes the deficit and captures a taller window; `pixel_diff.spl` crops
  only when told (`--ref-viewport-rows`). For hand oracles use
  `chromium_headless_shell-*/chrome-linux/headless_shell` (viewport == window).
- **A comparison is not a verdict.** The gate printed `PASS … worst=33.89`;
  PASS meant "a diff ran". Without a baseline file the verdict now says
  `compared, not judged`.
- **One seed binary lies.** `src/compiler_rust/target/bootstrap/simple` (built
  2026-11-05, bootstrap profile) returns `"760".to_i32() == 95` under its JIT; a
  release seed built from current source is right. The two differ in age,
  profile and features, so the cause is not isolated — record the binary with
  any number and re-run on another before chasing an inexplicable value.
- **Never edit the worktree while a render reads it.** `src/lib` is read as
  source on every run; pages rendered across a cherry-pick are mixed-source.
- CPU vs Vulkan on `overview`: 69 differing px, all at clipped run ends — a
  cheap cross-backend probe that located the clip in the CPU lane.

Open, in size order: `animation` (wrapped inline text continues under its own
run start instead of the line box's left edge; canvas/svg/audio/video row not
painted and over-tall), `html`, `forms-media`, `css-paint`, `css-layout`.

## 2026-11-14 — mid-line text runs wrap into the line box, not their own column

- **Model.** A `#text` that starts mid-line (after an inline sibling) and wraps
  owns the WHOLE line box (`bx` = line left, `bw` = line width); only line 0 is
  inset, by `LayoutResult.first_line_dx[node]` (empty when no run needs it).
  Both painters add the inset to line 0 exactly where `text_indent_px` is
  added; read it through `text_first_line_dx_at`. Any new `LayoutResult(` /
  `TextWrapCache(` that feeds a painter MUST copy the field, or the old
  hanging-indent paint silently returns on that path.
- **Three arms** in the inline run loop (`..._layout_engine.spl`): first word
  fits the remainder -> inset run; it does not -> break the line BEFORE the
  run (as `<wbr>` does); inline content after a wrapped run continues on the
  run's LAST line behind its tail.
- **Not modelled:** an inline ELEMENT that starts mid-line and wraps
  (`text <span>long …</span>`), centred/right/RTL runs, float-band lines.
- **Trap — Chrome's text-node rect includes the collapsed leading space.**
  `Range.getClientRects()` line 0 x is the pen BEFORE the space; the first
  glyph (what the renderer's box reports) is one space advance further right.
- **Trap — `.len()` on `text` is codepoints in current seeds, bytes in the
  Nov-5 seed.** The wrap path indexes bytes; a `by.len() != txt.len()` arity
  check silently drops every non-ASCII run to the flat estimate. Use
  `byte_len()` for byte arity. Still open elsewhere in the style/metrics stage:
  a lone `<p>— partial; values</p>` measures 160 px on the current seed vs 119.
- Spec: `test/01_unit/browser_engine/inline_text_wrap_line_box_spec.spl`.
## 2026-11-14 — combination matrix vs Chrome 159 (tag x tag, tag x CSS, CSS x CSS)

`sh scripts/check/check-web-combo-matrix-chrome.shs` (about 45 s; set
`SIMPLE_BIN`): 979 generated cells / 3880 element ids (849 / 3415 before the `lh_normal` page) in
`test/fixtures/browser/combo_matrix/` (generator:
`scripts/generate/generate-web-combo-matrix.shs`), each cell in its own 400x140
slot and compared slot-relative at 1 px. It is a RATCHET on
`scripts/check/web_combo_matrix_baseline.txt`: a fix must delete the rows it
turns green in the same change, or the check FAILs as stale.

- Matching after the first three fixes: 544 / 849 cells (64.1%).
- Open clusters, largest first (cells): form-control UA size, i.e. `button`
  and `input` have no UA border and `input` a different content width (78);
  table-cell residue: max-content width drops the spaces around an inline child (9), a `td` whose `display` is not `table-cell` is not laid out (8);
  `sub`/`sup` (36, CLOSED -- see the sub/sup section below); floats (34, CLOSED -- see the float section below); `fieldset`/`legend` (24); `flex-grow` on an (row/wrap CLOSED, see below)
  item with a definite width (17); monospace metrics for `code` (16); width /
  height / vertical padding applied to non-replaced inline boxes (15).
- **`parse_int` drops the sign.** Any signed CSS integer read through it is
  wrong for negatives; `left`/`top`/`order` were fixed, `right`/`bottom` are
  not, because `right_px >= 0` doubles as "right is set".
- **`left:10%` is read as 10 px**: offsets have no percentage form yet.
- The Chrome harvest is `check-chrome-layout-geometry-diff.shs --harvest
  <page> <out>`; rows now end in `id=<id>`. Use the headless shell under
  `~/.cache/ms-playwright/chromium_headless_shell-*` (viewport == window); the
  131 build has an outdated UA stylesheet.
- Record: `doc/08_tracking/bug/web_combo_matrix_signed_offset_order_flex_basis_2026-11-14.md`.
- Table UA defaults (`border-spacing:2px`, `td,th{padding:1px}`) landed with
  the matrix; spacing is forced to 0 under `border-collapse:collapse` in the
  layout, because the default is no longer 0. Record:
  `doc/08_tracking/bug/web_table_ua_border_spacing_and_cell_padding_2026-11-14.md`.

## State at landing (2026-11-14, Chrome 159.0.8154.6, Linux aarch64)

- Catalog pixel gate, 900x760 `cpu_simd`: overview 2.88, html 15.98,
  css-layout 6.11, css-paint 9.28, forms-media 6.38, animation 12.23,
  evidence 1.72, tab-bar 0.68 (baseline row 0.63, inside the +0.25 tolerance).
- Combination matrix: 608 of 849 cells match (71.6%); 463 element ids baselined.
- **The matrix verdict depends on WHICH Chrome 159 binary runs it.** Full
  Chrome (`chromium-1255/.../chrome`, `--headless=new`) gives 241 mismatching
  cells; the headless shell gives 259 (21 `<code>` cells: generic `monospace`
  is 192.66 px in full Chrome, 192.03 in the shell). The baseline is measured
  with full Chrome; set `CHROME_BIN` to it.
- **Two paint lanes, one layout.** The software-pixel lane paints text below
  16 px with the 5x7 bitmap rasteriser; Draw IR lanes paint the resolved face.
  `web_set_bitmap_paint_lane` keeps the bitmap advance clamp on for the
  software entry points only. Dropping the clamp everywhere joins `ll` at 13 px.
- 4K (3840x2160, Vulkan on llvmpipe) is ratcheted in
  `chrome_catalog_pixel_diff_baseline.Linux-aarch64.3840x2160.vulkan.txt`:
  overview 0.24 (9.15 before the clamped-width auto-margin fix), html 2.77,
  css-layout 2.09, css-paint 2.50, forms-media 1.96, animation 2.63,
  evidence 0.15, tab-bar 0.05. About 2 min per page on llvmpipe. Not yet
  measured on a hardware Vulkan driver.
- Open review items: `doc/08_tracking/bug/web_render_chrome_lane_review_residue_2026-11-14.md`.

## 2026-11-14 — replaced media (canvas / svg / audio / video) vs Chrome 159

- **Oracle trap:** Chromium 131 scales a media-less `<video>` 2:1 from one
  specified axis (`width=120` -> 120x60). Chrome 159 does not (120x150). Any
  number taken with the chromium-1148 build must be re-measured.
- The 300x150 default is a CONTENT size: an auto axis of canvas/svg/video adds
  the element's own padding and border even under `box-sizing:border-box`
  (310x160 with `border:2px;padding:3px`). `<audio controls>` is an explicit
  UA size and stays 300x54. `<audio>` without `controls` is `display:none`.
  Owners: `replaced_auto_box_w` / `replaced_auto_box_h`
  (`simple_web_html_layout_renderer_layout_foundation.spl`), shared by the
  final box and the inline pen prediction.
- Paint is lowered to Draw IR rects in `_html_draw_ir_replaced_media_commands`
  (`simple_web_html_layout_renderer_paint_layout.spl`): svg `<rect>`, the
  `<video controls>` panel (#333 -> #000), the `<audio controls>` pill
  (#f1f3f4). A video WITHOUT `controls` is transparent in Chrome — the dark
  box is the controls panel, not a video surface.
- The skia SVG rasteriser (`std.skia.feature.codec.svg_render`) is not wired:
  the Draw IR result cannot return an image resource.
- Measured: catalog `animation` 12.23% -> 7.36%; `forms-media` 6.38% unchanged;
  combo matrix unchanged (463 baselined ids, 0 new, 0 stale).
- Residues: `doc/08_tracking/bug/web_replaced_media_residues_vs_chrome_159_2026-11-14.md`.

## 2026-11-14 — svg viewBox / percentage / em sizing, self-closing foreign elements

- A valid `viewBox` gives an `<svg>` a ratio and NO size: one specified axis
  derives the other on the content box; with both auto the width is the
  available width (`viewBox="0 0 200 50"` in 900 px -> 900x225). Owners:
  `replaced_auto_box_w/h`, `svg_view_box_milli` (shared with the painter).
- **Inline percentage trap:** `layout_with_style` receives the predicted pen
  width for an inline child, so a percentage width must be resolved at the
  inline-run site (`inline_media` in `layout_engine.spl`), not inside it.
  A percentage height against an auto-height container computes to auto.
- `width`/`height` in `em` went through `parse_int` (`height:1em` = 1 px);
  they now use `_decl_font_relative_length_px` in BOTH declaration paths
  (`decl_apply.spl` and the dispatch fast path in `declarations.spl`).
- `html_tree_builder` honours the tokenizer's `self_closing` flag only in
  svg/math foreign content (`_TreeStack.in_foreign_content`); `<div/>` stays
  open, as in Chrome.
- **Ratio-only svg and shrink-to-fit:** it contributes 0 to min/max-content
  (a specified height contributes `height x ratio`) and then fills the width
  the container resolved to. `intrinsic_text_width` serves BOTH shrink-to-fit
  and a span's pen prediction, so a span holding such an svg takes the line's
  available width instead (`inline_box_holds_ratio_only_svg`). A floated or
  absolute replaced box is not shrink-to-fit: size it with
  `replaced_auto_box_w` against the available width.
- **1 px box floor:** an empty inline-block is 1x1 here, 0x0 in Chrome; 0-wide
  oracle rows are asserted as `<= Chrome + 1`. `display:inline-flex` is
  dropped by the cascade as unsupported (the box stays a full-width block);
  `Style.display_inline_flex_authored` records it so an unsized svg there
  keeps the 300x150 default instead of filling the row. A flag set in
  `apply_authored_style_metadata` only sees INLINE styles: stylesheet rules
  are applied without display, so set display-derived flags beside
  `_final_authored_display` in `core.spl`.
- **Self-closing flag:** a `/` before `>` is the flag only when it is not
  the tail of an UNQUOTED attribute value (`<a href=/x/>` has `href="/x/"`);
  `_trailing_slash_self_closes` in `html_tokenizer.spl`. HTML integration
  points (`foreignObject`, `desc`, `mi/mo/mn/ms/mtext`, `annotation-xml` with
  an HTML encoding) end foreign content in `_TreeStack.in_foreign_content`.
- **Span holding a ratio-only svg:** `inline_box_ratio_only_svg_fill_w` adds
  the svg's constrained fill width to the span's intrinsic width; it skips
  out-of-flow svgs and is scanned once per inline subtree. Derived viewBox
  sizes saturate at 33554432 px (`svg_ratio_scaled_px`).
- **Out-of-flow child of a span:** `iw` inside a span is the span's own
  width, so a float / absolute REPLACED child is sized through
  `inline_parent_containing_block` (nearest block container; for an absolute
  box the nearest positioned ancestor, tested on EVERY ancestor including
  inline ones, with insets and percentages resolved against it), and `intrinsic_text_width` skips out-of-flow children
  of an inline box. `svg_ratio_view_box_milli` is the viewBox for SIZING (it
  drops Chrome's unusable sub-unit-wide ratios); the painter keeps
  `svg_view_box_milli`.
- `style_rule_index.spl` scans raw markup on its own; its self-closing test
  is the tokenizer's `html_start_tag_content_self_closes`, not `ends_with("/")`.
- Open from follow-up 2: residues 12-14 (non-replaced absolute box in a span;
  svg `title` dropped; the exact-10^7 ratio boundary).
- Still open: residues 6-11 (9: a rule `em` is resolved before an inline
  `font-size`; 11: the 1 px floor, inline-flex, percentage width in a
  shrink-to-fit container) in
  `doc/08_tracking/bug/web_replaced_media_residues_vs_chrome_159_2026-11-14.md`.
## 2026-11-14 — `font-family` is a LIST, resolved name by name

`font_provider.spl` used to classify the whole `font-family` value by substring
(`mono`, `code`, `sans`, `arial`, ...) with the mono stack as the unmatched
default. One resolver, `browser_resolve_font_family`, now walks the list in
order (CSS Fonts 4 §5) and feeds every consumer: the candidate list,
bold/italic routing, the bundled lookup, the host-face test, the
`font_renderer.spl` category and the layout `style_font_is_monospace` test.

Chrome 159.0.8154.6 (Linux), width of `Hamburgefonstiv 0123` at 16px in an
inline-block span — the width identifies the face:

| font-family | Chrome | Simple before | after |
|---|---|---|---|
| `"IBM Plex Sans", Arial, sans-serif`, `Arial`, `Helvetica`, `sans-serif` | 160.98 (Liberation Sans) | 161 | 161 |
| `serif`, `"Times New Roman"`, `Times` | 147.69 (Liberation Serif) | 148 | 148 |
| `NoSuchFont`, `Roboto`, `"Segoe UI"`, `Verdana`, `cursive`, `fantasy`, `ui-monospace` | 147.69 | 193 | 148 |
| `ui-sans-serif`, `-apple-system` | 147.69 | 161 | 148 |
| `"Source Code Pro", Arial` | 160.98 | 193 | 161 |
| `system-ui`, `"DejaVu Sans"` | 183.91 (DejaVu Sans) | 161 | 184 |
| `"Courier New"`, `Courier` | 192.03 (Liberation Mono) | 193 | 192 |
| `monospace` | 192.66 (DejaVu Sans Mono) | 193 | 193 |

Traps:

- **Which Chrome.** Generic `monospace` is 192.66 in full Chrome and 192.03 in
  `chrome-headless-shell` of the same version (no fixed-font preference, so
  Blink's "Courier New" default). The combo-matrix baseline is full Chrome:
  the headless shell reports 259 mismatching cells where full Chrome reports
  241, all of the difference in `<code>` cells.
- **The blocky text in `web_render_page_ppm.spl` output is not a family bug.**
  The `cpu_simd` lane paints every family with the 5x7 bitmap face at
  `font_size / 8` scale (`fb_text_thin_scaled_clip_range`). Measure widths with
  `simple_web_layout_debug_layout_by_id`, or render through
  `simple_web_render_html_to_pixels`, before blaming resolution.
- **Scope gate.** The per-name walk runs only where the measured face set
  exists (`browser_host_has_measured_linux_face_set`: Liberation Sans, Serif
  and Mono, no macOS system faces). **macOS is unmeasured** and keeps the old
  substring classification verbatim (`_browser_resolve_family_legacy`), as does
  any host without Liberation.
- **Non-CSS literals.** `""`, `inherit` (common/ui/style.spl) and bare `sans`
  (panel2d, widget_draw_ir, window_scene_draw_ir) are not CSS lists and keep
  the stack they had. Chrome resolves bare `Sans` to DejaVu Sans; Simple does
  not follow it for that reason.
- **`line-height: normal` is the face's own metric, for text AND elements.**
  A #text style used the resolved metric (`font_size` on the pure-Simple
  outline lane) and an element style used `9 * (font_size / 8)`; `style_line_h`
  now asks one source, `browser_normal_line_height_px` (font_renderer.spl):
  ascent, descent and line gap, each scaled and rounded ON ITS OWN, then
  summed (rounding the sum gives Liberation Serif 14 at 12px; Chrome says 15).
  Chrome 159 at 12/16/24/32px: Liberation Sans 14/18/28/37, Liberation Serif
  15/18/27/37, DejaVu Sans Mono 14/19/28/38. Source is the `OS/2` typo metrics
  when USE_TYPO_METRICS is set (Chrome honours it: Pagul 17/34/68), else `hhea`.
  Measured-Linux-host only; `ResolvedFontMetrics.line_height` (non-web text) is
  untouched everywhere.
- **Gates that do not move are not evidence.** The combo matrix and the 8-page
  catalog all declare `font: 16px/1.5`, so neither exercises `line-height:
  normal`; prove a line-height change with a page that uses it
  (`wrapped_line_advance_normal_line_height_spec.spl`).
- **A test page with no `font-family` is SERIF in Chrome and sans in Simple**
  (Style default). Set the family in every oracle page or the numbers compare
  two faces.
- `line-height: 150%` was 150x and `line-height: normal` could not override an
  inherited factor; both fixed with the above. Residuals are listed in
  `doc/08_tracking/bug/web_wrapped_line_advance_16px_vs_chrome_18px_2026-11-14.md`.
- The legacy (unmeasured-host) classification is pinned on every host by
  `font_family_legacy_classification_spec.spl`, which calls
  `_browser_resolve_family_legacy` directly.

Specs: `test/01_unit/browser_engine/font_family_list_resolution_spec.spl`,
`font_family_generic_classification_spec.spl`.
## Looking at a comparison yourself (2026-11-14)

`SIMPLE_COMPARE_VIEW=stay|auto` (default off) makes Chrome-vs-Simple and
Skia-vs-Simple-2D comparison sites write both buffers to
`build/compare_view/<name>/` and open a viewer sized to the host screen
(side by side -> tabs -> fit/scrollbars). New comparison code should call
`compare_view_inspect` from `std.nogc_sync_mut.ui.compare_view_host`.
Design and migrated sites: `doc/05_design/ui/web_diff/compare_view_inspection.md`.

## 2026-11-14 — selector combinators, `:has()` with context, and the step budget
The layout matcher (`simple_web_html_layout_renderer_core_selectors.spl`) has
ONE An+B evaluator (`css_nth.spl`), `+` / `~` combinators, `:nth-*` (incl.
`An+B of S`), contextual `:has()` and a backtracking right-to-left walk, on
both the text and pre-parsed paths; every row is pinned against Chrome 159 in
`test/01_unit/browser_engine/{structural_pseudo_class,nth_child_of_selector,selector_hardening}_chrome_parity_spec.spl`.
Trap: CSS is untrusted, so one match is capped at 100,000 compound steps and
exhaustion must fail CLOSED everywhere (never negate an exhausted `:has()`,
never cache an answer computed while exhausted) —
`selector_sibling_complexity_spec.spl`. Known residual limits:
`doc/08_tracking/bug/web_selector_budget_residual_limits_2026-11-14.md`.



## 2026-11-14 — floats and `clear` (matrix 241 -> 205 mismatching cells)

- **Model.** `simple_web_html_layout_renderer_layout_engine.spl` keeps a float
  context: every placed float's MARGIN box in page coordinates
  (`g_float_side/x0/x1/y0/y1`), queried by `float_ctx_left_edge` /
  `float_ctx_right_edge` / `float_ctx_next_bottom` / `float_ctx_clear_bottom`.
  `layout_with_style` is now a thin wrapper over `layout_with_style_flow`: a
  box that establishes a block formatting context (`float_ctx_establishes_bfc`)
  gets its own slice of the list (`g_float_base`) and drops it on exit, and its
  auto height grows to enclose its floats.
- **Placement** (`float_ctx_place_y`): not above the previous float's top,
  below the floats `clear` names, then down past float bottoms until the
  margin box fits. A cleared FLOAT keeps its top margin below the clearance; a
  cleared BLOCK's border top sits at the clearance and its margin is absorbed.
- **Line boxes.** The inline run loop refreshes `inline_start_x` / `line_iw`
  from the float context at every line start (`inline_base_x` is the float-free
  start). A float met inside an open run joins the line if it fits and moves
  the boxes already on it (`line_nodes`) right.
- **Trap — the old band narrowed by the RUN's width.** `node_w` in the `#text`
  branch is the run's own box, so `node_w - indent` went to 1 px and `bb` beside
  any left float wrapped to two lines (every `…-b` cell was 48 px tall). The
  narrowed width comes from the run loop (now as per-line boxes, see the
  "per-line text boxes" entry below).
- **Trap — a `%` width float was resolved twice** (50% of 400 gave 100): pass
  `style_with_width(cst, resolved)` like the inline-block arm does.
- **Trap — page coordinates go stale when a subtree is translated.** The
  margin-collapse re-top calls `float_ctx_shift`; any NEW
  `offset_layout_subtree` on a non-BFC block that can hold floats must too.
- **Not modelled:** a FLOAT is fitted at its top row only, not over its whole
  height; a run that starts mid-line beside a float; `td` floats; the
  collapsed space after an inline float is counted twice (`aa <float> bb`,
  about 5 px). The full list is in the residue bug record.
- **Found, not float-related:** a 100 px block wraps
  `one two three four …` into 9 lines against Chrome's 7 (`one two three` is
  96.95 px but does not fit 100); `<span>bb</span> cc <b>dd</b>` puts `dd` 6 px
  right of Chrome.
- Spec: `test/01_unit/browser_engine/float_clear_chrome159_geometry_spec.spl`.

## 2026-11-14 — `<sub>` / `<sup>` join the line box (matrix 205 -> 167 cells)

- **Cause.** A `vertical-align: sub | super` box was laid out at line top
  +- font-size/4 and never entered `inline_baseline_nodes`, so the line box
  could not grow (every block 3 px short, 5-6 px in a heading). `<sub>`/`<sup>`
  also reset `line-height` to normal; html.css sets only `vertical-align` and
  `font-size: smaller`.
- **Model (Blink).** Baseline lowered by parent-font/5 + 1 (sub) or raised by
  parent-font/3 + 1 (super): `vertical_align_baseline_shift`. In
  `align_inline_line_baselines` a plain inline element's ascent/descent are
  `inline_box_shifted_ascent/descent` -+ its own shift, which also walks the
  sub/super boxes NESTED in it (`<b>x<sup>2</sup></b>` grows the line and
  lowers `<b>`). The shifted box's top is `baseline + shift -
  inline_content_area_ascent`.
- **Two placements.** On a block's line the aligner places the box. Inside an
  inline parent (`st.display == "inline"`) the run loop places it from the
  parent's content-area top, because that parent's box must stay its content
  area. Inline-block / replaced boxes with sub/super keep the flat nudge.
- **Trap — integer metrics drift 1 px per term.** Deriving the top from
  `strut offset` and `half-leading` separately lost 2 px; go through
  `inline_content_area_ascent` once.
- **Found, not fixed:** `line-height: normal` on a block does not override an
  inherited unitless factor (block stays 24 px, Chrome 18-21); the
  `td`/sub cells are the table-cell max-content residue, not sub/sup.
- Spec: `test/01_unit/browser_engine/sub_sup_baseline_shift_chrome159_spec.spl`.

## 2026-11-14 — `flex-grow` on an item with a definite width or basis (matrix 167 -> 152 cells)

- **Cause.** The nowrap row pass split items into "explicit" (width or basis:
  never grows) and "auto" (shares the remainder by weight). `flex-grow` on an
  explicit item was ignored and the free space went to `justify-content`; a
  basis + grow item with no auto sibling took the WHOLE remainder and pushed
  its siblings out. The wrapping pass did compute a grown width but laid the
  item out with its authored `width`, which won.
- **Fix.** `grow_definite_total` collects flex-grow of definite-base items
  (`flex_item_definite_base_w`); positive free space is split
  `definite : auto` by grow weight (`definite_grow_space`), each definite item
  gets `base + share` (cumulative rounding) and is laid out through
  `style_with_width` so percentages inside it resolve against the used width.
  `justify-content` gets no space when anything grows.
- **Not fixed:** `flex-direction: column` ignores flex-grow (`.i flex-grow:1`
  in a 90 px column stays 24, Chrome 42) and `column-reverse` is laid out as a
  row; a wrapped line's items are not stretched to the line height
  (`align-content: stretch`, 24 vs 45); a growing item with AUTO width still
  starts from base 0 instead of its content width (`flex-grow:1` on two text
  items gives 141/141, Chrome 111.73/170.47), because `flex-basis: 0` and
  `auto` share the `flex_basis_px == 0` encoding.
- Spec: `test/01_unit/browser_engine/flex_grow_definite_size_chrome159_spec.spl`.

## 2026-11-14 — follow-ups to the float / sub-sup / flex-grow fixes

- **Trap — `layout_selected` bypasses `layout()`.** The `contain: layout`
  boundary is re-laid-out through `layout_with_style` directly, so any state
  `layout()` resets must be scoped another way. Floats: a `contain: layout`
  box is a formatting-context root in `float_ctx_establishes_bfc`; without
  that, a second partial pass placed each float beside its own stale copy
  (AC-14 of the float spec: 3 boxes differed from the full pass).
- **Not modelled, sub/sup:** when `<sup>` follows a WRAPPED text run, the
  reopened last line lowers its baseline for the sup but the run's own last
  line (part of the tall text box) does not move, so words before and after a
  footnote marker can differ by 2-3 px in paint. Element geometry matches
  (`sup` at y=26 in a 200 px `<p>`, Chrome 26).
- **Not modelled, flex:** `flex: 1` on an item that also has a `width` now
  grows from that width; Chrome grows from basis 0. Equal widths give the
  same result, unequal ones do not (`flex-basis: 0` and `auto` share one
  encoding).
- **Bitmap lane.** `check-simple-web-engine2d-js-bitmap-evidence.shs` refuses
  the Rust seed (`simple_bin_status=forbidden`) and needs a self-hosted
  `bin/simple`; on a host without one it reports `unavailable`, not a verdict.

## 2026-11-14 — paint follows the float inset; an explicit zero flex-basis overrides width

- **Per-line text boxes.** `LayoutResult.first_line_dx` is the mid-line inset
  of line 0 and nothing else (never negative). A run whose lines floats
  shorten has `LayoutResult.line_boxes[node]`: flat `(dx, width)` pairs, one
  per line; lines past the list span the box. A node has one form or the
  other. Read BOTH only through `text_line_box_dx` / `text_line_box_w`
  (`..._layout_foundation.spl`); the readers are both raster loops, the Draw
  IR first-line command and its `_line{n}` loop, the `text_line_x0` probe,
  and the CPU layout execution port (`browser_cpu_line_box`, with
  `browser_cpu_line_insets_from_boxes` recovering both forms). Any new
  `LayoutResult(` / `TextWrapCache(` that feeds a painter must copy
  `line_boxes` as well as `first_line_dx`. Specs:
  `test/01_unit/browser_engine/float_band_text_paint_inset_spec.spl`,
  `float_line_fit_chrome159_spec.spl`,
  `test/01_unit/lib/gc_async_mut/gpu/browser_engine/cpu_execution_port_line_boxes_spec.spl`.
- **Trap — do not pack a second meaning into an existing integer table.** A
  first version encoded the float inset as a negative `first_line_dx` entry;
  a reader outside the renderer files (the CPU execution port) read the table
  raw and would have put line 0 about 65,000 px left. Grep `src/` for every
  reader before changing what a shared field means.
- **`Style.flex_basis_zero`.** `flex: <n>` / `flex: <n> <m>` / `flex-basis: 0`
  / `0%` set it; `flex_basis_px` stays 0. EVERY such item, with or without a
  `width`, has base size padding + border (`flex_item_zero_basis`), joins the
  definite-grow share and is laid out via `style_with_width`.
- **Automatic minimum size.** A zero-basis item never ends below
  `flex_zero_basis_floor_w`: its min-content width (`flex_item_min_content_w`,
  longest word from the RESOLVED advances), capped by a specified `width`;
  no floor when `min-width` is declared (`Style.min_width_set`, true even for
  `min-width: 0`) or the item clips. Nowrap rows freeze too-small shares at
  the floor and redistribute (`zero_fixed_w`); with no free space every one
  sits at its floor and takes no part in shrinking.
- **Trap — `_table_text_min_content_width` is a flat cell estimate** (11 px
  per character at 16 px): `Label` measured 55 against Chrome's 39.16. Use
  the resolved per-byte advances for anything compared with Chrome.
- **Trap — the old shorthand parser read numbers positionally**
  (`parse_nth_int`): `flex: auto` set nothing, `flex: 1 200px` made shrink 200.
  It is token-based now: unitless = grow, shrink; length or `auto` = basis.
- This supersedes the "`flex: 1` on an item that also has a `width`" item in
  the follow-ups section above.
- Open residue (one record):
  `doc/08_tracking/bug/web_combo_matrix_float_subsup_flex_residue_2026-11-14.md`.
- Catalog pixel ratchet, 900x760 `cpu_simd`, measured at the tip of this
  change: overview 2.88, html 15.98, css-layout 5.85 (row 6.11), css-paint
  7.44 (row 9.28), forms-media 6.38, animation 7.09 (row 7.36), evidence 1.72,
  tab-bar 0.68 (row 0.63, inside the tolerance, not raised). The three lower
  rows were lowered. The same three values were measured before the paint and
  zero-basis commits, so those two moved no catalog pixel.
- `check-text-len-unit-mix.shs` at this tip: 0 new rows; it still FAILs on two
  STALE baseline rows outside the renderer (`src/app/spipe/model/canonical.spl
  _json_escape`, `src/compiler/80.driver/driver_compile_vhdl_source_map.spl
  _json_escape`), present on the release tip as well.
- Base comparison (release tip `c1099bb7897` vs this change, same seed
  `sha256 08aba9746a813ee7…`, 59,635,056 bytes, 2026-11-14 09:32, `--simple-only`
  over overview + evidence + css-layout): mismatch identical on all three
  (2.88 / 1.72 / 5.85), so the float, sub/sup and flex changes move NO catalog
  pixel and the lowered rows record improvements that were already on the
  release tip. Render time 54.1 / 32.1 / 260.4 s base vs 54.5 / 32.7 / 259.2 s;
  max RSS 814 MB vs 820 MB. The text-len check FAILs identically on the base
  (0 new, the same 2 stale rows).
- A float's auto width takes the wider of `flex_item_max_content_width` and
  `intrinsic_text_width`: only the second sizes a replaced child
  (`svg_viewbox_percent_sizing_spec` AC-13 went 1 px wide without it).

## 2026-11-14 — review round: lines and blocks fit beside floats over their own extent

- **Line start.** The run loop probes the floats over `[cy, cy +
  line_probe_h)` (the block's line height), not one pixel row. An EMPTY line
  that cannot take its first piece (`inline_first_fit_w`: first word, whole
  nowrap run, or atomic box) moves to `float_ctx_next_bottom_span` and tries
  again -- two half-width float columns followed by `<p>` no longer stack one
  word per line. `<br>` with `clear` moves `cy` below the named floats.
- **Wrapped run.** `float_ctx_line_boxes(y, line_h, left, right)` gives one
  `(dx, width)` pair per line for as long as a float reaches below the line
  top; `compute_style_wrap_ranges_float_band` wraps into them and leaves a
  shortened line EMPTY when the next word does not fit it. The Draw IR text
  command's y is the line top + 3 at 16px/1.5 (half-leading), the same number
  Chrome's `Range.getClientRects()` reports.
- **Formatting-context block.** Placed where the room over `[top, top +
  height)` holds it; auto height comes from a trial `layout_with_style`
  whose result is discarded (safe because the box scopes its own floats and
  the text tables are re-recorded by the real pass).
- **Alignment.** `block_sole_inflow_child` replaces `child_count == 1` for
  the centred/right sole-text widening: a float sibling is not in flow. An
  RTL box with no declared `text-align` gets `start`.
- **Cost.** `g_float_max_y1` (lowest float bottom of the current context
  slice, saved and restored by the `layout_with_style` wrapper) lets every
  float query return at once for a row at or below it.
- **Baseline arithmetic.** The ratchet lists element IDS, the gate table
  counts CELLS; a cell has a slot id plus 1-3 element ids and is green only
  when all of them match. 463 -> 263 ids (200 removed) is 241 -> 152 cells
  (89 fixed). The gate FAILs on a mismatching id that is not baselined and on
  a baselined id that matches, so its PASS line is the proof that no
  still-mismatching id was dropped.
- Residue: `doc/08_tracking/bug/web_combo_matrix_float_subsup_flex_residue_2026-11-14.md`.

## 2026-11-14 — second review round: fallbacks, long words, wrap freeze, trial reuse

- **Trap — a "whole run" fallback is a floor of the whole paragraph.**
  `text_longest_word_advance` returned the run's advance when the style had
  no per-byte table (`compute_styles(..., vector_fonts: false)`), so every
  `flex:1` paragraph froze at its full width. A minimum must fall back to a
  WORD in the unit that lane wraps with (`style_char_w` cells), never to the
  run. Spec row AC-30 lays out with `vector_fonts: false`; keep a no-face row
  for any measurement that feeds a floor.
- **Trap — a specialised wrap must keep the general wrap's arms.**
  `compute_style_wrap_ranges_float_band` lacked the `word_end_byte` arm
  (long word overflows whole) and was entered whenever a float existed below
  the line, shortened or not (`line_boxes_shorten` is the precondition now).
- **Wrapping flex lines** freeze per line after measuring
  (`wrap_frozen` / `wrap_line_of`): a frozen item leaves
  `line_grow_totals` and `line_zero_excess`, the rest share the line.
- **Trial reuse.** The formatting-context fit stashes its trial layout into
  `out_*` and the scalars (`trial_height`, margins); the real layout is
  skipped when `(x, y, w)` are unchanged. Without it nested
  `overflow:hidden` + float cost 2^depth (22 levels did not finish).
- **`Style.text_align_set`** (inherited with `text_align`) separates an
  authored `left` from the initial value for the RTL `start` default.
- **Rounding.** Definite grow shares round to the NEAREST pixel
  cumulatively, which reproduces Chrome's rounded item edges (400 / 3 ->
  0, 133, 267).
- Still open (residue record): the exact float bottom for a word moved
  down inside a run, integer flex factors, the eager `float_ctx_line_boxes`
  list, `align="left"` under RTL, cell-estimate minimum without a face.
- Filed after the third review (residue items 25-27, and 6): the faceless
  float-aware wrap still chops long words (as the normal faceless wrap
  does); one twice-layout case remains when the room over a
  formatting-context box's height is narrower than at its top row;
  `<td align="left" style="direction:rtl">` probably still aligns `start`;
  the faceless cell wrap gives 6 lines where Chrome has 3 for the AC-30
  paragraph.

## 2026-11-14 — combined tip check (floats + line-height normal + selector combinators) and the `lh_normal` matrix page

- **No interaction regression.** At `2d9344c6eae` (three separately gated
  lanes merged) the matrix is 152 / 849 cells with 263 ids, 0 new and 0
  stale; the 8 catalog pages measure exactly their rows (tab-bar 0.68 against
  0.63, inside the tolerance). Nothing to tighten in either baseline.
- **Spec sweep.** 118 specs in `test/01_unit/browser_engine` plus the CPU
  port spec: 107 green. The 11 red ones fail the SAME cases at the pre-lane
  base `00afc10545b` (browser_renderer_utils closure 21/22, dom_identity_index
  5/6, fractional_advance_accumulation 4/11, html5lib_tokenizer 7/11,
  html_tree_builder_hardening 11/13, html_tree_builder 8/37, js_integration
  0/12, kern_pair_advance_accumulation 1/9, platform_system_face_metrics
  15/25, declarations closure 52/54, table_fractional_column_width 0/2).
  `corpus_fifth_line_exact_pixel_spec` (0/1) is `@tag:in-development` and
  documents its own expected failure.
- **`lh_normal.html`** (generator `page_begin` takes the body font as a third
  argument): 130 cells / 465 ids under `font: 16px sans-serif`, i.e. the
  initial `line-height: normal`, which no fixture covered -- every other page
  sets `16px/1.5`. Groups: tag-tag (7 parents x 10 children), font,
  font-inline, line-height, line-height-inherit, line-height-reset, wrap,
  box. Matrix is now 979 cells / 3880 ids.
- **Found and fixed through it:** a percentage or `em` `line-height` was
  stored as a factor, so a 24 px child of `line-height:150%` got 36 px
  (Chrome 24). It computes to a LENGTH against the declaring element's own
  font-size and is inherited as that length; only a unitless number stays a
  factor. Spec:
  `test/01_unit/browser_engine/line_height_percent_em_inherits_length_spec.spl`.
- **Trap — the length needs the element's FINAL font-size.** Declarations
  are applied once per matching rule, so `.a{line-height:1.5em}` plus an
  inline `font-size:32px` saw the stale 16 px when the length was computed
  at parse time (24 where Chrome has 48). The factor is kept on the Style as
  `line_height_em_milli` (thousandths, so `112.5%` survives), converted to
  `line_height_px` at the end of EVERY declaration application, reset by
  `inherit_from` / never passed by `inherit_style`, so children get only the
  length. Any other value that depends on a property which can cascade in
  later needs the same pending form.
- **Baselined clusters on the new page (17 cells, 27 ids):** `td` parents
  (10 cells: the known table-cell max-content residue, the cell wraps to two
  lines); inline button / small in `h1` / `h3` (3: baseline alignment of a
  smaller or atomic inline in a heading, same as the 1.5 page); `pre` with
  button / input (2: monospace form-control width, same as the 1.5 page);
  `<span style="font-size:10px">` sits 2 px high (1: a smaller inline font's
  baseline under the normal line height); `position:absolute` without
  offsets is placed at the container top instead of its static position
  (1: y 0 where Chrome has 18).
- **Trap — `rem` is not `em`.** `_decl_line_height_own_font_milli` tests
  `ends_with("em")` and must exclude `rem`, which still goes through the old
  factor parse.
- **4K lane (3840x2160, Vulkan on llvmpipe) fits in 8 GB:** 16 min 52 s,
  max RSS 4.5 GB for all 8 pages. Measured at this tip: overview 0.24, html
  2.77, css-layout 2.09, css-paint 2.47 (row 2.50), forms-media 1.96,
  animation 2.23 (row 2.63), evidence 0.15, tab-bar 0.05. The two lower rows
  were lowered. Run it with
  `VK_DRIVER_FILES=/usr/share/vulkan/icd.d/lvp_icd.json … --width 3840
  --height 2160 --backend vulkan`.

## 2026-11-14 — matrix clusters: inline button baseline, max-content of mixed inline content, control UA font (169 -> 106 cells)

- **Cluster census at 169 cells / 290 ids (by root cause, largest first):**
  inline `<button>` position (about 44 cells: every `*/button` child cell and
  most `button/*` cells); non-replaced inline boxes taking `width` / `height`
  / `min-*` and vertical padding/border growing the line (about 20: `span/*`,
  `display:inline` cells); `td` parents (24 cells on two pages); controls
  inheriting the parent font (9); `td` with a non-`table-cell` display or
  out-of-flow position (9); flex column / column-reverse / wrapped-line
  stretch (18); `display:inline-flex` (10); `width: min-content |
  max-content` and `white-space: pre-wrap` (8); percentage / negative
  offsets (5).
- **Inline button.** A `<button>` is an inline-block WITH a text child, so the
  run loop's baseline-set test (`display == "inline" or child_count == 0`)
  skipped it and it stayed at the line top. It is now in the set and
  `inline_widget_baseline_from_top` gives its baseline: the LAST label
  line's (Chrome: a three-line 51 px button sits at the top of a 52 px
  line), the label block centred in the content box; an empty button aligns
  on its content-box bottom. Margins take part through the existing
  `margin_ts` / `margin_bs`.
- **Max-content.** `flex_item_max_content_width` (auto table columns,
  absolute / float / flex shrink-to-fit) now mirrors `intrinsic_text_width`
  for inline content: a collapsible space between pieces counts, `<br>` ends
  the measured line, replaced inline children use
  `inline_replaced_predicted_width`, text controls
  `text_control_auto_outer_w`.
- **Control font.** `font: -webkit-small-control` is a whole shorthand: the
  tag defaults for `button` / `input` / `select` reset family
  (`sans-serif`), weight and style, not only size and line height.
- **Trap — whole-pixel pieces drift.** `ab <button>cd</button> ef` in a `td`
  is 78 px where Chrome has 76.13: five pieces each rounded to a pixel. The
  matrix keeps `tt-td-button-w/-p` baselined for it.
- **Heading margins.** `h6` carried 26 px margins; 2.33em of its 10.72 px
  font is 24.98. The others were already right.
- **`html` catalog page (15.98%) by area, 900x760:** rows 124-219 are 10.8
  of the 15.98 points -- the article's `<header>` has
  `background: linear-gradient(120deg, #173b7a, #6d28d9)` and the CPU raster
  lane paints it FLAT (`#173b7a`): `fb_style_background_opacity_clip` only
  knows the two-colour vertical form (`background_gradient_from/to`), while
  an angled or N-stop gradient is carried as stop lists for the Draw IR
  lane. A paint defect, not geometry. Text rows 240-760 are about 4.6
  points (glyph raster differences); the rest 0.6. Element geometry inside
  the viewport matches Chrome; the first geometry delta on the page is the
  `h6` example at y = 4534 (fixed above), then `<q>` without quotation marks
  (10 px narrower) and a `tbody` 2 px low.
- **Trap — the geometry differ's default Chrome run has a 15 px scrollbar.**
  Without `GEOM_DIFF_CHROME_EXTRA_FLAGS="--hide-scrollbars
  --force-device-scale-factor=1"` every block on a page taller than the
  viewport reports `dw = 15` and the real deltas drown (357 "mismatches"
  against 162 with the flag).
- Specs: `inline_button_baseline_chrome159_spec`,
  `table_cell_max_content_inline_chrome159_spec`,
  `form_control_ua_font_reset_chrome159_spec`,
  `heading_ua_margins_chrome159_spec` (all in `test/01_unit/browser_engine`).
- Residue: `doc/08_tracking/bug/web_matrix_table_button_html_page_residue_2026-11-14.md`.
- **Trap — an atomic inline box keeps its edge spaces inside.**
  `inline_subtree_edge_is_space` follows an inline element's first / last
  text to find a space on the line; it must not be asked about an
  inline-block, button or replaced child (`ab<button> cd </button>ef` is as
  wide as `ab<button>cd</button>ef`). The call sites gate on
  `display == "inline"` and not replaced. `white-space: nowrap` still
  collapses (only `pre` keeps spaces), so a nowrap cell keeps the
  inter-inline space in max-content.
- **Trap — `max-width: <percent>` used to be N px.** Percentage min-/max-
  sizes are now the negative sentinel (like `width`) and resolve in
  `style_with_resolved_percent_min_max`; every clamp reader tests `> 0`, so an
  unresolved sentinel is `none`, which is what max-content needs. Resolve at
  EACH call site against that site's containing block (normal flow, inline
  atomic, float, abspos padding box, flex container); `layout_with_style`
  only maps a leftover sentinel to `none`. Resolving there against the box's
  own width was wrong everywhere it mattered: an inline input came out 16 px,
  a float 193 instead of 200, an abspos 193 instead of 210, and
  `td{max-width:10%}` (ignored by Chrome) shrank the cell to 13 px. A flex
  item also needs the clamp INSIDE distribution (`flex:1;max-width:25%` of
  400 is 100 / 300), not only on the final width.
- **Trap — a gradient row has two painters.** The CPU raster paints a typed
  `linear-gradient` in `fb_style_background_opacity_clip` (fb lane) AND the
  Draw IR engine2d ramp (`emu_draw_linear_gradient_stops`); a fix in one
  lane only is invisible or half-visible, so run each new spec row red first
  to learn which lane it hits. Corner keywords are box-dependent: the parser
  stores 1000 + the square angle and both lanes resolve it with
  `gradient_corner_dir_q16`. Interpolation is premultiplied; stop positions
  never decrease. Emit a ramp a ROW at a time (`draw_image`): one
  `draw_rect_filled` per colour run cost the catalog `html` page 120 s.
  (`parse_color("red")` was #dc3232 until 2026-11-15.) The corner codes
  (>= 1000) share the angle slot, so every real angle must be reduced to
  0..359 first (`3turn` painted as "to top left" until it was). Ramp
  positions multiply by 1000: keep them in i64 past ~1073 px.
- **Trap — a UA reset needs `inherit` to exist.** Resetting the control
  font exposed that NO font property resolved the `inherit` keyword
  (`font-family: inherit` stored the literal text; `font: inherit` cleared
  weight and style). It only looked right while controls inherited by
  default; `button, input { font: inherit }` (normalize, Tailwind preflight)
  would have rendered every control in the UA font. `Style.inherit_font_*`
  / `inherit_bold` / `inherit_italic` / `inherit_line_height_px` capture the
  PARENT's computed values in `inherit_from` and `inherit_style`; `font`,
  `font-family`, `font-size`, `font-weight`, `font-style` and `line-height`
  read them for `inherit`. Before adding any tag default that replaces an
  inherited value, check that `inherit` restores it.
- **Button baseline, any content.** With auto height the content fills the
  content box, so the last line's baseline is `h - border_b - pad_b -
  descent` whatever the content is (a label in `<b>`, `ab<br>cd`, an image).
  Only an explicit height needs the centring lead, and that path still looks
  for a direct text child.
- **Max-content, spaces.** One collapsible space counts between inline
  pieces wherever it sits: a whitespace-only text node (`<a>Edit</a>
  <a>Del</a>`), the end of the previous element's text (`<span>ab
  </span>cd`), or the start of the next (`inline_subtree_edge_is_space`).
  Text controls are clamped by min/max-width (`constrained_outer_width`)
  and atomic inline boxes carry their horizontal margins.
- **Trap — one colour parser, CSS Color 4 values.** `parse_color` and
  `parse_color_alpha` hand `rgb()` / `hsl()` and keywords to dom_color's
  `parse_color_value_checked`, alpha kept in every syntax. 0 means
  "transparent or invalid" to every caller, so an invalid value must be
  rejected (never read as 0 = black), and a colour longhand OR shorthand
  (`background`, `border*`, `outline`) holding a malformed colour function
  is dropped whole in `_decl_table_build_inner`. A shortcut keyword above the table (`red` = #dc3232 survived
  for months) silently repaints every page; pin new forms in
  `css_color_parse_chrome159_spec.spl` against `getComputedStyle`.
- **Trap — a collapsed cell's box overlaps its neighbour.** In
  `border-collapse: collapse` the tracks hold half of each shared border, so
  the cell box is laid out from `cell_x - (b+1)/2` to `cell_right + b/2`
  (layout_engine table loop) and paints its full border with the ordinary
  paint path. Moving the border paint instead of the box leaves the content
  one pixel off (seen and reverted). Column edges round half up in both
  `table_distribute_auto_columns` and the fixed split; probe a fraction
  >= .5 when pinning one, or floor passes too
  (`table_collapsed_border_paint_chrome159_spec.spl`).

## 2026-11-15 — lane parity: Draw IR gradients, cpu_simd vs Vulkan census, hardware Vulkan 4K

- **Draw IR angled / multi-stop linear gradients now match the fb raster
  bit for bit (opaque).**
  `emu_draw_linear_gradient_stops` (`engine2d/backend_emu.spl`) used the
  corner pixel CENTRES as the line ends (`(w-1)` span) and truncated alpha;
  it now uses the fb raster's mapping (integer Q16 sin/cos tables generated
  from `gradient_angle_sin_cos_q16`'s series -- this file is also the
  baremetal raster, so no `f64` -- line `|w sin a| + |h cos a|`, `t16 / 64`
  quantisation, rounded premultiplied alpha). Was 13-16 levels off on 10x10 /
  12x6 boxes. Spec: `test/01_unit/browser_engine/linear_gradient_angle_draw_ir_chrome159_spec.spl`
  (Chrome 159 rows for 45/135deg, `to bottom right` on 12x6, translucent
  stops, and a whole-box lane-parity row; 9/11 -> 11/11). Translucent stops
  stay up to 2 apart: the fb raster quantises alpha to 0..100 %.
- **The default top-to-bottom two-stop ramp changed on the Draw IR lane
  too** (it goes through the same primitive): row centres along the line
  instead of exact stops on the first/last row. That is what Chrome does --
  10x10 `#000 -> #fff` row 0: Chrome #0d0d0d, Draw IR #0d0d0d (was #000000).
  The fb raster keeps its endpoint-exact dithered painter
  (`mix_color_vertical_centered`), which is now the outlier: #000000 there,
  up to 21 off on 12x6, within 2 on 200x100 (AC-11 bounds it at 2, AC-12
  pins Chrome). AC-13 runs the primitive on a real `VulkanBackend`
  (llvmpipe): device readback equals the software reference pixel for pixel.
- **Trap: the catalog gate's `vulkan` lane never calls that function.**
  `simple_web_render_html_to_pixels_with_engine2d_backend` paints non-"text
  document" pages through the fb raster and presents them; only the Draw IR
  entry `simple_web_layout_render_html_pixels_engine2d` reaches
  `draw_gradient_rect_stops`. And that entry with `"vulkan"` resolved to
  `selected=cpu` in a probe -- read `Engine2dDrawIrAdvResult.selected_backend`
  before claiming a GPU ran. `feature_showcase.spl` is the place where the
  primitive runs on a real `VulkanBackend` (byte-identical, 38 primitives).
- **cpu_simd vs Vulkan (llvmpipe), 900x760: 62 pixels over all 8 pages**,
  all text ink: some glyphs one row lower on Vulkan; Chrome mismatch
  identical per page. FIXED the same day (see the next section). Record + 25 px repro:
  `doc/08_tracking/bug/web_vulkan_lane_control_text_one_row_past_clip_2026-11-15.md`.
- **Hardware Vulkan 4K (NVIDIA GB10, driver 580.173.02,
  `VK_DRIVER_FILES=/usr/share/vulkan/icd.d/nvidia_icd.json`, strict
  backend):** runs. overview 0.24, html 1.67, css-layout 2.09, css-paint
  2.41, forms-media 1.96, animation 2.23, evidence 0.15, tab-bar 0.05 --
  identical to the llvmpipe rows. 932 s for 8 pages (llvmpipe 1012 s), max
  RSS 4.5 GB: the interpreted page pipeline dominates, not the device. Run
  with `--baseline <nonexistent>` so it is compared, not judged against the
  llvmpipe file. The RenderDoc layer still cannot load on this driver.
- **Perf note (superseded 2026-11-15):** the "54 s of 76 s" `font_atlas_pack_u32_to_u8`
  figure is stale. On tree `7b88ee7874a` with the same seed, forms-media renders
  in 13-17 s and the pack was 0.8-1.5 s (21 packs, ~60 ms each); the drop came
  from upstream source, not from the binary. 12 of those packs were full
  repacks caused by the atlas being wiped on every text-size change, fixed in
  `doc/08_tracking/bug/font_atlas_wiped_on_size_change_full_vulkan_repacks_2026-11-15.md`
  (12 -> 3 full packs). The opt-in `SIMPLE_VK_FONT_UPLOAD=u32` lane renders a
  DIFFERENT pixel sum (`2697956136642868` vs `2697697746427296`) and must not
  become the default until that is explained. Checked 2026-11-15: it is already
  so on base `b8b14272484`; disabling the #9435 `clipped-out` return leaves the
  u32 sum byte-identical, so that is NOT the cause; draining the deferred u32
  upload at once moves it only to `2697952473848308`, and this branch (atlas kept
  across sizes) gives `2697955134348331`: the lane depends on atlas layout and
  upload order. The gap is the sum-equivalent of ~15.4k black-to-white pixels
  (no framebuffer diff yet); cause open. RESOLVED: the deferred u32 copy
  declined under the compiled array ABI after the dispatch was recorded, so
  the lane drew no text; see
  `doc/08_tracking/bug/vulkan_font_u32_lane_draws_no_text_compiled_abi_2026-11-15.md`.
- Gradient paint cost, same seed: 300 x 900x100 120deg boxes 1.02 s -> 0.39 s
  wall (startup 0.24 s), RSS +4 MB; 6000 12x6 boxes 0.25 s -> 0.25 s, +5 MB
  (boxes under 1025 px skip the table; a table per box cost +87 MB).

## 2026-11-15 — transparent is a value, mitred border corners, `width:0`, column-reverse, border cascade, whitespace by computed display

- **Trap — 0 still means "unset" to the parsers; transparency is decided at
  the applier.** `_parse_color_delegated` keeps returning 0 for both
  `transparent` and garbage. Every applier that must *override* an earlier
  colour asks `_decl_transparent_color(raw)` (any top-level token with alpha
  0, functions kept whole by `_decl_top_level_tokens`), so
  `background:red;background:transparent`, `color:transparent` and
  `border-*-color:transparent` clear the earlier value instead of being
  ignored. Both paths need it: the declaration table appliers
  (`_decl_apply`) AND the dispatch fast path in `..._declarations.spl`
  (`color`, `outline`) — the review caught the fast path missing it.
  Alpha-0 hex (`#f000`, `#ff000000`) returns 0 too.
- **Trap — named colours inside shorthands never parsed.** `border:4px solid
  blue` painted nothing until `_shorthand_color_token` ran before the
  rgb/hsl/hash fallback in `parse_color_any`. Multi-value `border-color`
  takes 1-4 values (top right bottom left); a first-token-only parse
  painted a square instead of a triangle.
- **Mitre.** A corner pixel belongs to a side when
  `(2c+1)*side_w > (2r+1)*cross_w`; the exact diagonal pixel gets ONE
  premultiplied 50/50 mix (`mitre_mix_color`; Chrome #7f0080 for red/blue,
  #ff7f7f for red/transparent). Blending it once per side double-blends.
  Framebuffer twin `_fb_border_sides_mitred`, Draw IR twin
  `_engine2d_draw_ir_render_borders_mitred`; only taken when adjacent sides
  differ.
- **`width:0` is a set width.** `node_w == 0` used to mean auto, so a CSS
  triangle was full width and `width:0;white-space:nowrap` grew. The
  `width_zero` style flag (copied in `copy_from`, `style_with_width`,
  `style_with_height_without_grid_fields`; false whenever the final width is
  not 0, so `width:0;inline-size:50%` is 150) is honoured by the "is width
  set" tests in layout_engine, `constrained_outer_width` (its `< 1 -> 1`
  clamp made every zero box 1px -- the first cut missed it), floats, abspos
  and the flex sizing branches. `height:0` is still auto (48 sites; filed).
- **Text alpha.** `_fb_text_px` blends glyph pixels with alpha 1..254 in the
  5x7 bitmap lane; engine2d `SoftwareBackend.draw_text` blends via
  `sw_blend_const_raw_span`. TTF and other backends: open.
- **Unclosed function at the end of an inline style** (`color:rgb(0,255,0`)
  is closed by `_inline_style_closed` before the priority split (CSS
  Syntax: EOF closes open blocks).
- **Trap — whitespace is judged by COMPUTED display, never by tag.** The
  parser keeps a whitespace-only text node after any element as one space
  (never inside `<pre>`), and `compute_styles_with_material` hides it
  (display:none) inside flex/grid/table containers and beside a block-level
  sibling. The first cut kept it after "inline tags" and broke two catalog
  pages: forms-media (`label{display:block}` -> an extra line per control,
  6.37 -> 9.46) and tab-bar (a space flex item + two gaps between every
  button, 0.68 -> 2.00). Flex row/column and grid loops now skip
  display:none children (no item, no gap). Kept whitespace fixed the
  animation page's 4-9px shifts. Simple's space advance is 6px vs Chrome
  4.45 — open.
- **Trap — a shorthand must store its longhands at its own source
  position.** The appliers run in a fixed order, so
  `border-top-color:red;border-color:blue` stayed red until
  `_border_shorthand_longhands` (foundation, `_decl_table_build_inner`)
  started writing `border-*-color/width/style` entries right after the
  shorthand; the last-wins lookup then sees source order. A `border-color`
  with a non-colour token returns `["!"]` and drops the whole declaration.
  A shorthand also stores what it omits (width 3px, style none, color
  `currentcolor` -> the element colour): `border-top-style:dashed;border:2px
  red` paints nothing in Chrome. Logical properties (shorthands AND
  longhands) are stored as their physical longhands only (horizontal-tb
  ltr), so the fixed-order logical appliers never re-apply them; only a
  `var()` value still reaches them. Trap: the table used to be allocated at
  26 slots per declaration whenever the text held "border" (even
  `box-sizing:border-box`) and was never trimmed -- every lookup scanned
  the empty slots. It is cut to the used length now.
- **Trap -- abspos stretch tests must read "is set", not "> 0".**
  `left:0` and `inset:0` were never stretched because the test was
  `left_px > 0`; use `left_auto`. The rtl over-constraint rule applies only
  with a definite width and uses the containing block's direction.
- **Trap -- outline `auto` is not a border style.** `css_border_style_token`
  does not know it; `outline_shorthand_paint_width_px` is the one resolver
  for both appliers (omitted width = 3px, omitted style = no paint).
- **Trap -- `white_space_pre` means nowrap too.** It cannot carry
  `pre-wrap`/`pre-line`; a kept newline between elements uses
  `Style.white_space_newline` + `HNode.ws_raw` (`html_kept_newlines` counts
  them; extra newlines add line heights) and is laid out by the `<br>`
  branches (layout_engine, layout_foundation measure). A multi-space
  whitespace node is NOT collapsed by normal-mode layout, so the parser
  stores the space count only inside preformatted tags.
- **`flex-direction: column-reverse`** restacks bottom-up from the content
  bottom in DOM order with physical margins (reflecting the column result
  got asymmetric margins wrong: t=38 vs Chrome 42). Chrome 159:
  flex-start/normal/`end` pack at the bottom, flex-end and `start` (the
  physical top) at the top, center/space-* keep the reversed order. Move
  items with `offset_layout_subtree` by (target - flow y): `out_by` already
  holds the `position:relative` offset, so subtracting it from the box y
  instead dropped `top:10px`. Auto main margins and `order` are not
  modelled (filed). Next cluster: flex-wrap line stretch under a definite
  height (align-content stretch; Chrome items 45 tall, Simple 24).

## 2026-11-15 — Vulkan text clip: cpu_simd and Vulkan byte-identical

- Root cause of the 62 px: `VulkanBackend.composite_font_batch` (the
  vector-face path behind `draw_text_with_advances`) ignored `set_clip`; only
  the bitmap path baked the clip into its quads. Draw IR clips control text to
  its box, so descenders spilled below `<input>`/`<select>` on Vulkan only.
  Fixed by clipping the quads on the host; a fully clipped batch is the
  admitted status `clipped-out`. Record:
  `doc/08_tracking/bug/web_vulkan_lane_control_text_one_row_past_clip_2026-11-15.md`;
  RenderDoc params-buffer evidence in the simple_renderdoc skill.
- 900x760: all 8 catalog pages `cmp`-identical cpu_simd vs Vulkan (llvmpipe).
- `draw_ir_adv_branch_coverage_spec` hostile-advance row expected 8 skips,
  but the executor now paints such runs with the font's own advances
  (`text-advance-arity` fallback; no code emits `text-font-advances` any more,
  only a stale comment at `draw_ir_adv.spl:555`). Row re-pinned to 9 rendered /
  0 skipped plus a pixel row proving hostile advances paint exactly like no
  advances.
- `engine2d_software_offscreen_dispatch_spec` (0/3) asserts a software rung
  that `engine.spl` todo 303 says does not exist; filed, not edited:
  `doc/08_tracking/bug/engine2d_software_offscreen_dispatch_spec_asserts_missing_rung_2026-11-15.md`.
- Hosts without `/usr/share/vulkan/icd.d/lvp_icd.json` do NOT exercise the
  Vulkan rows of `vulkan_text_advances_clip_parity_spec` or AC-13 of
  `linear_gradient_angle_draw_ir_chrome159_spec`: each prints a
  `[skip] ... was not exercised` line and returns. Read the log, not the
  pass count, before citing them as Vulkan evidence.
- Draw IR advances are applied only when they sum to the command width;
  otherwise the run silently paints with the font's own advances. A test of
  "advances applied" must set the width to the sum (see the `7,7` row).

## 2026-11-15 — wrapped flex lines size their items; the headless shell is not the oracle

- **Trap — the gates must run FULL Chrome.** With no `CHROME_BIN`, the
  harvester (`check-chrome-layout-geometry-diff.shs --print-chrome`) prefers
  the Playwright headless shell, which resolves `monospace` to DejaVu Sans
  Mono through fontconfig: every `<code>` line box is 1px shorter and the
  matrix reports 28 NEW ids (127 cells) at an untouched base. Full Chrome
  (`CHROME_BIN=$HOME/.cache/ms-playwright/chromium-1255/chrome-linux-arm64/chrome
  CHROME_NO_SANDBOX=1`) gives the recorded 102. Never baseline those ids;
  cross-check any hand measurement of text from the headless shell.
- **Fonts on both sides (audit).** Simple's Linux face set is Liberation
  Sans / Serif / Mono (`browser_host_has_measured_linux_face_set`). Chrome is
  not handed that file: it resolves the generics through fontconfig to its
  Arial / Times New Roman / Courier New defaults, which this host aliases to
  the same Liberation files -- same face by host configuration only. The
  catalog uses 16px / 24px text and no `@font-face`; no fixture enlarges
  text to hide a mismatch. High-DPI comparison (owner rule: >= 300 dpi or a
  shared 1px bitmap font) is blocked on a device scale the renderer does not
  have: `doc/08_tracking/bug/web_render_no_device_scale_hidpi_gate_2026-11-15.md`.
- **Wrapped lines align their items.** The wrap branch placed each line at
  its align-content-stretched offset but laid every item out at content
  height. After the line loop, each in-flow item is aligned inside its line
  (CSS Flexbox 9.4 step 11): an auto-height `stretch` item (not replaced,
  no max-height, no auto cross margin) grows to the line's cross size, an
  `end`/`flex-end`/`center` item moves down by the free space
  (`offset_layout_subtree`). The line cross size is the larger of the
  stretched estimate and the tallest real item, and the next line starts
  below the REAL items (`line_heights` estimates an auto-height item as one
  line box, so `aa<br>bb` used to overlap the next line). `wrap-reverse`
  keeps the old placement. Matrix 102 -> 95 cells (21 `cc-fx-fw-wrap-*`
  ids). Spec: `flex_wrap_line_stretch_chrome159_spec.spl`.

## 2026-11-15 — `simple_web_renderer_spec` was red from a stale snapshot; the matrix gate picks full Chrome

- **Trap — a red main spec can be a lost harness, not a lost feature.**
  `88aac2ffe28` (release/1.0 transplant) replaced the spec with an older copy:
  five helpers, three rows, ten imports and the head of the content-visibility
  row vanished, so 9 rows died on `function/variable ... not found`. Before
  triaging a value, grep the spec for every `_helper(` it calls and diff the
  row against `88aac2ffe28^`. Restored: 111 -> 114 rows, 83 -> 92 passing;
  the 22 left are classed in
  `doc/08_tracking/bug/simple_web_renderer_spec_red_rows_2026-11-15.md`.
- **The matrix gate no longer takes the headless shell.** Without
  `CHROME_BIN` it uses a system Chrome, else the newest Playwright
  `chromium-*/chrome-linux*/chrome`; a headless shell (found or passed) is an
  ERROR naming the reason (`full_chrome_in`, `is_headless_shell`; selftest 11
  -> 14 fixtures). The geometry differ's own preference for the shell is
  unchanged.
- Batch 1 (`71ff31154d5`) catalog 900 px: every page equal to its row
  (worst css-paint 6.80); `html` 216.2 s vs 226.6 s at base, `css-layout`
  266.0 s vs 274.3 s, same seed.

### Batch 3a (2026-11-15): host-dependent renderer rows, numeric Playwright pick

- **Playwright build is picked by number, not by glob order.** Both the
  matrix gate (`full_chrome_in`) and the catalog gate
  (`newest_playwright_chrome`) parse the `chromium-<n>` build and keep the
  largest, so `chromium-999` can no longer shadow `chromium-1255`. Each gate's
  selftest has a 999/1255/1200 fixture expecting 1255.
- **A backend-name row is host-dependent, not a regression.** The resolver
  probes the real device and honestly falls back to `software`
  (`9970185d1de` surfaced the reason). Expect the canonical name only where an
  independent `Engine2D.probe_backend` initializes; check aliases with
  `backend_canonical_name`. On this aarch64 host: cuda/vulkan/cpu_simd
  initialize; hip, opencl and metal ("Metal requires macOS") do not.
- **Chrome pixel probe without ImageMagick:** screenshot with full Chrome,
  then load the PNG into a canvas in a second headless page
  (`--allow-file-access-from-files --disable-web-security`) and print
  `getImageData` through `--dump-dom`.
- **Chrome samples a vertical 2-stop ramp at row centres.** Measured
  2026-11-15, Chrome 159: a 4 px `#000 -> #fff` ramp gives 1F/60/9F/DF, and a
  16 px one gives 08 at the top row and F7 at the bottom. The CPU raster's
  endpoint-exact `mix_channel_gradient_centered` (t = pos/(span-1)) is wrong
  against this; Draw IR already samples centres (AC-12 in
  `linear_gradient_angle_draw_ir_chrome159_spec`).

### Batch 3b/3c (2026-11-15): opacity composite, paint order, ink rows

- **A group-opacity composite must honour the child's own alpha.**
  `engine2d_composite_region_milli` (`engine.spl`) blended the child at a
  constant alpha since `ece10b378c8`; with a full-viewport opacity layer every
  transparent pixel darkened the page (`0x807c7d7e`). Effective alpha is now
  `src_a * a8 / 255`.
- **Positioned z-auto boxes paint after in-flow content.** The Draw IR paint
  order (`_html_draw_ir_node_paint_order`) groups positioned boxes with
  `z-index >= 0` after their context's in-flow members.
- **8 px text has no exact-colour pixels in Chrome.** Assert ink, not the
  text colour, for small text; exact-colour counts only describe the 5x7
  bitmap face.
- **Never pair a probe with a create to gate a GPU row.** The GPU is shared;
  take name and reason from one `..._resolved_backend_name_with_reason` call.
- **Put a seed probe inside the worktree it tests** (e.g. an ignored
  `build/wr_probe/`): from a scratch dir, `std.*` can fail to resolve
  root ("resolves from the project stdlib roots only").
- **Old trees do not run on the current seed** (HIR lowering errors before
  ~2026-11-14), so find introducing commits from the code and `git log -S`.

## Gradient ramps (2026-11-15)

- **Chrome never paints a stop colour exactly on a vertical ramp.** It samples
  row centres, `t = (2*row+1)/(2*h)`, then dithers per device pixel with Skia's
  8x8 ordered matrix: `X = x`, `Y = y ^ x`, `M` interleaves the low 3 bits
  (`Y&1<<5 | X&1<<4 | Y&2<<2 | X&2<<1 | Y&4>>1 | X&4>>2`), stored
  `floor(v + (2M+1)/128)`. `gradient_dither_threshold` returns `M`.
- **Fit before porting.** Replay a candidate model in a scratch awk script
  against every Chrome pixel you have (`cpixel.shs`) and port only on an exact
  match. Pins that hit stop colours exactly were never Chrome values.
- Dither uses DEVICE coordinates; within one row only `x & 7` matters, so the
  painter computes 8 phase colours per row and merges equal runs.

## 2026-11-16 — min-width beats max-width

- **Order matters:** CSS 2.1 10.4 applies `max-width` first, then `min-width`, so `min-width` wins a conflict. `constrained_outer_width` (`..._layout_foundation.spl`) clamped in the opposite order, and the auto-margin centring clamp (`..._layout_engine.spl`) never consulted `min-width`. `width:50%;max-width:300px;min-width:500px` was 300 wide; Chrome 159 makes it 500.
- **Trap — running the gates by hand:** both Chrome gates need `SIMPLE_BIN` (seed path) and `CHROME_BIN` (full Chrome) in the environment; without them they print `ERROR — nothing was checked` and exit 2, which is easy to miss in a chained script.
- **Gates at the fix:** matrix 95/979 (no change), catalog 900 worst 6.80 (no change).

## 2026-11-16 — rem uses the root font-size

- **Root font is cascade state:** `css_cascade_root_font_set` is set to 16 at the start of `compute_styles_with_material`, set to the `html` node's computed `font_size` once that node is stored, and reset at pass end. Every `rem` reads it (`css_cascade_root_font_px()` in `..._decl_apply.spl`, `_css_cascade_root_font_px` in `..._declarations.spl`). The root's own `font-size:Nrem` still uses 16, which is the initial value.
- **Trap — two dispatchers:** `margin-left` is parsed in BOTH `_apply_decls_dispatch` (`..._declarations.spl`, fast path) and `_apply_decls_without_grid_inner` (`..._decl_apply.spl`). Fixing one leaves the spec red; grep both for any longhand you touch.

## 2026-11-16 — box-sizing:inherit

- **`inherit` on a non-inherited property** needs the parent's value carried on the child Style, as `inherit_font_size` is. `inherit_border_box` is set in `inherit_from`, copied in `copy_from`, and added to `inherited_digest`. Skip the digest and the cascade memo can hand a child the style computed under a different parent.
- **Trap — CSS braces in spec literals:** write `body{{margin:0}}`. A bare `{margin:0}` inside a `"..."` literal is interpolation and fails with `variable margin not found`; `{margin:0;font:...}` only happens to survive.

## 2026-11-16 — compound selectors in any order

- **One splitter, four consumers.** `_compound_base_tokens` feeds `parse_selector_part` (ParsedSel), `base_selector_matches` (text path, the debug oracle's other side), `selector_bucket_kind/value_from_base` (rule candidate buckets), and `_part_specificity`. If a bucket key is wrong, the rule is never a candidate. The matcher alone cannot show this: `.a#t` matched once parsed, but it sat in the `a#t` class bucket.

## 2026-11-16 — :first/last/only-of-type

- **A new structural pseudo-class needs SIX touch points** in `..._core_selectors.spl`: the `PSEUDO_*` code, `_pseudo_code_for`, the text-path allow-list in `simple_match` (the `pseudo != ...` chain), the text-path ctx branch, the parsed-path ctx branch, and `_option_needs_ctx` (without it, `:not(X)` is evaluated with no siblings). Miss the allow-list and the text path returns false while the parsed path matches; `web_selector_parsed_equivalence_spec` catches that.

## 2026-11-16 — absolute height stretch and margins

- **`absolute_containing_h` is the PADDING-box height** (`content_height_limit + pad_t + pad_b` at every call site), while `containing_w` is the CONTENT width and callers add the padding back. Mixing the two up gives the wrong stretch only when the parent has padding, so the spec includes a padded parent.
- Absolute boxes now take their margins in `absolute_child_x/y` and in the width stretch. Before this an abs box with `margin:1px` sat at the inset with no offset, which no catalog page exercised.
- **Trap — per-call-site variable names:** the five `absolute_child_style` call sites name the child `c`, `fc`, `fc_wrap` and `flex_c`. A blanket `nodes[c]` replace only fails with `variable c not found` when a flex absolute child is actually laid out. `layout_renderer_box_geometry_chrome159_spec` ("flex row/col abs child") caught it, and nothing at load time did.

## 2026-11-16 — absolute static position

- The static y of an auto-inset absolute box is `cy + prev_margin_b + margin-top`, not `cy`. The previous sibling's bottom margin is still pending in `prev_margin_b` (it has not been added to `cy` yet), and Chrome places the box after it.

## 2026-11-16 — percentage flex-basis

- A percentage that is only known at layout lives in its own Style field with default `-1` (`flex_basis_permille`), so none of the giant `Style(...)` constructors need editing. Only the decl_apply constructor passes it, and `copy_from` copies it. `flex_item_percent_style` (called at every ROW flex item site) resolves it into `flex_basis_px` and resets it to -1. The column path at the `flex_c` loop deliberately does not call it, so a column percent basis stays auto (it needs a definite height).

## 2026-11-16 — flex min-width freeze

- The §9.7 freeze loop for zero-basis items already existed. It keyed on `zero_floor_w` (the automatic minimum), which returned the bare frame when `min-width` was set. Making the floor the declared min-width was enough: no new loop.

## 2026-11-16 — column flex grow and shrink

- **The column path had no grow/shrink at all** (row-only Flexbox 9.7). `col_flex_target_heights` returns per-child outer targets in SIBLING order (-1 = untouched, empty = nothing to do), and the item loop indexes it with a `col_k` counter bumped on every child, absolute and `display:none` included. Keep the two loops walking the same `first_child`/`next_sibling` chain.
- **The natural-first rule** applies only to auto-height items with children: lay out once with the original style, and keep that result if it is at least the target. It costs a second layout only in that case. Explicit-height items take the target directly, which is what lets a 40px text item shrink to its line height.
- **The natural pass and floats:** `layout_with_style` APPENDS floats (`float_ctx_add`), while line boxes are indexed per node and get overwritten. So the second (target) layout first calls `float_ctx_truncate` back to the count from before the natural pass and restores `g_float_max_y1`.
- **Bail rather than guess:** an auto-height item with element children returns base -1 and the helper returns `[]` for the whole container, which keeps the old layout. A one-line estimate there made siblings shrink or grow wrongly (review finding), which is worse than doing nothing.
- **Perf:** the helper returns early unless the container has a height, max-height or min-height. Measured on `layout_renderer_box_geometry_chrome159_spec` with the seed 59635056 B (2026-11-14 09:32): 16.3 / 15.9 s and 428 MB on head vs 15.4 / 15.6 s and 428 MB on base.
- **Trap:** a merged Chrome oracle page shifts every y. Re-measure the COMBINED page, never add offsets by hand.

## 2026-11-16 — single-line row flex cross alignment

- The wrap path aligned items per line after layout, but the single-line path had no such pass: stretch, center and end there only used `st.height_px`. The fix is the wrap path's loop run once with `max_child_h` as the line. Stretch only raises `out_bh`, since block content stays at the top; center and end move the subtree with `offset_layout_subtree`.

## 2026-11-16 — background shorthand after the size group

- `_parse_background_shorthand` is a token state machine. `after_slash` must END at the first non-size token, or every box, attachment or colour keyword after `pos / size` fails the whole layer closed. Its regression partner is `layout_renderer_background_and_grid_decls_spec` "refuses a malformed position/size slash": `center / 1px 2px 3px` must stay invalid, which is why a position token after the slash returns empty.

## 2026-11-16 — text Draw IR line-height

- `_html_draw_ir_resolved_text_command` merges the resolved-font props over the CSS computed style. `line-height` must stay the CSS value (`style_line_h`); the face metric only stands in for `normal`, and `style_line_h` already answers that. Nothing in Engine2D reads the value, only its presence.
- Narrow Draw IR fixtures drop text that starts past the surface edge. Spans with no whitespace between them never wrap, so a fixture that once fit with bitmap metrics culls once real faces are wider. Widen the surface; don't relax the expect.

## 2026-11-16 — background-image longhand witness

- `bg_layers_raw` does double duty: it is the fail-closed witness (css-cascade spec), and Draw IR treats any non-empty value as "not lowerable". A lone exact `url()` longhand keeps its text there and must still lower: `_html_draw_ir_single_url_witness`. When adding a raw witness to a new branch in decl_apply, check `_html_draw_ir_background_layers` and the material gate (`raw_layers_empty`) in paint_layout.

## 2026-11-16 — raster-only paint is invisible

- The pixel API (`simple_web_render_html_to_pixels`) renders Draw IR through Engine2D. Anything painted only in `paint_raster.spl`'s `paint` never reaches it: the widget-image placeholder (now ported) and the widget panel, button and chrome-text fills (still open). When a pixel row shows only the page background, grep `paint_raster.spl` for the feature before debugging layout.

## 2026-11-16 — device-scale (>=300 dpi) render path

- Rule: Chrome-vs-Simple pixel checks run at >= 300 dpi (device scale >= 3.125); we use integer k=4 (384 dpi). Same font file on both sides; never enlarge CSS font sizes to pass.
- Entry: `simple_web_render_html_to_pixels_at_device_scale(html, css_w, css_h, k)` (simple_web_renderer.spl) -> `simple_web_layout_render_html_pixels_engine2d_at_device_scale` (simple_web_layout_engine2d_fast.spl). Layout and the document cache stay in CSS px; only the composed Draw IR is scaled, by `draw_ir_composition_at_device_scale` (src/lib/common/ui/draw_ir_device_scale.spl), then painted into a (css_w*k)x(css_h*k) target.
- Scaled: command x/y/w/h, border/content/hit/clip rects, embedding x/y/w/h, points, edge points, advance_widths, glyph-run xs/ys, fractional geometry, affine tx/ty; style props font-size, line-height, letter-/word-spacing, text-indent, stroke-width, outline-width/-offset, text-decoration-thickness, text-underline-offset, border-*-width, border-*radius, box-shadow-blur-radius, box-shadow-layer-N-{offset-x,offset-y,blur-radius,spread-radius}, background-tile-*/shape-*/radius-*, backdrop-filter-realized-blur-radius-px, the two px ints of legacy box-shadow/text-shadow, every entry of font-advance-widths. Text is re-rasterized at k x font-size (real outlines), not upscaled.
- NOT scaled, by design: colors, gradient stops (colors + permille positions), angles, counts, identities; raw CSS text (box-shadow-raw, backdrop-filter, background-layers-raw, box-geometry-raw-tokens) because Engine2D reads their scaled typed twins; layout INPUT props (width, margin-*, padding-*, left, background-size-*/position-*) because paint never reads them and they can hold sentinels.
- Known gap: the Engine2D linear-stroke path admits only stroke-width 1, so a scaled straight edge/path (stroke-width k) is skipped and the pixel entry returns []. Not exercised by the spec fixtures; fix before a gate page uses SVG/edge strokes.
- Measured (Chrome for Testing 159.0.8154.6 aarch64, `--headless --force-device-scale-factor=k`, tol 8, boxes + "Hello Simple" in DejaVu Sans 16px, both sides /usr/share/fonts/truetype/dejavu/DejaVuSans.ttf 759720 B): k=1 3.85% (770/20000), k=4 0.93% (2990/320000). Spec: test/01_unit/browser_engine/web_device_scale_spec.spl.

## 2026-11-16 — input text overflows and is clipped, never truncated

- `input_text_paint_plan(nd, st, x, y, w, h, ancestor_clip)` paints the WHOLE value (password: one `*` per codepoint) and relies on `plan.clip` (content box ∩ ancestor clip). There was a `content_w / advance + 1` glyph cap at five call sites; Chrome 159 keeps the full value (`scrollWidth` 56 in a 36px content box) and clips it. Do not reintroduce a cap to save glyph work: all three painters (raster TTF, raster bitmap, Engine2D `set_clip`) honour the clip.
- An overflowing value ignores `text-align` (CSS Text 3 §6.1): LTR starts at `content_x`, RTL ends at the content right edge. Buttons (`type=button/submit/reset`) still centre an overflowing label. That is a known divergence: Chrome 159 start-aligns it (a 40px submit with 2px padding and 12 Arial-8px `M`s paints ink from x=3 to x=41, past the content box, so it is clipped at the border box, not the content box). It is open for the owner.
- Chrome 159 gives `<input>` a default `box-sizing:border-box`, but the engine uses content-box. Author `box-sizing` explicitly in input oracle pages, or the content box differs before paint is even reached.
- Oracle: test/01_unit/browser_engine/input_text_overflow_clip_chrome159_spec.spl.

## 2026-11-16 — catalog gate `--device-scale K` (384-dpi lane)

- `sh scripts/check/check-chrome-catalog-pixel-diff.shs --device-scale 4` (integer >= 1, default 1 = old behaviour byte-for-byte). Chrome gets `--force-device-scale-factor=K` on both the viewport probe and the capture; `--window-size`/`innerHeight`/deficit stay CSS px (Chrome 159 fresh profile: deficit 200 at K=1 and K=4); differ crop is `--ref-viewport-rows H*K`; frames are 3600x3040 at K=4.
- Simple side: `examples/06_io/ui/web_render_page_ppm.spl` reads `PAGE_DEVICE_SCALE`; K=1 keeps the old entry, K>1 calls `simple_web_layout_render_html_pixels_engine2d_at_device_scale` with the backend resolved at DEVICE px (the public `simple_web_render_html_to_pixels_at_device_scale` hardcodes "auto", which would defeat `SIMPLE_2D_BACKEND_STRICT`). An empty frame at K>1 prints `error: device_scale=K render returned 0 px (skipped commands ...)` (the stroke-width>1 gap).
- Pipeline attribution: the at_device_scale path at K=1 is byte-identical (`cmp`) to the gate's K=1 PPM on tab-bar, so a K=1 vs K=4 delta is the dpi change, not a pipeline change.
- Fonts (Chrome canvas measureText, 40px probe): `sans-serif` = `Arial` = `"Liberation Sans"` (1133.926) != `"DejaVu Sans"` (1286.992); `monospace` = `"DejaVu Sans Mono"` (1444.922). Simple's font_provider uses the same two files. Do NOT use `fc-match sans-serif` (says DejaVu Sans) — Chrome resolves the generic via its Arial pref.
- Baseline: own file per scale, `chrome_catalog_pixel_diff_baseline.<host>[.<w>x<h>.<backend>].dprK.txt`; the 1x file is untouched.
- Measured K=1 -> K=4 mismatch_pct (baseline `chrome_catalog_pixel_diff_baseline.Linux-aarch64.dpr4.txt`): overview 2.88->1.49, html 5.25->3.74, css-layout 5.85->4.01, css-paint 6.80->4.49, forms-media 6.37->5.86, animation 6.75->4.14, evidence 1.72->0.58, tab-bar 0.68->0.54. All 8 pages render at K=4 (no stroke-gap empties).
- Cost (cpu_simd, interpreter, 2 lanes in parallel on a shared box): Simple 14.5-38.7 min per page at K=4 (evidence 14.5, tab-bar 17.3, overview 19.9, html 29.1, forms-media 36.8, css-paint 37.0, animation 37.3, css-layout 38.7) vs 0.4-5.4 min at K=1; Chrome <1 s. Full 8-page K=4 run ~2 h wall as two --pages halves (7508 s + 6398 s); serial would be ~3.8 h. Each K=4 PPM is 32.8 MB.

## 2026-11-16 — coverage lane on this tree + layout_core / input overlay specs

- Coverage lane (seed `08aba9746a813ee7…`): `SIMPLE_COVERAGE=1 SIMPLE_COVERAGE_OUTPUT=<x>.sdn simple run <spec>`, then score with `coverage_module_report` (doc/10_metrics/gpu/render_coverage_2026-11-14.md). `simple spl-coverage module` itself no longer loads on release/1.0.0 `49e6a927ae8` (`error[E1002]: function friend not found`; dropping its `std.fs` import is enough to avoid it, `std.platform` was not isolated). A driver importing only `std.common.coverage_module_report` plus an `rt_file_read_text` extern gives the same numbers. `SIMPLE_COVERAGE=1 simple test` still fails with the child-APK receipt error.
- `layout_core.spl` went from 22.2% (18/81, 2026-11-14 sweep; 14/81 from its existing specs on this tree) to 96.2% (78/81) union. Spec: test/01_unit/browser_engine/layout_core_block_flex_chrome159_spec.spl, 12/15 green. The 3 red examples are Chrome 159 divergences in `_layout_block_be`: (1) `width` is used as the border-box width, not the content-box width; (2) adjoining sibling margins are added (25) instead of collapsed (15); (3) a bordered 300px parent gets a 290px content width.
- `input_text_source_byte_at_x` was never called by any spec, and the overlay branches of `input_text_paint_plan_with_overlay` were also unreached. Spec: test/01_unit/browser_engine/input_text_overlay_plan_contract_spec.spl, 12/13 green, expectations from the overlay contract. It found one divergence (red): for a focus byte that is not a boundary, scrolling resolves focus to the end, but the caret x uses byte-not-found = 0, so the caret is painted at the value start.
- 2026-11-16 `layout_core.spl` `_layout_block_be`: explicit `width`/`height` are content-box unless `StyleProps.box_sizing == "border-box"` (new field, `set_style("box-sizing")`); sibling vertical margins collapse in block flow only (never for flex, incl. column flex which reuses this fn); `layout_core_block_flex_chrome159_spec` 12/15 -> 15/15. `layout.spl` `_layout_block_node` (layout_tree path) still adds margins and treats width as border box.
- 2026-11-16 `layout.spl` `_layout_block_node` (the `layout_tree` path behind `browser_renderer` and `engine_merge`) now follows the same box model as `_layout_block_be`: content-box `width`/`height` (border-box floored at the insets, content height >= 0), sibling margin collapse in block flow only, and a bordered parent keeps its content width. Porting trap: `_layout_block_node` places the child at the `y` it is given (it does not add its own `margin-top`), so pass `cursor + gap` directly — copying layout_core's `cursor + gap - margin_top` lands the second box 15px too high. Spec: test/01_unit/browser_engine/layout_block_node_chrome159_spec.spl (base 2/7, head 7/7). Still open there: horizontal margins (case a), `display:none` children (case f).
- 2026-11-16 `layout.spl` `_layout_block_node` second pass: the PARENT loop applies a child's horizontal margins (passes x = content x + `margin-left`, avail = content width - both margins, clamped at 0), mirroring how it already applies `margin-top`, so the layout root's own margins stay unapplied; `display:none` children are skipped before margin bookkeeping so siblings around them still collapse (Chrome 159: f-collapse y=35). `layout_block_node_chrome159_spec` 7/12 -> 12/12. Open: `margin:auto` (parses to 0, no auto flag), parent/child collapse, `display:none` root.

## 2026-11-16 — K=4 paint cost: extern span calls copied the whole frame per row

- Cause: the software backend's span primitives (`sw_fill_raw_span`, `sw_copy_raw_span`, `sw_blend_const_raw_span`, the native branch of `draw_image_blend`) handed `self.buf` to an extern (`rt_engine2d_simd_*_span_u32`) or to `simd_span_batch_execute` (`var work_buf = self.buf`, then the first store forces a copy-on-write). Under the interpreter every such call unpacks and repacks the WHOLE framebuffer (`unpack_u32_array`/`pack_u32_array` in the seed's `interpreter_extern/simd.rs`). One call per scanline gives O(rows x surface), about k^3: 64x at K=4 for a 16x pixel increase. Hit by `clear()`, every opaque/alpha fill, every glyph-quad row, the shadow `draw_image`, and the host-memory writeback `engine.draw_image(0,0,W,H,read_pixels())` (3040 rows x 2 whole-array copies).
- Fix (pure Simple, `backend_software.spl`): `sw_span_scratch(offset, count)` copies only the span out; the SAME kernel runs on it; `self.buf.write_span(...)` writes it back in place. Copy spans call `write_span` directly. `simd_isa_fill_const` replaced its per-pixel store loop with one `dst.write_span(row, ...)`. `record_simd_*_hit` and `simd_batch_hits` accounting is unchanged.
- Byte identity and timing were measured on the interpreter lane only, which is the lane the gate uses. The effect on native/JIT lanes is unmeasured. There the extern already worked in place, so the scratch path only adds an O(span) copy per call. `record_simd_copy_hit()` now counts a `write_span` copy, not SIMD execution.
- Byte identity: `cmp` was identical, base vs fix, for tab-bar K=4, evidence K=4 and tab-bar K=1. Spec failures are identical on base and branch (same test names): simple_web_renderer 112/114, simple_web_engine2d_renderer 14/21, web_device_scale 7/7, backend_software_simd 10/14, backend_software_kernel_table_bucket 20/20. On the branch only: simd_provider 10/10 and simd_isa_provider 24/24.
- Measured (seed `/home/yoon/.cache/cargo-target-webrender-vk/release/simple`, 59635056 B, 2026-11-14 09:32; cpu_simd, interpreter, aarch64 host, MemoryMax=8G, one job at a time). On aarch64 the font path reports `cpu_simd:no-native-alpha-hit`, because its winner check requires `active_arch_text() == "x86_64"`:

  | page | K | before wall / RSS | after wall / RSS |
  |---|---|---|---|
  | tab-bar | 1 | 21.3 s / 0.81 GB | 7.9 s / 0.75 GB |
  | tab-bar | 4 | 839 s / 5.02 GB | 91.6 s / 2.93 GB |
  | evidence | 4 | 1153 s / 5.12 GB | 245 s / 2.88 GB |

  Phases for tab-bar at K=4, before -> after: document (parse, style, layout, compose) 0.46 s -> 0.46 s; device-scale pass 0.04 s -> 0.04 s; paint 810 s -> 69 s; PPM encode 27 s -> 21 s. Phase lines come from `SIMPLE_WEB_PHASE_TRACE=1`, which also covers the at_device_scale entry.
- Remaining cost: interpreter per-pixel work (the box-shadow loop, 64 px glyph raster, the PPM encoder). See `doc/08_tracking/bug/web_render_dpr4_residual_per_pixel_cost_2026-11-16.md`.

## 2026-11-16 — select UA background, native vs styled

- Chrome 159 computes `background-color: ButtonFace` (`rgb(239,239,239)`) for every `<select>`, but paints it only when the author styles the box: any `border*` (radius alone counts), `background*`, `box-shadow` or non-`auto` `appearance`. Otherwise the native menulist paints a WHITE field. `padding`, `color` and `font-size` do not count. A listbox (`multiple`, or `size` > 1) is a white `Field` either way. The UA fill is in `form_control_ua_box_decls`; the native white is the cascade tail's `_select_author_styled` check (`..._core.spl`). Spec: `select_ua_background_chrome159_spec`. forms-media 6.37 -> 6.08 at 1x.
- **Trap — computed value is not painted value for `appearance:auto` controls.** `getComputedStyle` says ButtonFace on the unstyled select too; only a `--screenshot` pixel shows the white. Pin control colours from pixels, not from computed style.
- **Trap — Chrome's catalog screenshots use LCD subpixel text AA** (colour fringes, e.g. `f0ce8c`/`6ec0f2` next to a `#172033` stem); Engine2D is grayscale. On forms-media the list text bands are about 70 % of the remaining mismatch with geometry aligned to <= 1 px. Before chasing a text band, sample a few pixels: coloured fringes mean AA mode, not layout. Changing the gate's Chrome flags (`--disable-lcd-text`) would rebase every row and is an owner decision. **Superseded 2026-11-16:** the owner chose to implement LCD text in Simple; see the LCD section below.
- Method that found it: a tile map (50x20 px mismatch counts) plus per-row ink profiles of the two frames. Rows aligned within a pixel ruled out layout; the remaining non-text tiles were the select.
- Gates at the fix: matrix 979 cells, 88 mismatching (no change, geometry-only gate); catalog 1x worst 6.80 (css-paint), every row unchanged except forms-media 6.37 -> 6.08 (baseline lowered).
- 2026-11-16 `layout.spl` `_layout_block_node` third pass: `margin:auto` via `StyleProps.margin_left_auto`/`margin_right_auto` (set by the longhands and every `margin` shorthand form; the f64 stays 0.0) resolved in the PARENT loop by `_used_horizontal_margins` (CSS 2.2 §10.3.3: explicit width only, split/one-side/over-constrained -> 0), and a `display:none` layout root returns a 0x0 childless box. `layout_block_node_chrome159_spec` 16/22 -> 22/22. Trap: `width` 0 means auto, so `width:0`/percent widths never centre. Open: parent/child collapse, root's own margins.
- 2026-11-16 `layout.spl` `_layout_block_node` fourth pass: parent/child margin collapse (CSS 2.2 §8.3.1) from DOM-derived margin SETS `[max_pos, min_neg]` (`_top_margin_set`/`_bottom_margin_set`), never pairwise `collapse(a, collapse(b, c))` (10/-5/3 must give 5); a private `bfc_root` param carries container-only BFC facts (layout root, flex/grid items); trap: Chrome `overflow:clip` is NOT a BFC root, it still collapses. Spec cases wrap the parent in a style-less root mirroring a `display:flow-root` Chrome wrapper.
- 2026-11-17 `layout.spl` `_layout_block_node` fifth pass (margin collapse round 2): empty blocks self-collapse (`_self_collapses`: no own BFC, no vertical padding/border, height auto or explicit 0, min-height 0, every in-flow child self-collapsing); such a child is placed at `cursor + value(prev ∪ its top set)`, adds no height, and joins its whole set into the running set (or into the parent's top set when it leads a top-through parent). `_top_margin_set`/`_bottom_margin_set` walk past self-collapsing children. New `StyleProps.height_zero` (explicit zero length; NOT `css_declared("height")`, which is also true for `auto`/`%`) and `StyleProps.min_height`. Trap: Chrome blocks the bottom parent/child collapse only when min-height RAISES the height (min-height 5px under 10px content still collapses), so the decision is made at layout time and handed up in `BeLayoutBox.after_margin_pos/neg` instead of the static set. Floats/abs boxes and whitespace-only text are skipped for collapsing (float/abs at `cursor + prev + own margin-top`, no cursor advance; a BFC-root box still contains its floats); grid items never collapse (`collapse = not items_bfc`). Spec rows `mc-*`: 16 red -> green, 5 guards. Open: per-side borders (not parsed), clearance, float avoidance.
- 2026-11-17 `browser_engine` per-side borders (`layout.spl` `_layout_block_node`, `layout_core.spl`, `BeLayoutBox`): `StyleProps` now stores specified `border_<side>_width` (initial `medium` = 3px) and `border_<side>_style` (initial `none`); layout reads the USED width through `border_top()`/`border_right()`/`border_bottom()`/`border_left()` (0 for none/hidden). `border_width`/`border_style` are gone; fixtures use `style.set_border_all(w, "solid")`. **Trap: resolve the used width at read time, never at parse time** — `border-width:5px` then `border-style:solid` must give 5, `border-style:solid` alone 3, `border-style:solid;border:5px` 0 (the shorthand resets the omitted style), and parse-time zeroing gets at least one order wrong. **Trap: `border-width` with no style is 0 in Chrome**, so a fixture that only sets `border-width` measures nothing; two older fixtures (`layout_box_content_contract_spec`, `ui.chromium/css_spec`) gained `border-style:solid`. Only top/bottom borders stop self-collapse (an empty block with just `border-left` still collapses, Chrome). Paint keeps one `stroke_rect` for a uniform border, else one `fill_rect` per side. Rows `bw-*` (Chrome 159): 18 red -> green, 2 guards. Open: per-side border colours / `currentcolor`, fractional-width device-pixel snapping. Bug record: round-4 file, section "Per-side borders on `_layout_block_node`".
- 2026-11-17 `layout.spl` `_layout_block_node` floats and `clear` (sixth pass): a `BlockFloats` context (margin-box rects in page coordinates) is created by every BFC root (`own_bfc or _establishes_bfc`) and shared BY REFERENCE down non-BFC boxes, so `clear` sees floats from earlier sibling subtrees (cl-10) and a BFC root's height takes the max float bottom of its own context (a non-BFC parent of a float stays h0). Placement (`_float_place`): outer top = max(static position, earlier float tops, own clearance), then down past float bottoms until the margin box fits beside the floats meeting `[y, y+h)`; right floats take `right edge - outer width`. Clearance: border edge = relevant float bottom when the hypothetical edge (margins collapsed as if `clear:none`) is above it; the cleared box then stops the collapse and its own margin is dropped (negative too). BFC root (`overflow`/`flow-root`) beside floats: border x = max(left + margin-left, float edge) — its margin may overlap the float — and an explicit width that does not fit drops to the next float bottom. **Trap — clearance across a parent boundary is decided BEFORE layout** (`_top_margin_set` runs on the DOM): Chrome stops a first child's margin from collapsing through its parent when it clears a float that precedes it in that parent (even a 5px float with a 20px margin: child y=5, parent y=0) or when the collapsed hypothetical edge is above an earlier float; so `_top_margin_set` takes the float context and a base y. **Trap — clearfix:** an empty `clear:both` after a float is not self-collapsing, and neither is its parent (`_self_collapses` checks for a sibling float), otherwise the parent is skipped as empty and the next sibling overlaps it. **Trap — a dropped BFC root has no float at its new y**, so keep the new y even when `_bfc_place` reports "no float here" (width -1). **Trap — a `display:none` float is no float:** every "preceding float" scan must check `_generates_box` first (cl-h1, cl-h3). **Trap — a box that took height in layout is not empty** even when the static `_self_collapses` says so (its empty `clear:both` child cleared a float OUTSIDE it, cl-h2). Spec `layout_block_float_clear_chrome159_spec.spl`: 27 red -> green, 13 guards (base 13/40, head 40/40). Open: float shrink-to-fit, BFC fit tested at the top edge only, line-box shortening (no inline layout on this path), floats in flex/grid, layout root margins.

## 2026-11-16 — WM material alpha is per-mille opacity on every backend; widget chrome text on Draw IR

- **WM material alpha (`wm-material-surface-alpha-milli`).** The CPU twin, Metal and Vulkan all read it as opacity: alpha `255 * milli / 1000`, straight-alpha src-over, result copied in place. The files are `draw_ir_glass_material.spl:222`, `backend_metal_msl.spl:361,373` and `shaders/glass_material.comp:146`, plus `backend_vulkan.spl:2857` `VK_IMAGE_COMPOSITE_COPY`. It is read once, backend-neutrally, at `draw_ir_adv.spl:805`, so there is no per-backend value to emit. 0.80 → 800. The old 200 oracle was 1000 - 800, which no consumer reads. On lavapipe it paints a 20 % surface (0xFFD2D2D2 instead of 0xFF4B4B4D).
- **Trap: a spec value that disagrees with its sibling field is the tell.** The row's own `background-color` carried alpha 0xCC, so 800 was the only value consistent with it.
- **Vulkan device proof recipe:** `VK_DRIVER_FILES=/usr/share/vulkan/icd.d/lvp_icd.json`, `simple_web_render_html_to_pixels_with_resolved_engine2d_backend(html, w, h, "vulkan")`, then `vulkan_device_glass_material_count()` (reset with `vulkan_device_material_census_reset()`). Compare against `"cpu_simd"`. Rows are in `backend_vulkan_device_glass_blur_spec`. Metal stays static analysis on Linux.
- **Legacy widget chrome text on Draw IR.** `simple_web_layout_uses_legacy_widget_chrome` pages now get the F5F5F5 base (`_simple_web_layout_canvas_base`) and the generated chrome-text table (`generated_widget_chrome_text_pixels`). The Draw IR producer emits the table as `widget-chrome-text-<k>` 1x1 rects, gated by `widget_chrome_text_active`, and skips `#text` nodes under that gate. The raster uses the same three helpers. The frame rects, the sparse +8/+7 text and the background skipping are still raster-only.
- **Trap: in widget mode an empty `widget-panel` section fills the viewport height in Draw IR layout.** Text after it is off screen, so put a fixture's non-widget text before the panel.
- Gates at the fix: matrix 979 cells, 88 mismatching (no change); catalog 1x worst 6.80 (no change). Specs, base -> branch, same failing names otherwise: `simple_web_renderer_spec` 112/114 -> 116/116 (2 new rows); `simple_web_engine2d_renderer_spec` 14/21 = 14/21; `browser_renderer_spec` 130/131 = 130/131; `simple_web_html_layout_renderer_coverage_spec` 36/39 = 36/39; `paint_layout_coverage_closure_spec` 52/52; `paint_primitives_coverage_closure_spec` 26/26; `web_draw_ir_clip_cache_contract_spec` 1/2 = 1/2; `backend_vulkan_device_glass_blur_spec` 9/9 (2 new rows, lavapipe).
- Reach of the gate, checked 2026-11-16: `simple_web_layout_uses_legacy_widget_chrome` is `widget-panel` with no `<style` tag. No real producer hits it. `ios_css.spl`, `glass_css_components.spl` and `ui.web/html_css.spl` emit CSS only, and `glass_debug.spl` emits a text tree. `ui.render/html_widgets.spl` emits fragments that `ui.render/html.spl` / `ui.web/html.spl` wrap in a document with `<style>`. `glass_test_page.spl` carries `<style`. `widget_to_dom.spl` builds a DOM rendered through `render_dom_to_pixels`, not through the HTML gate. Only test fixtures reach it. The WM/widget specs (`theme_package`, `glass_css_backdrop_admission`, `widget_draw_ir_theme`, `glass_debug_interface`, `glass_css_output`, `dom_build_gpu_offload`) fail the same names on base and branch.
## 2026-11-16 — four owner-approved form-control / RTL behaviours ("all same as chrome")

Owner decision 2026-11-16: password mask, overflowing button label, RTL Latin order and the `<input>` UA `box-sizing` all follow Chrome 159. Each has its own `*_chrome159_spec.spl` with a Vulkan (lavapipe) device-readback row that asserts `resolved == "vulkan"` and `source == "device_readback"` before comparing pixels.

- **Password mask = U+2022.** `INPUT_PASSWORD_MASK_GLYPH` in `..._paint_raster.spl`. **Trap — the shared 5x7 table is the glyph source for BOTH the browser raster and Engine2D.** A non-ASCII mark needs a new packed cell AND a `glyph_index_for_char_code` arm; `FONT_CHARSET` stays ASCII (it is byte-indexed by `host_web`/`host_tui`/`cross_app_glyph_capture`). Appending a cell moves the Engine2D atlas unknown slot (`glyph_atlas_unknown_index`, now 89). The Vulkan bitmap-font atlas covers only ASCII 32..126 and rejects a run with anything else, so a bullet goes through the shared raster on that lane. Spec: `input_password_mask_chrome159_spec` (base 0/5, head 5/5).
- **Oracle trap — headless `--screenshot` stopped painting part-way down several pages** (everything below y≈52 was blank, even with `--virtual-time-budget`). Put every probed row near y=0, add a coloured sentinel box at the bottom and check it is painted before trusting a band. Pixels can be read back with Chrome itself: load the PNG into a canvas with `--allow-file-access-from-files`, then `getImageData`.
- **Overflowing button label = start edge, padding-box clip.** In `input_text_paint_plan` (`..._paint_raster.spl`), `type=submit|button|reset` labels are centred only when they fit. An overflowing label uses the text-value rule (content x, or content right minus width under RTL) and is clipped at the padding box. Chrome inks 3..28 in a 30px/1px-border/2px-padding button: into the padding, never into the border. Spec: `input_button_label_overflow_chrome159_spec` (base 0/6, head 6/6).
- **RTL = bidi visual order, not glyph reversal.** `bidi_visual_text_for_rtl` (`..._paint_primitives.spl`) replaced `reverse_text_for_paint` at every paint/metric site. **Trap — the `core.spl` advance-metric table must use the SAME visual string as the painters**, or a reordered glyph takes its neighbour's fractional advance. `input_text_visual_map` mirrors carets only when the text has a strong RTL character. **Trap — div text differs between the legacy software raster and the Engine2D path** (440 px on a 96x64 page, unrelated to direction), so a Vulkan row compares the device frame with `simple_web_render_html_to_pixels`, not with the software raster. Spec: `direction_rtl_bidi_order_chrome159_spec` (base 1/6, head 6/6).
- **`<input>` UA `box-sizing: border-box`** (all types but `image`/`hidden`) is one UA declaration in `form_control_ua_box_decls` (`..._core.spl`). It goes ahead of author declarations, so `box-sizing:content-box` still wins. Layout already honoured `st.border_box` for explicit control sizes, and an auto-sized input stays 185x21. **Re-pin rule (coordinator, 2026-11-16):** when a behaviour change moves an existing row, pin the EXACT new engine value with Chrome's measurement in a comment beside it. Never loosen a check to a range or a relation; a Chrome-closeness check can only be an extra assertion. Spec: `input_ua_box_sizing_chrome159_spec` (base 3/7, head 7/7).
- Gates after all four behaviours (2026-11-16, Chrome 159.0.8154.6, seed `cargo-target-webrender-vk`): matrix 979 cells, 88 mismatching (no change; the matrix has no form-control-only cells that these touch). Catalog 1x PASS, worst 6.80 (css-paint); forms-media 6.08 (no change); animation 6.75 -> 6.68 (baseline lowered; not attributed, since the base catalog was not re-run); every other row unchanged. Regression base -> head over 26 specs: 0 head-only failures.
## 2026-11-16 — LCD subpixel text (Chrome 159 LCD16) on the CPU lanes

Owner decision: implement LCD text in Simple; Chrome's flags stay as they are. Setting `SIMPLE_WEB_LCD_TEXT` (`engine2d_draw_ir_lcd_text_enabled`, `draw_ir_adv.spl`) defaults to on, like Chrome. `SIMPLE_WEB_LCD_TEXT=0` gives grayscale.

Measured Chrome behaviour (probed with `--headless=new --disable-gpu`, one `l` per page):
- **Mask.** Skia LCD16, 5 bits per channel, RGB order left to right. Black on white is always `255 - 8k`.
- **Blend.** `d + (((src - d) * s32) >> 5)`, where `s5 = cov >> 3` and `s32 = s5 + (s5 >> 4)`.
- **FIR.** A joint fit over four phases (48 subpixel samples) gives `[0.090, 0.225, 0.370, 0.225, 0.090]`, RMS 0.33/32. FreeType's default filter fits at 0.91/32 and Skia's gaussian at 0.50/32.
- **Size.** LCD when the DEVICE size is 48 px or less, grayscale from 49 px. At dpr4, 12px CSS text is LCD and 16px CSS text (64 device px) is grayscale.
- **Layers.** `will-change:transform` gives grayscale. `opacity` and `rotate` keep LCD.
- **Quarter-pixel phases.** Glyph pens snap to a quarter pixel: 1/3 becomes 1/4, 2/3 becomes 3/4. Left 1/1.25/1.5/1.75 px gives `ffe7b7 5f1f07 2f77cf f7ffff` / `ffffdf a74f17 0f3f97 d7f7ff` / `fffff7 d78f3f 0f174f a7e7ff` / `ffffff efc777 2f0f1f 67bfef`.
- **Mask gamma (preblend).** Light text gets thicker coverage per channel. Same glyphs, white on black vs black on white, step 2 becomes 3, 8 becomes 10.5, 17 becomes 19, out of 32. This is modelled as `cov^(1 - 0.22 * L/255)` per text-colour channel L.

Code path:
- `sfnt_render_glyph_lcd` (`sfnt_glyf.spl`) builds a 3x horizontal exact-span raster with 4 rows, then the FIR.
- `FontRenderer._lcd_glyph` produces atlas cells `(avg<<24)|(r<<16)|(g<<8)|b`.
- `_lcd_apply_pen_phases` swaps a quad to a phase cell (glyph_index `-1 - phase`) when the exact milli pen (`_text_pen_milli`, shared with `measure_text_advances`) rounds to a non-zero quarter.
- `engine2d_lcd_quad_composite` (`engine.spl`) applies the preblend tables and the Skia blend on an opaque destination. A non-opaque destination falls back to the grayscale blend.
- `_lcd_text_active` admits `cpu`/`cpu_simd`/`software` and, since 2026-11-17, `vulkan` (below).
- Spec: `test/01_unit/browser_engine/lcd_subpixel_text_chrome159_spec.spl` (AC-1..5 CPU, AC-6..7 Vulkan device).

### Vulkan LCD (2026-11-17)

The packed font kernel (`shaders/font_atlas_batch.comp`, blob `backend_vulkan_font_spirv.spl`, pin `check-font-atlas-batch-spirv-pinned.shs`) now has an LCD branch that reproduces `engine2d_lcd_quad_composite` byte for byte. Facts a maintainer needs:
- **Decision is per QUAD, like the CPU.** LCD math only if the quad holds an LCD cell (host scan, `_vulkan_font_quad_has_lcd_cell`) AND every destination pixel of the quad is opaque and on the surface (kernel gate). Otherwise the whole quad takes the old gray "over" blend. Inside an LCD quad a GRAY cell (rgb 0xFFFFFF) is blended through the s32 tables with cr = cg = cb = alpha, NOT through the over blend.
- **One workgroup per quad.** The opacity gate needs the whole quad, so an LCD batch dispatches X = 1 (the kernel strides over the quad's pixels); gray batches keep one group per 64 pixels.
- **Tables travel in the params buffer, not a 4th binding.** The seed fixes the pipeline layout at bindings 0..2 (`interpreter_extern/gpu.rs` ~5054). The glyph record stays 7 words (Metal parity, `VULKAN_FONT_PACKED_MAX_BYTES == 114720`). Header word 7 bit 31 marks an opt-in trailer after the glyph records: `G` words (low 16 bits = table index, 0xFFFF = no LCD; high 16 bits = chain length, see "Chains" below) then one 768-word s32 table per distinct LCD text colour (cap 32; more is refused, not drawn gray). Tables come from `engine2d_lcd_s32_tables` (`helpers/lcd_s32_tables.spl`, moved out of `engine.spl`, not duplicated). The pooled params buffers are `VULKAN_FONT_PACKED_POOL_BYTES` (max + trailer).
- **Trap: the 5x7 bitmap atlas has rgb = 0**, which the LCD-cell test would read as "LCD cell, zero coverage" and blank the text. The packer skips LCD for `VULKAN_BITMAP_FONT_CONFIG_IDENTITY` batches.
- **Clip trimming and surface overhang (updated 2026-11-30).** Draw IR clips each text box, so `vulkan_bitmap_text_clip_quads` bakes the clip into the quad and the kernel only sees the on-surface part. Since #13038 the CPU lane also clips each quad to the surface and keeps LCD on an edge-crossing glyph, so the Vulkan side no longer vetoes trimmed quads (the old `vulkan_font_lcd_veto_keys` was removed) and the kernel's opacity gate tests on-surface pixels only. html.html 900x760 vulkan == cpu_simd byte for byte.
- **`runtime-glsl` keeps the legacy layout.** The packer only emits the trailer and the X = 1 grid when `pipeline.artifact_mode == "precompiled-spirv"`; the common gray GLSL has no stride loop and would draw 64 pixels per glyph.
- **Chains: an overlapping LCD batch is ONE dispatch (2026-11-19).** LCD quads carry 1 px of padding, so the glyphs of a word overlap. `vulkan_font_partition_quads` (bucket = 1 + highest earlier overlapping bucket) then needed one dispatch per glyph of the longest word, and each sub-batch re-ran the whole composite (validate, identity, 768-word table pack). Now `composite_font_batch` sorts each connected group of overlapping quads ("chain", `vulkan_font_chain_ids/_order/_lens`) into consecutive records in painter order, and the kernel workgroup of a chain's first quad blends the whole chain, quad after quad, with `memoryBarrierBuffer(); barrier();` between quads; the other members' workgroups return at once. Chains share no pixel, so no race. Taken only when the batch overlaps, the kernel is `precompiled-spirv`, and `vulkan_font_lcd_color_count` is 1..32 (the batch WILL carry the trailer). Gray batches, `runtime-glsl`, and more than 32 colours keep the split.
  - Measured (lavapipe, blend seed, typed atlas upload): 900x760 three-family text page 456 -> 60 font dispatches, `font_packed_params` 2556 -> 635 ms, `font_composite` 6195 -> 5405 ms, wall 25.6 -> 24.2 s (cpu_simd 29.9 s); 12 one-face pages (sans/serif/mono x 4 styles, 8..64 px) 28..62 -> 10..12 dispatches each.
  - Byte equality: cpu_simd == Vulkan head == Vulkan base on all 12 pages and the text page at 1x. At device scale 4 Vulkan head == Vulkan base on all 12, but cpu_simd != Vulkan on BASE too (not from this change, not investigated).
  - Spec: `vulkan_font_lcd_packed_params_spec` ("packed Vulkan font LCD chains", host) and `lcd_subpixel_text_chrome159_spec` AC-8 (device, words).
  - **Trap: a kernel edit needs the blob regenerated**, never hand-edited: `glslangValidator -V`, `scripts/tool/spirv-to-spl-words.shs <spv> 8`, split the body into the head / tail halves of `backend_vulkan_font_spirv.spl`, update both header sha lines and `FONT_ATLAS_COMPOSITE_VULKAN_SPIRV_SHA256`, then `sh scripts/check/check-font-atlas-batch-spirv-pinned.shs`.
  - **Trap: wall time on Vulkan is the atlas upload, not the dispatch count.** With the default byte upload the same text page takes 308 s (base 324 s), 287 s of it in 60 full `[u32] -> [u8]` atlas repacks; `SIMPLE_VK_FONT_UPLOAD=u32` gives the 24 s above with equal bytes. See `doc/08_tracking/bug/vulkan_font_atlas_full_repack_interleaved_faces_2026-11-19.md`.
- **Cost (2026-11-17, before chains):** LCD on Vulkan was about 60 % slower steady (cold several times) than gray on a 900x760 text page; gray is unchanged within ~5 %. See the bug record, open items 5-6, for numbers and an unexplained RSS drop.
- **CUDA / OpenCL / Metal LCD remain open (2026-11-17, gpulcd lane: investigated, nothing implemented).** `_lcd_text_active` (`engine.spl` ~2751) admits only cpu/cpu_simd/software/vulkan. No device-run verification is possible on the sanctioned seed, so no red-to-green pixel spec exists, and none was written (a spec asserting only `resolved_backend` equality would be green on base, because the `cuda`/`opencl` requests resolve to `software`, which already paints LCD on its CPU mirror):
  - **OpenCL.** `src/compiler_rust/compiler/src/interpreter_extern/gpu.rs:2836-2858` stubs `rt_opencl_create_context`, `rt_opencl_create_queue`, `rt_opencl_create_program`, `rt_opencl_build_program` (return 0 / false), so `OpenClBackend.init` fails with `opencl-program-build-failed` (`opencl_session.spl:167`). The kernel source is not at fault: a scratch C harness over `libOpenCL.so.1` built the generated source (`opencl_2d_generated_source`) with `clBuildProgram` = 0 on the NVIDIA ICD. Existing specs `backend_opencl_facade_spec` (6) and `backend_opencl_text_fallback_spec` (2) pass (they exercise the CPU mirror).
  - **CUDA.** `rt_cuda_init()` returns 3 and `rt_cuda_device_count()` 0 through the seed (`gpu.rs:1311` non-`cuda`-feature path via `get_cuda_dl`, `libcuda.so.1`), while a native `cuInit(0)` on the same host returns 0 with 1 device (GB10). `backend_cuda.spl:313` therefore reports `cuda_runtime` unavailable. Pre-existing on base in `backend_cuda_renderbackend_spec`: 2 of 31 fail ("routes both CUDA image blend interfaces through the native kernel", "propagates CUDA font completion state to facade readback"); `backend_cuda_processing_spec` (7) and `backend_cuda_font_launch_args_spec` (1) pass.
  - **No CPU-executable kernel form exists** (`backend_emu*.spl` composes RenderBackend calls, `portable_compute_emit` only emits text), so a CPU reference would be a second copy of the algorithm.
  - **Metal** cannot run on Linux.
  - **When device execution is unblocked, carry over from Vulkan and the CPU composite:** the gate is per quad over the whole quad (opaque and on-surface over the untrimmed rect; off-surface reads as non-opaque), done by one work item looping over the quad (both backends launch once per quad); a gray cell inside an LCD quad uses `cr = cg = cb = alpha`; keep the `has_lcd` gate and the solid fast path; skip the bitmap atlas; take tables from `engine2d_lcd_s32_tables`, uploaded as one buffer per distinct text colour. OpenCL is far cheaper than CUDA (runtime-compiled text, no PTX regeneration or SHA pins, `font_atlas_composite_opencl_source`); CUDA needs the nvcc `--ptx` regeneration and the `FONT_ATLAS_COMPOSITE_CUDA_*` pins in `backend_cuda_font_ptx.spl`. The fix that unblocks both is in the Rust seed externs, a separate lane.
- Reference for device parity is `simple_web_render_html_to_pixels` (default backend) or `cpu_simd` on vector-font pages; `cpu_simd` on 8px Arial form-control pages takes the bitmap lane and differs from Vulkan with LCD off too.

Gates and remaining gaps:
- Catalog 1x went from 2.88/5.25/5.85/6.80/6.08/6.75/1.72/0.68 to 2.53/5.14/4.74/5.68/5.17/4.93/1.07/0.71 (overview, html, css-layout, css-paint, forms-media, animation, evidence, tab-bar).
- tab-bar is +0.03 against a base rerun of 0.68; its row was not raised. The cause is geometry, not the mask. Centred white tab labels sit about 3/4 px right of Chrome, because only the run-relative fraction is phased and a fractional run ORIGIN is still snapped. Chrome also snaps horizontal strokes to whole rows (vertical hinting) and we do not.
- **Trap — div-only pages never reach this path.** Only pages that `_simple_web_engine2d_text_document` admits (`<p`, `<span`, `<h1`, ...) use Draw IR to Engine2D. A `<div>`-only probe page renders through the software raster and shows no LCD at all. Chrome paints `<p>` and `<div>` identically, so probe with `<p>`.
- **Trap — `simple run` of a scratch render script OOMs at 8G**, on base too. Run renders through `simple test` with a scratch spec.
- Catalog 4x, run on two pages only: forms-media 5.86 -> 5.56 (row lowered); tab-bar 0.54 -> 0.54. Its 16 px CSS text is 64 device px, so it stays grayscale.
- **Two assertions encoded grayscale AA, and Chrome's own pixels failed them.** Both are re-pinned (2026-11-17, owner: same as Chrome) to exact engine values at the same strength, with the Chrome value beside each:
  - `simple_web_renderer_spec` "uses explicit line-height for wrapped text layout" expected at least one pixel exactly `#0f172a` in 8 px text. Chrome's screenshot of the same HTML has 0 such pixels, because LCD coverage never saturates all three channels on a 1 px stem. It now pins the engine's darkest ink, `0xFF352A44` x 2 (Chrome: `0xFF4B3E5A` x 1). The y=42 `.after` line-height check is unchanged.
  - `web_device_scale_spec` "re-rasterizes text at k x font-size" expected 4x ink > 10 x 1x ink. It now pins the ink counts exactly: 1x 190, 4x 1629, i.e. 8.6x (Chrome: 199 and 1640, i.e. 8.2x). LCD fringes widen the 1x ink. The non-uniform 4x4 block check is kept.
- Perf: the first LCD commit was 45-51 % slower. After optimising the composite (s32 tables per colour, LCD before the gray subrect, empty and solid fast paths) and adding an O(1) atlas slot hint for phase cells: 1x 3.22 -> 3.52 s (+9 %), 4x 26.6 -> 30.4 s (+14 %). Frame digests are byte-identical to the first LCD commit. The remainder is the interpreted per-pixel blend; see `doc/08_tracking/bug/lcd_text_cpu_composite_44pct_slower_2026-11-17.md`.
- Combo matrix: 979 cells, 88 mismatching. Unchanged; it is a geometry gate.

## 2026-11-17 — css-paint residual classified (no fix)

- css-paint 5.68% = 38,905 px: ~75% glyph residual (LCD, vertical hinting, pen phase; excluded), 16.7% vertical drift (everything below the h3 sits 1 row low), ~7% the 18.72px h3 (integer font-size, 5 px wide), ~0.4% box edges. Table and fix sketch: `doc/08_tracking/bug/web_render_css_paint_residual_2026-11-17.md`.
- **Trap — a 1-row text offset on a plain `<p>` is not a baseline bug.** A probe page of `<p>` blocks matches Chrome ink rows exactly at 12/16/20/24 px; the drift comes from em margins (0.83em, 1em) and line-height 28.08 rounded box by box in i32 layout (Chrome 331.33 vs Simple 332). Do not touch the glyph baseline; carry a fractional margin remainder through the block cursor instead (all block-flow paths together).
- **Trap — `--dump-dom` without `--hide-scrollbars` lays out 15 px narrower.** Use only the y column of such a run.

## 2026-11-17 — flex-row main axis keeps fractions; edges are snapped

- **Trap — a row of `<button>` flex items drifted right one pixel per item.** `form_control_label_width_px` (layout_foundation) rounds each label UP, so tab-bar buttons were 74/55/90/80/109/78 wide against Chrome's 73.55/54.30/89.13/79.5/108.36/77.28, and by the 7th the left edge was 582 vs Chrome 578.
- Fix: `form_control_label_width_milli_px` measures the label unrounded (1/36 px oversample, floored to LayoutUnit 1/64), `form_control_button_frac_delta_milli_px` is the gap to the whole-px width, and the row loop in `layout_engine` (`frac_adj_milli`) snaps EDGES: `left = round(x)`, `right = round(x + w)`, `width = right - left`. The whole-px chain `cx` is unchanged, so only flex-row main-axis drawing positions move; block axis, wrap rows, reversed rows and the font renderer are untouched.
- Chrome 159 tab-bar (900 wide) snapped x,w: 48,74 130,54 192,89 289,79 376,109 493,77 578,73. Pinned in `flex_row_fractional_positions_chrome159_spec`.
- **Trap — the snapped width is NOT `round(w)`.** `289 + 79.5` is 368.47, so the 4th button is 79 wide, not 80. Always `round(right) - round(left)`.
- **Trap — oversample resolution matters.** At 1/30 px the four-label error (+0.03 px) pushed button 5's left from 376.47 over the .5 boundary to 377; 1/36 px plus a floor to 1/64 keeps it at 376.

## 2026-11-17 — Legacy widget frame rects and offset text on Draw IR

- **One rect list, two consumers.** `WidgetChromeRects` (`paint_primitives.spl`) is the shared shape for the legacy widget overlays. The raster writes it with `fb_widget_chrome_rects`; Draw IR lowers it with `_html_draw_ir_widget_rect_commands` (`paint_layout.spl`). Generators: `widget_frame_rects` (prefix `widget-frame-<k>`) and `widget_offset_text_node_rects` (`paint_raster.spl`, prefix `widget-offset-text-<k>`), built from `sparse_text_rects` and `text_decoration_rects`. The inline raster branches and `fb_glyph_sparse` are gone.
- **Paint order is the trap.** The raster paints every box, then the frame, then node text. Draw IR interleaves box and text per node, so in widget mode it skips every `#text` run in the node loop and emits frame, then offset text (document order), then the chrome table after the loop. `_html_draw_ir_commands` takes `widget_mode` separately from `widget_chrome_text`: the offset path is `widget_mode and not widget_chrome_text`.
- **Trap: a `{word:...}` inside a spec string literal is interpolation.** `"<style>body{margin:0}</style>"` fails with `variable margin not found`. Use a multi-declaration rule (`html,body{margin:0;padding:0;...}`), as the other rows do.
- **Proof recipe:** compare `simple_web_layout_render_html_software_pixels` (raster) with `simple_web_render_html_to_pixels_with_resolved_engine2d_backend(html, w, h, "cpu_simd")` over the whole frame, then the same call with `"vulkan"` under `VK_DRIVER_FILES=/usr/share/vulkan/icd.d/lvp_icd.json`; `vulkan_readback_count()` delta proves the device ran.
- **Residue at the time (fixed in the next section):** widget page/node background suppression (549 px with an inline panel or body `background-color`) and the widget-image placeholder (raster paints it only outside widget mode: 384 px). Both need the per-node box-with-style command changed. Reach is fixture-only (production widget pages ship a `<style>`), so deleting legacy widget mode is the owner-call alternative.
- Specs, base -> head, same failing names otherwise: `simple_web_renderer_spec` 116/116 -> 118/118 (2 new rows, one #9850 assertion updated to the raster's offset text); `backend_vulkan_device_glass_blur_spec` 9/9 -> 10/10; `simple_web_engine2d_renderer_spec` 14/21 = 14/21; `browser_renderer_spec` 131/131 and 4/4; layout renderer coverage 36/39 = 36/39; paint primitives coverage 77/77 and 26/26; paint layout coverage 52/52; text byte codepoint residue 9/9; `widget_panel_text_divider_spec` 67/68 = 67/68.
- Legacy-page widget specs, base = head failing names (12 files): `theme_package` 2/3, `glass_css_backdrop_admission` 5/5, `glass_debug_interface` 24/24, `glass_css_output` 29/29, `dom_build_gpu_offload` 36/38, `simple_web_layout_child_index` 22/22, `simple_web_css_var_root_merge` 7/7, `simple_web_window_renderer` 14/28, `app/ui/html_render` 46/47, `web_wm_modern_shell` 3/5, `web_render_backend_api` 17/18, `03_system/gui/web_api` 13/16. Skipped (no style-free `widget-panel` page): `widget_draw_ir_theme`, office `html_render`. `check-cpu-hotloop-idiom.shs` is red on base with pre-existing violations; every new loop here is annotated.

## 2026-11-17 — Legacy widget box suppression and placeholder on Draw IR

- **Suppress the paint, keep the command.** In widget mode the html/body box and every `widget-*` / `icon-image` box still emit their Draw IR box command (id, geometry, owner node unchanged), but `_html_draw_ir_widget_suppressed_box` (`paint_layout.spl`) rewrites its paint props to the raster's `skip_widget_page_bg` / `skip_widget_node_bg`: fill color 0, `background-color` 0, gradient props cleared (left alone for a body with background layers), and for widget nodes border widths, `outline-width`, box shadow and typed shadow layers zeroed, with no styled border commands. Dropping the command would break id lookups and opacity owners.
- **Trap: `Style` is a `class`, so a reference type.** Mutating a "copy" of `styles[i]` mutates the shared style. Rewrite the emitted `DrawIrCommand` (a struct) instead.
- **Gated on `not widget_mode`, as the raster's `non_widget_mode`:** the widget-image placeholder, the checkbox/radio accent control and the select chevron.
- **Red -> green (raster vs `cpu_simd`, 40x64):** body bg 549 -> 0, panel bg 549 -> 0, panel border + shadow + outline 752 -> 0, placeholder 240 -> 0, checkbox 169 -> 0, select 16 -> 0. Vulkan (lavapipe) device pixel at the suppressed spot `0xFFFF0000` / `0xFF00FF00` / `0xFF2563EB` -> `0xFFF5F5F5`, device == `cpu_simd` on all three pages.
- **Residue, still divergent in widget mode (single-layer body radial fixed 2026-11-17, radial entry below):** a `body` radial background stack (1203 px, unchanged from base: the raster paints it, Draw IR paints the page base; `html` radial 1531 -> 0 and `body` linear 672 -> 0 were fixed by this change), URL background-layer commands on widget nodes (unprobed), inline `<svg>` 200, text `<input value>` 61, `overflow-y:scroll` scrollbar 300 px. The raster gates them on `non_widget_mode`; Draw IR does not. Recorded in `doc/08_tracking/bug/web_layout_cascade_selector_paint_chrome159_round4_divergences_2026-11-15.md`.
- Specs, base -> head, same failing names otherwise: `simple_web_renderer_spec` 118/118 -> 120/120; `backend_vulkan_device_glass_blur_spec` 10/10 -> 11/11; `simple_web_engine2d_renderer_spec` 14/21 = 14/21; `widget_panel_text_divider` 67/68, `html_render` 46/47, `simple_web_html_layout_renderer_coverage` 36/39, `web_render_backend_api` 17/18, `paint_layout_coverage_closure` 52/52, `widget_image_placeholder_draw_ir` 3/3, all unchanged. Legacy-page specs at head: `glass_css_backdrop_admission` 5/5, `glass_debug_interface` 24/24, `glass_css_output` 29/29, `simple_web_layout_child_index` 22/22, `simple_web_css_var_root_merge` 7/7, `browser_engine/browser_renderer` 4/4; base = head failing names for `dom_build_gpu_offload` 36/38, `simple_web_window_renderer` 14/28, `theme_package` 0 executed (string-brace parse error in the spec).

## 2026-11-17 — Legacy widget svg, input text, scrollbar and URL background on Draw IR

- **All gated on `widget_mode` in `_html_draw_ir_commands`, following the raster's `non_widget_mode`:** scrollbar lowering is never armed; the replaced-media emitter skips `svg` only (the raster paints video/audio in neither mode); static input value text is skipped but a live edit overlay target still paints (the raster has no overlay at all); the background-layer block (URL image commands and the border overlay) is skipped for a suppressed widget node and for html/body.
- **Trap: the background border overlay rebuilds its border from the raw style**, so a box-suppressed widget node with a URL background repainted its border (144 px) even after #9926.
- **Pixel proof with images:** `simple_web_render_html_to_pixels_with_resolved_engine2d_backend` takes no image resources, so URL backgrounds never lower there. Use `simple_web_layout_render_html_engine2d_result_with_images(html, w, h, "cpu_simd", [image]).pixels`.
- **Red -> green (raster vs `cpu_simd`, 40x64):** svg 200 -> 0, input `value='ABCD'` 69 -> 0, scrollbar 300 -> 0, widget-node URL background 144 -> 0. Vulkan (lavapipe) device `0xFFFF0000` / `0xFF000000` / `0xFF6B7280` (svg, input, thumb) and `0xFF0000FF` / `0xFFFF0000` (URL panel border 8,10, tile 11,10, via `..._engine2d_result_with_images(..., "vulkan", [tile])`) -> `0xFFF5F5F5`, device == `cpu_simd`.
- **Twin trap:** never assert raster == `cpu_simd` on a `<style>` twin; outside widget mode the raster paints the F5F5F5 panel fill and `cpu_simd` paints white (1144-2072 px, pre-existing). Assert `_count_color(cpu, X) > 0`.
- **Residue at the time, single-layer case fixed 2026-11-17 (radial entry below):** `body` radial stack in widget mode (1203 / 669 px). The raster's `fb_background_radial_stack_clip` (first stop only, linear alpha falloff by isqrt distance) has no Engine2D equivalent: `emu_draw_radial_gradient_stops` takes its centre/radius from the command box (`max(w,h)/2`), fills `d <= r` with opaque `draw_rect_filled` runs (no alpha blend) and ignores the box clip. Not attempted; needs a new primitive on `cpu_simd` + Vulkan or the owner call to delete legacy widget mode.
- Specs, base -> head, same failing names otherwise: `simple_web_renderer_spec` 120/120 -> 122/122; `backend_vulkan_device_glass_blur_spec` 11/11 -> 13/13; `simple_web_engine2d_renderer_spec` 14/21 = 14/21; `widget_panel_text_divider` 67/68, `paint_layout_coverage_closure` 52/52, `widget_image_placeholder_draw_ir` 3/3, `simple_web_html_layout_renderer_coverage` 36/39, `html_render` 46/47, `web_render_backend_api` 17/18, `scrollbar_wpt` 1/6, `simple_web_layout_child_index` 22/22, `dom_build_gpu_offload` 36/38, `web_wm_modern_shell` 3/5, all unchanged (same failing names at base and head).
- Trap (2026-11-17): the parsed-HTML layout root is `#document`, not `<html>`, so "the layout root is a BFC root" did not cover the real root element; `_is_root_element` checks the `html` tag. Pin root-element behaviour with a `BeDomNode.document()` > `html` tree, not a bare div root.
## 2026-11-17 — block-axis margins carry fractions (LayoutUnit-style cursor)

- **Fixed the css-paint vertical-drift class.** `Style.margin_t_milli` / `margin_b_milli` (milli-px, 0 = unset => whole-px margin) carry the UA h1-h6 em margins floored to Chrome's 1/64 px (21437 / 19906 / 18718 / 21265 / 22171 / 24968, all verified against Chrome including h4). `block_margin_milli(st, top, viewport_h)` in `..._layout_foundation.spl` is the ONE reader; the block loop in `..._layout_engine.spl` collapses on milli values and keeps `cy` = rounded y plus a residual `cy_frac` in [-500, 500). `LayoutResult.leading_margin_t` / `trailing_margin_b` are now milli-px. Box heights stay whole pixels.
- Spec: `test/01_unit/browser_engine/block_fractional_margin_chrome159_spec.spl` (Chrome y 20.906 / 189.53 / 238.25 / 274.25 pinned as painted rows 21 / 190 / 238 / 274; whole-px margins gave 239 / 275).
- **Trap — an author margin must clear the fraction.** `decl_apply` drops `margin_*_milli` whenever the cascade touched that side (`margin_t_pos >= 0` or a value change); a copy constructor that omits the two fields silently reverts a heading to whole px.
- **Trap — Chrome floors to 1/64 px, it does not round.** h2 `0.83em` of 24 is 19.90625, not 19.92: a +1 px offset on a 20-heading chain needs the floored value.
- **Not carried (known limits):** [a container's own y and auto height ARE now carried, see "containers carry a fractional start y down", 2026-11-17 below] PERCENT author vertical margins (`margin-block: 2.5%`, `margin-top: 5%`) are still not resolved against the containing-block width at all (the token parses as a whole px count; the vertical sentinel space is -999..-1 literal px and <= -1000 vh, so a width-relative percent needs a new field plus the containing width at every `resolve_vertical_margin_px` reader), negative em/rem vertical margins keep the old whole-px parse, flex/grid/contents/float-band margins stay whole px (flex main axis is another lane). h3 18.72px font size is still `i32`.
- **Author em/rem/fractional-px vertical margins now carry the fraction too (2026-11-17).** `_decl_vertical_margin_exact_milli` / `_decl_vertical_margin_milli` / `_decl_vertical_margin_px` (decl_apply) turn a non-negative `em` / `rem` / `px` / bare token into milli-px floored to 1/64 px and store it in `margin_t_milli` / `margin_b_milli` instead of clearing it; the whole-px field becomes round-half-up of it so every px-only reader stays within 0.5 px. Whole values (`1em` of 16, `10px`) keep milli = 0. Sites: `margin` shorthand (decl_apply `margin_t_v`/`margin_b_v`, fast path in `declarations.spl`), `margin-top`/`-bottom`, `margin-block` (now token-split: one or two values), `margin-block-start`/`-end`. `decl_apply`'s final Style takes `margin_*_milli_v` when the side was authored (`margin_*_pos >= 0`), the inherited fraction otherwise.
- **Trap — vertical `em`/`rem` margins were never resolved before this.** `margin_token_vh_px`, `margin-block` and `margin-block-*` used `parse_int`, which stops at the first non-digit: `0.7em` -> 0, `1.5em` -> 1, `1.3rem` -> 1 (only `margin-left/right` went through `_decl_font_relative_length_px`). So this is a correctness fix as well as a fraction carry; the pre-fix painted rows were 11 to 126 px off (cumulative) in the new spec. `margin-block: 1.3em` also hit a `parse_nth_int` quirk (it counted the digit run after the dot as a second value and set the bottom margin to 3).
- **Trap (resolved by the containers entry below) — test the 13px section on a whole-pixel start.** Before containers carried their start fraction a second section after a fractional-height section lost it (Chrome 171.09 vs Simple 170.x); the spec still gives `.a` an explicit `height:160px`.
- Spec: `test/01_unit/browser_engine/author_fractional_margin_chrome159_spec.spl` (10 cases, 0/10 on base, 10/10 now; Chrome y 12.1875 / 42.984 / 63.484 / 94.281 / 125.078 / 146.266 at 16px and 171.094 / 201.891 / 222.391 / 249.281 / 276.172 / 295.266 at 13px). No other pinned spec moved; the 1x catalog rows and the combo matrix (154 baselined ids) are unchanged (measured: every page equals its row, so no row was lowered).

## 2026-11-17 — line-box strut uses the face's real ascent/descent (Chrome half-leading)

- **Rule (verified, Chrome 159, Liberation Serif 16px, standards mode):** ascent and descent are the face's own, each rounded to whole px (14 / 3; line gap 1, so `line-height: normal` = 18). Half-leading = `(line-height - (ascent + descent)) / 2`, FLOORED (true floor for negatives) and placed above; the remainder goes below. An inline-block 10x10 on the baseline sits at y = 7 / 5 / 4 / 4 / 10 / 15 / 0 / 1 for line-height 24 / 20 / 17 / normal / 30 / 40 / 10 / 12. A textarea or canvas that ends a line adds the strut descent below its bottom edge: 46 + 7 = 53 at line-height 24 (the old estimate gave 52).
- **Root cause:** `style_baseline_offset` (layout_foundation) was `font_size * 7 / 8` and `inline_line_strut_baseline_offset` split the leading on `font_size`, giving baseline 18 / descent 6 for a 24px line (Chrome 17 / 7). `inline_content_area_height` (9/8 em) disagreed with Chrome's 17 px content area too, which put a `<sub>` box 2 px high at 32px.
- **Fix:** `browser_face_ascent_descent_px` (font_renderer, same first-existing-candidate walk and measured-host scope as `browser_normal_line_height_px`) over `sfnt_line_metric_units_ascent_descent_px` (sfnt_kern). `style_face_ascent_descent` feeds `style_baseline_offset`, `inline_line_strut_baseline_offset` and the inline content area height/ascent. Off the measured host or without a face the old 7/8 estimate stays.
- Spec: `test/01_unit/browser_engine/line_strut_baseline_chrome159_spec.spl` (8 cases, red on 1add4219312 with y one px low). No other pinned spec moved; `sub_sup_baseline_shift` AC-5 stayed green only because the content-area ascent now follows the same real metrics.
- Catalog (1x, cpu_simd): forms-media 6.22 -> 4.73, animation 6.22 -> 4.67; every row lowered (overview 1.76, html 4.87, css-layout 4.09, css-paint 4.73); evidence 1.07 and tab-bar 0.48 unchanged. Per-page wall time unchanged (tab-bar 8955 -> 8965 ms, forms-media 84377 -> 85760 ms).
- **Known limit / open bug:** `<div>` with the default line-height holding `<span style="line-height:24px">x<inline-block></span>` lays out as two lines in Simple (h 48, inline-block y 34) where Chrome has one (h 24, y 7). Same on 1add4219312; independent of this fix.
- **Trap:** fractional line-heights (e.g. 1.5 x 13 = 19.5) are still whole px here; Chrome keeps the half-pixel.

## 2026-11-17 — CSS radial-gradient matches Chrome 159 (raster, cpu_simd, Vulkan)

- **One evaluator:** `radial_gradient_pixels` (`engine2d/backend_emu.spl`) — Q10 (1/1024 px) centre/radii, pixel-centre sampling, 1025-entry premultiplied-sRGB stop LUT (`_emu_gradient_color_at_q16`), seeded Newton isqrt per pixel, last stop past the end. Raster: `fb_radial_gradient_clip` (Engine2D `blend`); cpu_simd: `Engine2D.draw_radial_gradient_ellipse` -> `draw_image_blend`; Vulkan: the same host pixels composited on the device (`_draw_image_blend_native`, SRC_OVER). No new shader.
- **Geometry resolves once** in `paint_primitives.radial_gradient_geometry_q10` (circle/ellipse, closest/farthest side/corner — ellipse corner sizes are sqrt(2) x side, explicit px/%, `at <position>`) and travels to Draw IR as prop `background-gradient-radial-geometry` = `cx,cy,rx,ry,px,py,pw,ph` (Q10, relative to the command origin); `draw_ir_device_scale` scales it as an int CSV.
- **Canvas propagation:** a legacy-widget body radial paints the canvas, positioned on max(viewport, html box) (`canvas_background_extent`). Proven only for no-doctype (quirks) pages; standards-mode root positioning is untested.
- **Shorthand trap:** single-layer `background: radial-gradient(...)` used to flatten to its first stop (`decl_apply` over_layers==1 now types it radial).
- **Chrome measurement:** Chrome deviates <= 0.995/channel from the ideal model over 117,760 device px (5 frames, k=4), no dither; tolerance +-2. Oracle rows: `web_device_scale_spec` (A-E + raster), `simple_web_html_layout_renderer_coverage_spec` (two re-pinned rows), Vulkan row in `backend_vulkan_device_glass_blur_spec` (counter: `vulkan_image_reason_count(0)`; small/full-surface counts only move under timing).
- **Widget page E (40x64) cannot match Chrome at 40x64:** Simple's legacy widget layout gives the empty widget-panel section 56 px (Chrome 0), so Simple's html box is 72 px; pinned against Chrome at `--window-size=40,72` instead.
- **Residue (fixed 2026-11-17, gradient layer stacks entry below):** a body radial + linear stack (`radial(...), linear-gradient(...)`) was still unlowered on Draw IR, and neither lane painted the linear layer; raster vs cpu_simd 626 -> 1475 px because the raster's radial layer now covers the canvas (the older 669 figure came from a different fixture).
- **Perf regression (recorded in the bug file):** the 640x480 corpus page `10-radial-gradient.html` (530x300 radial box) costs ~1 s/render at base (flattened to its first stop: almost no work) vs ~6 s/render at head, interpreter only. Spec wall times are unchanged, but those fixtures are 40x64.
- **Probe trap:** importing `simple_web_html_layout_renderer` alone demotes a probe from the seed JIT to the interpreter (`cannot infer field type while lowering interpolate: struct 'ANY' field 'b'`), at base too; a probe without that import runs JIT. So every web-render probe timing is interpreter timing.

## 2026-11-17 — Multi-layer gradient backgrounds match Chrome 159 (raster, cpu_simd, Vulkan)

- **Path:** a raw gradient-only background list (`gradient_layer_list`, foundation: every image layer a plain `linear-gradient(`/`radial-gradient(` with >= 2 stops, optional trailing colour layer) -> `background_gradient_layers` (paint_primitives: per-layer geometry against the background positioning area; radial `radial_gradient_geometry_q10`, linear `linear_gradient_line_q10` = gradient line start/end in Q10, |w sin| + |h cos| long) -> raster `fb_gradient_layers_clip` / Draw IR props `background-gradient-layer-geometry` (paint rect + 4 lengths per layer, device-scaled; radial [2],[3] are radii) + `background-gradient-layer-stops` (`R|L:<colours>:<permille>;...`, unscaled) -> `draw_ir_adv` -> `Engine2D.draw_radial_gradient_ellipse` / `draw_linear_gradient_line` -> `draw_image_blend` (Vulkan: device SRC_OVER). Layers paint last-to-first over the box colour.
- **One linear evaluator for stacks:** `linear_gradient_pixels` (`backend_emu`), the radial twin (shared `_emu_gradient_stop_lut`, 1025 entries). Typed single linear layers keep their existing paths (raster dithered 180deg row painter + `fb_linear_gradient_general_clip`, Draw IR `emu_draw_linear_gradient_stops`): measured already +-1 of Chrome at k=4, so not migrated.
- **Traps:** (1) a single linear ending in `transparent` is NOT typed (`_background_is_exact_typed_linear_layer` rejects a zero stop, and `from/to != 0` gates every typed-linear site); it now takes the gradient-list path. (2) The `background:` raw branch used `parse_color_alpha(whole list)` = the first gradient stop as `bg`; only the trailing colour layer counts now. (3) `fb_background_radial_stack_clip` stays radial-only (the closure spec pins "non-radial layers are ignored"); the widget body canvas path calls `fb_gradient_layers_clip` when the list is gradient-only. (4) Python late binding in scratch model scripts: bind loop variables as lambda defaults or the "ideal model" lies.
- **Chrome measurement:** Chrome vs ideal model: <= 0.98 per channel on one linear layer, <= 1.88 on a two-layer stack (each layer dithered). Simple vs model: <= 0.53 / <= 1.85; most of the stack error is Engine2D `blend` truncating (open, recorded in the bug file). Full-frame Simple vs Chrome: single layers +-1, stacks max 3 at 4-7 of 20,480 px; oracle rows sample at +-2 (`web_device_scale_spec` gradient-stack describe, Vulkan row in `backend_vulkan_device_glass_blur_spec`).
- **Typed linear over a colour:** `draw_ir_adv`'s typed stops branch now fills `command.color` before `draw_gradient_rect_stops` (it painted a translucent linear over the page, not the box colour). **Gate:** gradient lists with a non-default `background-size` or a px `background-position` stay fail-closed (colour only); size/tiling per layer is still unimplemented. (Superseded: see "Per-layer background size / repeat / position for gradient lists" below.)
- **Widget page sample points** must avoid Simple's widget chrome (panel frame plus two inner boxes at rows 128-184 / 200-256, x 20-116 / 20-136 at k=4): (100,160) lands on one.
- **Perf (hybrid JIT/interpreter mode, not #9960's interpreter numbers):** 640x480 stack page 12.2 s / 2.0 GB (base, wrong) -> 8.3 s / 1.4 GB (head) for 1 raster + 2 cpu_simd renders; `10-radial-gradient.html` unchanged within noise. Numbers in the bug file.

## 2026-11-17 — dpr4 residual per-pixel cost: shadow and PPM encode

- **Fixed (pixels byte-identical, PPM sha256 equal on tab-bar, evidence, forms-media at dpr4):** `emu_draw_shadow_rect` (`backend_emu_adv.spl`) skips zero-coverage rows/columns, fills the constant interior with one formula + one `write_span` when the destination segment is uniform, and reads only the surface-clipped region; `encode_ppm_p6` (`common/image/ppm_decode.spl`) writes flat rows and 64-pixel blocks as one `write_span` of a doubling-built RGB pattern. Shadow 31.2 s -> 5.7 s (evidence-size), PPM 21.0 s -> 3.4 s (3600x3040). Whole pages: tab-bar 96 -> 81 s, evidence 258 -> 212 s, forms-media 306 -> 284 s, RSS within +-1.1 %.
- **Trap:** in the interpreter a read method (`slice`, `min`, `max`) interleaved with `write_span` on the same array re-decodes its whole backing store (11-13 ms at 3.66 M px). Keep one read-only `src` and one write-only `outp`. Bug record: `doc/08_tracking/bug/interpreter_array_read_after_write_redecodes_backing_2026-11-17.md`.
- **Trap:** the shadow was NOT the dominant cost of the box command (about 30 s of 113 s); do not extrapolate a per-phase share from a command total.
- **Open / not investigated:** glyph raster on an atlas miss (item 2) and full-frame fills (item 4); remaining page time not attributed per phase. Details: `doc/08_tracking/bug/web_render_dpr4_residual_per_pixel_cost_2026-11-16.md`.

## 2026-11-17 — selectors round 4 (adopted from abandoned `28dff1927c4`)

- **Two compound fixes now coexist.** Upstream `_compound_base_tokens` reads
  the base (tag/#id/.class) in any order. `_canonical_compound` (run on every
  part `selector_group_parts` returns) also moves a pseudo-class written
  BEFORE a class or id behind it, so `:is(p, div).k` and
  `div:first-of-type.k` match. Both matcher paths consume
  `selector_group_parts`, so one fix reaches the text and the pre-parsed path.
- **Of-type codes:** upstream's `PSEUDO_FIRST_OF_TYPE` (16), `PSEUDO_LAST_OF_TYPE`
  (17) and `PSEUDO_ONLY_OF_TYPE` (18) won the merge; the abandoned lane's
  "map first-of-type to nth-of-type(1)" variant was dropped. A new
  pseudo-class must still be added to both `simple_match`/`_pseudo_ctx_matches`
  and `_pseudo_code_for`/`_pseudo_ctx_matches_parsed`, or
  `web_selector_parsed_equivalence_spec` diverges.
- **Invalid vs unsatisfied.** `_pseudo_code_for` returns -1 for both an unknown
  name and a valid-but-static-false one (`:hover`). Only an unknown name drops
  the whole rule: `selector_list_has_unknown_pseudo`, called once per rule in
  `_extract_css_vw_with_rule_limit` (the only rule-admission site). It
  recurses into `:not()`, `:has()` and the `of S` of `:nth-child()` /
  `:nth-last-child()`, NOT into `:is()`/`:where()` (forgiving in Chrome), and
  checks `::` names against `CSS_KNOWN_PSEUDO_ELEMENTS` (`::-webkit-*` always
  accepted).
- **Validate the name tables against Chrome, not memory.** A `<style>` probe
  (`st.sheet.cssRules.length` after `div:NAME{}`) found `:first`, `:left`,
  `:right` and `:blank` rejected in style rules (@page-only) and
  `:active-view-transition` missing. A name missing from a table drops valid
  rules on real pages, so add before you remove.
- **Was permissive, fixed 2026-11-17 (see "selector rule admission, strict"
  below):** unknown `:-webkit-*` pseudo-classes, a pseudo-class after a
  pseudo-element, a pseudo-element inside `:not()`, and `:nth-of-type(1 of p)`.
- **Gates at the fix (2026-11-17, Chrome 159.0.8154.6, seed `cargo-target-webrender-vk`):**
  matrix 979 cells, 88 mismatching (base 88, no change). Selector structural spec
  base 62/71 -> head 71/71. 25 nearby specs, no new failing names.
  `simple_web_html_layout_renderer_module_split_spec` "keeps every parser input
  below 128 KiB" was already red at base (`..._core_selectors.spl` 138,390 B),
  and this change grows the file to 147,903 B. Split the file before adding more.
- **Split done (2026-11-17, pure move, no logic edits).** Rule admission,
  rule indexing and cascade ordering moved to
  `simple_web_html_layout_renderer_core_rule_index.spl` (47,584 B):
  `CSS_KNOWN_PSEUDO_CLASSES`/`_ELEMENTS`, `selector_list_has_unknown_pseudo`
  and its helpers, the `selector_bucket_*` keys, `build_rule_buckets`,
  `style_rule_candidates`, the sorted-list merge helpers, `_part_specificity`/
  `_group_specificity` and the candidate / z-index / style-order sorts.
  `_core_selectors.spl` (104,598 B) keeps parsing and matching, plus
  `_canonical_compound` (called by `selector_group_parts`) and
  `selector_group_matches_node_parts` (writes the module-level `_sel_*` step
  budget, so it must stay beside it). Five helpers are used on both sides
  and are `pub` in `_core_selectors` (the rebuilt seed rejects importing a
  non-pub name): `_compound_base_tokens`, `_nth_of_offset`,
  `_comb_code_of_part`, `_parse_attr_test`, `PSEUDO_NTH_LAST_CHILD`.
  Import chain is now
  `core_types -> core_selectors -> core_rule_index -> core_css_rules -> core`;
  each layer `export use`s the one below with an explicit list, so a symbol
  moved between layers must also leave the lower list. Import
  `build_rule_buckets`, `style_rule_candidates` and the sort helpers from
  `_core_rule_index`, not `_core_selectors`. A new family file must also be
  added to the `names` list in
  `simple_web_html_layout_renderer_module_split_spec` (it compares the
  directory walk count to that list).
## File layout: paint / facade parser-input splits (2026-11-17)

Pure moves, no logic edits. Each original keeps its name and `export use`s
every moved name, so importers are unchanged. A moved set never imports its
original file (no cycles), and it carries no module `var`, no `nil` and no
`extern fn`.
- `simple_web_html_layout_renderer.spl` (facade, 179,572 -> 110,660 B) ->
  `_compose_support.spl`: hit-test index, scrolled layout, material
  witnesses, CSS animation scheduling, opacity nesting, GPU paint state.
  These stay in the facade: the nil-returning `_animation_computed_value` /
  `_animation_progress` and every function that calls them, the result
  classes, `SimpleWebRetainedLayoutPreparation`,
  `_simple_web_layout_compose_retained`..`simple_web_layout_compose_prepared`
  and `_simple_web_draw_ir_translate_command`. Contract specs read all of
  these by path.
- `_paint_primitives.spl` (179,717 -> 101,730 B) -> `_paint_gradients_text.spl`:
  gradient layers, border mitre, thin and TTF text raster, bidi, widget
  chrome. The `_ttf_*` cache `var`s and both `_isqrt_i64` copies stay.
  Re-exports now chain through three hops (facade -> paint_layout ->
  paint_primitives -> paint_gradients_text). The chain resolves:
  `simple_web_renderer_spec` passes 123/123.
- `_paint_layout.spl` (158,898 -> 84,286 B) -> `_paint_draw_ir.spl`: style
  props, text commands, gradient and background layers, replaced media, SVG
  shapes, checkables. `_html_draw_ir_commands` and `_html_draw_ir_visible`
  stay (path-read contract specs).
- **Not split:** `_decl_apply.spl` (164,991 B). `_apply_decls_without_grid_inner`
  is a single 153,985 B function, so any split cuts its body, which is a
  logic change.
- **When moving code, also move its path-keyed rows:**
  - `cpu_lane_hotpath_files.txt`: a new file joins the list next to its original.
  - `cpu_lane_hotloop_baseline.txt`
  - `fail_open_baseline.txt`
  - `text_len_unit_mix_baseline.txt`

## 2026-11-17 — selector rule admission, strict (four Chrome-drop cases)

- **Where:** `_selector_range_has_unknown_pseudo(sel, start, end, element,
  no_elements)` and `_css_pseudo_class_allowed_after(element, name)` in
  `simple_web_html_layout_renderer_core_rule_index.spl`. `element` is the
  pseudo-element the current compound follows ("" for none; reset by a
  combinator, replaced by the next `::x`); `no_elements` is set for the
  argument of `:not()` and `:has()` only (Chrome accepts
  `:nth-child(1 of ::before)`).
- **Chrome 159.0.8154.6 `<style>` probe table (2026-11-17)** for what may
  follow a pseudo-element: `::part()`, `::details-content`, `::picker()` take
  any known pseudo-class except tree-structural, `:has`/`:host`/`:scope` and
  the scrollbar states (`::part(x):state(x)`, `:checked`, `:open` accepted;
  `:first-child`, `:empty`, `:has(p)` dropped). `::-webkit-scrollbar*` and
  `::-webkit-resizer` take hover/active/enabled/disabled/window-inactive and
  the scrollbar states, not `:focus`. Any other `::-webkit-*`,
  `::file-selector-button` and bare `::cue` take only user-action classes
  (hover/active/focus/focus-visible/focus-within); `::cue(p):hover` is
  dropped. `::scroll-button()` adds enabled/disabled, `::scroll-marker` adds
  target-current/before/after. `::selection` takes only `:window-inactive`,
  `::search-text` only `:current`, `::view-transition-*()` only
  `:only-child`. `::before`, `::after`, `::marker`, `::placeholder`,
  `::first-line`, `::backdrop`, `::highlight()`, `::slotted()` etc. take
  none. `:is()`/`:where()` follow anything (their argument is forgiving);
  `:not()` follows only if its argument passes the same element table. A
  class, id or attribute after a pseudo-element drops the rule
  (`::before.a`).
- **`:-webkit-*` pseudo-classes Chrome accepts:** exactly `-webkit-any`,
  `-webkit-any-link`, `-webkit-autofill`, `-webkit-drag`,
  `-webkit-full-page-media`, `-webkit-full-screen`,
  `-webkit-full-screen-ancestor`. Dropped (probed): `-webkit-frob`,
  `-webkit-hover`, `-webkit-read-only`, `-webkit-full-screen-document`,
  `-webkit-animating-full-screen-transition`, `-webkit-autofill-*`, etc.
- **Trap — legacy single-colon pseudo-elements.** `:before`, `:after`,
  `:first-line`, `:first-letter` sit in `CSS_KNOWN_PSEUDO_CLASSES`, but
  Chrome treats them as pseudo-elements: `p:before:hover` and `:not(:before)`
  are dropped. The scanner promotes them to `element` when no pseudo-element
  is active.
- **Trap — the scrollbar states are valid on their own.** `div:horizontal`,
  `div:window-inactive` are accepted by Chrome, so they are now in
  `CSS_KNOWN_PSEUDO_CLASSES` (they used to drop the rule).
- **Still open (measured, not fixed):** `:-internal-*` is accepted wholesale
  (Chrome accepts `-internal-autofill-selected`, `-autofill-previewed`,
  `-popover-in-top-layer`, `-dialog-in-top-layer`, drops `-internal-foo`);
  pseudo-class arity (`:-webkit-any` bare, `:-webkit-autofill(p)` dropped);
  a combinator after a pseudo-element (`::before > p`); `::marker::before`
  ordering.
- **Gates** (seed `cargo-target-webrender-blend`, base `83bb26da9b2` vs head, serial, failing NAMES compared): structural spec 83/97 -> 97/97 (14 fixed); parsed_equivalence 10/10, compound_any_order 9/9, of_type 7/7, selector_helpers 12/12, selector_matching 58/58, attr_select 11/11, nth_child_of_selector 28/28, selector_hardening 42/42, structural_pseudo_class 114/114 on both; simple_web_renderer 106/123, `_coverage_spec` 37/39 and module_split 1/3 fail the same names on both (0 new); combo matrix 979 cells, 88 mismatching on both, identical id set.

## 2026-11-17 — slight vertical hinting (Chrome FreeType autohinter, y only)

Glyph residual was ~75% of css-paint. Classified on a probe page (16 px sans, 16 px serif, 13 px sans, black on white, 3 lines, 2,791 mismatching px at tolerance 8 before the fix, heuristic split; scripts were scratch .spl, not committed):

| rank | class | px (base) | share | status |
|------|-------|-----------|-------|--------|
| 1 | vertical metrics: no y hinting (cap 11 rows vs Chrome 12, x-height 8 vs 9, baseline/bottom rows blurred) | 772 | 27.7% of the mismatch | FIXED (`sfnt_glyf.spl`) |
| 2 | horizontal-stem edge snapping (H crossbar, e bar: Chrome puts the TOP edge on a row boundary) | ~1,025 (delta 17-64 after fix) | ~37% | open |
| 3 | low-amplitude coverage / FIR / gamma (delta 9-16; ink 2.9% under Chrome after fix, 8% before) | ~876 | ~31% | open |
| 4 | advance / kerning (per-word ink centroid within +-0.23 px, one word -0.65 px) | <1% | - | none at 16 px |

- **Measured Chrome behaviour.** Liberation Sans 16 px: H is 12 rows (unhinted 11.0), x is 9 rows (8.45), g descender and l ascender land on the same rows as ours after the fix. This is FreeType's latin autohinter in light mode: (1) the y scale is fitted so the x-height is a whole pixel, `fitted = floor(scaled + 40/64)`, with `52/64` for 6..14 ppem (`increase-x-height` defaults to 14); (2) each blue zone (baseline, x-height, cap height, ascender, descender) is snapped to a whole row and the overshoot collapses onto it unless it is >= 1/2 px.
- **Code.** `_lcd_hint_knots` builds piecewise-linear font-y to pixel-y knots from the font's own `x o H O l p g` outlines (cached per font + size in `_lcd_hint_cache`); `sfnt_render_glyph_lcd` warps the outline y with `_hint_commands` and now anchors the raster to the BASELINE (`bearing_y` = floor of the hinted bottom). Before, the bitmap was anchored to the ink bottom and `bearing_y` was `round(min y)`, so a glyph's rows could sit up to half a row off. Unhinted fonts (no `x o H`) keep the old path.
- **Trap — a `[a, b]` literal on the line after a `match` arm parses as an index of the arm.** Bind it (`val extent: [f64] = [...]`) first.
- **Trap — ink count is not a closeness metric.** `web_device_scale_spec` 1x ink went 190 to 186 while Chrome measures 146 on that exact crop (the "199" in the LCD section was a different crop); per-pixel mismatch against Chrome went 114 to 77 of 960. Compare per pixel.
- **Not done.** The grayscale raster (above 48 device px, `sfnt_render_glyph_into`) is not hinted: the 4x `Hg` frame is unchanged (827 of 15,360 px mismatching Chrome). Horizontal-stem edge snapping (rank 2) needs edge detection and stem placement, not a blue-zone warp.
- **Superseded 2026-11-17 (see the "8 px (and 6 px) text" entry at the end): the cause was the x-height round-up, not pen phase.** Earlier note: `simple_web_renderer_spec` "uses explicit line-height for wrapped text layout" pins the darkest ink px (`0xFF352A44` x 2). Hinting now gives the 8 px caps Chrome's 6 rows, but that pin is a pen-phase statistic (Chrome's L stem sits about half a pixel right of ours): text-box mismatch 711 to 709 px, sum of abs delta +1.3%, darkest px `0x283151` (Chrome `0x483E5F` x 1). Not strictly closer, so not re-pinned; the spec stays red until the 8 px pen phase is fixed.
- Spec: `test/01_unit/browser_engine/glyph_shape_vertical_hint_chrome159_spec.spl`. Bug record: `doc/08_tracking/bug/web_render_css_paint_residual_2026-11-17.md`.

## 2026-11-17 — CSS opacity groups (saveLayer) match Chrome 159

- **Chrome's rule (fitted, not guessed).** A box with `opacity < 1` and two or more painted items rasterises its subtree into a transparent premultiplied 8-bit layer (children use the solid rule), then restores it with paint alpha `A = round(opacity*255)` through SkBlendARGB32: `sc = A+1`, `p = 0xFFFF - La*sc`, `ds = (p + (p>>8)) >> 8`, `out = (L*sc + D*ds) >> 8` on every channel. Fit: 601884/604800 (single level) and 602574/604800 (nested, 2-decimal opacities) channels; a no-group control page is 604800/604800. Rejected: NEON lowp `div255r`, `S32A_Blend`, 2-term truncation, float.
- **Tile seams are Chrome's, not the rule's.** Every miss sits in a few device columns just left of x = 256*k (k >= 2), +-1 (rarely 2), only on group pages, and the runs stay at the same device x when the content moves 16 px. Pin cells inside one 256-device-px tile; a full-frame row across a seam asserts max deviation <= 2 (`opacity_group_chrome159_spec`).
- **Code.** The math lives only in `engine2d/css_opacity_group.spl` (alpha mapping, pixel restore, region restore, surface-id prefix `html-opacity-group-`). `engine2d_composite_region_milli` is untouched (its 930 -> 117 oracle is Simple-internal).
  - Draw IR: `_simple_web_opacity_root_bounds` gives each opacity root a surface rect = union of its commands clipped to the viewport. A root with an untranslatable command (glyph runs, points, fractional/affine geometry, paint transforms, CSS background images) or a member with box-shadow/outline (halo outside the command rect) keeps a viewport surface — but only a SINGLE such root is admitted; on a page with two or more roots one such root turns surfaces off for the whole page (base behaviour: flat, no opacity). >= 2 painted commands name the surface as a group; `draw_ir_adv` routes it to `Engine2D.draw_ir_composite_readback_css_group` (region readback + .spl restore + opaque `draw_image`, all backends, so Vulkan == cpu_simd). A box's border and outline ride its background command but count as items of their own (once per owner), matching the raster. One painted item keeps the old single-item surface.
  - Vulkan: `Engine2D.draw_ir_composite_device_css_group` restores the layer straight from the shared offscreen's device buffer with `shaders/css_group_restore.comp` (integer twin of `css_opacity_group_composite_pixel`; generated `backend_vulkan_css_group_restore_spirv.spl`, pinned by `scripts/check/check-css-group-restore-spirv-pinned.shs`, regenerated by `scripts/tool/gen-css-group-restore-spirv.shs`). It is submitted on its own after a flush, because the layer buffer belongs to another backend and must not enter the pending-source release list. Clip, mask or a host fallback on either side declines to the readback restore. Counter: `vulkan_device_css_group_restore_count`.
- **Trap: Vulkan region readback is a whole-frame read.** `read_pixels_region` on Vulkan inherits the RenderBackend default (full-frame read + host crop) and, without `SIMPLE_VK_READBACK=native`, the read is an interpreted per-pixel unpack (~5 us/px). The first group restore spent 713 ms of ~900 ms per 140x60 group there (600x200 frame); never read the destination back for a per-element composite on Vulkan.
  - Raster: `paint()` is now a front end over `_paint_passes`. Admitted groups are painted with their members hidden, then each group is painted alone into a bounded layer (coordinates shifted, root opacity forced to 100) and restored after the passes — Chrome's order for a z-auto stacking context relative to in-flow content. Ops are counted like Chrome (bg + border on one box = 2 ops = a group: Chrome paints `ff7e7e`, not the folded `ff7f7f`). Not admitted: nested groups, iframes, widget pages, html/body roots, a group overlapped by a positioned box that paints above it (later in tree order or z > 0), and any member the transparent layer cannot hold exactly (shadow, gradient, image, form control, translucent colour, text without an opaque root background) — the raster blenders treat a transparent destination as opaque black.
- **Trap: multi-root pages lost their opacity entirely.** Before this, two or more opacity roots that were not `overflow:hidden` and equal-sized failed admission and painted FLAT at full opacity on cpu_simd/Vulkan; the raster painted group children unfaded. A group page at base is wrong by tens of levels, not by one.
- **Follow-ups.** Multi-root Draw IR pages where any root holds text, a shadow or an outline still paint flat on cpu_simd/Vulkan (needs per-root text translation and halo padding). Nested groups: done, see the nested-group entry below. Translucent children on the raster: a translucent child over a transparent layer pixel gets alpha 255 (measured `166975` vs Chrome `1e7b9d`); cpu_simd/Vulkan match Chrome on that probe. Vulkan cost is now ~19 ms per 140x60 group (offscreen create 1 ms, render 15 ms, device restore 2-5 ms).

## 2026-11-17 — Chrome 159 source-over rule measured; blend fix BLOCKED on native kernels (red rows only)

- **Two Skia rules, both fitted exactly** (arm64 software raster; `--disable-gpu` output is byte-identical):
  - Solid colour fill (rgba background, `opacity` folded into the paint alpha, alpha `= round(css * 255)`): `round(s*a/255) + ((d*(256-a)) >> 8)` (SkPMSrcOver). Fits 6096/6096 single-layer, 3072/3072 two-layer, 1059/1059 `opacity`, 594/594 decimal-alpha channels, plus 2032 + 2032 channels with the source and destination terms isolated.
  - Shader/image composite (gradient layers, `<img>`): `round(s*a/255) + div255r(d*(255-a))`, where `div255r(v) = (v + 128 + ((v + 128) >> 8)) >> 8` (raster pipeline lowp, NEON exact divide). Fits 12288/12288 channels of a translucent pixelated PNG over an opaque one. The solid rule fits only 8659 of those, so do not use one function for both.
- **Base lanes:**
  - cpu_simd and Vulkan truncate (`(s*a + d*(255-a)) / 255`).
  - The raster's `composite_over_base` rounds the ideal; its percent `blend_opacity` gives `#ff8080` where Chrome gives `#ff7f7f`.
- **Blocker, partial (measured with temporary `color.spl` edits, reverted):**
  - **Solid fills are blocked.** With the solid rule in `blend`, the six cells did not move on cpu_simd or Vulkan (`4c 05 ff8080 b2`). On a NEON/AVX2 host the unclipped translucent rect spans run in the seed's Rust kernel (`rt_engine2d_simd_blend_const_span_u32` -> `blend_pixel`, `runtime/src/value/engine2d_simd_ops.rs`; interpreter twin `engine2d_blend_pixel_u32`). Vulkan reads back the same truncated value, so Vulkan solid fills are composited by the CPU rule, not by lavapipe float blending (which would give `06` / `4d`). The raster's `opacity` spans use `rt_engine2d_blend_const_span_pct_u32` (Rust).
  - **Gradient-layer composites are not blocked.** They do reach `.spl` `blend` on cpu_simd: 4471 / 4798 of 20,480 px moved on S1 / S2, with deviations identical to the raster.
  - **Why `blend` cannot simply change:** `blend` is also the clipped solid-fill path (`sw_set_pixel_blend`). Changing it alone splits clipped from unclipped solid fills, and the raster from cpu_simd (`web_device_scale_spec` pins `gstack_mismatches == 0`).
  - **Perf of routing:** sending the spans to the `.spl` scalar loop costs about 62 µs/px in the interpreter (5089 ms vs 0-1 ms native for 81,920 px). The Rust kernels plus a seed redeploy are the owner's call.
- **`opacity` group (saveLayer, >1 child): superseded by the opacity-group entry above (#9986, SkBlendARGB32 restore).** Original note: No two-term 8-bit candidate fits: best `round(S*a/255) + d*(255-a)//255` at 1060/1524, float ideal 750/1524. The bias is -0.5..-1 vs ideal. A single solid child folds into the solid rule (1059/1059).
- **Feasibility (temporary `.spl` experiment on the raster, reverted):** with the shader rule, full-frame max deviation on the #9970 stacks S1/S2 drops from 3 (4 / 7 px) to 2 (0 px). With the solid rule it is still 3 (1 / 2 px).
- **Red rows:** `test/01_unit/browser_engine/translucent_blend_chrome159_spec.spl` (0/5 at base).
  - Six cells on cpu_simd, raster and Vulkan.
  - Full-frame S1/S2 at k=4 against the Chrome PNGs in `test/fixtures/browser_engine/blend_chrome159/`.

## 2026-11-17 — Chrome 159 source-over implemented on every lane (supersedes "BLOCKED" above)

- **Rules (one each, shared):** `color.spl` `_blend_rule(src, dst, solid)`; `blend` = image rule, `blend_solid` = solid rule. Twins: C `engine2d_blend_u32(s, d, solid)` (`runtime_simd_dispatch.c`), Rust `blend_pixel(s, d, solid)` (`engine2d_simd_ops.rs`) and `engine2d_blend_pixel_u32` (`interpreter_extern/simd.rs`), oracle `oracle_src_over_chrome`, GLSL blit (`_glsl_blit`, mode 1 image, new mode 2 solid), MSL `blend_rule` (`blend_src_over` = solid, `blend_src_over_image`). Translucent dst: straight src-over with every division rounded (`dw = (da*(255-sa)+127)/255`, channels `+oa/2`).
- **Which rule where:** solid fills (rect, circle, rounded rect, triangle, gradient-rect rows via `draw_rect_filled`, `buf_set_pixel_blend`, const spans, percent `opacity`) = solid; image/layer composites (`draw_image_blend`, blend_row/blend_span, gradient-layer stacks, raster typed-linear gradient rows) = image. Opacity scale rounds: `ea = (a*milli + 500)/1000`, percent `a = (pct*255 + 50)/100` (Chrome `round(css*255)`; `ff7f7f` needs alpha 128).
- **Kept on the old truncating rule, deliberately:** the coverage MASK (`oracle_mask_src_over`, C `rt_engine2d_blend_mask_span_u32`, `simd_isa_mask_src_over`) — no Chrome grayscale-coverage measurement exists (the LCD lane only measured LCD16), so text pixels stay as they were; the glass material (`_glass_blend_over`, MSL `glass_blend_over`, `glass_material.comp`) — WM surface with no Chrome equivalent.
- **SIMD kept:** NEON/SSE2/AVX2/RVV bodies compute both rules in 16-bit lanes (exact: products <= 65280), select sa==255/0 lanes, and send translucent-dst lanes to the scalar rule (`engine2d_blend_lanes`). NEON proof: `engine2d_simd_span_test.c` sweeps 3,559,424 px per kernel (every sa x 4096 random dst, 1/8 translucent) against the scalar rule; two hand mutations of the NEON body make it fail (rc 12/14). x86/RVV are compile-only on this host (`-fsyntax-only` + `-O2` cross objects).
- **Trap — percent quantisation:** the raster typed-linear row painter passed the gradient stop alpha as a percent (16 -> 6% -> 15), which the old percent formula happened to absorb; with the solid rule it moved the Aetheric pin off Chrome's `#575758`. Gradient rows now pass `image_alpha255` to `fb_rounded_rect_row_span_opacity_clip` and composite with the image rule (`fb_blend_image_row`, native blend_span on a row copy).
- **With the opacity group (#9986):** the restore keeps its own SkBlendARGB32 math (`css_opacity_group.spl`, no double rounding: alpha8 = round(milli*255/1000) once); layer children paint through Engine2D/raster fills, i.e. the solid rule implemented here. A single painted item takes the fold path (`engine2d_composite_region_milli`: rounded alpha + image rule) and gives Chrome's `#ff7f7f`.
- **Trap — seed carries the rule:** interpreter runs take blend_const_span/blend_span/pct from the SEED's Rust kernels, so head lib on the old seed still truncates those spans. A rebuilt seed (`~/.cache/cargo-target-webrender-blend`) also rejects importing private `sfnt_render_glyph_lcd` / `gradient_corner_dir_q16` (23 failing rows, 21 of them new against the reference seed; identical with base lib + rebuilt seed, so visibility debt, not blend).
- **Perf (NEON, aarch64 host, `-O2` C bench, 4096 px x 2000 reps, best of 5, ns/px base -> head):** blend_into 5.06 -> 0.77, boxed span 2.98 -> 0.88, boxed const 3.64 -> 0.68, pct 0.90 -> 0.68 (base scalar bodies are slower than the vector rule).
- **Sweep (48 blend-adjacent specs, failing-name diff vs base lib on the reference seed `cargo-target-webrender-vk`):** head lib + rebuilt seed: 0 new blend failures, 21 new names all the private-import rejection above, 6 fixed (5 red rows + embedded `opacity_milli=500`). Head lib + REFERENCE seed: 41 new names, every one a native-span vs `.spl`-rule parity row (the old seed's Rust spans still truncate) — so this change needs the seed redeploy to land green.

## 2026-11-17 — Gradient layers evaluated on the Vulkan device

- **Path:** `Engine2D.draw_radial_gradient_ellipse` / `draw_linear_gradient_line` -> (Vulkan primitive target, same precedence as `draw_image_blend`) `radial_gradient_device_tables` / `linear_gradient_device_tables` (`backend_emu`) -> `VulkanBackend.draw_gradient_layer_device` -> `shaders/gradient_layer.comp` (blob `backend_vulkan_gradient_layer_spirv.spl`, pin `scripts/check/check-gradient-layer-spirv-pinned.shs`, regen `scripts/tool/gen-gradient-layer-spirv.shs`). Any decline (empty tables, no pipeline, mask, buffer) falls back to the host evaluator + `draw_image_blend`, unchanged. Typed single linear layers (`emu_draw_linear_gradient_stops`) do not take this path.
- **Upload:** binding-1 tail = header (t_max, past-end colour, linear divisor, linear shift) + the host's own 1025-entry stop ramp + O(w + h) geometry terms. Radial: per-column u / per-row v (the host's clamped t16 axis values, `_emu_radial_axis_t16`, shared with the host evaluator). Linear: the projection split into per-column and per-row i64 terms whose sum is the host's `proj` exactly. Same 2-binding layout as `shadow_rect.comp` (the seed fixes bindings 0..2; no new binding).
- **Bit-exactness trap:** the seed's interpreter Vulkan device (`interpreter_extern/gpu.rs`) enables NO `VkPhysicalDeviceFeatures`, so `shaderInt64` is off and GLSL int64 is undefined. The kernel is 32-bit only: `(hi, lo)` uint pairs via `umulExtended` / `uaddCarry`, isqrt = float seed + exact integer correction (floor isqrt is unique, so it equals the host's seeded Newton), linear t = restoring 64/32 division after a `t_max * D` range check. The host declines when t_max > 4,000,000, len2 >= 2^48, or |proj| could reach 2^46. Proven bit-exact: device == `radial_gradient_pixels` / `linear_gradient_pixels` + the Chrome rule on translucent radial (t_max > 1), short-line (len2 < 2^32) and long-line linear layers (`backend_vulkan_device_gradient_spec`).
- **Composite:** Chrome's layer rule `round(s*a/255) + div255r(d*(255-a))` in ONE GLSL function, `chrome_layer_src_over`. Since #9993 (blend rounding, `a44733b2237`) the host image `blend` uses the same rule, and `backend_vulkan_device_glass_blur_spec`'s stack row (S1 / S2 / S3, previously 11,880 / 10,944 / 11,437 px off by exactly 1 level) passes unedited — but only on the rebuilt seed `cargo-target-webrender-blend` (sha256 `119feb0f865390b5...`); the older `cargo-target-webrender-vk` seed still carries truncating span kernels. Destination alpha < 255 (outside the rule): host straight-alpha src-over with rounded divides; vs cpu_simd 0 px over transparent, max 2 levels over a 50% destination.
- **Counters:** `vulkan_device_gradient_count()` (backend_vulkan, in the material census) rises per device layer; `engine2d_host_gradient_eval_count()` (engine) counts host evaluations and must stay put on Vulkan.
- **Declines (fail closed, host evaluator paints the same pixels):** a set mask (the kernel has no mask input) and geometry past the 32-bit kernel's range (`*_device_tables` return `[]`: t_max > 4,000,000, linear len2 >= 2^48 or projection >= 2^46). A clip is NOT a decline: `_finish_image_composite` honours it on the device. Rows in `backend_vulkan_device_gradient_spec` (masked, out-of-range linear, clipped), each shown red by removing its guard.
- **Trap — the blend seed rejects private imports in `run`:** on `cargo-target-webrender-blend` a hybrid `simple run` of a page dies (observed at base and head) on `private fn gradient_corner_dir_q16 ... is not visible` (and 2 more); `SIMPLE_EXECUTION_MODE=interpreter` runs. Same root as the 21 known private-import spec failures.
- **Perf (lavapipe, interpreter mode, blend seed, median of 3 processes x 3 renders):** `10-radial-gradient.html` 640x480 Vulkan steady render 4966 -> 1629 ms, process 15.91 -> 6.67 s, max RSS 739 -> 731 MB; cpu_simd shares the refactored table-driven host evaluator (`_emu_radial_axis_t16`): 7645 -> 7510 ms (-1.8%, base spread 7622-7651 ms, so outside run-to-run noise), 25.4 -> 25.6 s process, RSS flat at 669 MB. Numbers and identity in the bug file.

## 2026-11-17 — form-control sizing follows Chrome 159 ("all same as chrome")

Follow-up to the four 2026-11-16 behaviours. Each item has a `*_chrome159_spec.spl` with a lavapipe Vulkan device-readback row.

- **Authored checkbox/radio size, `type=image`, `<select>` border-box** (`form_control_authored_size_chrome159_spec`). Layout (`..._layout_engine.spl`, form-control branch) uses `css_outer_width/height` of an authored size and keeps 13 only for auto. Paint (`fb_input_accent_control_clip` and `_html_draw_ir_checkable_commands`) draws a square of side min(w,h) centred in the border box; Chrome 159 inks a 40x16 checkbox at (4,3) as columns 16..31, rows 3..18. A 13x13 box paints exactly as before. The UA decls (`form_control_ua_box_decls`) give `image` no border and add `box-sizing:border-box` to `<select>`. `<textarea>` stays content-box. **Trap — moving one control's height moves every later y in the fixture.** Pin x,y and the size together, from the same Chrome page.
- **Trap — an oracle page without `<!DOCTYPE html>` is QUIRKS mode (adopted 2026-11-17).** In quirks mode Chrome 159 makes `<textarea>` and text/password/email `<input>` border-box. In standards mode a `width:40px;height:16px;padding:2px` textarea is 46x22 and text/password/email are 48x24 content-box; search, button, submit, reset, checkbox, radio and select stay border-box. The abandoned lane pinned quirks values, and its textarea border-box broke `line_strut_baseline_chrome159_spec` AC-8 (Chrome standards: 106x46 textarea). This renderer has no quirks path, so start every oracle page with the doctype and pin standards values. Open: #9859 made text/password/email border-box from a quirks-mode reading, and `input_ua_box_sizing_chrome159_spec` still pins those rows on a doctype-less PAGE. See the bug record.
- **Glyph lookup by text uses codepoints** (`glyph_lookup_codepoint_chrome159_spec`). `glyph_index_for_char` / `glyph_rows_for_char` / `_glyph_charset_index_of` in `common/ui/glyph_bitmap_5x7.spl` now decode the one codepoint with `text_codepoints` (bounded by `byte_len() <= 4`) instead of gating on `ch.len() == 1`. **Trap — on the current seed `text.len()` counts CODEPOINTS** (`"•".len() == 1`, `byte_len() == 3`, measured 2026-11-17), so the old gate did not misfire there and the spec is 4/4 on base too; it is a guard for the owner-approved byte-unit `len()` (text slice units = bytes), under which the gate sends `•` to the unknown box. Do not cite "len() counts bytes" as current seed behaviour.
- **Password disc advance** (`input_password_mask_chrome159_spec` AC-6). `input_text_glyph_advance(nd, st)` (`..._paint_raster.spl`) is the ONE advance for an input value: the face's U+2022 advance (`resolve_font_metrics_with_language` at 10x size, rounded; 8px Arial 2.80 -> 3) for a masked password, else `style_text_advance`. All four consumers take it: the raster walk, `input_text_paint_plan` measured width, `input_text_visual_map` (carets) and the overlay plan. **Trap — the Engine2D page frame does NOT reuse the CPU raster for text:** it executes the Draw IR `_value` text command with `eng.draw_text` at the cell advance, so changing only the raster broke "Engine2D == software". The producer now adds `bitmap-glyph-advance` to that command when the advance differs from the cell, and `_engine2d_draw_ir_bitmap_text` (`engine2d/draw_ir_adv.spl`) steps each codepoint by it. Chrome's three 8px discs ink 3..10; the engine inks 4..12 (the disc cell `01110` starts at cell column 1).

## 2026-11-17 — horizontal-stem edge snapping (FreeType light autohinter, y)

- **Measured Chrome rule (Chrome 159, Liberation Sans/Serif, 12-24 px, H/e/A/digits grid, per-row coverage vs Simple):** stem WIDTH is not adjusted (light mode): thickness stays the scaled outline width (H bar 1.31 px at 16, A 1.22, e 1.03). Only position is fitted: stems of 1..1.5 px put their centre on k+26/64 (H16 bar = 5.75..7.06 px above baseline = one full row + a quarter row), <=1 px on k+1/2, >=1.5 px an edge on a row boundary (H20 bottom 6.40 / top 8.0; H24 8.0..9.875). A stem edge on a blue zone keeps the zone fit and its partner follows at natural width. e's bar anchors on the baseline overshoot (shift +0.16 px).
- **Trap — Chrome coverage is quarter-row quantised** (Skia 4x supersampling): bar rows read 0 / bfbfbf (0.25) / 77 (0.53) / 37 (0.78). Row coverage cannot tell edge rules apart within 1/8 px; compare sample counts, not "thickness".
- **Code (`sfnt_glyf.spl`):** `_hstem_segments/_hstem_pairs` (mutual nearest opposite-direction near-horizontal line runs, incl. the CLOSE edge, |dy|*14<=|dx|), `_hstem_knots` (per-glyph knots merged into the cached size knots, 26.6 integer FreeType arithmetic), wired in `sfnt_render_glyph_lcd`. Never stored in `_lcd_hint_cache`. Also: the x-height fit ratio now uses FreeType's rounded 26.6 values, and `_lcd_accumulate_row` takes Skia's tie rule (sample on an edge: top excluded, bottom included).
- **Not done:** round (curve) extrema are not stems; diagonal-stem points (7, 4 legs) only get linear interpolation (7 at 12/14/18 px 1-2 px worse); Simple's 4 row samples cannot give Chrome's exact thin-bar coverage (serif H16 0x3f vs 0x37).
- Probe (9 configs x 15 glyphs, delta>24 px): 3685 -> 3079 mismatching (-16.4%); H 132->36, A 219->106, 4 284->90, e 311->243. Catalog 1x: overview 1.29, html 4.68, css-layout 3.12, css-paint 3.67, forms-media 4.04, animation 3.59, evidence 0.77, tab-bar 0.42.
- Spec: `test/01_unit/browser_engine/glyph_hstem_snap_chrome159_spec.spl` (3 cases, red 0/3 on base). Re-pin: `simple_web_renderer_spec` 8 px darkest ink 0xFF283151 x3 -> 0xFF1B2A4B x1 (Chrome 0xFF4B3E5A x1); whole-image mismatch vs Chrome 419 -> 412 px, summed delta 52,265 -> 50,769.
- **Unconfirmed observation:** one early probe (a grid of `<div style="position:absolute;...line-height:24px">` glyphs, 320x100 page, seed cargo-target-webrender-vk 2026-11-14) showed Simple text 4 rows below Chrome, and the same grid as `<p>` did not. A later lane could not reproduce it on 16 minimal variants, and my first run may have compared against a stale PPM (the render had hit the 10 s watchdog). Treat it as unconfirmed, not a bug.

## 2026-11-17 — percent vertical margins resolve against the containing WIDTH

- **Rule (CSS 2.2 8.3, Chrome 159):** `margin-top` / `margin-bottom` / `margin` / `margin-block` percentages are of the containing block's content WIDTH (never height), floored to the 1/64 px LayoutUnit, and then ride the fractional block cursor like the author em margins (#10008 / #9951). Before: `2.5%` parsed as 2-3 px and no width was consulted.
- **Encoding:** a non-negative `N%` / `N.M%` is stored as a NEGATIVE `Style.margin_t_milli` / `margin_b_milli` = -(percent x 1000) (`_decl_vertical_margin_percent_x1000`, called first in `_decl_vertical_margin_milli`, decl_apply). Every parse site already routes through `_decl_vertical_margin_milli` (margin shorthand, `margin-block`, `-block-start/-end`, `margin-top/-bottom`, the `declarations.spl` fast path), so no parse site changed. The whole-px `margin_t`/`margin_b` keep their legacy value for px-only readers (flex/grid/float/inline-baseline paths still see the old whole-px guess for a percent).
- **Resolution:** `block_margin_milli(st, top, viewport_h, containing_w)` (layout_foundation) turns a negative milli into `floor_1/64(containing_w * pct / 100)`. The four block-flow callers in `layout_with_style_flow` pass the parent's content width `iw`; the `<body>` self-margin sites pass `viewport_w` (the html content width). Flex, grid, float and inline-baseline readers of vertical margins are NOT percent-aware yet (they read the legacy whole px).
- **Trap — percent margin escapes through a padding-less parent:** a child's top margin collapses through a parent with no padding/border, so the box that moves is the PARENT; its `getBoundingClientRect().y` is the one to compare. Give the oracle container `padding-top:1px`.
- Chrome oracle (headless `--dump-dom` + inline script, `.w{padding-top:1px;height:160px}` containers of width 300/333/450): `margin-top:2.5%` y = 8.5 / 170.3125 / 334.25; `margin:3% 0` second block 27.5 / 190.296875 / 357.75; `margin-block:1.5%` third 46.5 / 210.28125 / 381.25; nested `.in{width:200px;margin-top:3%}` in a 400 px content box + `margin-top:5%` child = 507.
- Spec: `test/01_unit/browser_engine/percent_vertical_margin_chrome159_spec.spl` (11 cases, red 0/11 on base, green 11/11).
- Catalog 1x: animation 3.59 -> 3.52 (row lowered), every other page unchanged (overview 1.29, html 4.68, css-layout 3.12, css-paint 3.67, forms-media 4.04, evidence 0.77, tab-bar 0.42). css-layout simple_ms 65.8 s (base) vs 62.2 s (head), noise. Regression: simple_web_renderer 123, browser_renderer 131, box_geometry 68, round4 53, block-fractional 8, author-fractional 10, line-strut 8, margin/abs/flex chrome159 specs and web_device_scale all green, 0 failing names.

## 2026-11-17 — Per-layer background size / repeat / position for gradient lists

- **Representation:** no new Style fields. `decl_apply` rewrites a gradient list so every image layer carries its own shorthand tail, `<fn>(...) <pos> / <size> <repeat>`. The entry of each longhand list is taken cyclically, else the layer's authored tail (`gradient_layer_list_apply_longhands`). Painters read the tails (`background_gradient_layers` -> tile 0 rect in Q10 px plus repeat axes). All-default lists (size `auto`/`100%`/`cover`/`contain`, no px offset, any repeat) stay byte-identical, so the typed paths are unchanged.
- **Tiles:** `engine2d/gradient_tiles.spl` `gradient_tile_spans` is the ONE pixel-centre tile cutter (raster + Draw IR).
  - Raster: `gradient_layer_tiled_pixels` evaluates whole-pixel tiles once and copies them.
  - Draw IR: `background-gradient-layer-tiles` (scaled) + `background-gradient-layer-repeat` (unscaled), emitted only when a tile fails to cover the painting area. `draw_ir_adv` makes one Engine2D gradient call per tile, so the Vulkan kernel (#10006) sees each tile, or declines.
  - Spec: `test/01_unit/browser_engine/background_layer_tiling_chrome159_spec.spl`.
- **Chrome facts (k=4):**
  - Gradients re-evaluate per tile.
  - `auto` / `cover` / `contain` on a gradient = the positioning area; one-value size = height `auto` = area height.
  - Default repeat tiles into the border under the border-box clip.
  - A fractional tile edge BLENDS the straddling pixel (open): keep pinned tiles on whole device px.
- **Trap — typed path dither:** a single tail-less gradient with `no-repeat` must stay on the typed path (`gradient_layer_list_apply_longhands` returns ""). The layer path has no ordered dither, so rerouting it moved `browser_renderer_spec`'s Chrome-pinned no-repeat rows by 1 LSB.
- **Trap — the spec helper's div vs frame size:** a bordered page's frame (48x40) is not its div (40x32). Passing the frame size as the div size made a correct render look like a 7-channel miss.
- **Trap — stdlib from scratch:** `simple run <scratch>.spl` cannot resolve `std.*` ("resolves from the project stdlib roots only"). Put probes in a temporary `test/` spec inside the worktree, and dump frames with `std.sffi.io.file_write_text`; failure messages are truncated.
- **Fail-closed (colour only):** `space`, `round`, 3/4-value positions, tail boxes / `fixed` / colours inside an image layer, a radial with a px/em radius on a fractional-size tile, and any layer above `BACKGROUND_GRADIENT_TILE_CAP` (1,024 tiles, `(area/tile+2)` per repeating axis) so a sub-pixel size cannot issue unbounded per-tile work.
- **Perf (640x480 page, two tiled layers: 40x40 linear + 64x48 radial at 10px 10px = 313 tiles; `simple test` process wall, median of 3, `/usr/bin/time -v` under `systemd-run MemoryMax=8G`, blend seed sha256 119feb0f865390b5... (60799992 2026-11-17 16:01:56.6), host load ~13-15):**
  - cpu_simd: base 16.0 s (colour only, fail-closed), head 64.2 s; an untiled head twin (same two layers, no size) 52.4 s. Tiling overhead is +11.8 s (+23%): one host LUT plus one evaluation per tile.
  - Vulkan (lavapipe): base 13.4 s, head 29.4 s, untiled twin 14.5 s. Tiling overhead is +14.9 s (~2x): one device dispatch per tile, ~48 ms each.
  - Max RSS 0.95-1.0 GB on every lane, base and head (one ~0.24 GB run in most triples).
  - Follow-up (perf, filed here): evaluate a whole tile grid in ONE Vulkan dispatch (tile-local coordinates in `gradient_layer.comp`), and reuse one host tile on cpu_simd when tiles are pixel-aligned.
## 2026-11-17 — html catalog page classified; `<a>` needs href for the UA link style

- **Classification (32,034 px = 4.68%, full table in `doc/08_tracking/bug/web_render_html_page_residual_2026-11-17.md`):** glyph residual ~67%, one-row drift below the flex `<article><header>` 24.5% (Chrome header 97.52 px high, Simple 98, article start rounded to 121 vs 120.81), fractional h3 18.72 px ~7.5%, card corner AA 0.25%, `<a>` link style 0.43%.
- **Fixed:** `tag_defaults` painted every `<a>` blue + underlined; Chrome's `a:-webkit-any-link` needs `href` (empty `href=""` counts). The style pass in `core.spl` restores the inherited `fg` / underline for an `<a>` without `HNODE_ATTR_HREF_BIT`. Spec `anchor_without_href_chrome159_spec` (red 2/4 on base). html 4.68 -> 4.66; the catalog feature list holds hundreds of `<a>` examples but only one is inside the 760 px viewport, so the page gain is small.
- **Trap (both halves now landed, see "containers carry a fractional start y down") — the drift needs BOTH known limits fixed.** A fractional flex-container height alone gives 121 + 97.52 = 218.52 -> 219, Chrome 218.33 -> 218. The container's start fraction (120.81) must reach its children as well. Do not land one half.
- **Trap — `tag_defaults` sees only the tag.** Anything in Chrome's UA sheet keyed on an attribute (`a[href]`, form `type`) is applied in the `core.spl` style pass, ahead of author declarations, using `nd.attr_mask` hot bits.
- **Method note:** the scratch tools (band histogram, dy-credit, pixel probe) are `.spl` scripts run with `SIMPLE_EXECUTION_MODE=interpreter` from the repo root (imports resolve from the cwd); `cli_get_args()` includes the script path as `args[0]`.


## 2026-11-17 — Nested CSS opacity groups match Chrome 159 (raster, cpu_simd, Vulkan)

- **Chrome's rule:** every level is a layer. An inner group restores into its parent's transparent premultiplied layer with the same SkBlendARGB32 rule, in tree order. Nothing is folded, even when an outer group's only item is the inner group: `0.5{0.5{red,green}}` over gray gives `a06060`/`60a060`. A premultiplied model reproduced all 37 sampled cells before any code was written. A straight-alpha layer is safe: `premul(unpremul(P,A),A) == P` for every `0 <= P <= A <= 255` (exhaustive).
- **Draw IR producer** (`simple_web_html_layout_renderer.spl`):
  - `_simple_web_fractional_opacity_command_roots` returns `root_parent`. A root may nest up to level 2 (`_SIMPLE_WEB_OPACITY_NEST_MAX_LEVEL`), because the executor's `ENGINE2D_DRAW_IR_EMBED_MAX_DEPTH` is 3; deeper nesting turns surfaces off.
  - No root may be re-entered after its subtree's run closed.
  - Bounds fold each command into its root and every ancestor. A root that holds or is a nested root is always a group (`bounds.group`).
  - There is one batch per top-level root. A nested command is moved into its innermost layer and tagged `css-opacity-group-nest` = `root,x,y,w,h,milli` per level, outermost first, each rect relative to its parent layer.
  - Only top-level layers count toward the one-viewport surface budget; every level must be translatable.
- **Executor** (`draw_ir_adv.spl`): `_engine2d_draw_ir_render_css_group_layer` cuts a group layer's commands into runs by nest entry `depth`. A plain run paints into the layer; a nested run becomes a group batch rendered through `_engine2d_draw_ir_render_batch_embedded` at `depth + 1` (fresh offscreen, restore into the parent layer). On Vulkan the device kernel restores into a translucent parent layer too: `css_group_restore.comp` already has the `da < 255` branch, so no shader change was needed. Measured: 18 device restores (8 top-level + 10 nested), no fallback.
- **Trap: device scale.** `draw_ir_composition_at_device_scale` must scale the nest prop's x/y/w/h (`_dir_scale_opacity_nest`). Without it, k=4 drew inner layers at 1x offsets (worst error 104 levels).
- **Raster** (`paint_raster.spl`): `_raster_layer_passes` paints a group's layer. If the layer holds nested groups, it holds back the nested groups plus every positioned box after a nested group that overlaps it ("late" subtrees). It paints the rest, then interleaves the nested restores (`_raster_restore_group`, recursive) and the late subtrees in tree order. Inside a layer, one painted item is already a nested layer (`min_painted` 1). A group whose subtree mixes nested roots with text or z-index stays on the per-element path.
- **Pins** (`opacity_group_chrome159_spec`): 37 Chrome cells × raster, cpu_simd and Vulkan, including 3 levels, overlapping sibling inner groups and a box after an inner group that overlaps it. The k=4 full frame of 3 blocks is pinned exactly (dev 0): this page has no tile-seam deviation in Chrome.

## 2026-11-17 — Raster opacity groups with translucent, shadow and gradient members (two-pass layer)

- **Mechanism.** The raster blenders ignore destination alpha and write 255. A layer with non-opaque members is therefore painted twice, both times with the members' positions intact:
  - **B** over opaque black. Its colour channels are exactly Chrome's premultiplied layer colour, for every Chrome rule (solid, image, coverage).
  - **W** over opaque white.
  - Layer alpha = `255 - (W - B)` (green channel), and colour = B divided back out (`_raster_group_layer_from_passes`).
  - Opaque-only layers keep the single zero-initialised pass. The 12-group page does not change.
- **Exact only for disjoint non-opaque paint.** Each rule's white-backdrop term is exactly `255 - a`, so alpha is exact for one non-opaque paint per not-yet-opaque pixel, plus any number of opaque paints. A model checked this: 40000/40000 random restricted sequences exact; unrestricted, 12% are off by ±1 after the restore.
  - Admission (`_raster_group_node_translucent_items`): a layer's non-opaque paint rects (shadow extent, translucent bg/border/outline, non-opaque gradient or image layer, img) must be pairwise disjoint, at most one per node.
  - A two-pass layer may not hold nested groups.
  - Otherwise the group stays on the per-element path. Open: two translucent boxes overlapping (Chrome `E3D994`) and image plus translucent black (`9A9FBC`). The general fix is a white-forced alpha pass at every raster pixel-write site.
- **Trap: B must start opaque black, not 0.** Gradient layers go through Engine2D `blend`, which honours a transparent destination and leaves straight colour (measured `1ca569` vs Chrome `24b05e`).
- **Trap: shadow extent.** The tile pad `_paint_shadow_pad` (+8, symmetric) made a shadow group overlap the next row of cells and fail the overlap rule. `_raster_group_shadow_extent` is directional: offset + spread + 2*blur per edge.
- **Ops now counted like Chrome:** shadow, img and gradient or image layers are paint ops of their own.
- **Gap, not caused here:** the raster lane paints a plain `<img>` only with the widget image class, so image members contribute nothing on the raster. The pin for that pixel is left out.
- **Pins:** `opacity_group_chrome159_spec` row "translucent, shadow, gradient and image members on the CPU raster", 19 exact cells plus the dithered gradient block (Chrome's own `24b05e`/`24b15e`).

## 2026-11-17 — Multi-root opacity pages with shadow, outline and text roots (cpu_simd, Vulkan)
- **Was:** on a page with 2+ opacity roots, every root needs a bounded translated surface. A root with a shadow or outline (halo past the command rect) was marked untranslatable, which declined surfaces for the WHOLE page: every group painted flat (no opacity).
- **Halo** (`_simple_web_opacity_halo`, producer): the root rect grows per side by each outset shadow's offset toward that side + spread + 2*blur, and by outline width + |offset|. A shadow length that is not px returns `[]`, and the root stays untranslatable (declined, as before). Symmetric growth was tried first and overlapped the neighbour cells, which blew the one-viewport admission budget.
- **Text roots:** on this page the text command has no glyph run, so it is translatable. A text root needed only the halo fix, plus the `pub` fix below. A root with a real glyph run (`glyph_run.valid`) is still untranslatable and declines surfaces for the page. That case is open: no pinned page produces one.
- **Group count:** a gradient or image background paints from the style (the command colour is 0), so the producer counts it as a paint item once per owner, like `_raster_group_node_ops`. Without this the group folds, giving ±1.
- **Trap:** small text on cpu_simd and Vulkan needs `sfnt_render_glyph_lcd` to be `pub` (upstream `08486feffd2`, cherry-picked). Without it every text page dies with a semantic error under the seed.
- **Pre-existing, unpinned:** no lane paints an `outline` on a positioned box or this `<img>`. Chrome draws the same 3px 50% shadow as `5F5F5F` on a 10x8 box and as `606060` on an 8x5 box; Simple gives `606060` on both. Engine2D gives +1 green where two translucent paints overlap.
- **Pins:** `opacity_group_chrome159_spec` has 3 rows: `tg_page` and `mr_page` on cpu_simd and Vulkan against Chrome, plus the text root on the multi-root page equals the text root alone (Simple-internal glyph check).


## 2026-11-17 — Coverage lane: sfnt_glyf public API and browser face line metrics
- **Measurement trap:** `simple test <dir> --coverage` does not work on the blend seed. Every spec aborts with "coverage instrumentation wrapper failed to compile ... NEVER run under the requested coverage path". Use name-reference function coverage (`doc/08_tracking/test/web_render_coverage_2026-11-17.md`) as a lower bound only.
- **Pins:** `sfnt_glyf_public_api_spec` (raw-byte oracles: table directory, hmtx advance * size / unitsPerEm). `browser_face_line_metrics_chrome159_spec`: normal line height equals Chrome at 12/16/24/32/48px for serif, sans-serif, monospace; ascent equals Chrome except 48px serif and sans-serif.
- **Gap:** Chrome baseline at 48px is 44 for serif and sans-serif, Simple returns 43 (`browser_face_ascent_descent_px`). Bug: `doc/08_tracking/bug/browser_face_ascent_48px_off_by_one_2026-11-17.md`.
## 2026-11-17 — percent vertical margins in flex, absolute, float and inline-block layout

- **Gap:** #10039 stored a percent vertical margin as a negative `margin_t_milli` / `margin_b_milli` and only the block-flow callers resolved it. The other paths read the whole-px `margin_t` / `margin_b`, which for a percent held the bare number (`margin-top:4%` read as 4 px).
- **Fix:** `vertical_margin_px_in(st, top, viewport_h, containing_w)` (layout_foundation) floors a percent margin to whole px and leaves every other form on `resolve_vertical_margin_px`. `style_with_resolved_percent_margins(st, containing_w, viewport_h)` returns a copy with `margin_t` / `margin_b` resolved and the milli cleared. Applied in `flex_item_percent_style`, the column-flex measure / base / placement styles, `absolute_child_style` and the `absolute_child_y` / static-position callers (containing width = padding box), float margins, inline baseline margins and the `display:contents` child loop.
- **Chrome oracle (300 px containers):** flex row item `margin-top:4%` y 12; abs box in a 200 px + 2x20 padding relative parent `margin-top:5%` y 12 (5% of the 240 px padding box); float `margin:3%` x 9 y 9; inline-block `margin-top:2%` y 6; flex column item `margin-top:4%` y 12, next item y 22.
- **Horizontal percent margins** (`margin-left:5%`) already resolved through `resolve_horizontal_margin_px`; no change.
- **Still open:** grid items (percent of the grid area width, `grid_margin_t` still reads whole px); `vertical-align:top` inline-block ignores `margin-top` even in px (Chrome offsets by it).
- Spec: `test/01_unit/browser_engine/percent_margin_contexts_chrome159_spec.spl` (5 cases, red 0/5 on base, green 5/5).
## 2026-11-17 — Glyph grayscale raster: scanline sweep (perf, byte-identical output)
- **Was:** `_glyf_edge_coverage` tested every outline edge for each of the 16 samples of every pixel (pixels x 16 x edges) and `rasterize_sfnt_glyf` pushed one byte per pixel. Large glyphs (64 device px on the dpr4 catalog) dominated render time.
- **Now:** `_glyf_raster_alpha` (`src/lib/common/encoding/sfnt_glyf.spl`) gathers each sample scanline's edge crossings once, insertion-sorts them and sweeps the 4 sample x positions of each pixel with one pointer; the buffer is preallocated. Same crossing expression, `<=` test and integer winding sum, so every coverage byte is unchanged. Used by `rasterize_sfnt_glyf`, `sfnt_render_glyph_into` and `sfnt_rasterize_glyph_baseline_aligned`.
- **Proof:** Simple PPM sha256 equal on base and head for all 8 catalog pages at 1x and css-layout at 4x. css-layout wall: 1x 62s -> 49s, 4x 324s -> 158s (peak RSS 2.82 GB -> 2.91 GB at 4x).
- **Not changed:** the LCD path (`_lcd_accumulate_row`) is already a per-row crossing sweep; its extra cost is the 3x subpixel columns plus the FIR, not a per-pixel edge scan.

## 2026-11-17 — Gradient polish: length stops, rounded gradient lists, canvas propagation (Chrome 159)

- **Length stops (`px`, `em`):** `parse_gradient_stops_on_line(raw, line_q10, em_px)` (foundation) parses each stop as unset / percent / length (`gradient_stop_token`), resolves lengths to permille of the layer's gradient line (rounded), then runs the CSS fix-up with a separate `placed` flag (a resolved negative position is not "unset"). `parse_gradient_stops(raw)` = line 0, so %-only lists are byte-identical. `background_gradient_layers` resolves per layer AFTER its tile geometry: linear = |end - start| of the line, radial = the gradient ray (`rx`). `em` = the element's `font_size` (passed by all 4 callers). Kernels and the Vulkan shader are untouched: the device tables carry the host LUT, so the stop unit never reaches the shader.
- **Trap — typed paths parse at cascade time** (no box): `gradient_has_length_stop` makes `_background_is_exact_typed_linear_layer` and the three typed-radial branches of `decl_apply` decline, so those gradients take the list path (same move as the `transparent` trap). `gradient_stop_color_text` now strips a length too (`#f00 10px` used to parse as no colour). Negative percentages used to read as positive (`-20%` -> 200); `rem` stays unpositioned (no root font size there).
- **Rounded boxes:** Chrome clips the WHOLE background once (`two.png` == solid fill within 1 level), so per-layer coverage is wrong (two opaque layers compounded the corner alpha, 260 px off the solid fill). Raster `fb_gradient_layers_round_clip` and Draw IR (`elif layered:` in `draw_ir_adv`) build ONE image of the clip rect: box colour, then each layer via `gradient_layer_stack_over` (Engine2D `blend`, transparent start), alpha scaled once by `gradient_pixels_round_clip` (`engine2d/gradient_tiles.spl`, the solid fill's `_emu_corner_cov256` formula), one `draw_image_blend`. Vulkan composites that host image on the device (the kernel has no coverage input). Radii: `background_gradient_clip_shape` (border-box radii minus border/padding insets of the clip box), Draw IR prop `background-gradient-layer-clip-radii` (device-scaled). The typed-nonuniform branch no longer pre-empts a layered box.
- **Chrome corner AA is NOT our formula:** on a flat rounded fill Chrome differs from `_corner_coverage256` by up to 57 levels at partial-coverage pixels (five fitted models — exact area, 4 sub-rows, Skia supersample, distance with radius offset — all leave 34-64). Gradient corners inherit that residue and no new one; pin only fully inside/outside corner pixels.
- **Canvas propagation outside widget mode:** `canvas_gradient_source` = html when it has any background, else body; it must carry a gradient list, a typed radial (raw kept) or a default-geometry typed linear. Positioning area = the html box (Chrome: `body{margin:4px;height:20px}` repeats every 28 CSS px from the canvas top), painting area = `canvas_background_extent`. That node's own box background is suppressed (raster `_paint_passes` pass 1; Draw IR `_html_draw_ir_root_canvas_gradient` zeroes the command colour and re-resolves the layers). Widget mode is untouched.
- Spec: `test/01_unit/browser_engine/gradient_polish_chrome159_spec.spl` (12 rows incl. Vulkan == cpu_simd rows and a device-kernel row for length stops).
- **Full frame vs Chrome (k=4, max per-channel / px > 2):** px/em/radial/tiled length-stop pages max 1-2, 0 px; body propagation pages max 1-2, 0 px; rounded uniform page max 61 at 277 px, all within 1.5 px of a corner arc; per-corner padding-box page raster max 54 (472 px: the raster double-blends a translucent border's square corner), cpu_simd max 131 (1705 px: the Draw IR lane paints a per-corner-radius box's border as a square band). Vulkan == cpu_simd on all 8 pages (0 px).
- **Open:** Chrome rrect corner coverage model. (Re-measured 2026-11-19 on page 6: raster and cpu_simd both 235 px, all at the three rounded corners; the Draw IR per-corner band and the raster double blend are closed.) (`rem` stops: fixed 2026-11-19, rewritten to px at cascade time by `gradient_rem_stops_to_px`; pinned by `gradient_rem_stops_chrome159_spec`.)
## 2026-11-17 — 8 px (and 6 px) text: x-height fits down, not up (`_lcd_hint_knots`)
- **Was:** 8 px sans `l` / `H` / `x` / `d` were 7 / 6 / 5 / 7 rows against Chrome's 5 / 5 / 4 / 5 (+34% ink on the `l`). The earlier "L stem half a pixel off" note was NOT a pen-phase error: pen phases match Chrome to 0.03 px for `l` at 8, 10, 11, 12 px and `H` exactly; the residual was vertical.
- **Cause** (`src/lib/common/encoding/sfnt_glyf.spl`, `_lcd_hint_knots`): the x-height round-up (`increase-x-height`, threshold 52/64 for 6..14 ppem) was applied at every size. Measured rows in Chrome: 10 px rounds up (x-height 6 rows, H 8 rows), but 8 px (and 6 px) fit DOWN (x 4 / 3 rows) as if the 40/64 threshold were used. The round-up is refused when it would grow the em by 1.25 px or more: 10 px = 1.19 px (accepted), 8 px = 1.33, 6 px = 1.46 (refused). 7, 9, 11-14 px are the same either way. The 1.25 boundary is empirical, between 1.19 and 1.33 (FreeType's two-pixel cap over an effective max_height of about 1.6 em).
- **Not caused here:** the spec page in `simple_web_renderer_spec` has no `font-family`: Chrome draws it in Liberation Serif, the engine in the sans face. Whole-page mismatch against Chrome there is dominated by that (412 -> 426 px, 50,769 -> 63,370 summed delta). With `font-family:sans-serif` on both sides the same text goes 318 -> 106 px and 60,346 -> 7,607. Open: default font family should map to serif.
- **Pins:** `small_text_vertical_hint_chrome159_spec` (3 cases, red on base): ink rows l 11..15, H 11..15, x 12..15, d 11..15, p 12..17 equal Chrome's; `l` stem x=5 `0x77BFEF` is Chrome's byte, x=4 `0xD7975F` (Chrome `0xCF8F5F`); H bar row 13 (engine `0x778787`, Chrome `0x6F7777`). `simple_web_renderer_spec` 8 px darkest ink `0xFF1B2A4B` -> `0xFF42375F` (Chrome `0xFF4B3E5A`).
- **Trap:** the per-glyph centroid trick (split ink by empty columns) finds pen-phase errors fast: `l l l …` gives per-glyph centroids to 0.02 px. Row sums (ink per row per glyph) found this bug; an `l` that is 2 rows too tall is invisible to centroid x.
## 2026-11-17 — containers carry a fractional start y down and a fractional auto height up

- **Fixed the two "Not carried" known limits of the block-axis margin entry (a container's own y was rounded before its children started; its auto height dropped the residual).** `layout_with_style_flow` now takes a start fraction through `g_origin_frac_milli` (set by the caller right before `layout_with_style`, read and CLEARED at flow entry so it cannot reach another box) and seeds `cy_frac` with it instead of 0. It returns the cursor residual at its bottom edge in `LayoutResult.end_frac_milli` / `end_frac_valid`; the parent block loop sets `cy_frac = child end frac` after `cy = cy + child_height`, so the next sibling continues from the TRUE bottom. Box edges stay rounded: top = round(true y), height = round(true bottom) - round(true y) (Chrome pixel snapping).
- **Single-line flex row.** A plainly placed item (child_y equals the whole-px formula, non-negative non-auto margins) starts at `cursor_advance_px(origin_frac, margin_t_milli)`, hands the residual to its own cursor, and contributes `margin_t_milli + (height*1000 + end_frac - item_origin) + margin_b_milli` to `flex_max_outer_milli`; the container height is `cursor_advance_px(origin_frac, flex_max_outer_milli + pads*1000)` and it returns the matching end fraction. With whole margins and heights this is byte-identical to the old `max_child_h + pads` (checked by the regression set below).
- **A box with an authored or clamped height** (`height`, `contain: size`, min/max/fill that changed it, `h < 1`) returns its START fraction, because its bottom is start + h exactly. A retopped child (its first child's margin collapsed through it, `offset_layout_subtree` by whole px) keeps the shifted end residual only while it stays in [-500, 500), else the parent keeps its own residual (old behaviour).
- **Spec:** `test/01_unit/browser_engine/fractional_container_origin_chrome159_spec.spl` (4 cases, 0/4 on base, 4/4 now; Chrome tops 10.5 / 31 / 74.72 / 123.44 / 159.44 / 164.44 flex 97.4375 / 199.16 / 261.875 pinned as painted rows).
- **Still not carried:** the flex-wrap and flex-column paths, grid, table and float-band containers return `end_frac_valid = false` (parent keeps its own residual) and start their children at 0; line heights are whole px (a 28.08 px line of an 18.72 px h3 is 28 here, so the html header is 97.44 vs Chrome 97.52, which still rounds to the same row; the rest of that gap is the `i32` font size).
- **Trap — the start fraction must be stored right before the call.** Any new `layout_with_style` call site that is NOT given a fraction gets 0 automatically (the flow entry clears the global), which is the old behaviour; a call that sets it and then does not reach flow would leak it to the next box.
- **Measured (blend seed, 1x catalog):** overview 1.29, html 4.66 -> 3.65 (row lowered), css-layout 3.12, css-paint 3.67, forms-media 4.04, animation 3.59, evidence 0.77, tab-bar 0.42. Animation 3.59 vs its 3.52 row is PRE-EXISTING (same 3.59 on a base worktree run side by side), not this change. css-layout simple_ms 57.1 s (base) vs 57.3 s (head). Regression: simple_web_renderer 123, browser_renderer 131 + 4 (two files), no grid chrome159 spec exists, box_geometry 68, round4 53, block-fractional 8, author-fractional 10, line-strut 8, percent-margin 11, every margin/collapse/abs/flex/float/grid chrome159 spec, web_device_scale 22, background_layer_tiling 9: identical pass counts on base and head, 0 failing; combo matrix 154 baselined ids unchanged, no new, no stale.

- Face ascent vs baseline (2026-11-18): Chrome's `line-height: normal` baseline = rounded ascent + floor(rounded line gap / 2). Serif/sans 48px: ascent 43, baseline 44. `browser_face_ascent_descent_px` returns the face ascent (43) and the strut adds the half-leading; do not "fix" the rounding. Pinned by `line_strut_baseline_large_chrome159_spec`.


## 2026-11-17 — parser-input file splits (foundation, layout_foundation, webgl_context)

Pure moves, no logic edits, to get files under the 110 KiB lane target (spec cap 128 KiB): Sizes are post-#10061 (gradient polish).

| original (before -> after, bytes) | new file (bytes) | what moved |
|---|---|---|
| `simple_web_html_layout_renderer_foundation.spl` 172,172 -> 109,515 | `..._foundation_values.spl` 66,197 | position-aware string find, nil-free CSS value parsers (color tokens, lengths, gradient stop pieces, transforms, line-height, nth-box, margin tokens, object-position), declaration-table readers, `decl_get`, `ws_tokens` (107 decls) |
| `simple_web_html_layout_renderer_layout_foundation.spl` 171,862 -> 105,686 | `..._layout_text.spl` 70,863 | text measurement, wrapping, intrinsic widths, replaced / form-control intrinsic boxes (92 decls) |
| `webgl_context.spl` 186,715 -> 93,867 | `webgl_context_objects.spl` 49,016 and `webgl_context_pipeline.spl` 50,610 | `WebGLContext` methods moved into `impl WebGLContext:` extension files |

- **Re-export pattern.** The original keeps its name and gains one `export use <new>.{every moved name}`. This binds locally and re-exports, so importers don't change. Re-exporting private (`fn`) names is accepted by the `cargo-target-webrender-blend` seed: verified on specs that import moved private names through the facade, with no new failing names.
- **The moved set must be dependency-closed.** Nothing moved may reference a declaration left behind, so the new file never imports the old one. Module `var`s stay with every writer. `g_text_first_line_dx*` / `g_text_line_boxes*` remain in layout_foundation, because layout_engine assigns them through its import.
- **WebGL uses the JsInterpreter precedent** (`nogc_sync_mut/js/engine/interpreter.spl`). Extension files `use webgl_context.{WebGLContext, ...}`, and webgl_context.spl ends with `use webgl_context_<x>.{WebGLContext}`.
- **Push gates count moved code as NEW** (base 0 for a new file). `check-nil-outside-unsafe-added` cannot be annotated, so declarations with `nil` outside `unsafe`, and every moved declaration that reaches them, stay in the old file. That is why the animation/transition validators, `parse_color*` and the gradient parsers are still in foundation. `check-primitive-api-added` takes `# reason: ...` + `# @allow(primitive_api)` above each moved `pub fn` that has bare primitives. Run both with `--changed origin/release/1.0.0..HEAD` before pushing.
- **Bookkeeping a move touches.** List every new `simple_web_html_layout_renderer_*` file in the `module_split_spec` names list, because the walk count must equal the list. Repoint source-contract specs that read a file by path (`web_jit_unique_names_contract_spec`, `baremetal_string_split_abi_spec`), keeping negative checks over both halves. Prune `private_import_baseline.txt` rows whose fn left the file (`check-private-import-baseline.shs --prune`). Relocate `cow_alias_hotpath_baseline.txt` rows by file and line.
- **Blocked: `simple_web_html_layout_renderer_layout_engine.spl` (233 KB).** `layout_with_style_flow` is a single 184,361 B function (line 960). It cannot go under the cap without cutting the function body into helpers, which is a logic refactor.
- **Still over 128 KiB:** layout_engine, the main facade, paint_primitives, decl_apply, paint_layout and core_selectors (other lanes).
## 2026-11-18 — inline-block `vertical-align: top | bottom | text-top | text-bottom` aligns the margin box

- **Was:** only baseline-aligned items entered `align_inline_line_baselines`; a top/bottom/text-* aligned inline-block stayed at its natural y and never grew the line, so `margin-top:6px; vertical-align:top` sat at y=0 (Chrome 6) and `margin-top:30px` left the line 18 px (Chrome 40).
- **Fix** (`simple_web_html_layout_renderer_layout_foundation.spl`, `inline_atomic_valign` + `align_inline_line_baselines`; caller in `..._layout_engine.spl` near the inline contribution): atomic inlines (display != inline, not text) with those four keywords join the line's alignment list with their resolved margins and are placed by MARGIN box (CSS 2.2 10.8). `top`/`bottom` hang from the line box and grow it by their margin-box height (a taller `bottom` box pushes the baseline down); `text-top`/`text-bottom` hang from the parent content area (`inline_content_area_ascent` / height) and enter ascent/descent. The border-box height no longer inflates `inline_line_h` for them.
- **Chrome 159 matrix** (default serif 16px, 20x10 box after "x"; y, line h): top mt6 6,18 mb6 0,18 6/0 6,22 mt30 30,40; bottom mt6 8,18 mb6 2,18; text-top same as top; text-bottom mt6 7,18 mb6 1,18 6/0 6,23 mt30 30,41. All 24 match.
- **Spec:** `inline_block_vertical_align_margin_chrome159_spec` (4 cases, 0/4 on base, 4/4 now).
- **Not done:** `middle` (needs x-height, Chrome lands on fractional y) — `doc/08_tracking/bug/inline_block_vertical_align_middle_ignores_margin_2026-11-18.md`. Plain `display:inline` elements with these keywords are untouched. A top item and a taller bottom item in the same line use `max` for the line and drop the baseline by the bottom growth only; not measured against Chrome.
## 2026-11-18 — Default font family is serif (Chrome 159)
- **Rule:** a page with no `font-family` computes "Times New Roman", which fontconfig maps to Liberation Serif. Form controls compute to Arial (Liberation Sans); code, kbd and textarea to monospace.
- **Change:** the default `Style.font_family` is now `serif`. The UA overrides are unchanged.
- **Pin:** `default_font_family_chrome159_spec`.
- **Trap:** any spec page that sets no family was being compared against Chrome's serif glyphs with our sans glyphs. Re-measure such pins against Chrome before reading their whole-image metric. On the 8 px wrapped page, mismatch went from 426 to 149 px.

## 2026-11-18 — Fractional computed font-size (Chrome 159)
- **Rule:** Chrome keeps `font-size` as a float. The UA h3 is 18.72 px, and `1.17em` or `117%` stay fractional. Run width, the `normal` line height and the strut all scale from the float.
- **Change:**
  - `Style.font_size` stays whole px, for the raster. `Style.font_size_milli` carries the fraction; 0 means whole px.
  - Helpers live in `foundation_values.spl`: `font_milli_of`, `font_milli_round_px` and `font_milli_store`.
  - Run advances are rescaled from an 8x reference size (`resolve_font_metrics_with_language_milli`).
  - Ascent, descent and gap are each rounded at the float size (`sfnt_line_metric_units_*_milli_px`).
- **Trap:** an exact .5 px size rounds DOWN for raster rows. Chrome's 13.5 px ink rows equal its 13 px rows.
- **Pin:** `fractional_font_size_chrome159_spec`.
- **Catalog 1x:**

| page | before | after |
|---|---|---|
| html | 3.65 | 3.51 |
| css-layout | 3.12 | 3.00 |
| css-paint | 3.67 | 3.55 |
| forms-media | 4.05 | 3.93 |

- **Rows tightened:** the four rows above. The animation row is untouched, because its measurement is noisy at 3.47-3.59.

## 2026-11-18 — Mid-line text run keeps Chrome's fractional pen origin (LCD phase)
- **Rule:** Chrome 159 lays a line out in fractional units. A `#text` run after an inline element starts at the exact sum of what precedes it. `<span>ll</span> l` at left:1 starts at `1 + 7.1094 + 4.4453 = 12.5547`, so its first glyph takes the 12.5 quarter phase. The inline loop is whole-pixel (pen 12 or 13), so every glyph in the run was painted at the wrong LCD phase. Chrome alone repaints 4,329 px of one forms-media `<li>` when its origin moves from .617 to .0.
- **Change:**
  - `Style.resolved_font_width_milli` / `resolved_space_milli` hold exact widths. They are set only for an unadjusted run.
  - The inline loop carries `inline_err_milli`, the exact-minus-integer error. It stays valid only while the cursor sits at the recorded (x, line); a line start is 0. See `inline_pen_err` and `inline_item_width_err_milli` in layout_foundation.
  - An exact advance is a one-line `#text` run, or a plain inline element with one such run. Anything else makes the error unknown, and the run keeps today's integer pen.
  - Each `#text` records `LayoutResult.pen_origin_milli` (`g_text_pen_origin_milli`, same lifecycle as `g_text_first_line_dx`). It is recorded only on left-aligned lines.
  - Draw IR carries the origin as the `pen-origin-milli` style prop on the single-line or first-line command.
  - `_lcd_apply_pen_phases(..., pen_origin_milli)` folds the origin into each glyph's quarter phase. A glyph with no phase cell takes a whole-pixel round shift, which is 0 when the origin is 0. The draw band widens by `ceil(|origin|)`.
- **Pin:** `inline_run_pen_origin_chrome159_spec`: AC-1 frac 12.5547 and AC-2 whole 9.0. Both fail on base (0/2) and pass now (2/2).
- **Catalog 1x:** forms-media 3.93 -> 2.84. Each `<li><code>` line dropped from ~4.3k to ~1.8k mismatched px.
- **Not done:**
  - Wrapped runs (lines 2+ start at a line-box edge, so they are exact anyway).
  - Centred, right-aligned and RTL lines.
  - Letter- or word-spacing-adjusted runs.
  - The integer cursor itself still drifts: `<span>l</span> l` places at 10, where Chrome places at 9. The origin corrects the paint, not the box.
- **Catalog 1x, measured on base 9368a4df112 and head (rows lowered to head):**

| page | before | after |
|---|---|---|
| html | 3.51 | 2.62 |
| css-layout | 3.00 | 2.52 |
| css-paint | 3.55 | 2.80 |
| forms-media | 3.93 | 2.84 |
| animation | 3.47 | 2.91 |

  overview, evidence and tab-bar are unchanged at 1.29, 0.77 and 0.42.


## Outline (2026-11-18)
- Engine2D executor paints the outline ring in `_engine2d_draw_ir_render_outline` (`engine2d/draw_ir_adv.spl`); its raster twin is `fb_outline_clip` (`paint_primitives`). Keep them in step. Pinned by `outline_engine2d_chrome159_spec` plus the opacity spec ring points.
- Trap: a missing paint on the Engine2D lanes often means the executor ignores a Draw IR style prop the producer already emits. Grep `draw_ir_adv.spl` for the prop key before suspecting layout.


## Images (2026-11-18)
- Trap: the direct `html -> pixels` entries pass `images: []` and resolve no `data:` URLs. Resource loading is the hosted session's job. To test image paint, decode the resource and call a `*_with_images` entry (`simple_web_layout_render_html_pixels_engine2d_with_images`). "Image unpainted" through a direct entry is not a renderer bug.
- The raster (fb) lane has no image paint; only Draw IR has `_html_draw_ir_image_command`.
## 2026-11-18 — A collapsible space between inline boxes advances one face space
- **Rule:** Chrome 159 advances exactly one space of the face between two inline boxes. For Liberation Sans 16 that is 4.4453, so inline-block 120 + space puts the next box at 124.45, and the catalog button (119.48) + newline puts `<output>` at 123.94.
- **Bug:** Simple advanced 6 px:
  - a flat 5 px fallback lead space (`style_space_advance`, half the fixed cell);
  - plus a 1 px box that the `" "` node kept from a June heuristic (`space/3`, min 1). That heuristic predates the lead-space charge.
  - On forms-media this pushed "Not exercised" 2 px right.
- **Change:**
  - `resolved_space_advance` falls back to the face space (`Style.resolved_space_milli`, rounded) when the run has no interior space.
  - A collapsible whitespace-only run measures 0 once the face is known, and the inline loop zeroes its box after layout (`collapsed_space_run`), because `layout_with_style` floors a `#text` box at 1 px.
  - A run's edge spaces round together with the run: `round(width_milli + edges*space_milli)`. Rounding each piece put `, ` at 4+4 instead of Chrome's 8.89 -> 9, which drifted the overview paragraph 3 px left until this was added.
- **Pin:** `inline_space_between_elements_advance_chrome159_spec` (6 ACs). It fails on base (0/6) and passes now (6/6).
- **Matrix:** 5 button cells now match Chrome and left the baseline (154 -> 149 ids): `tt-td-button-{w,p}`, `ln-tt-td-button-{w,p}`, `tt-legend-button-p`.
- **Catalog 1x** (base b974addb1b0 -> head, both measured; rows lowered): overview 1.29 -> 1.21, html 2.62 -> 2.57, forms-media 2.84 -> 2.74, animation 2.84 -> 2.77 (row 2.91). css-layout 2.52, css-paint 2.80, evidence 0.77 and tab-bar 0.42 are unchanged.

## 2026-11-18 — `<summary>` disclosure marker: Chrome's advance and filled triangle
- **Rule (Chrome 159, list_marker.cc / list_marker_painter.cc):**
  - The disclosure symbol is a `0.66em` square, and an inside marker adds a `0.4em` end margin. Each is truncated to a LayoutUnit (1/64 px) separately, so 16 px is 675/64 + 409/64 = 16.9375.
  - The advance is identical for sans-serif, serif and monospace.
  - The symbol is a filled path in the unit square, painted with analytic AA: closed (0,0) (0.86,0.5) (0,1); open (0,0.07) (0.5,0.93) (1,0.07).
  - The square sits at the content start and ends on the baseline: top = text top + ascent − size.
- **Was:** a fixed 16 px advance (`SIMPLE_WEB_SUMMARY_MARKER_INLINE_WIDTH`, now deleted), and a `▶` / `▼` text command whose glyph Liberation Sans lacks, which painted a missing-glyph box.
- **Change:**
  - `summary_marker_symbol_64` and `summary_marker_inline_width` (layout_foundation) replace the constant.
  - The marker is a Draw IR `path` command carrying `path-fill` (ARGB) and `path-units: 64`, with its pixel bbox as the command box. Without that box, a 0x0 command paints nothing.
  - `_engine2d_draw_ir_path_fill` (draw_ir_adv) fills it with exact per-pixel area coverage: each pixel is clipped by Sutherland-Hodgman and measured by shoelace. Full spans use `draw_rect_filled` and edge pixels use `draw_rect_blend`.
  - The strict-Vulkan preflight accepts a filled path, which its fill loop clamps to the surface.
- **Pin:** `summary_disclosure_marker_chrome159_spec` (label x at 16/13 px plus closed and open triangle cells, TOL 16). It fails on base (0/3) and passes now (3/3).
- **Re-pinned toward Chrome:**
  - `details_summary_rendering_spec`: label x 16 -> 17; the marker is a `path` with exact points and box [0,3]. That spec's `-1 to equal 7` / `[0,12,0,0]` failures are pre-existing on base.
  - The paint_layout coverage-closure marker `it`.
- **Catalog 1x:** forms-media 2.74 -> 2.65.
- **Trap (narrowed 2026-11-19):** a page with no `<p>`/`<span>`/`<h1-3>`/`<button>`/`<code>`/`<label>`/`<a ` AND no bare text in the body takes the CPU raster lane (`_simple_web_engine2d_text_document`), not Draw IR. So does a bare-text page that authors `letter-spacing`, `word-spacing` or `text-shadow`. See "Bare text in a `<div>` takes the Draw IR text lane".
- **Residue:** the vertical placement uses the sans ascent (0.905em). That matches Liberation Serif at 16 px (both ascents are 14), but it is not the resolved face's ascent at every size.

## 2026-11-18 — Summary marker sits on the face baseline
- **Rule (Chrome 159):** the disclosure square ends on the summary strut's baseline. That baseline uses the resolved face's own rounded ascent and descent, with the floored half-leading above: `inline_line_strut_baseline_offset`, the same function layout uses.
- **Was:** the sans approximation, ascent 0.905em and descent 0.212em (`_html_draw_ir_chrome_text_top` + `_html_draw_ir_chrome_ascent`). It is right for Liberation Sans, but for serif 24px with `line-height: normal` (27) it gives a baseline of 22 where Chrome has 21, so the marker sat one row low.
- **Pin:** `summary_disclosure_marker_chrome159_spec` AC-4. At x=4 the closed triangle's ink spans rows 5..20 (Chrome). Base gives [6, 21] (3/4); now 4/4.
- **Residue:** at serif 24 the triangle's top edge is about 0.07 px higher than Chrome's (first-row grey 0x76 vs 0x88). The 0.66em square size has not been re-derived for that face.
- **Investigation note (forms-media 1x, not fixed):**
  - Body-text bands have 0 vertical offset (row ink centroids within 0.05 px) and matching per-glyph x.
  - The residue is per-glyph LCD coverage: Simple has about 3.5% less ink, with a +5..+8 grey bias on Chrome-coverage 1/8..1/2 pixels, plus two-signed shape noise.
  - Smaller separate classes:
    - h3 18.72px text, which is rasterised at an integer size;
    - the list disc's AA (about 14 px per bullet);
    - the inline-block control x at 92/99/91, already equal to Chrome since #10113.
## 2026-11-18 — device-px line metrics at dpr4, stage 1: text sits on Chrome's device strut baseline

- **Chrome rule (Chrome 159, `--force-device-scale-factor=4`):** line metrics are DEVICE px (zoom-for-dsf). The strut ascent and descent come from the face at size x k, each rounded on its own. Blink's subpixel-positioning borrow is on at dsf > 1 and off at 1x (hinted). It applies when the rounded descent is below the raw one and the ascent is at least 1: it moves 1 device px from ascent to descent. The half-leading is floored in device px.
  - DejaVu Sans 64 device px: 59.41 / 15.09 → 58 / 16.
  - Liberation Sans 44: 40 / 9 → 39 / 10.
  - Liberation Sans 56 and 60 take no borrow, because their descent rounds up.
- **Where k reaches layout:** `layout_device_scale_set(k)`, in `layout_foundation`.
  - It is set only by `simple_web_layout_render_html_pixels_engine2d_at_device_scale`, around layout + compose, and restored to 1 before paint.
  - The document cache key carries `;dsf=k`.
  - At k == 1 nothing is computed or recorded, and every table stays empty.
- **Strut:** `sfnt_line_metric_units_ascent_descent_device_px` (`sfnt_kern.spl`) and `browser_face_ascent_descent_device_px` (`font_renderer.spl`). k == 1 is the old milli function, with the same memo key.
- **Per-line delta:** `align_inline_line_device_dy` mirrors the baseline pass of `align_inline_line_baselines` in device px.
  - Strut items use the device strut. Atomic, bottom-edge and widget baselines use k x their CSS value, because boxes stay CSS-snapped.
  - The plain-inline recursion and sub/super are mirrored.
  - A line with a top/bottom/text-top/text-bottom box gets no correction.
  - `line delta = device ascent - k x CSS ascent`.
- **Per-text dy:** each `#text` gets `dy = line delta + (k x css ascent - round(device ascent, no borrow))`. The second term is the painter: it adds the face ascent rounded at the device size to the command top.
  - Lines 2..n of a wrapped run use the max of the line style's strut and the run's own strut.
  - Tables: `LayoutResult.device_dy` / `device_dy_rest`.
  - **Trap:** the compose rebuilds `LayoutResult` in `compose_support.spl` twice. A new per-node field must be copied there too, or it never reaches paint.
- **Wire:** the text command carries the Draw IR prop `device-y-offset` (device px). `draw_ir_composition_at_device_scale` adds it to the scaled y and strips it. It is never scaled.
- **Not moved:** text-decoration rects. The `<a href>` underline was already 2 device px above Chrome's on base (rows 60-63 vs 62-67 below the line top), so shifting it by the glyph dy would make it worse.
- **Pin:** `device_px_line_metrics_chrome159_spec`. Base 4/11, head 11/11.
  - AC-1..7 are red → green at k=4: DejaVu 16/13/12, Liberation Serif 16, Liberation Sans 11, a 24px span line, and a span with `line-height:40px`.
  - AC-8/9 are guards.
  - AC-10 holds every case at its Chrome 1x value.
  - AC-11 checks that a 4x render does not leak into a later 1x render.
- **Left for stage 2 (line-box geometry):** line-box HEIGHTS are still k x CSS px.
  - DejaVu 16px: 76 device px vs Chrome 74.
  - Liberation Sans/Serif 16px: 72 vs 74.
  - Lines and block tops therefore still drift by about 2 device px per line. Inline-block and replaced baselines are still k x CSS.
- **Residual not in this lane:** for Liberation Sans 14/15/18/20px and DejaVu 20px, the painter's own baseline sits 1 row above round(device ascent). This comes from glyph raster anchoring (the parked grayhint lane). It shows at 1x 64px Liberation Sans too: glyph ink ends at row 57 vs Chrome's 58, while the box baseline matches.
- **Catalog, stage 1 (measured 2026-11-18, blend seed, aarch64).**
  - **1x:** byte-identical code path. Every page is at its baseline row; animation is 3.40 vs its 3.52 row (noisy page).
  - **dpr4, base 9368a4df112 → head:**

    | Page | Base | Head |
    |---|---|---|
    | overview | 0.81 | 0.82 |
    | html | 2.96 | 2.87 |
    | css-layout | 4.07 | 4.02 |
    | css-paint | 4.93 | 4.87 |
    | forms-media | 5.35 | 5.27 |
    | animation | 4.16 | 4.09 / 4.06 (two runs) |
    | evidence | 0.58 | 0.57 |
    | tab-bar | 0.30 | 0.30 |

  - css-paint is still above its 4.49 row (the #9951 regression), so stage 1 alone does not close it.
  - Re-measured after rebasing onto 84ebb6ebf1b, base and head are the same numbers. The dpr4 rows lowered are html, forms-media and animation (to the worse of the two head runs). evidence (-0.01) is not a clear margin, so it is left alone.
  - The two bands that got worse are the bold h1 (overview) and the bold h3 (css-paint): their block tops are still CSS px x 4 (h1 top 66.44 CSS px lands at device row 264; Chrome puts it at 266), so the correct borrow moves the glyph 1 px further from Chrome there. Stage 2 (fractional block y and line-box height in device px) is the follow-up.

## 2026-11-18 — dpr4 snapped block top, stage 2

- **Chrome rule (dpr4):** Chrome lays out in device LayoutUnits (1/64 px) and pixel-snaps each painted edge, rounding halves up.
  - A block whose true top is 10.61 CSS px paints from round(42.44) = 42.
  - Simple's block cursor keeps y rounded to whole CSS px (`cursor_advance_px`), with the milli residual in `cy_frac`. Scaling ×4 put that block at 44.
- **Record:** `box_device_top_record`, k > 1 only, where the block cursor (or a flex row) hands a child its residual (`g_origin_frac_milli = ...`). Inline-blocks, floats, abspos and text are not recorded there, so they take their nearest recorded ancestor's top. Recording at `layout_with_style` entry instead caught inline-blocks with a reset residual 0 and moved them off their line (css-paint 4.43 vs 4.23).
  - It stores k × `g_origin_frac_milli` (milli device px) in `LayoutResult.device_top`.
  - Unset nodes hold `DEVICE_TOP_UNSET` and inherit their nearest recorded ancestor's value at paint.
  - **Trap:** a collapsed top margin re-tops a child after its layout (`corrected_top_milli`). `box_device_top_shift` moves the subtree's recorded residuals by `cy_frac - child_start_frac`, or the h2 under an h1 lands 1 px off.
- **Snap:** `box_device_top_px` first puts the residual on the 1/64 grid, then rounds halves up.
  - Simple's em margins truncate: 0.67em of 32px = 21.437, where Chrome has 21.4375.
  - Without the grid, the overview h2 at 543.496 device px rounded to 543; Chrome paints it at 544.
- **Paint:** `_html_draw_ir_device_top` (in paint_layout) post-passes `_html_draw_ir_commands` through `owner_nodes`.
  - Every command moves by its owner's snapped top. For text this adds to the stage-1 `device-y-offset`.
- **Top only, measured:**
  - Snapping bottoms from the box's END residual (`end_frac_milli`) moved the overview section's border 1 device px above Chrome (rows 1487-1490 vs 1488-1491), because Simple's container residual drifts from Chrome's.
  - With top only, a box keeps k × its CSS height. overview went 0.79 → 0.73, against 0.78 on base.
- **Pin:** `device_px_block_y_chrome159_spec`. Base 1/3, head 3/3.
  - AC-1: block rows R42-137 G224-415 R438-629 G631-726 R727-742.
  - AC-2: text baselines 111/507/603/700.
  - AC-3: guard; 1x rows stay as they are.
- **Catalog, base 4eaf71809da → head (dpr4):**

  | Page | Base | Head |
  |---|---|---|
  | overview | 0.78 | 0.73 |
  | html | 2.84 | 2.74 |
  | css-layout | 4.02 | 3.59 |
  | css-paint | 4.87 | 4.23 |
  | forms-media | 5.23 | 5.21 |
  | animation | 3.97 | 3.85 |
  | evidence | 0.57 | 0.57 |
  | tab-bar | 0.30 | 0.30 |

  - css-paint is under its 4.49 row, so the release dpr4 gate is green.
  - 1x is identical to base on every page.
- **Open:**
  - Normal line-height line boxes are still k × CSS: DejaVu 16px is 76 device px against Chrome's 74. The catalog uses `16px/1.5` everywhere, so this was not needed for the gate.
  - Fractional `height` is truncated before layout, at 1x too: `doc/08_tracking/bug/web_render_fractional_height_truncated_1x_2026-11-18.md`.
  - The Liberation Sans glyph anchoring residual is still open: h1 baseline 404 vs Chrome's 405.


- Group layers (2026-11-18): Chrome keeps an opacity-group layer premultiplied in 8 bits. Engine2D stores it straight, so its translucent-destination blend must compute the premultiplied value first (`_blend_premul_over`), then store it straight. The round trip is exact. The rule has 8 twins (C, Rust runtime, seed interpreter, oracle, scalar fallback, Metal, Vulkan GLSL+SPIR-V); change all of them together and rebuild the seed.

- Per-corner borders (2026-11-18): Engine2D paints them with `engine2d_draw_ir_render_typed_border_ring` (outer per-corner mask minus elliptical inner corners, side colour by the outer-to-inner-corner join). The corner mask samples pixel centres. The raster lane keeps its own corner AA; it is unpinned.

## 2026-11-18 — LCD low/mid coverage lift for dark text
- **Measured:** on forms-media body text (#172033), Simple's LCD mask level per channel against Chrome's, for 76.7k channel samples in rows 476..760 (tool: a per-level histogram of `round((255 - v) * 32 / (255 - L))`).
  - Chrome is one LCD16 step heavier for engine steps 2..17 of 32 and equal from about step 19 up.
  - Glyph positions and row offsets already match (see the earlier entry).
- **Change** (`lcd_s32_tables.spl`): before the colour exponent, `cov + LIFT (1 - L/255) 6.75 c^2 (END - c) / END^3` for c < END.
  - Two fitted constants: LIFT 7.5 and END 136.
  - Both are capped by Chrome-exact pins: the 16 px H stem `efbf67` has raw G 65 (< 72), and the 8 px l stem `77bfef` has raw R 133..135 (< 136).
  - Raw coverage of a pin pixel: `sfnt_render_glyph_lcd(blob, CODEPOINT, cp, size, phase)` `slg_rgb`; the bucket is `raw >> 3`.
- **Rejected shapes:**
  - The earlier exponent 0.95 for black: B 149 crosses to bucket 19 and breaks `efbf67`.
  - A parabola: it inks raw 6..7, so the device-scale 1x ink count went 186 -> 199, away from Chrome's 146.
  - An unweighted lift: light-on-dark text got worse.
- **Re-pinned toward Chrome:** in `small_text_vertical_hint_chrome159_spec`, x=4 is now Chrome's exact `CF8F5F` (was `D7975F`), and the H bar is `777777` (was `778787`; Chrome `6F7777`).
- **Hold-out** (not used to fit LIFT or END, but the `(1 - L/255)` weight was added after its white-on-dark row regressed; serif #000, serif #0f172a, sans/serif #c00000, #ddd on #101820): mismatch 2069/2252/2042/1386/1684 -> 1744/2080/1810/1248/1677.
- **Catalog 1x:**

  | page | before | after |
  |---|---|---|
  | overview | 1.21 | 1.14 |
  | html | 2.57 | 2.44 |
  | css-layout | 2.52 | 2.29 |
  | css-paint | 2.80 | 2.50 |
  | forms-media | 2.65 | 2.40 |
  | animation | 2.77 | 2.46 |
  | evidence | 0.77 | 0.68 |

## 2026-11-18 — Fractional font-size glyph raster (float x scale + float pens)
- **Was:** after #10100, layout used the float size (18.72 px), but every glyph was still rasterised at the rounded size (19 px) on the run's whole-pixel pens. `_lcd_apply_pen_phases` compared the layout's 18.72 advances with whole-19 px pens, found a mismatch, and silently returned, so the run got no quarter phases at all.
- **Measured** (Liberation Sans, `line-height:normal`, 320x40, mismatched px > 8 / summed |delta|):

  | page | base | pens only | x scale only | both | whole-px reference |
  |---|---|---|---|---|---|
  | sans 18.72 | 1264 / 158k | 1066 / 99k | 933 / 130k | 725 / 70k | 19 px: 379 |
  | sans 13.28 | 666 / 74k | 535 / 33k | 532 / 71k | 309 / 28k | 13 px: 209 |
  | serif 18.72 | 1235 / 140k | 1048 / 100k | 1197 / 130k | 814 / 78k | |
  | serif 13.28 | 687 / 84k | 514 / 37k | 653 / 82k | 369 / 34k | |
  | sans 10.72 | 567 / 65k | 438 / 31k | 506 / 54k | 252 / 20k | |

  - Pens contribute most of the summed delta; the x scale contributes the most mismatched px at 18.72, because each 19 px glyph is 1.5 % too wide. Neither alone is enough.
  - **Vertical hinting contributes nothing.** Chrome's 18.72 px rows equal its 19 px rows, and its 13.28 rows equal its 13 rows. FreeType's light autohinter fits the y scale to the whole-pixel x-height. The 18.72 residual after the fix has the same row shape as the whole-19 px residual.
- **Change:**
  - The producer emits `font-size-milli` on the text command only when the size is fractional. `draw_ir_device_scale` scales it by k.
  - `draw_ir_adv` → `Engine2D.draw_text_with_advances(..., size_milli)` (and the `_vulkan_only` twin) → `stage_text_with_advances_configured` → `_lcd_apply_pen_phases`.
  - **Exact pens:** the paint side rebuilds the layout's model (`resolve_font_metrics_with_language_milli`). It takes exact milli pens at ref = 8 x round(size), capped at 512, and rescales them to `size_milli`. Whole-pixel boundaries use `round(round(ref_pen) * milli / ref)`. On the 18.72 probe the advances match the layout's exactly. A mismatch keeps the float outline at phase 0.
  - **Raster:** every glyph of a fractional run is swapped for a cell from `sfnt_render_glyph_lcd_milli`. The outline x is scaled by `milli / (size_px * 1000)`. y, the hint knots and the hint cache stay at the whole `size_px`, so the "13.5 rounds down for rows" pin holds.
  - Cells are keyed `glyph_index = -1 - phase - 4 * size_milli`, and `_lcd_phase_glyphs` includes `x_milli`.
  - Whole-px runs carry no prop and take the old code path byte for byte.
- **Pin:** `fractional_glyph_raster_chrome159_spec` (18.72 and 13.28, four Chrome windows). Red 0/2 on base, green 2/2.
- **Catalog 1x** (base and head measured on the same seed; rows lowered to head):

  | page | base | head |
  |---|---|---|
  | html | 2.44 | 2.35 |
  | css-layout | 2.29 | 2.22 |
  | css-paint | 2.50 | 2.43 |
  | forms-media | 2.40 | 2.33 |
  | animation | 2.39-2.46 | 2.33-2.40 (paired re-runs 2.46 -> 2.33 twice) |
- **Catalog dpr4:** identical on all 8 pages, base and head (css-paint 4.87 against its 4.49 row is red on base, from the strut lane). No catalog page has a fractional LCD run at dpr4.
- **Perf** (css-paint 1x, same seed): base 54.5 / 53.2 s, head 55.8 / 52.6 s; RSS 774-791 MB on both.
- **Not done / found:**
  - Grayscale glyphs (device size > 48 px, i.e. 18.72 and 13.28 at dpr4) still rasterise at the whole device size.
  - At dpr4 the layout advances are k x CSS advances, which never equal the device-size model. A fractional LCD run (10.72 x 4) therefore takes the float outline at phase 0.
  - **Serif bold is not bold** (separate bug, face resolution): `font-family:serif;font-weight:bold`, including the UA serif `<h3>`, paints Liberation Serif Regular on both the LCD and gray paths, even at 19 px. That is 1839 mismatched px per line against Chrome, which dwarfs the fractional effect on serif h3 lines. Sans bold is fine.
  - **`line-height:1` at a fractional size** puts the baseline one row low. Blink floors the half-leading (-1.14 → -2), and Simple does not. That belongs to the line-box lane.


## 2026-11-18 — Bold serif paints Liberation Serif Bold (Chrome 159)

- **Was:** `browser_font_family_for_weight` (`src/lib/nogc_sync_mut/text_layout/font_provider.spl`) routed bold only for the sans and mono generic families. A serif family, and the default serif face (no name served, #10089), kept the regular face. Every UA heading and `<b>` on a serif page painted Liberation Serif Regular, on both the LCD path and the grayscale path above 48 device px. The `<b>` band was byte-identical to the regular `<span>` band.
- **Chrome 159** (fontconfig `serif:bold` -> LiberationSerif-Bold.ttf): `<b>Hamburgefonstiv</b>` at 16px is 120.00 px wide; the regular face is 111.69 and the UA h3 at 18.72px is 140.28.
- **Fix:** `browser_platform_serif_bold_faces()` (Liberation Serif Bold, only when Liberation Serif Regular is also present, so it is never a typeface swap). Routed for `category == "serif"` and for an unserved list whose default is serif. `web_font_face_candidates` goes through the same router, so the grayscale path is fixed too.
- **Measured** (320x100, dark = 765 - (r+g+b), mismatched px = dark delta > 24 against Chrome): h3 1297 -> 359, `<b>` 1022 -> 249. Ink extent h3 0..130 -> 0..139 (Chrome 0..140), `<b>` 0..111 -> 0..119 (Chrome 0..119). 60px bold `H` stem row dark 4398 -> 7074 (Chrome 7050).
- **Byte-identical** base vs head: sans regular/bold/italic/bold-italic, mono bold, regular serif, serif italic.
- **Spec:** `test/01_unit/browser_engine/serif_bold_face_chrome159_spec.spl`, base 1/4 -> head 4/4.
- **Catalog:** every catalog page declares `font: 16px/1.5 sans-serif`, so 1x and dpr4 are unchanged . 1x head equals every row (overview 1.14, html 2.35, css-layout 2.22, css-paint 2.43, forms-media 2.33, animation 2.40, evidence 0.68, tab-bar 0.42). dpr4 base/head: overview 0.78/0.78, html 2.84/2.84, css-layout 4.02/4.02, css-paint 4.87/4.87 (red against the 4.49 row on base too, from #9951), forms-media 5.23/5.23, animation 3.94/3.97 (all-sans page, capture-timing noise), evidence 0.57/0.57, tab-bar 0.30/0.30. No row changed. Perf on a bold-serif page (2 runs each): base 5.9/4.9 s and 685/691 MB, head 6.0/5.0 s and 684/691 MB.
- **Follow-up landed:** serif italic and bold-italic are routed by the next entry (Liberation Serif Italic / BoldItalic).
- **Trap:** the pure-Simple PNG decoder rejects Chrome's `--screenshot` stream and this host has no `magick`. Decode it in Chrome itself: load the PNG into an `<img>` on a `file://` page, `drawImage` it onto a canvas, and dump `getImageData` as P3 text through `--dump-dom --allow-file-access-from-files`.

## 2026-11-18 — Italic serif paints Liberation Serif Italic / BoldItalic (Chrome 159)

- **Was:** `browser_font_family_for_style` (`src/lib/nogc_sync_mut/text_layout/font_provider.spl`) routed italic only for the sans and mono generic families. `<i>`/`<em>` in a serif family, or in the default serif face when no listed family is served, painted Liberation Serif Regular upright (the `<i>` band was byte-identical to the regular band), and `<b><i>` painted upright Bold.
- **Chrome 159** (LiberationSerif-Italic.ttf / LiberationSerif-BoldItalic.ttf): `<i>Hamburgefonstiv</i>` at 16px is 110.52 px wide and `<b><i>` 115.56, for the default family, `font-family: serif`, `'Times New Roman'` and an unserved name alike; upright regular 111.69, upright bold 120.00.
- **Fix:** `browser_platform_serif_italic_faces()` and `browser_platform_serif_bold_italic_faces()`, each only when Liberation Serif Regular is also present (never a typeface swap), routed for `category == "serif"` and for the unserved default-serif case, the same condition the serif bold route uses. Linux paths only; no macOS face is guessed. A host without the italic file keeps the weight-only routing.
- **Measured** (320x100, dark = 765 - (r+g+b), mismatched px = dark delta > 24 against Chrome): `<i>` 772 -> 244, `<b><i>` 1002 -> 218, regular 238 -> 238. Ink extent `<i>` 0..111 -> 0..110 (Chrome 0..110), `<b><i>` 0..119 -> 0..115 (Chrome 0..115). 60px `l` stem left edge near top / bottom: `<i>` 26/26 -> 29/24 (Chrome 30/24), `<b><i>` 124/124 -> 128/122 (Chrome 128/122).
- **Byte-identical** base vs head: sans and mono regular/bold/italic/bold-italic, serif regular/bold/UA h3, and the serif bold spec page.
- **Spec:** `test/01_unit/browser_engine/serif_italic_face_chrome159_spec.spl`, base 1/4 -> head 4/4.
- **Catalog:** every catalog page declares `font: 16px/1.5 sans-serif`, so no row moved. 1x head equals every row (overview 1.14, html 2.35, css-layout 2.22, css-paint 2.43, forms-media 2.33, animation 2.40, evidence 0.68, tab-bar 0.42). dpr4 head/base: overview 0.73/0.73, html 2.74/2.74, css-layout 3.59/3.59, css-paint 4.23/4.23, forms-media 5.21/5.21, animation 3.85/3.82 (all-sans page, capture-timing noise as in the serif bold entry), evidence 0.57/0.57, tab-bar 0.30/0.30.
- **Perf** (3 runs each, same seed): pages without serif italic are unchanged (sans 7.12 -> 7.14 s, mono 7.16 -> 7.13 s, serif regular/bold 5.90 -> 5.89 s; RSS 685..693 MB both sides). The italic spec page goes 4.83/4.91/4.94 s -> 5.75/5.75/5.77 s at the same 686 MB: it now loads three faces (Regular, Italic, BoldItalic) where base loaded two (Regular, Bold), and each extra face load costs about 0.9 s in the interpreter (the three-face serif bold page is 5.85 s on both sides).
- **Not pinned:** the 60px serif ink box sits two rows higher than Chrome's (rows 11..52 against 13..53) for the upright face too; this is vertical placement, not the face.

## 2026-11-18 — Negative and fractional leading: every inline box floors its half-leading (Chrome 159)

- **Chrome rule (measured, Liberation Sans/Serif, 10 sizes x 5 unitless line-heights):** ascent and descent are rounded to whole px at the float size. The half-leading `(line-height - (ascent + descent)) / 2` is FLOORED for the strut AND for each inline box. A content area taller than the line-height overflows the line; it does not grow it.
  - `16px/1` (14/3): span top -1, baseline 13, div 16.
  - `18.72px/1` (17/4): -1.14 -> -2, baseline 15.
- **Was (three defects, one symptom: text one row off at 1x):**
  - The text run's own half-leading (`text_half_leading` in `align_inline_line_baselines`) used `/ 2`, which truncates toward zero. An odd negative leading lost a row: `16px/1` baseline 14, `22.4px/1` 19 (Chrome 13 / 18). The strut already floored.
  - A one-line inline element gave the line its content area (`layout_engine`, inline branch). A `16px/1` div with a `<span>` was 17 px, a `19px/1` one 21 (Chrome 16 / 19).
  - The `font:` shorthand dropped the size fraction (`font_size_milli_v = 0`). `font:15.5px/1.5` was 15 px with a 22 px line (Chrome 23.25); `17.6px` was 17 px. The `font-size` longhand kept it.
- **Fix:** `_floor_div_i32` for the run's half-leading. The inline branch keeps the pre-swap box height as the line contribution when the content area is taller. `parse_font_shorthand_size_milli` (replaces `parse_font_shorthand_size_px`) feeds `font_milli_round_px` / `font_milli_store`.
- **Pin:** `line_height_one_half_leading_chrome159_spec`, base 1/7, head 7/7.

  | probe (Chrome-equal cases) | base | head |
  |---|---|---|
  | geometry, `font:` shorthand (b top, span top, span height) | 46 / 99 | 99 / 99 |
  | geometry, longhands | 81 / 99 | 99 / 99 |
  | 1x glyph baseline, 50 cells | 35 / 50 | 50 / 50 |
  | dpr4 glyph baseline, worst cell | 5 rows | 3 rows |

- **Catalog:** 1x and dpr4 equal every baseline row on all 8 pages (the pages use `font: 16px/1.5`: positive leading, whole size), so no row moved. dpr4 animation read 3.82 on base and 3.85 on head, one run each (3.85 is its row; earlier lanes recorded the page as noisy). Matrix unchanged at 85 mismatching cells.
- **Perf** (css-paint 1x): base 51.29 / 51.28 s, head 50.52 / 50.84 s; max RSS 795-797 MB on both.
- **Found, not landed (dpr4 fractional size):** `draw_ir_device_scale` scales `font-size` as round(css) x k, so 14.4 px paints at 56 device px and 15.5 at 60 (Chrome 57.6 / 62). Scaling from `font-size-milli` (and reading the painter ascent at that size in `text_device_painter_dy`) makes 20 of the 50 dpr4 cells exact and leaves the other 30 one row high, but the dpr4 catalog got worse on two pages: html 2.74 -> 2.76, forms-media 5.21 -> 5.23. On a UA-size probe the h5 and h6 bands improved (3193 -> 2759, 3069 -> 2827 mismatched px) and the sub/sup band got worse (3481 -> 3702). Two older dpr4 offsets sit under it: `<small>` in a 16px/1.5 line is 5 device rows above Chrome, and `<sub>` 3 rows below. Fix those first.
- **Consequence at dpr4:** a `font:` shorthand with a fractional size now behaves like the longhand. For 14.4 and 15.5 px that is one device row further from Chrome than the truncated 14 / 15 px was (2 -> 3 rows high at worst). No cell of the other eight sizes is further, and 16, 17.6, 18.72, 22.4 and 10.72 px are up to 5 rows closer.
- **Still open:** line heights are whole px (`17.6px/1` is 17, Chrome 17.59).
- **Trap:** the export lists of the `simple_web_html_layout_renderer*` modules name every function on one line. Renaming a function means editing nine of them, and any other lane that adds an export conflicts.
- **Trap:** a probe script outside the repo cannot import `common.*` or `std.*`; put it under the worktree, untracked, and move it out before committing. `simple run` on a file under `examples/` stops after 10 s unless `SIMPLE_TIMEOUT_SECONDS=0` is set; the output looks like a fast run.
- **Trap:** `decode_png_to_argb` did decode Chrome's `--screenshot` PNGs here, so a probe can read both sides in one `.spl`.

## 2026-11-18 — "Per-face" load cost is per cold GLYPH: 1.03 s -> 0.68 s per 15-glyph face, byte-identical

- **Reframe:** #10208 read the +0.9 s of a third serif face as a face-load cost. Loading is 2..3 ms (`file_read_bytes` 2 ms, `font_runtime_ttf_default_supported` 1 ms, `try_load_runtime_ttf` 2 ms). The cost is the first raster of each (face, size, glyph): a page with ONE face goes 2.76 s for 1 glyph, 3.65 s for 15, 4.57 s for 30, and a second size of the same 15 costs the same +1.1 s. A new face only brings 15 cold glyphs with it.
- **Breakdown** (interpreter lane, the catalog's `SIMPLE_EXECUTION_MODE=interpreter`, 15 glyphs at 16px, of 1050 ms): LCD raster `sfnt_render_glyph_lcd_milli` 503 ms in 26 calls (15 at phase 0, 11 quarter-phase cells; inside: edges 165, row scan + FIR 199, cmap/table setup 58, hint 63); grayscale `sfnt_render_glyph_into` 198 ms whose pixels the LCD glyph then replaces; measure 77 ms and `has_glyph` 62 ms, each a full cmap re-parse; about 200 ms outside the glyph path. The interpreter runs about 1 us per basic op, so op count is the lever, not table size.
- **Fixes** (all in `src/lib`, no rendered byte moves):
  - `_selected_outline_gid` (`font_renderer.spl`): the cold glyph path takes the glyph id from the per-face ASCII table (`_gid_warm`, one cmap parse per face) for `has_glyph`, the measure pass and the phased LCD cell. Guarded by `FontRasterizer.has_glyph_reads_selected_blob()` so a foreign provider still answers its own `has_glyph`.
  - LCD first: an LCD-size glyph kept only two receipts of the grayscale render, the advance (already in the measure meta) and "has ink" (`meta[9] > 0`). `sfnt_glyph_gray_row_has_ink` (`sfnt_glyf.spl`) proves the second from the middle pixel row through the same kernel on the same coordinates (`_outline_edges_band`, `_glyf_raster_alpha_rows`). No proof (`:`/`=` have an empty middle row) or no LCD glyph runs the old path unchanged.
  - `_add_edge` no longer aliases its array (`var result = edges` made each push copy: 500 pushes 6.8 ms against 3.3 ms, quadratic beyond, on the JIT too) and `_quad_edges` emits the last split's two chords itself (31 -> 15 calls per curve, same points).
  - `_edge_row_index`: both scanline kernels read only the edges that can reach the pixel row (a superset filter; the exact test and the edge order are kept). Neutral at 16px, it is what makes a one-row raster cheap.
- **Trap:** shifting the outline to raster one row as "row 0" is NOT the same floats (`(-y*s) - (top + r)` against `((-y*s) - top) - r`); the row proof must keep the render's coordinates and select rows in the kernel.
- **Perf** (seed 60799992 bytes 2026-11-17 16:01, 3 runs, median wall; RSS 687..692 MB both sides): serif page with 0/1/2/3/4 faces base 2.58/3.65/4.65/5.71/6.71 s, head 2.61/3.32/4.00/4.59/5.34 s. Sans 4 faces 7.06 -> 5.32 s, mono 7.20 -> 5.53 s, a 10-size 1..18.72px page 24.8 -> 17.4 s.
- **Byte-identical** base vs head (`cmp` of the PPMs): serif 0..4 faces, sans and mono all four styles, 30 glyphs, two sizes, sizes 1..18.72px incl. fractional, 24/40/49/60px, and the JIT/Vulkan lane.
- **Spec:** `test/01_unit/lib/common/encoding/sfnt_glyf_public_api_spec.spl`, 2 new cases (the row proof is never true for a bitmap the render leaves empty, over ASCII at 1/3/16px; input rejection). Base 10/10 with the two absent, head 12/12.
- **Catalog** (900x760, one run each, PPMs identical on all eight): overview 21.7 -> 18.9 s, html 44.4 -> 42.5, css-layout 47.3 -> 44.9, css-paint 52.4 -> 48.6, forms-media 42.3 -> 39.3, animation 42.5 -> 40.0, evidence 13.3 -> 12.2, tab-bar 6.2 -> 5.5. Glyph raster is 5..13% of a catalog page; the rest is layout and paint.
- **Left on the table:** the phase-0 LCD cell of a glyph that is then drawn from a quarter-phase cell (11 of 26 LCD rasters here, about 200 ms per face) and the LCD raster itself (about 12 ms per glyph).

## 2026-11-18 — Large text sits on Chrome's baseline row (grayscale frame, blockified inline half-leading)
- **Measured (Chrome 159, `H`, Liberation Serif / Sans, ink rows with dark > 380):** the 60px serif glyph of #10208 was two rows high for two separate reasons, one row each.
- **Cause 1, layout** (`align_inline_line_baselines`, `simple_web_html_layout_renderer_layout_foundation.spl`): a text run takes its own floored half-leading only when the line owner is not `display:inline`. A floated or absolutely positioned `<span>` is blockified (CSS 2.2 9.7) but its `display` still reads `inline`, so the run got none. One row at `line-height: normal` wherever the rounded line gap is 2 px or more (serif from 40px, sans from 48px), and the WHOLE half-leading with an authored line-height: abs span `16px/40px` painted rows 13..23 (Chrome 24..34), `48px/1` 21..52 (Chrome 18..49). Fix: the condition also accepts `float_mode != 0`, `position_absolute`, `position_fixed`.
- **Cause 2, raster** (`_gray_frame`, `src/lib/common/encoding/sfnt_glyf.spl`): the grayscale bitmap (device size above 48 px: every dpr4 glyph, 1x from 49px) hung from its own ink top with `height = ceil(ink height)` and `bearing_y = round(min y)`, so the ink bottom floated up to one row above the baseline, by a different fraction per glyph. Chrome keeps the outline unhinted there but counts rows from the baseline (96 device px serif `H`: bottom row solid 765, top row partial 561; ours was 573 bottom / 765 top). Now `bottom = floor(min y)`, `top = ceil(max y)`, `bearing_y = bottom`, shared by `sfnt_measure_glyph_into`, `sfnt_render_glyph_into` and `sfnt_glyph_gray_row_has_ink`. Below 49 px the old frame stays (Chrome paints LCD there; that raster is unmeasured for other consumers).
- **Rows, abs span at top 0, Chrome / base / head:** serif 40px 11..36 / 10..35 / 11..36; 48px 12..43 / 11..42 / 12..43; 60px 15..53 / 13..51 / 15..53; 72px 18..64 / 16..62 / 18..64. Sans 48px 11..43 / 10..42 / 11..43; 60px 14..54 / 12..52 / 14..54; 72px 16..65 / 15..64 / 16..65. dpr4 UA `<h1>` sans 115..202 / 114..201 / 115..202. UA `<h1>`/`<h2>` at 1x already matched (29..49, 86..100).
- **Spec:** `test/01_unit/browser_engine/large_text_vertical_placement_chrome159_spec.spl` (4 cases, 0/3 on base before AC-4 existed, 4/4 now).
- **Re-pin (engine value, toward Chrome):** `web_device_scale_spec` 4x `Hg` ink 1629 -> 1625 (Chrome 1640). Per-pixel mismatch against Chrome 664 -> 445 of 15,360, summed channel difference 191,742 -> 75,900.
- **Catalog:** 1x css-layout 2.22 -> 2.19 (row lowered), others equal. dpr4 base/head: overview 0.73/0.65, html 2.74/2.60, css-layout 3.59/3.42, css-paint 4.23/4.06, forms-media 5.21/5.16, animation 3.85/3.81 (row kept), evidence 0.57/0.50, tab-bar 0.30/0.30; six rows lowered.
- **Residual:** at 1x above 48px Chrome still hints the grayscale outline (cap top on a whole row, edges 765/765); ours keeps a partial top row (serif 60px row 14 at 25%, sans 49px row 11 at 75% where Chrome starts at 12). `g` at 60px sans: Chrome 24..66, head 23..67, base 21..65. That needs the blue-zone knots on the gray raster at dpr 1 only, and the raster does not know the dpr. At dpr4, block tops below the first line still drift (CSS-snapped line heights, the device-px line lane).
- **Trap:** `git worktree add` for a base run costs 2.8 GB. With the change committed, `git checkout origin/release/1.0.0 -- <changed src files>` in the lane worktree gives the same base, and `git checkout HEAD -- <files>` restores it.

## 2026-11-19 — LCD cold glyph: undrawn phase-0 cells deferred, raster reads only the edges a sample crosses (byte-identical)

- **Why the phase-0 cell was built at all:** `stage_text_with_advances_configured` reads every glyph of a run through `get_glyph` before the pens are known (`_glyph_pen_advances`, then three loops in `_stage_text_active`), and `get_glyph` only knew how to answer with a rastered cell, which the quad loop then put into the atlas. `_lcd_apply_pen_phases` runs last and swaps every quad whose exact pen rounds to quarter 1..3 (and every quad of a fractional-size run) for a phase cell. For such a glyph the pass had read the phase-0 cell's metrics only (advance, width, height, bearings); its pixels and its atlas cell were never drawn.
- **Fix 1, deferral** (`font_renderer.spl`): while that one pass runs (`lcd_defer_cells`), a cold LCD glyph is answered with its metrics alone, `CachedGlyph.lcd_frame_only` (`_lcd_frame_glyph`, from `sfnt_lcd_outline_frame`: same width, height and bearings as the raster, no pixels). Its quad is staged with `atlas_x = -1`. `_lcd_apply_pen_phases` swaps in the phase cell as before; `_lcd_resolve_deferred_cells` then rasters only the cells still drawn at phase 0 and names them in the dirty rects (`_lcd_publish_cells`, the block the phase cells already used). `get_glyph` outside the pass never returns a frame: a cached frame is filled in place first (`GlyphCache.fill_frame`). An atlas that cannot take a deferred cell is reset and the run staged again with every cell up front.
- **Fix 2, one outline per glyph** (`sfnt_glyf.spl`): `sfnt_render_glyph_lcd_milli` is now `sfnt_lcd_glyph_outline` (parse, x scale, hint, vertical frame, advance: nothing the phase touches) followed by `sfnt_lcd_outline_raster(outline, phase)`. The renderer keeps the outline per (face, glyph, size, x milli) in `_lcd_outlines`, so the second to fourth phase of a glyph, and the fill of a deferred cell, skip the parse and the hint.
- **Fix 3, the raster** (`sfnt_glyf.spl`). `sfnt_render_glyph_lcd_milli` at 16px by glyph index: 14.8 -> 10.8 ms per call; the raster alone, on a cached outline, is 8.0 ms.
  - `_lcd_outline_edges` leaves out the chords no sample scanline crosses. A curve is always 16 chords, and the kernel reads an edge only at sy = (2t + 1) / 8: 76% of the edges of a 12px glyph, 71% at 16px, 63% at 24px and 49% at 40px lay between two scanlines, built and indexed for nothing. A whole sub-curve is skipped when the y range of its three control points holds no scanline.
  - `_edge_sample_index` indexes edges by sample scanline instead of by pixel row (`_edge_row_index` made the kernel test each of a row's edges four times).
  - `_lcd_accumulate_row` takes its crossing scratch from the caller, and reports the subpixel span it wrote; the FIR and the gray plane are computed over that span plus the filter's reach only. The rest of the row is the 0 it was allocated as.
- **Trap, and a bug filed:** a deferral that keeps its frames OUT of the renderer's `GlyphCache` changes pixels on any page with more than 8 (face, size) pairs. `get_glyph_advance_milli` refills an evicted advance slot from the glyph cache with `advance * 1000`, a whole pixel, so which glyphs are in that cache decides the pens (and whether a run gets quarter phases at all). The first draft rendered sizes 1..15 in four faces differently on the 1, 4, 8, 12 and 15px lines. The frames are therefore inserted into the glyph cache at the moment base inserted the rastered glyph, and filled in place. `doc/08_tracking/bug/glyph_advance_refilled_whole_px_from_glyph_cache_2026-11-19.md`.
- **Trap:** `_lcd_resolve_deferred_cells` and the fill path must not rescan. `_font_atlas_entry_index` and the cross-instance raster-key scan are linear in everything rastered so far; one extra scan per resolved quad made the 120-pair page slower than base (110.9 -> 123.9 s user; 109.9 -> 108.7 after) until the resolve pass kept its own codepoint list and the fill skipped the key scan.
- **Trap:** edges cannot be shared between phases. The phase enters as `x * scale - (x0 - phase / 4)` before the midpoint splits, so a translated edge list is not the same floats; only y, the direction and the sample index are phase-free. Not done.
- **Cold glyph now** (16px, interpreter lane, per glyph): measure 1.7 ms, ink row proof 2.7, outline 2.7, raster 8.0. Base was 1.7 + 2.7 + 14.8, plus another 14.8 for a phased glyph.
- **Perf** (seed 60799992 bytes 2026-11-17 16:01, interpreter lane, 3 interleaved runs, median wall, load 3.6; RSS 688..712 MB both sides): serif page with 0/1/2/3/4 faces base 2.57/3.28/3.96/4.69/5.31 s, head 2.58/3.11/3.52/3.97/4.44 s, so 0.69 -> 0.47 s per 15-glyph face. Sans 4 faces 5.44 -> 4.53 s, mono 5.47 -> 4.51 s. Seven fractional sizes in four faces (every glyph phased) 35.3 -> 24.2 s. Sizes 1..15 in four faces 41.5 -> 37.9 s: with 60 (face, size) pairs the advance quirk above puts nearly every glyph on phase 0, so only the raster gain is left.
- **Catalog** (900x760, base and head run side by side, user s): overview 18.7 -> 17.4, html 41.0 -> 40.0, css-layout 43.7 -> 42.2, css-paint 48.8 -> 47.5, forms-media 38.9 -> 37.6, animation 39.6 -> 38.5, evidence 11.7 -> 11.2, tab-bar 5.0 -> 4.7. About 3%: glyph raster is a small part of a catalog page, and those pages are past 8 (face, size) pairs. At dpr4 the pairs differ by less than the run-to-run noise.
- **Byte-identical** base vs head (`cmp` of the PPMs): serif 0..4 faces, sans and mono four faces, 30 glyphs, two sizes, 24/40/49/60px; serif, sans and mono in all four styles at every size 1..60px, at 1..15px with dpr4, and at seven fractional sizes; all eight catalog pages at 1x and dpr4; the JIT + Vulkan lane (three families, fractional page). Raster level, `sfnt_render_glyph_lcd_milli` hashed over ASCII 33..126 x 4 phases: Liberation Serif at every size 1..60 (22,560 cells), Sans, Sans Bold, Mono, Serif Italic and Mono Bold Italic at 29 sizes 1..60 (10,904 each), all six at seven sizes with a .72 fractional x scale.
- **Spec:** `advance_staging_pen_drift_spec.spl` AC-4..6 (the atlas holds only the cells the run draws: base 24 cells for 15 drawn, head 15; a deferred run equals an eagerly rastered one cell for cell; a glyph read afterwards has its pixels) and `sfnt_glyf_public_api_spec.spl` (the outline frame is the raster's metrics at every phase). Base 4/6, head 6/6 and 13/13.
- **Left on the table:** the measure pass, the ink proof and the outline each parse the table directory and the glyph (three parses, about 2.5 ms of the 15 ms cold glyph). `cache.lookup`, `_font_atlas_entry_index` and the raster-key scan are linear and run per glyph per run; on the 60-pair page staging is 21 s of 40 s.

## Images

- Raster (software) lane paints `<img>` only via `simple_web_layout_render_html_software_pixels_with_images(html, w, h, images)`; the plain entries paint none. The painter (`_fb_paint_img_clip`, paint_raster) runs in document order right after the node's box paint, with Draw IR geometry via the shared `html_image_fit_size`. Nearest-neighbour is exact only for uniform images (`# ponytail:`); overlapping-paint opacity cells (`tg_page` (50,12)) stay un-admitted on the raster. Spec: `test/01_unit/browser_engine/img_raster_chrome159_spec.spl`.

- Raster per-corner borders (2026-11-18): differing radii + solid sides go through `fb_border_ring_per_corner_clip` (pixel-centre outer mask minus elliptical inner corners, same model as Engine2D `typed_border_ring`); uniform radii keep the AA arc painter. Pinned by `border_per_corner_radius_chrome159_spec`.

- Outline phase (2026-11-18): in-flow outlines paint after their context's in-flow members, before positioned children (raster: after pass 1; Draw IR: `<id>#outline` twin flushed at the context boundary).

## 2026-11-18 — atomic inline `vertical-align: middle` centres the margin box on baseline + x-height/2

- **Was:** a `middle` inline-block / `<img>` / form control never entered `align_inline_line_baselines`: it stayed at the line top (y=0) for every margin and the line only grew to its border box. `<img>` and `<input>` (which this engine carries as `display:inline`) also missed the margin-box path for `top | bottom | text-top | text-bottom`, because `inline_atomic_valign` rejected every `display:inline` box.
- **Rule (Blink):** with X = `LayoutUnit::FromFloatRound(x-height / 2)` (1/64 px) and M the margin-box height, the margin box spans `[baseline - X - M/2, baseline - X + M/2]`; the line's ascent / descent are the max of the strut and those two reaches. x-height is Skia's: OS/2 `sxHeight` (Liberation Sans 1082/2048, Liberation Serif 940/2048), 0.56 x ascent for a face without one.
- **Fix:** `sfnt_blob_x_height_units` (`sfnt_kern.spl`) reads `[sxHeight, upem]`; `browser_face_x_height_units` (`font_provider.spl`) resolves the style's face with the same candidate walk as ascent/descent and memoises per face file; `inline_middle_half_x_height_64` + the `middle` branches in `align_inline_line_baselines` (`simple_web_html_layout_renderer_layout_foundation.spl`) keep the reach in 1/64 px, snap the box top half up (the row Chrome paints on) and the line height to the rounded sum. `inline_atomic_valign` now treats a replaced element / form control as atomic whatever its `display`.
- **Chrome 159 vs base vs head** (y of a 20x10 box after "x", div height): 16px Liberation Sans no margin 4.766,18 / 0,18 / 5,18; `margin-top:6px` 7.766,18 / 0,18 / 8,18; `margin:5px 0` 5,20 / 0,18 / 5,20; 16px serif `margin:5px 0` 5.328,20.328 / 0,18 / 5,20; 24px Liberation Sans no margin 10.656,28 / 0,28 / 11,28; `<input>` 24px 5.156,28 / 0,28 / 5,28. Full matrix (5 keywords x 3 fonts x {inline-block 10/40 px, img, input} x 8 margins = 480 cells, rounded half up): base 260 wrong, head 0 wrong. Painted rows at 1x equal Chrome's (5..14, 8..17, 5..14, 11..20).
- **Spec:** `vertical_align_middle_margin_chrome159_spec` (10 cases, 0/10 on base, 10/10 now).
- **Residual:** boxes stay CSS-snapped at device scale > 1, and Chrome lays out in device px there (64 px face: baseline 59, not 4 x 14). dpr4 painted top in device px, Chrome / head (base lays every one out at y=0): 16px Sans 22 / 20, `margin-top:6px` 34 / 32, 24px Sans 42 / 44, serif `margin:5px 0` 23 / 20. A line's fractional height (20.328) is rounded, so the block below can sit up to half a px off. `middle` on a plain `display:inline` element (a span) is still unhandled.

## 2026-11-18 — grid item margins resolve against, and fill, the grid AREA

- **Rule (CSS Grid 6.1 / 11.1, Chrome 159):** a grid item's containing block is its grid area. Percent margins on ALL four sides are of the area's inline size (the spanned tracks plus the gaps between them), never the grid container's width. An auto-width item's margin box fills the area (`x += margin-left`, `w = area - margin-left - margin-right`); a specified width (px or percent) still resolves against the whole area. Vertical margins are part of an implicit row's size.
- **Was (wider than percent):** the grid loop in `layout_with_style_flow` (`..._layout_engine.spl`) read `margin_t` / `margin_b` as whole px (`10%` = 10 px, the pre-#10039 legacy value), ignored horizontal item margins entirely (px too) and sized implicit rows from the border box, so every item margin ran into the next row.
- **Fix:** `grid_child_width` (the area) is computed first; `grid_margin_l/r` = `resolve_horizontal_margin_px(.., area)` (auto = 0 as before), `grid_margin_t/b` = `vertical_margin_px_in(.., area)`; x and the auto width use them; an implicit row grows to `height + margin_t + margin_b`; the child style goes through `style_with_resolved_percent_margins(.., area, ..)` so no reader sees the negative milli.
- **Chrome 159 / base / head** (x y w h relative to a 400 px grid): `100px 300px` + `margin:10%` item 1 10 10 80 20 / 0 10 100 20 / =Chrome, item 2 130 30 240 20 / 100 10 300 20 / =Chrome, grid h 80 / 20 / 80; `1fr 3fr` `margin:25%` 175 75 150 10 / 100 25 300 10 / =Chrome; `1 / span 2` over a 20 px gap `margin:10%` 22 22 176 10 / 0 10 220 10 / =Chrome; `width:50%;margin-left:10%` in the 300 px track 130 0 150 10 / 100 0 150 10 / =Chrome; explicit 60 px row, 200 px track, `margin:10%` stretched 20 20 160 20 / 0 10 200 40 / =Chrome; px `margin:11px` 11 11 78 20 / 0 11 100 20 / =Chrome.
- **Trap — a percent `width` must NOT see the margin-reduced width.** `layout_with_style` resolves a percent width against the available width it is passed, so only an auto-width item gets `area - margins`.
- **Still open** (`doc/08_tracking/bug/web_percent_padding_unparsed_and_grid_bare_span_2026-11-18.md`): percent PADDING is not parsed anywhere (`_padding_length_px` rejects `%`, the declaration is dropped), so grid-area padding cannot be compared yet; a bare `grid-column:span N` normalizes to "" (`1 / span N` works); `normal` stretch only happens in explicit rows; auto inline margins and `justify-self` do not shrink-to-fit.
- **Spec:** `test/01_unit/browser_engine/grid_item_percent_margin_chrome159_spec.spl` (7 cases, 0/7 on base, 7/7 now).
- **Gates (blend seed):** catalog 1x base = head = rows on all 8 pages (1.14 / 2.35 / 2.19 / 2.43 / 2.33 / 2.40 / 0.68 / 0.42); dpr4 base = head = rows on 7 pages, animation 3.81 base vs 3.78 head (row 3.85 left alone, the page is time-sampled). No catalog page has a grid item with a margin, so no row moved. Matrix PASS (979 cells, 85 mismatching, no new id). css-layout 1x wall / RSS, 2 runs: base 47.6 s, 45.8 s / 767-774 MB; head 43.7 s, 43.8 s / 773 MB.
## 2026-11-18 — An inline box sits on the line baseline, not centred (Chrome 159)
- **Rule:** an inline non-replaced element's content-area top is `line ascent - its own face ascent` (CSS 2.2 10.8.1). `align_inline_line_baselines` centred the content area in the line box (`node_is_half_leaded`). That is the same place for the line's own font and wrong for any other size.
- **Chrome / base, top of the second box in `<div style="font:F"><span>H</span><X>H</X></div>`:** 16px/1.5 Liberation Sans `<small>` 5 / 4, 12 px span 6 / 5; 16px normal `<small>` 2 / 1, 12 px span 3 / 2. Same-size boxes (`code`, `kbd`, `strong`, a serif span) were already equal.
- **dpr4, first/last ink row of the second run, Chrome / base / head:** Sans `<small>` 33/69 / 29/64 / 33/68; Serif `<small>` 34/68 / 29/62 / 33/66; Sans `<b>` 10.72px 41/69 / 36/66 / 40/70; 12 px span 37/69 / 33/65 / 37/69. This was the "`<small>` 5 rows high" offset.
- **Fix:** `simple_web_html_layout_renderer_layout_foundation.spl`, the `node_is_half_leaded` arm: `aligned_line_y + ascent - inline_content_area_ascent(node) - (bh - content_area_height) / 2`.
- **Pin:** `test/01_unit/browser_engine/inline_box_baseline_alignment_chrome159_spec.spl` (4 cases; 1/4 on base, the guard; 4/4 now).
- **Matrix:** 82 mismatching cells, 0 new; `tt-h1-small-c`, `ln-tt-h1-small-c` and `ln-fontin-fs10-c` left the baseline.
- **Catalog:** 1x and dpr4 equal every row on all 8 pages (the only `<small>` is below the 760 px viewport of the html page).
- **Perf** (html 1x): base 40.88 / 40.44 s, head 40.75 / 40.89 s; max RSS 772-785 MB on both.
- **Measured, NOT landed — device font size at dpr4.** `draw_ir_device_scale` scales `font-size` as round(css) x k. Scaling from `font-size-milli` (round(css x k), with `text_device_painter_dy` reading the ascent at that size) is exact in isolation: `HHHHHHHH` rows, Chrome / base / patched, Sans 13.3 21/56 / 20/55 / 21/56; 14.4 23/61 / 23/60 / 22/61; 15.5 24/66 / 24/64 / 24/66; 17.6 29/76 / 29/77 / 29/76; Serif 22/56 / 22/55 / 22/56; 23/60 / 23/59 / 23/60; 26/65 / 25/63 / 26/65; 29/74 / 29/75 / 29/74. An isolated UA `<h3>` line goes from 9048 to 7150 mismatched px.
  - **Why it still makes two pages worse (dpr4 html 2.60 -> 2.61, forms-media 5.16 -> 5.17):** only the `Feature examples and support` h3 band moves (html rows 2160..2280 +1115 px, forms-media rows 1720..1840 +1425 px; the first html h3, rows 640..720, improves by 304). That h3 is placed too high before the change: Chrome lays the blocks above it out in device px. `--dump-dom` at `--force-device-scale-factor=4` against 1x: forms-media h3 top 429.80 vs 428.53 (text input 33.25 not 33, textarea label 56 not 55, button 33.25, output 18 not 17); html h3 538.32 vs 538.05 (the `<p>` with `kbd` / `samp` / `var` is 24.25 tall). Simple keeps the 1x tops, so the h3 is 5 device rows high on forms-media and 1 on html; the 76 px glyphs of the base (baseline 2 rows lower) hid part of it.
  - **Order to land it:** device-px heights of form controls and of mixed-font lines first, then the size patch.
  - **`sub` / `super` at dpr4:** Blink adds its 1 px in zoomed units: the shift is `k * size / 5 + 1` and `k * size / 3 + 1` device px (14 and 22 rows in a 16 px line at k=4), not k x the CSS shift (16 and 24). With the size patch every sub / sup row is Chrome's (Sans sub 47/83 vs 48/83, sup parent 35/78 exact; Serif exact). Without it the Serif sub bottom moves two rows away (82 -> 80), so it waits for the size patch.
  - **Also seen at dpr4:** a text `<input>` value is painted 14 rows low (47/79, Chrome 33/69); `pen-origin-milli` is not scaled by k and the grayscale path (above 48 device px) ignores it, so a mid-line run starts up to 2 device px right of Chrome's.
- **Trap:** `origin/release/1.0.0` is a shared ref: another lane's fetch moves it under you. Pin the base sha for any base-vs-head file swap.

## 2026-11-18 — percent padding, and bare `span N` grid placement

- **Rule (CSS 2.2 8.4, Chrome 159):** percent padding resolves on ALL four sides against the containing block's INLINE size — the parent content width (block, inline, inline-block, float, flex item), the grid AREA width (grid item), the padding box (absolutely positioned box). `padding-top:25%` in a 100 px grid track is 25 px, never 25% of a height.
- **Was:** `_padding_length_px` (`..._declarations.spl`) returned -1 for a `%` token, which dropped the whole `padding` declaration in every layout context.
- **Fix:** a percent is kept in `Style.pad_{l,t,r,b}_pct` (percent x 1000; the px slot stays 0, so an unresolved reader sees the old "no padding", never a sentinel). The cascade moves both through one slot codec (`padding_slot` / `padding_slot_px` / `padding_slot_pct_milli`: >= 0 px, -1 reject, <= -2 percent) so `padding-top:4px` after `padding:10%` clears only that side. `style_with_resolved_percent_padding(st, containing_w)` (layout_foundation) floors to whole px and clears the percent slots; it is called where each path first binds the child style: the block/inline/float loop (`cst`), `flex_item_percent_style` and the column-flex bindings, the grid loop (against `grid_child_width`), `absolute_child_style` / `absolute_outer_width` (against the padding box).
- **Trap — intrinsic walks read `styles[i]`, not the resolved style.** `intrinsic_text_width` / `flex_item_max_content_width` add the AUTHORED padding, where a percent is 0. Every shrink-to-fit width therefore adds `percent_padding_extra_w(styles[i], resolved)`: the inline / inline-block pen width, the float fit, the abspos shrink-to-fit, and `row_flex_item_auto_intrinsic_w`. Without it an auto-width float around a 50x10 box with `padding:5% 10%` was 50 wide (Chrome 130).
- **Trap — paint reads `styles[i]` too.** Children and text are placed by layout, so they are right (a `padding:10%` page is pixel-identical to its px twin), but paint-side content-box readers (replaced content box, `background-clip/origin:content-box`, input text inset) still see padding 0 for a percent. Open.
- **Bare `span N`:** `normalized_grid_placement` now keeps `span N` (auto start) and turns `span N / L` into the definite `L-N / L`; `grid_placement_start` reads a leading `span` as auto (`parse_int("span 2")` is 2 — it used to become line 2); `grid_placement_span` got the no-slash branch.
- **Auto-placement had to grow with it** (grid loop in `layout_with_style_flow`): the occupancy grid now tracks ROW spans; an auto-row item is searched from a sparse-packing cursor (CSS Grid 8.5 — the old scan from cell 0 back-filled the hole a full-row span leaves, Chrome never does); items with a definite row AND column mark their cells in a pre-pass, whatever the source order; an item spanning only explicit rows stretches to `grid_track_span_size` of them.
- **Chrome 159 / base / head** (x y w h in a 400 px container): block `padding:10%` 0 0 400 90 / 0 0 400 10 / =Chrome, its child 40 40 320 10 / 0 0 400 10 / =Chrome; `width:50%;padding:10%` 280x80 / 200x1 / =Chrome; border-box child 40 40 120 10 / 0 0 200 10 / =Chrome; flex items 180x100 + 220x100 / 100x20 + 300x20 / =Chrome; grid `padding:5%` in a 300 px track 300x30 / 300x1 / =Chrome; `padding-top:25%;height:10px` in a 100 px track h 35 / 10 / =Chrome; abspos 130x90 / 50x10 / =Chrome; `grid-column:span 2` 0 0 220 10 / 0 0 100 10 / =Chrome; `span 2;margin:10%` 22 22 176 10 / 10 10 80 10 / =Chrome; auto item after a full-row span 0 20 100 10 / 240 0 100 10 / =Chrome; `grid-row:span 2` over 30px 30px h 60 / 30 / =Chrome. All 77 measured rects: base 13 equal, head 77 equal.
- **Still open** (`doc/08_tracking/bug/web_percent_padding_unparsed_and_grid_bare_span_2026-11-18.md`): stretch in an implicit grid row (`padding:10%` beside `padding:5%`: Chrome 30/30, here 20/30); sub-px percent padding (floored); `grid-auto-rows`; the paint-side readers above.
- **Spec:** `test/01_unit/browser_engine/percent_padding_grid_span_chrome159_spec.spl` (23 cases, one small page each; 0/23 on base, 23/23 now). `simple_web_padding_units_spec` re-pinned: `padding:10%` used to be the "unsupported unit" example; it now asserts the percent slots (Chrome resolves it), and `10q` is the dropped unit.
- **Gates (blend seed):** catalog 1x base rows = head on all 8 pages (1.14 / 2.35 / 2.19 / 2.43 / 2.33 / 2.40 / 0.68 / 0.42); dpr4 base = head on all 8 (0.65 / 2.60 / 3.42 / 4.06 / 5.16 / 3.81 / 0.50 / 0.30). No catalog page uses percent padding or `grid-column` / `grid-row`, so no row moved. Matrix PASS (979 cells, 85 mismatching, 149 ids, none new, none stale). css-layout 1x wall / RSS, 2 runs: base 45.8 s / 767 MB, 45.3 s / 772 MB; head 43.8 s / 771 MB, 43.9 s / 769 MB.

## 2026-11-19 — grid implicit rows stretch, `grid-auto-rows`, painted percent padding

- **Rule (CSS Grid 11.5 / 12.5, Chrome 159):** a content sized row is only known after EVERY item in it, so stretch (`align-items: normal | stretch`), `center` / `end`, and the offset of every later row cannot be decided while the items are laid out in source order.
- **Was:** one pass. Only items in explicit rows stretched (`grid_row + grid_row_span <= explicit_rows.len()`), an item spanning columns never did, `center` / `end` did nothing, a definite-row item laid out before an earlier row grew kept a stale y, and a row-spanning item put its whole height in its first row.
- **Fix (grid branch of `layout_with_style_flow`, `..._layout_engine.spl`):** pass 1 places + measures each item and records (node, row, span, x, y, w, margins, height, style); rows are then finished (a spanning item shares its deficit equally among the content sized rows it spans; `fr` implicit rows take the largest content per `fr`); pass 2 re-lays ONLY items whose final y moved, that stretch to a content sized row, or that are centred / end-aligned. `grid_row_fixed[row]` (explicit row, or a `grid-auto-rows` length) marks rows that are final up front: their items still stretch in pass 1, so an all-explicit grid pays nothing.
- **`grid-auto-rows`:** `Style.grid_auto_rows`, normalized by `normalized_grid_auto_tracks` (`..._declarations.spl`) to `<N>px` | `auto` | `<N>auto` (`minmax(<length>, auto)`) | `<N>fr`, cycled over the implicit rows. Unsupported tracks (`minmax(<length>, <length>)`, `fit-content()`) drop the declaration. `grid-auto-columns` came later the same day (next 2026-11-19 entry): columns need placement BEFORE sizing.
- **Trap — `style_with_width` is a LAYOUT clone.** It rebuilds the Style from a field list. It dropped the Grid fields, so since percent padding landed a grid container with `padding:5%` (or `max-width:75%`, or a percent block margin) was laid out as a block; it now restores them like `style_with_height`. It also drops paint-only fields (the top / bottom border colours went missing when it was used for paint), so paint must never use it: copy with `Style.copy_from`.
- **Painted percent padding:** paint reads `styles[i]` (percent padding px 0). `web_styles_with_painted_percent_padding(nodes, styles, bx, bw)` resolves it from the laid-out boxes (parent content width past inline ancestors; parent padding box for abspos; grid area = track span starting at the last track at or before the item's left edge) and is applied at the two paint entries only: `paint` (software raster) and `_simple_web_layout_compose_retained` (draw-IR). The retained / hit-index state keeps the authored styles, so a re-layout still sees the percent. No percent on the page = the same array back, no copy.
- **Which lane paints a test page:** `simple_web_engine2d_render_html_pixels` sends a page with text through the draw-IR lane and a text-less page through the software `paint`. A paint fix checked on a text-less probe has only exercised the second; add a text page (or a px twin) before calling it done.
- **Percent padding rounds to nearest** (was floored): `padding:1.7%` of 333 = 5.66: Chrome child y 5.656 / box 21.31, floor 5 / 20, round 6 / 22.
- **Chrome 159 / base / head** (x y w h in a 400 px container): `padding:10%` beside `padding:5%` 100x30 / 100x20 / =Chrome; auto item beside `height:40px` 200x40 / 200x1 / =Chrome; `align-items:center` 10 px item in a 40 px row y 15 / 0 / =Chrome; column-spanning item 200x40 / 200x10 / =Chrome; `grid-auto-rows:50px` third item 0 50 100 50 / 0 1 100 1 / =Chrome; `1fr` rows 60+60 / 60+20 / =Chrome; `span 2;height:60px` beside two 10 px items, second item y 30 / 60 / =Chrome; grid container `padding:5%` children 100 px side by side / 360 px stacked / =Chrome. Paint, whole-frame mismatch vs Chrome: `background-clip:content-box` with `padding:10%` 52.50 % -> 0.00 %; `background-origin:content-box` 52.50 % -> 0.00 %; grid item 3.75 % -> 0.00 %; abspos 17.50 % -> 0.00 %; text page 52.69 % -> 0.32 % (= its px twin).
- **Still open** (`doc/08_tracking/bug/web_percent_padding_unparsed_and_grid_bare_span_2026-11-18.md`): fractional layout units; px-level paint gaps (input background ignores `padding-left`; a flex item's `background-clip:content-box` in the draw-IR lane).
- **Spec:** `test/01_unit/browser_engine/grid_auto_rows_stretch_paint_padding_chrome159_spec.spl` (31 cases; 0/31 on base, 31/31 now).
- **Gates (blend seed):** catalog 1x base rows = head on all 8 pages (1.14 / 2.35 / 2.19 / 2.43 / 2.33 / 2.40 / 0.68 / 0.42); dpr4 base = head on all 8 (0.65 / 2.60 / 3.42 / 4.06 / 5.16 / 3.81 / 0.50 / 0.30) — no catalog page has a content sized grid row with unequal items, `grid-auto-rows` or percent padding, so no row moved. Matrix PASS (979 cells, 82 mismatching, 146 ids, none new, none stale). Mandatory specs 123 / 131 / 68 / 22 green; the three coverage specs fail the same 5 names on base and head. css-layout 1x wall / RSS, 2 runs: base 45.2 s / 769 MB, 46.5 s / 754 MB; head 43.8 s / 770 MB, 43.8 s / 772 MB.
## 2026-11-18 — Lines and form controls take their device-px height at device scale > 1 (Chrome 159)

- **Rule:** at `--force-device-scale-factor=k` Chrome lays out in device px, so a box is a whole number of DEVICE px tall. Measured (`getBoundingClientRect`, CSS px, k = 1 / 2 / 3 / 4, `padding:8px;border:1px` controls in a 16px/1.5 Liberation Sans page):
  - text `<input>` and `<button>`: 33 / 33.5 / 33 / 33.25. The `normal` line of the 13.333 px UA font is the face's per-part rounded sum at 13.333k px: 15, 31, 45, 61.
  - `<select>`: 35 / 35 / 34.667 / 34.75. Its inner block padding is round(1.5k) device px (2, 3, 5, 6), not k x 2.
  - `<textarea>` (2 rows, monospace): 48 / 49 / 48.667 / 49.5; its label 55 / 55.5 / 55.667 / 56 (the textarea plus the strut's device descent, 26 at k=4).
  - a 16px/1.5 line holding a 13 px monospace `code` / `kbd`: 24 / 24 / 24.333 / 24.25 (97 device px at k=4: ascent 70, descent 27).
- **Was:** every height stayed whole CSS px x k, so each block below such a box was up to 2 device px off and the offsets added up: the forms-media h3 under the form sat 5 device rows high (Chrome top 429.80 at k=4, 428.53 at 1x).
- **Fix (`simple_web_html_layout_renderer_layout_foundation.spl`):**
  - `align_inline_line_device_dy` now mirrors the DESCENT too and returns the line's device height minus k x (CSS ascent + descent). `align_inline_line_baselines` hands it back as `InlineLineAlignment.height_frac_milli` (milli CSS px), only where the baseline pass set the line height and no `middle` / top / bottom box is on the line.
  - The block cursor adds it to `cy_frac` at its seven line-advance sites (`..._layout_engine.spl`), so it reaches the parent through `end_frac_milli` like every other residual.
  - `g_box_device_extra_h` (device px per node, k > 1 only): the form-control branch records `form_control_device_extra_h`, the block path records its own end residual. A line reads it for its atomic boxes: above the baseline for a bottom-edge box (textarea, checkbox), below it otherwise.
  - `style_device_font_milli` / `style_is_ua_control_font`: the UA control font is carried as 13 px with a 1.2 ratio; device metrics use the real 13.333 px / `normal` (61 device px at k=4, where 13 x 4 x 1.2 gave 62).
- **Trap — an inline container must not take the fraction.** A `<small>` runs its own text through the same line pass; adding its 0.75 px excess to its cursor made the inline box 20 px instead of 19 and moved its run 8 device rows up (`inline_box_baseline_alignment_chrome159_spec` AC-4: 25/60 against Chrome 33/69). `height_frac_milli` is 0 when the line's container is `display:inline`; the line around it reads the box's device reach from its struts.
- **Re-pins toward Chrome** (that spec, AC-4, second run first/last row, Chrome / was / now): Sans `<small>` 33/69 / 33/68 / 34/69; Serif `<small>` 34/68 / 33/66 / 34/68; Sans `<b>` 10.72 px 41/69 / 40/70 / 41/69. The 12 px span stays 37/69.
- **Matrix:** PASS, 979 cells, 82 mismatching, no new and no stale id. Catalog 1x equals every row.
- **Boxes stay CSS-snapped:** only the cursor moves. An input's own border box still paints 132 device rows, not 133. Lines 2..n of a wrapped run and later lines of the same block keep k x CSS.
- **Device font size, landed with it** (the patch held by #10262): `draw_ir_device_scale` scales `font-size` from `font-size-milli` (14.4 px -> 58 device px), `text_device_painter_dy` reads the ascent at that whole size, and `vertical_align_baseline_shift_device` is `k * size / 5 + 1` (sub) / `k * size / 3 + 1` (super) device px.
- **Pin:** `test/01_unit/browser_engine/device_px_block_height_chrome159_spec.spl`. Base 1/3 (the 1x guard), head 3/3.
  - AC-1 marker rows at k=4, Chrome = head / base: R197-236 G440-479 R768-807 G941-980 R1078-1117 G1215-1254 / R196-235 G440-479 R764-803 G936-975 R1072-1111 G1208-1247.
  - AC-3 first/last ink row, Chrome / base / head: 14.4 px 23/61 / 23/60 / 22/61 (only the baseline row is pinned); 15.5 px 24/66 / 24/64 / 24/66; 17.6 px 29/76 / 29/77 / 29/76; `sub` 48/83 / 49/84 / 48/83.
- **Catalog dpr4, base 5bd3ff5651b / heights only / heights + font size:**

  | Page | Base | Heights | + font size |
  |---|---|---|---|
  | overview | 0.65 | 0.62 | 0.62 |
  | html | 2.60 | 2.39 | 2.37 |
  | css-layout | 3.42 | 3.27 | 3.25 |
  | css-paint | 4.06 | 3.56 | 3.54 |
  | forms-media | 5.16 | 3.30 | 3.28 |
  | animation (time-sampled) | 3.81 | 3.39 | 3.34 to 3.37 |
  | evidence | 0.50 | 0.50 | 0.50 |
  | tab-bar | 0.30 | 0.30 | 0.30 |

- **Perf** (forms-media at dpr4, 2 runs): base 114.1 / 112.5 s, 2903 / 2924 MB; head 104.9 / 117.6 s, 2919 / 2928 MB.
- **Open:** device-px HEIGHT of the painted control box (bottom border 1 row high at k=4); the 14.4 px cap top (22, Chrome 23); a `<select>` padding split (top / bottom) was not measured, only its sum.

## 2026-11-19 — empty boxes are 0 px high; `grid-auto-columns` and implicit grid columns

- **Rule (CSS 2.2 10.6.3, Chrome 159):** an auto-height box with no in-flow content is 0 px high. **Was:** `if h < 1: h = 1` at the end of the block path and of the three flex paths (row, wrapping row, column) in `..._layout_engine.spl`, so every empty box was 1 px and shifted its followers by 1 px. **Fix:** the four floors are deleted.
- **Trap — the self-collapsing test leaned on that floor.** It read `child_height <= 1` ("0 and 1 both mean no content"), so a block with 1 px of REAL content (a 1 px rule inside a margin box) also lost its margins. It is `child_height == 0` now. Any other "is it empty" test must use 0 too.
- **Zero height is not "no box".** Readers that test `bh > 0` (hit testing, text-input overlays, gradient tiles, the scroll-reason probe) now skip an empty box. That is what Chrome does; do not re-add a floor to feed them.
- **Rule (CSS Grid 7.6 / 8.5 / 12.5):** the column count of a grid is not its template. A definite column or a span past the template, and column flow once the rows are full, open implicit columns sized by `grid-auto-columns`.
- **Was:** the grid branch ran only with a `grid-template-columns` (else the block path), sized the columns before placing anything, clamped out-of-template placements into the template, and column flow without template rows filled column 1 downwards.
- **Fix (`..._layout_engine.spl`):** placement is its own pass, `grid_item_placements` (the former in-loop code, unchanged in logic), run BEFORE the columns are sized; `grid_item_line_extents` gives the placement grid (row flow: max(template, furthest definite column / span); column flow: one spare column per item, rows = template rows, else the rows the items name, else 1). The grid keeps the columns it used. `grid_column_sizes_with_implicit` then sizes template + cycled `grid-auto-columns` tracks. `Style.grid_auto_columns` uses `normalized_grid_auto_tracks` with `percent_definite` (a whole `N%` stays `<N>%` of the grid width; for rows a percentage is still `auto`).
- **`auto` implicit columns** are the widest margin box lying in them alone (`row_flex_item_auto_intrinsic_w`, or the authored width), then share the free width equally (`justify-content: normal`). `Style.justify_content` defaults to `"flex-start"`, so that value means "not authored" here; an authored `start` / `center` / `end` leaves the columns at their content. Implicit `fr` columns take the free width instead.
- **A grid whose columns all come from the template takes the old sizing path** (`grid_column_count == grid_explicit_column_count`), so existing pages pay one placement pass and nothing else.
- **Grid enters with no template only when** `grid-auto-columns` is set or the flow is `column`. A plain `display:grid` with neither is still the block path (one full-width column either way).
- **Measure before fixing a residue line.** Two of the four residue entries this lane was given were not gaps: `<textarea style="padding:10%;width:100px;height:40px">` is 182 x 122 in Chrome AND here (the recorded "Chrome 100x80" was wrong), and a percent `margin-top` on a grid container is applied (20 px for 5% of 400) wherever the parent really is a formatting-context root. The failing probe used `display:flow-root`, which is not parsed, so the parent was a plain block and ANY first-child top margin collapsed through it.
- **Chrome 159 / base / head** (x y w h in a 400 px container): empty block 400x0 / 400x1 / =Chrome; empty `align-self:start` grid item 200x0 / 200x1 / =Chrome; 10 px item after an empty grid row y 0 / 1 / =Chrome; 5 px block after `margin:8px 0` around 1 px of content y 18 / 9 / =Chrome; `grid-auto-flow:column;grid-auto-columns:100px` third item 200 0 100 10 / 0 20 400 10 / =Chrome; template `100px` + `grid-auto-columns:50px` in column flow, third item 150 0 50 10 / 0 20 100 10 / =Chrome; `grid-column:3` past a `100px` template with `grid-auto-columns:60px` 160 0 60 10 / 0 10 100 10 / =Chrome; `auto` columns around 30 px and 70 px boxes 180 + 220 / 400 stacked / =Chrome; rows `20px 20px` in column flow, fifth item 200 0 100 20 / 0 0 400 1 / =Chrome; `padding:10%` item in a 100 px implicit column 115 5 100 30 / 5 19 400 90 / =Chrome.
- **Still open** (`doc/08_tracking/bug/web_percent_padding_unparsed_and_grid_bare_span_2026-11-18.md`): `display:flow-root` (margin collapsing, float enclosure, float avoidance); an empty inline box opens an 18 px line; an empty block's margin does not collapse through its parent; an empty `<li>` is 0 (Chrome 18, marker line); grid free width is shared in whole px, no `justify-content` track distribution, no auto inline margin on a grid item, paint-side percent padding reads template tracks only; `<input>` / `<select>` / `<button>` padding does not size the control.
- **Spec:** `test/01_unit/browser_engine/layout_residuals_chrome159_spec.spl` (35 cases; 2/35 on base, the two unchanged-behaviour guards; 35/35 now).
- **Gates (blend seed):** catalog 1x base rows = head on all 8 pages (1.14 / 2.35 / 2.19 / 2.43 / 2.33 / 2.40 / 0.68 / 0.42); dpr4 measured base = head on all 8 (0.62 / 2.37 / 3.25 / 3.54 / 3.28 / 3.37 / 0.50 / 0.30); the empty-box change alone was measured separately with the same result, and the css-layout 1x frame is byte-identical base vs head. No catalog page has an empty auto-height box that moves a painted pixel, or an implicit grid column, so no row moved. Matrix PASS (979 cells, 82 mismatching, 146 ids, none new, none stale). Mandatory specs 123 / 131 / 68 / 22 green, the four grid / percent / device-px specs green; of 90 more layout specs 10 fail the same 18 names on base and head. css-layout 1x wall / RSS, 2 runs: base 46.5 s / 770 MB, 52.4 s / 767 MB; head 46.4 s / 769 MB, 46.5 s / 766 MB.
## 2026-11-19 — Form-control chrome paints as Chrome 159 (vector parts, native frame, UA colours, device height)

- **Rule (Chrome for Testing 159 on Linux, screenshots at device scale k = 1 and 4, grip also at 2 and 3):**
  - Checkbox / radio are vectors on a `side` CSS px square scaled by k: a 1 CSS px #767676 ring whose centre line is 0.5 px inside the square (corner radius 2 px, a circle for a radio) over white; checked checkbox = #0075ff rounded square, no ring, white check stroked 0.16 x side through (0.2, 0.5) (0.4, 0.7) (0.8, 0.2) x side; checked radio = #0075ff ring + dot of radius 0.3 x side.
  - `<select>` arrow: chevron (0,0) (4k,4k) (8k,0) whose box starts at int(inner right - 11.5k), centred on the control's middle row, stroked **2 device px at every scale**.
  - `<textarea>` grip: two **aliased** lines (14k,7k)-(7k,14k) and (14k,10.5k)-(10.5k,14k) (10.5k rounds half up: 11, 21, 32, 42), k px wide, black at 60 %, measured from a point 16k px inside the padding box's bottom-right corner; then the same lines k px lower in white at 60 %, clipped at row 14k - 1 (row 14 at k = 1).
  - An unstyled text field / textarea / menulist is a 1 px #767676 frame at the outer edge of the UA border area over white; a button the same over #efefef. A control does not inherit `color` (FieldText / ButtonText = #000); a button with an author border keeps the #efefef ButtonFace.
  - Disabled (on #fff): field frame #d0d0d0 over #f8f8f8, text #545454; button #d0d0d0 over #eeeeee, text rgba(16,16,16,.3); select = the field at `opacity: 0.7` with #808080 text and arrow (#a5a5a5 on #fafafa); checkbox ring #d1d1d1 over #f8f8f8.
- **Was:** a square #2563eb outline with a filled inner square / circle, a 7-px filled triangle, no grip, a 2 px #767676 border on white for every field and button, the parent's `color` inherited into controls, and the painted box k x its CSS height at k > 1.
- **Fix:**
  - `form_control_chrome.spl` (new): the parts as ARGB spans in device px. Integer 1/64 px geometry, exact-area coverage by 8 x 8 supersampling of the edge pixels, runs merged horizontally and vertically, a 32-entry cache per (part, size, k, state).
  - `..._paint_draw_ir.spl`: `_html_draw_ir_chrome_span_commands` lowers a span to one rect. At k > 1 the rect carries `device-rect` = "dx,dy,w,h"; `draw_ir_device_scale.spl` moves the scaled CSS origin by (dx, dy) and sets the device size, so a part is sharp at every scale. `device-extra-height` grows a control's box (and its border / content / hit rect) by `box_device_extra_h_at`.
  - `..._paint_primitives.spl` / `..._paint_raster.spl`: the staging raster blends the same spans (`fb_chrome_spans_clip`), so the two lanes stay pixel-equal (the legacy widget-mode specs compare them).
  - `..._core.spl`: `form_control_ua_box_decls` adds the UA colours and `resize: both`; `_apply_native_control_look` replaces the old select-only white fill for every control the author did not restyle (`_select_author_styled`): border 1 px, the hidden border px moved into the padding, so the content box does not move.
  - Input value text (Draw IR lane): `_html_draw_ir_input_value_command` shapes the value with real advances on a line box centred in the content box, for fonts above 8 px -- the rule the raster already had (`use_ttf`). The Draw IR lane was still on the fixed-pitch cell model: `Simple` in a default field sat 3 rows low and 7 px too wide (rows 9..17, cols 5..50; Chrome 6..17, 5..43).
- **Traps:**
  - **A 1 px anti-aliased stroke is a Skia HAIRLINE**, not a filled stroke: at k = 1 the ring pixels are not the exact area of a 1 px ring (top-centre of the radio is 0x99, a full pixel would be 0x76). Those coverages are tables (`_FCC_RADIO_13_HAIRLINE`, `_FCC_BOX_HAIRLINE_EDGE`); from k = 2 the ring is the geometric stroke.
  - **Engine2D applies a node's opacity to the rects that name it as `parent_id`.** Pre-multiplying the span colour by `opacity_pct` applied it twice (disabled select arrow #bfbfbf, Chrome #a5a5a5). The old chevron did exactly that.
  - **The Draw IR lane has no `background-clip`** (the prop is emitted, nothing reads it): a translucent fill always runs under a translucent border. The disabled frame colours are therefore solved for a white page; on a coloured page they are off.
  - **Corner radius differs between the lanes**: `border-radius: 1px` differs by 4-5 px per box between the raster and Engine2D, and the widget-mode specs require 0. The native frame stays square (Chrome: outer radius 2.5 px, the 4 corner px are page colour).
  - A sample exactly on a stroke's cap: inside at the start cap, outside at the end cap. Without it the aliased grip is one diagonal too long at k = 2..4.
  - `pass` is a reserved word (a loop variable named `pass` fails to parse with "expected pattern").
  - `examples/` scripts that write a PPM need `SIMPLE_EXECUTION_MODE=interpreter`; in the default mode `encode_ppm_p6` wrote a broken header.
- **Spec:** `test/01_unit/browser_engine/form_control_paint_chrome159_spec.spl` (11 cases: 0/11 on base 0251987783a, 11/11 now). It embeds Chrome's 13 x 13 pixels of the four checkable states and of the arrow block, and measures every fact relative to the control's own box.
- **Per-control pixels differing from Chrome by more than 8 (band of the test page; Chrome / base / now):**

  | control | 1x base -> now | 4x base -> now |
  |---|---|---|
  | checkbox | 52 -> 0 | 977 -> 467 |
  | checkbox checked | 169 -> 25 | 2748 -> 521 |
  | checkbox disabled | 52 -> 0 | 969 -> 433 |
  | checkbox checked disabled | 169 -> 0 | 2794 -> 408 |
  | radio | 76 -> 0 | 863 -> 632 |
  | radio checked | 143 -> 26 | 1696 -> 877 |
  | radio disabled | 68 -> 0 | 851 -> 549 |
  | radio checked disabled | 132 -> 2 | 1679 -> 731 |
  | select | 279 -> 224 | 5633 -> 5102 |
  | select disabled | 423 -> 220 | 6618 -> 4992 |
  | textarea | 545 -> 540 | 11666 -> 5055 |
  | textarea disabled | 963 -> 541 | 15235 -> 5054 |
  | text input | 793 -> 277 | 15177 -> 9023 |
  | text input disabled | 1194 -> 277 | 19083 -> 9028 |
  | button | 627 -> 121 | 10563 -> 2133 |
  | button disabled | 714 -> 75 | 11776 -> 2035 |
  | catalog-styled select | 352 -> 281 | 4207 -> 2506 |
  | catalog-styled textarea | 625 -> 620 | 12537 -> 5540 |
  | catalog-styled input | 453 -> 337 | 6591 -> 3230 |
  | catalog-styled button | 1077 -> 159 | 17091 -> 1017 |

  The 4x rows of the default controls include a 2-row layout offset of the whole band; aligned on the box the parts are checkbox 823 -> 79, checked 2661 -> 81, radio 728 -> 152, checked 1546 -> 282.
- **Re-pins:** `simple_web_html_layout_renderer_coverage_spec` radio example `_distinct` 3 -> 28 (the Chrome parts are anti-aliased; pixels off Chrome on that page 280 -> 176); `simple_web_renderer_spec` widget-mode input pixel #f5f5f5 -> #ffffff (inside the white Field).
- **Gates (blend seed):** specs `simple_web_renderer_spec` 123/123, `browser_renderer_spec` 131/131, `layout_renderer_box_geometry_chrome159_spec` 68/68, `web_device_scale_spec` 22/22, `form_control_chrome159_geometry_spec` 42/42, `device_px_block_height_chrome159_spec` 3/3; matrix PASS, 979 cells, 82 mismatching, no new and no stale id; catalog 1x 1.14 / 2.35 / 2.19 / 2.43 / **2.27** (row 2.33) / 2.40 / 0.68 / 0.42; catalog dpr4 0.62 / 2.37 / 3.25 / 3.54 / **3.14** (row 3.28) / 3.37 / 0.50 / **0.26** (row 0.30). Rows lowered to the measured values.
- **Perf** (forms-media at dpr4, 2 runs, wall / peak RSS): base 114.1 / 126.1 s, 2884 / 2889 MB; head 122.3 / 119.0 s, 2916 / 2944 MB.
- **Open:**
  - Native frame corners are square (4 px per control at 1x).
  - The checked mark / dot differ by 25 / 26 edge px at 1x: Skia's small strokes are ~0.07 px bolder than their exact area.
  - **Device-px WIDTH of a control at k > 1 is not modelled** (layout): at k = 4 Chrome's default text input is 719 device px wide, here 740; the catalog's styled input 759 vs 780, select 289 vs 292, button 143 vs 144, textarea 775 vs 772. This is most of what is left of forms-media at dpr4.
  - The UA control font is carried as 13 px, Chrome's is 13.333 px: a textarea's monospace run is 160 px for 20 columns where Chrome has 161, so the textarea is 1 px narrower (181 vs 182 default, 193 vs 194 in the catalog) and its text sits 1 row low.
  - `test/03_system/app/browser/feature/browser_checkable_control_rendering_spec.spl` does not run on base (`dispatch_dom_event` not found on `BrowserSession`, a semantic error before any example). Its Draw IR pins describe the old flat chrome (frame colour #f8fafc, `border-radius` props, pixel (2,2) = accent); they need re-pinning to the parts when the spec is repaired. The `_checkable_frame` / `_checked_indicator` commands are kept as transparent state carriers.

## 2026-11-19 — Glyph advances stay exact past 8 (face, size) pairs (Chrome 159)

- **Symptom:** on a page with more than 8 (face, size) pairs the glyphs of a run sat `round(advance)` px apart and all on LCD phase 0, so their x positions drifted from Chrome's along the line. Twelve sizes of one face were enough; `html` in the catalog has more than 8 pairs.
- **Root cause** (`FontRenderer.get_glyph_advance_milli`, `text_layout/font_renderer.spl`): the milli advance cache has 8 (face, size) slots, evicted round-robin. On a slot miss the function asked the renderer's `GlyphCache` first, and a rasterised glyph carries only a whole-pixel advance, so a glyph that had been drawn before its slot was evicted answered `advance * 1000` and the refilled slot kept that. `H` at 13 px in Liberation Sans: 9000 milli; Chrome 159 measures 9.390625 px (`hmtx` 1479 / 2048 em).
- **Fix:** with a selected outline blob the glyph cache no longer answers. The index lane and the direct lane below it read `meta[18]`, the unrounded `hmtx` advance, without a raster, so a refill is the same number as a first fill. The cached whole pixel is the fallback for a glyph neither blob lane can answer, and still the direct answer on a backend without a blob.
- **Measured** (520x340, twelve lines of `Hamburgefonstiv Qy,.:;19`, 12 to 23 px, pixels with a channel more than 8 from Chrome / summed |delta|): 13272 / 1,585,925 -> 5506 / 479,830, no line worse. Catalog 1x `html` 2.35 -> 1.78, other pages unchanged; dpr4 unchanged on all 8 pages; combo matrix 146 / 146 ids.
- **Cost:** a page whose pairs were all past the eighth now rasters quarter-phase cells it never had: 36 paragraphs in nine faces, cpu_simd, 32.1 -> 36.7 s. The twelve-size page did not move (16.1 / 17.0 s -> 15.9 / 13.6 s).
- **Trap:** the order of measuring and drawing decided the pens, so two renders of the same text could differ. Anything that keeps a glyph out of `GlyphCache` (the LCD raster deferral of the entry above put its frames in for exactly this reason) no longer changes advances on the blob backend.
- **Trap for a scratch page (fixed 2026-11-19, see "Bare text in a `<div>` takes the Draw IR text lane"):** bare text directly inside a `<div>` was drawn in gray (no LCD) with other glyph shapes, 19908 mismatching pixels on the twelve-size page against 13272 with the text in a `<span>`. It was the raster lane, not the absolute position.
- **Spec:** `test/01_unit/browser_engine/glyph_advance_eviction_exact_chrome159_spec.spl` (AC-1 the advance after an eviction and a draw, AC-2 four Chrome pixel windows on the twelve-size page).

## 2026-11-19 — Vulkan font atlas repacks incrementally again (one sequence step per batch, 12 parked owners)

- **Symptom:** the Vulkan lane repacked all 1,048,576 atlas pixels (`font_atlas_pack_u32_to_u8`, about 5 s each on the interpreter lane) for nearly every text run: `pack_full=36 pack_incremental=0` on a 36-paragraph page, 177 s of a 211 s render against 38 s on cpu_simd.
- **Cause 1** (`_lcd_publish_cells`, `text_layout/font_renderer.spl`): one LCD run publishes dirty cells from up to three passes (staging, the phase cells of `_lcd_apply_pen_phases`, the phase-0 cells of `_lcd_resolve_deferred_cells`), and each publish stepped `atlas_owner_sequence`. A run that added both a phased and a phase-0 cell read `host + 2`, which the consumer's `+1` rule (`vulkan_font_mirror_continuity`) correctly takes for a batch it never saw. One face is enough: twelve sizes of Liberation Sans took 12 full packs. Now the sequence steps once per staged batch and later passes only add rects.
- **Cause 2:** `FONT_ATLAS_PARK_MAX` was 4, so a page cycling through more than five faces wiped an owner on every return (re-seeded sequence, every glyph inserted again, full pack). It is 11 (12 owners: three generic families in four styles) and `VULKAN_FONT_ATLAS_MIRROR_MAX` follows it; raising only the consumer's cap changes nothing, which is what the earlier lane measured.
- **Measured** (lavapipe, wall, `pack_full / pack_incremental`), Vulkan base -> head: twelve sizes of one face 71.8 s, 12 / 0 -> 15.1 s, 1 / 11; nine faces with new glyphs each round 152.2 s, 27 / 0 -> 66.2 s, 9 / 18; 36 paragraphs in nine faces 211.0 s, 36 / 0 -> 83.4 s, 9 / 27; catalog `html` 108.1 s, 17 / 7 -> 42.9 s, 4 / 20 (cpu_simd 44.9 s). Frames byte-equal base to head on every page.
- **Trap:** the advance fix of the entry above is what exposed cause 1 on pages with more than 8 (face, size) pairs. Before it their pens were whole pixels, every cell was phase 0, and a batch published once.
- **Trap:** never fix this on the consumer by accepting a gap. A gap also means a dirty batch that never reached the backend.
- **Still open:** the first batch of each owner is a full pack (9 x about 5 s on the nine-face page). See the bug record.
- **Spec:** `test/02_integration/gpu/vulkan_font_atlas_incremental_repack_spec.spl` (one LCD run is one step and reads INCREMENTAL; nine interleaved owners all restore; the mirror cap covers the park cap). Count with `SIMPLE_VK_TIMING=1`, trace with `SIMPLE_VK_ORDER_TRACE=1`.
## 2026-11-19 — Form-control follow-ups: rounded native frame, document-mode box-sizing, 13.333px control font, device-px control width

- **Rule (Chrome for Testing 159 on Linux, `--screenshot` at k = 1..4 and `--dump-dom` geometry, Liberation Sans / DejaVu Sans Mono):**
  - The native frame of an unrestyled text field, menulist, textarea and push button is a k px stroke whose centre line is k/2 inside the box with a corner radius, over a fill of the same rounded rect. Field / menulist / textarea are **not anti-aliased**, a button is. First ring column of the top rows of a text field: k=1 `1`, k=2 `3 1 1 0`, k=3 `5 3 2 1 1 0`, k=4 `7 5 4 3 2 1 1 0`: centre-line radius 2k at k = 1..3 and 8.5 device px at k = 4. A button at k = 1 is a Skia hairline: row 0 `ff a2 97 76`, row 1 `a2 ab ef`.
  - `box-sizing` depends on the document mode. Standards (a doctype): text, password, email, number, date, range, file inputs and `<textarea>` are content-box (`width:40px;height:16px;padding:2px` is 48x24, textarea 46x22); search, color, button / submit / reset, checkbox, radio, `<select>`, `<button>` are border-box. Quirks (no doctype): html.css adds `input:not([type=image]), textarea { box-sizing: border-box }` (40x16 for both).
  - The UA control font is 13.3333px. `Simple` in a default field inks columns 5-43 (5-42 at 13 px).
  - `<textarea cols=N>` content is `ceil(N x avgCharWidth) + 15`: 30 / 62 / 102 / 182 / 343 px boxes for N = 1 / 5 / 10 / 20 / 40 (the old `8N + 15` pins 181 / 101 / 341 and the catalog's 193 were 1-2 px short; Chrome is 182 / 102 / 343 / 194 in both modes).
  - Chrome lays out in device px: a control's device width is the same rule at k x the font size, not k x its CSS width. k = 4: text input 19 x 31 + 98 + 32 = 719 (4 x 185 = 740), textarea 643 + 60 + 24 = 727 (728), select ceil(136.41) + 88 = 225 (228); catalog-styled 759 / 775 / 289.
  - A check mark is #3b3b3b instead of white when the accent colour's WCAG contrast against white is below 3 (#8686ff 3.06 white, #8888ff 2.996 dark, #22c55e dark).
- **Was:** a square frame; every `<input>` border-box and every `<textarea>` content-box whatever the doctype; the control font carried as 13 px; `8N + 15` textarea columns and, at any other font size, the UA numbers times `font_size / 8` (a 16px input was 354 px wide, Chrome 215); k x the CSS width at k > 1; a white check mark on every accent colour.
- **Fix:**
  - `form_control_chrome.spl`: `chrome_frame_spans(kind, w, h, k)` builds ring and fill from four corner blocks (aliased for a field, 8 x 8 supersampled for a disabled button, the k = 1 button hairline as a table; an enabled button at k > 1 walks the SkStroke rrect with AAA since 2026-12-05, see rendering_parity skill.md) plus plain rects for the straight runs; a translucent (disabled) fill stops at the ring's inner edge. `_fcc_accent_needs_dark_mark` picks the mark colour.
  - `Style.native_frame` (set by `_apply_native_control_look`, copied by `copy_from`) marks the control. Outside widget mode the Draw IR lane suppresses the box (`_html_draw_ir_widget_suppressed_box`) and pushes `_html_draw_ir_native_frame_commands`; the staging raster skips the box's fill / border and blends the same spans. `Style.bg` / border keep their colours for every other reader.
  - `HNode.standards_mode` on the root node (`html_source_has_doctype`); `form_control_ua_box_decls(node, standards_mode)`. The UA decls are part of the cascade memo key, so the mode needs no key of its own.
  - `tag_defaults`: controls carry `font_size_milli = 13333` (`font_size` stays 13).
  - A `<button>` label wider than its whole-px content box used to stay on one line via a `label_slack` in the `#text` layout (a flex row snapped `CSS Paint` to 79 px where Chrome has 79.5). Removed 2026-11-22: flex items now carry LayoutUnit widths and the tab row stays one line without it.
  - `form_control_content_w_for_face(tag, face, cols, scale, font_milli, k)`: Chrome's rule on the face metrics (Liberation Sans xAvgCharWidth 1187 / bbox 3780, DejaVu Sans Mono 1233, of 2048), in device px.
  - `g_box_device_extra_w` / `device-extra-width`: the width twin of `device-extra-height`; `draw_ir_device_scale.spl` grows (here: shrinks) the box and its border / content / hit rect; the select arrow and the textarea grip follow the right edge.
- **Traps:**
  - A spec page without a doctype measures QUIRKS values in Chrome. `--dump-dom` of `document.compatMode` tells which (`BackCompat` / `CSS1Compat`).
  - The frame radius is not 2k at k = 4 (8.5). Fitting the outer and the inner edge separately looked like a 0.5 px sampling offset; it is one radius.
  - `_html_draw_ir_widget_suppressed_box(cmd, true, false)` is the way to make a box command paint nothing while keeping its rects, state props and children.
  - **More than 8 (face, size) pairs on a page used to evict glyph advance slots**: the two new 13.333px faces (Liberation Sans, DejaVu Sans Mono) then shifted the LCD raster of unrelated runs with byte-identical Draw IR (forms-media 2.27 -> 4.45 at 1x on the old base). Fixed upstream by d3ab3e1b873 (exact hmtx refill) while this lane ran; on it forms-media is 2.17. When text far from a change moves, count the page's (face, size) pairs.
  - A catalog regression can come from a page with no form control on it: run the catalog before trusting the per-control numbers.
  - Specs keep reading the files on disk: no source edits while a spec batch runs.
- **Spec:** `test/01_unit/browser_engine/form_control_frame_metrics_chrome159_spec.spl` (11 cases; AC-1..9 0/9 on base c824eadfdb0, AC-10 red on base by its numbers, AC-11 a wrap guard that is green on base; 11/11 now).
- **Re-pins (all toward Chrome, measured 2026-11-19):** textarea width 181 -> 182, 101 -> 102, 341 -> 343, 193 -> 194, 113 -> 114, 353 -> 355 (`form_control_chrome159_geometry_spec`, `form_control_authored_size_chrome159_spec`, `form_control_ua_font_reset_chrome159_spec`, `form_control_intrinsic_width_spec`); `form_control_content_w_for_face` unit rows take the new signature (DejaVu 175 -> 176, 335 -> 337).
- **`browser_checkable_control_rendering_spec` runs again (1/1):** `dispatch_dom_event(author_id, ...)` was removed by 8282e432b3b; the spec now dispatches through `dispatch_dom_event_route(system_dom_route(index, id), ...)`. Hit keys are DOM routes (`path:0` .. `path:2`). The flat-chrome pins are re-pinned to Chrome's pixels for that fixture: corner px page colour, unchecked fill #ffffff (was #f8fafc), disabled #f8f8f8, radio ring top #2abe61 (within 8), check mark on #22c55e #3b3b3b (was the accent colour); the `_checkable_frame` / `_checked_indicator` commands are transparent state carriers and the `_part_<n>` rects paint.
- **Per-control pixels differing from Chrome by more than 8 (band of the test page; base c824eadfdb0 -> now):**

  | control | 1x | 4x |
  |---|---|---|
  | select | 224 -> 64 | 5102 -> 4406 |
  | select disabled | 220 -> 202 | 4992 -> 4292 |
  | textarea | 540 -> 295 | 5055 -> 2100 |
  | textarea disabled | 541 -> 294 | 5054 -> 2047 |
  | text input | 277 -> 194 | 9023 -> 7848 |
  | text input disabled | 277 -> 196 | 9028 -> 7843 |
  | button | 121 -> 64 | 2133 -> 2131 |
  | button disabled | 75 -> 10 | 2035 -> 2005 |
  | catalog-styled select | 281 -> 125 | 2506 -> 1473 |
  | catalog-styled textarea | 620 -> 359 | 5540 -> 2325 |
  | catalog-styled input | 337 -> 258 | 3230 -> 1617 |
  | catalog-styled button | 159 -> 126 | 1017 -> 909 |

  Checkbox / radio rows are unchanged (0 / 25 / 0 / 0 / 0 / 26 / 0 / 2 at 1x).
- **Gates (blend seed):** specs `simple_web_renderer_spec` 123/123, `browser_renderer_spec` 131/131, `layout_renderer_box_geometry_chrome159_spec` 68/68, `web_device_scale_spec` 22/22, `form_control_paint_chrome159_spec` 11/11, `form_control_chrome159_geometry_spec` 42/42, `form_control_frame_metrics_chrome159_spec` 11/11, `device_px_block_height_chrome159_spec` 3/3, the other form / input specs green; `simple_web_html_layout_renderer_coverage_spec` 37/39 with the same two failing names as base (`rasters rounded corners under fractional opacity`, `rasters a text run carrying decoded numeric entities`); matrix PASS, 979 cells, 82 mismatching, 146 ids = 146 baselined (no new, no stale); catalog 1x 1.14 / 1.78 / 2.19 / 2.43 / **2.17** (row 2.27) / 2.33 / 0.68 / **0.34** (row 0.42); catalog dpr4 0.62 / 2.37 / 3.25 / 3.54 / **3.06** (row 3.14) / 3.37 / 0.50 / **0.21** (row 0.26). Rows lowered to the measured values.
- **Perf** (forms-media at dpr4, 2 runs, wall / peak RSS): base b6d1f929081 118.4 / 118.0 s, 2873 / 2859 MB; head 118.4 / 116.5 s, 2873 / 2867 MB.
- **Open:**
  - Default controls at k = 4 sit 2-3 device rows above Chrome's (text input top 32 vs 34, select 36 vs 39, checkbox 40 vs 42): the line's device baseline is not applied to an inline control's box. This is most of what is left of the default-control rows at 4x.
  - Boxes after a control on the same line keep their CSS-snapped x at k > 1 (up to `k x w - device w` px right of Chrome's); a `<button>`'s fractional device width is not modelled (135 vs 136 at k = 4).
  - FIXED 2026-11-20 (see below): an `<input>` / `<textarea>` at `font-size:16px` was 209 / 214 px against Chrome 215 / 221.
  - The k = 3 frame differs from Chrome by one px per corner (Chrome's inner edge is not symmetric there); a button's anti-aliased corner at k = 4 differs by up to 15 levels on ~6 px per corner; a listbox (`<select multiple>`) frame is anti-aliased in Chrome and aliased here.
  - `simple_web_browser_engine_production_hardening_spec` still expects an `id:stage` hit key; hit keys are `path:` routes since 8282e432b3b.

## display:flow-root (2026-11-19)

- `flow-root` is now a supported display keyword (`is_supported_display_keyword`, `declarations.spl`, `decl_apply.spl`); `st.display == "flow-root"`. Because margin-collapse-through predicates require display block/list-item and `float_ctx_establishes_bfc` treats every non-block display as a BFC root, it blocks parent-child margin collapse, contains floats and is narrowed beside a preceding float with no other change.
- Spec: `test/01_unit/browser_engine/display_flow_root_chrome159_spec.spl` (6 examples, Chrome 159 measured). Trap: a percent `width` in a Chrome oracle depends on the headless viewport (780 not 900) - use px widths for oracles.
## 2026-11-19 — Bare text in a `<div>` takes the Draw IR text lane (Chrome 159)

- **Symptom:** `<div style="position:absolute;left:20px;top:30px">text</div>` painted grayscale glyphs one px right of Chrome's run and one row lower. Reported for an absolutely positioned box; a static or fixed `<div>` did the same. Chrome writes byte-identical PNGs for the bare text, the text in a `<span>` and the text in a `<p>`.
- **Root cause** (`_simple_web_engine2d_text_document`, `simple_web_engine2d_renderer.spl`): the lane router asked for a tag (`<p`, `<h1-3`, `<button`, `<span`, `<small`, `<code`, `<label`, `<a `). A page with none took the raster lane (`simple_web_layout_render_html_pixels`): 1-bit-looking grayscale text, no LCD, whole-pixel pens. Layout was never wrong: the box and the line breaks were Chrome's on both lanes.
- **Fix:** `_simple_web_engine2d_has_flow_text` finds character data in the body outside tags (not `style`, `script`, `title`, `textarea`, `select`). Such a page takes the Draw IR lane; if that lane discards the frame (skipped commands) it keeps the raster frame it had.
- **Held back:** the Draw IR lane ignores `letter-spacing`, `word-spacing` and `text-shadow` (a `<p>` page paints the same pixels with and without them), the raster lane paints them. A bare-text page that authors one stays on the raster lane (`_simple_web_engine2d_raster_only_text_property`). Bug: `doc/08_tracking/bug/draw_ir_text_lane_ignores_letter_word_spacing_text_shadow_2026-11-19.md`. Delete the hold when Draw IR paints them.
- **Chrome 159 / base / head** (400x120, `font:16px Liberation Sans`, `Hamburgefonstiv Qy`; ink bbox, LCD fringe pixels, pixels with a channel more than 8 from Chrome):

  | page | Chrome | base | head |
  |---|---|---|---|
  | absolute, bare | 21,32..165,46, 970 | 22,32..166,47, 0, 1236 | 21,32..165,46, 934, 357 |
  | static, bare | 21,32..165,46, 970 | 22,32..166,47, 0, 1236 | 21,32..165,46, 934, 357 |
  | absolute `width:90px`, bare | 20,32..140,64, 965 | 21,32..141,65, 0, 1253 | 20,32..140,64, 924, 357 |
  | absolute in a 60 px relative box | 35,42..155,74, 965 | 36,42..156,75, 0, 1253 | 35,42..155,74, 924, 357 |
  | fixed, bare | 21,32..165,46, 0 | 22,32..166,47, 0, 1086 | 21,32..165,46, 934, 1084 |
  | absolute, `<span>` (unchanged) | 21,32..165,46, 970 | 21,32..165,46, 934, 357 | same |

- **Re-pins, all toward Chrome** (8 px pages of `browser_renderer_spec.spl`, 96x32; they pinned the raster lane's exact-colour pixels, Chrome has none at 8 px because the run is LCD): non-white pixels Chrome / base / head: `text-transform` 416 / 228 / 411; `text-decoration-color` 311 / 191 / 309 with exact `#2563eb` 0 / 143 / 0; ltr `ABC` 86 / 51 / 83; rtl 87 / 49 / 81; clipped 233 / 114 / 231; ellipsis 177 / 68 / 131. Mismatch against Chrome base -> head: 454 -> 163, 289 -> 181, 94 -> 54, 94 -> 83, 251 -> 101, 184 -> 108. `simple_web_engine2d_renderer_spec.spl` bare `Simple Web` on `#123456` (120x40): off-background pixels 608 / 433 / 577, exact black 4 / 55 / 3, mismatch 596 -> 62.
- **More re-pins toward Chrome** (non-white pixels Chrome / base / head, mismatch base -> head): `test/feature/web_platform/css/pseudo_text_wpt_spec.spl`, 80x60, 8 px: ellipsis 165 / 58 / 90 against untruncated 411 / 200 / 402 (169 -> 113, 435 -> 176); `word-break:break-all` 546 / 287 / 537, second line on rows 10..15 with 35 pixels on row 14 (617 -> 238); `overflow-wrap:break-word` 549 / 287 / 541 (605 -> 198); `text-align:center` 65 / 38 / 61 (69 -> 62); `text-align:right` 65 / 38 / 57 (70 -> 13). `web_engine2d_gpu_offload_parity_spec.spl` bare `Simple Web` at 80x60, first line: 361 / 255 / 343.
- **LCD blend with a translucent text colour** (`engine2d_lcd_s32_tables`, `engine2d/helpers/lcd_s32_tables.spl`; shared by the CPU composite and the Vulkan kernel): the 5-bit coverage was scaled by alpha BEFORE the 31 -> 32 upscale, so `rgba(0,0,0,.5)` at full coverage was s = 17 and painted #777777 over white. Chrome 159 paints #7f7f7f: upscale first, then `* (alpha + 1) >> 8`, s = 16. Opaque text is the same table. It surfaced because `css_transparent_color_chrome159_spec` AC-7 renders a bare-text page, which now takes the LCD lane (darkest channel Chrome 127 / raster lane 127 / LCD lane before 119 / after 127). The same spec's AC-2 and AC-8 fail on base and pass on head.
- **Cost:** a bare-text page now pays the Draw IR lane: 8.9 / 9.6 s -> 11.3 / 11.8 s wall, the same as the `<p>` page (11.4 / 11.5 s on base); peak RSS 729 / 739 MB -> 732 / 739 MB. Catalog pages all carry a text tag and do not reach the new scan: 1x rows unchanged on all 8 pages; the dpr4 driver calls `simple_web_layout_render_html_pixels_engine2d_at_device_scale` directly and never went through the router.
- **Trap:** a spec that compares a plain bare-text page with a `letter-spacing` / `word-spacing` / `text-shadow` one now compares two lanes. Give the plain page the initial value (`letter-spacing: 0px`) so both stay on the raster lane.
- **Still open, measured here** (`doc/08_tracking/bug/inline_span_never_wraps_and_fixed_text_is_lcd_2026-11-19.md`): a `<span>` wider than its line never wraps (Chrome two lines, here one, 618 mismatching pixels against 357 for a `<p>`); Chrome draws `position:fixed` text without an opaque background in grayscale, here LCD (1084 against 356 with `background:#fff`).
- **Spec:** `test/01_unit/browser_engine/abspos_bare_text_chrome159_spec.spl` (8 examples, 0 / 7 on base before AC-8 was added, 8 / 8 on head).

## Fixed-position text is grayscale without an opaque background (2026-11-19)

- Chrome 159 (fringe pixels, red/blue differing by more than 16, 400x120): `position:fixed` with no background, `rgba(255,255,255,.5)` or `#fff0` is grayscale (0); `background:#fff` on the box, an opaque `<span>`/`<div>` background between text and box, `position:absolute` and `position:sticky` are LCD (970).
- Rule: the Draw IR text command carries `text-lcd:0` when walking from the text node up reaches a `position:fixed` ancestor before any element with alpha-255 `bg` (`_html_draw_ir_fixed_gray_text`, `simple_web_html_layout_renderer_paint_draw_ir.spl`); `draw_ir_adv.spl` sets Engine2D LCD per text command from it.
- Spec: `test/01_unit/browser_engine/fixed_position_grayscale_text_chrome159_spec.spl` (5 examples, 3 / 5 on base, 5 / 5 on head). Gradient backgrounds are not treated as opaque; not measured.
## 2026-11-19: Draw IR honours letter-spacing and word-spacing

- **Change:** `_html_draw_ir_resolved_text_command` (`simple_web_html_layout_renderer_paint_draw_ir.spl`) adds `letter_spacing_px` to every codepoint advance and `word_spacing_px` to each U+0020, and the run width, before the advances go on the wire (layout already folded the same values, so wrapping agreed). The routing hold `_simple_web_engine2d_raster_only_text_property` now lists only `text-shadow`.
- **Chrome 159 measured** (16px Liberation Sans, `Hamburgefonstiv`, 15 chars): `letter-spacing:2px` Range width 150.953125 (+30), `0.1em` 144.953125 (+24, i.e. 1.6px/char), `-1px` 105.953125 (-15), no spacing 120.953125; `a b c d` 48.03125, `word-spacing:10px` 78.03125 (+30 on 3 spaces); the last character's trailing spacing counts toward width. Wrap: `abcdef abcdef abcdef` in 110px is 2 lines, 3 lines with `letter-spacing:3px`.
- **Trap fixed:** `letter-spacing:-1px` was parsed with `parse_int` (sign dropped, +1) and `0.1em` as 0; `_decl_signed_spacing_px` reads sign and em.
- **Still open:** spacing is whole px (`Style.letter_spacing_px: i32`), so `0.1em` floors to 1px (ink x1 154 vs Chrome 163) and `-1px` is 1px off (125 vs 126); needs a milli field. A shaped run's `glyph_run` does not carry spacing. text-shadow unchanged.
- **Spec:** `test/01_unit/browser_engine/drawir_letter_word_spacing_chrome159_spec.spl` (6 examples; 1 / 6 on base, 6 / 6 on head). `abspos_bare_text_chrome159_spec` AC-8 re-pinned: letter-spacing now Draw IR, text-shadow still raster.

## 2026-11-19: fractional letter-spacing / word-spacing

- **Change:** `Style.letter_spacing_milli` / `word_spacing_milli` (i32, `0.1em` at 16px = 1600) are parsed by `_decl_signed_spacing_milli`; the `_px` fields stay as the truncation for the raster lane. `spaced_advances_milli` (`simple_web_html_layout_renderer_foundation.spl`) folds spacing into per-codepoint advances as differences of the ROUNDED cumulative pen, shared by layout (`core.spl`) and the Draw IR composer, so run width = round(natural + n x spacing) (Chrome 144.953125 -> 145) and wrapping agrees.
- **Pens:** Draw IR advances stay whole px on the wire. The exact spacing rides as `letter-spacing-milli` / `word-spacing-milli` props (device-scaled) to `FontRenderer._lcd_apply_pen_phases`, which adds it to the exact pen and takes the staged pen from the running sum of `advance_widths`, so each glyph gets its quarter phase and the ink matches Chrome.
- **Trap:** a negative letter-spacing pulls the box end in past the last glyph's ink; the horizontal band clip in `draw_ir_adv.spl` is widened by that overhang (`-1px` was clipped to 125, Chrome 126).
- **Chrome 159 measured (ink x1):** `0.1em` 163, `-1px` 126, `0.5px` 147, `word-spacing:2.5px` 74; `0.1em` wrap at w120 = 3 lines (20,32..76,79), w130 = 2 lines (..139,61).
- **Spec:** `drawir_letter_word_spacing_chrome159_spec` 8 examples (AC-7/8 new; AC-3/4 re-pinned to Chrome).

## Shaped-run letter/word-spacing (2026-11-19)

- **Which text is shaped:** only Arabic/Devanagari (`_resolved_font_complex_script`) with a `lang` the font registry maps to an accepted bundled face. `lang="ar"` -> Noto Sans Arabic gives `glyph_run.valid`; `lang="hi"` currently does NOT (unshaped fallback, width 103 vs Chrome 73). Latin ligatures/kerning never take this path.
- **Chrome 159 rule (measured, Range widths):** letter-spacing is added after every unit except Arabic-script letters (joined or isolated); spaces, digits and Latin in the run take it. `مرحبا بالعالم` 77.09 -> 79.09 at 2px, `م ر ح` +4, `مرحبا abc` +8. Devanagari spaces per grapheme cluster (+16 for 8 clusters).
- **Change:** `spaced_advances_milli` skips the letter gap for `Script.Arabic`. Engine2D paints shaped runs from the command advances, so the glyph run needed no edit.
- **Trap:** ink bbox y/x0 for Arabic differ from Chrome on base (font raster/line box), so the spec pins width (`cmd.width`) and ink x1/x0 DELTAS vs the unspaced render, not absolute ink boxes.
- **Spec:** `shaped_run_spacing_chrome159_spec` 6 examples.
## 2026-11-19: empty inline opens no line box

- **Change:** `inline_subtree_is_empty` (layout_engine.spl) classifies an inline child; the block child loop tracks `inline_run_has_content` and skips the line-box cursor advance when a run is all empty inlines / collapsible whitespace (CSS 2.1 9.4.2). A 0-height block then self-collapses, so 20px margins collapse through `<div><span></span></div>`.
- **Chrome 159 measured (div height):** `<span></span>` 0, `<span> </span>` 0, `<b></b><i></i>` 0, `padding-left:4px` span 18, `border-left:1px` span 18, `<span>x</span>` 18; `p{margin:20px 0}` + empty div + `p`: second p top = first bottom + 20.
- **Content test:** text, `br`, replaced/atomic box, non-zero horizontal margin/padding/border (nonzero vertical-only padding still counts as empty, unmeasured).
- **Spec:** `empty_inline_line_box_chrome159_spec` (7 examples; 3 / 7 on base, 7 / 7 on head).
## 2026-11-19: Draw IR sharp `text-shadow`

- **Change:** `Style.text_shadow_raw` keeps the cascaded value (inherited like the other text-shadow fields). `_html_draw_ir_text_shadow_commands` (`simple_web_html_layout_renderer_paint_layout.spl`) parses it with `parse_box_shadow_layers` and, for each blur-0 layer, pushes a copy of the `#text` run (and of each wrapped line) BEFORE the run, in the layer colour at the layer offset (x device scale). Layers go last-to-first so the FIRST listed ends up on top.
- **Chrome 159 measured** (16px Liberation Sans, `Hamburgefonstiv Qy`, abspos at 20,30): shadow glyphs are LCD like the text (`color:transparent;text-shadow:2px 2px black` fringe 970 = plain text 970); a BLURRED shadow (`0 0 3px black`) is grayscale (fringe 0 on a transparent-text page). Ink bboxes: `2px 2px red` 20,32-167,48 (red 442 px); `-2px -1px red` 18,31-166,46 (486); `1px 1px red, 3px 3px blue` 20,32-169,49 (red 184, blue 275); `0 0 3px black` 18,29-168,49.
- **Routing:** `_simple_web_engine2d_raster_only_text_property` now holds only a BLURRED (or unparsable) text-shadow on the raster lane. The raster lane does not paint the blur either (ink 839 px vs Chrome 2466), so blur is a known gap: it needs a glyph blur primitive (Gaussian on the glyph mask, sigma = blur/2), not yet in Engine2D.
- **Trap:** the shadow bbox x1 is 1px short of Chrome for the same reason plain text is (166 vs 165); pin it within 1px.
- **Spec:** `drawir_text_shadow_chrome159_spec` (5 examples, 0 / 5 on base, 5 / 5 on head); `abspos_bare_text_chrome159_spec` AC-8 re-pinned (sharp shadow -> Draw IR, blurred -> raster).

- Double borders (2026-11-18): stripe = `(w+1)/3`; uniform-width double = two solid rings (outer on border box, inner inset `w-stripe`, radii `max(r-inset,0)`). Draw IR `<id>_d0`/`_d1`, raster via `fb_border_ring_per_corner_clip`. Engine2D sends all rounded borders to the typed ring. Pinned by `border_double_radius_chrome159_spec`.

- Raster outline over text (2026-11-19): deferred in-flow outlines that no positioned box overlaps paint after pass 6 (Chrome paints them over later in-flow text); overlapped ones keep the pre-pass-2 flush. Pinned by `outline_over_text_chrome159_spec`.

- `<img>` natural size (2026-11-18): layout reads the supplied resources (`layout_set_images` around `web_html_layout_tree`); auto sides take the natural size or follow the aspect ratio of the given side (`img_resource_auto_outer_w/h`). Pinned by `img_natural_size_chrome159_spec`.

- Dash layout (2026-11-19): `border_dash_runs` gives Chrome's dash runs on a straight side: dash 2t (dotted t), nominal gap t fitted by SelectBestDashGap so both ends are full dashes; L <= 2·dash is solid, 2·dash < L < 2·dash+gap scales two dashes and the gap together. Raster and Draw IR share it. Pinned by `border_dash_layout_chrome159_spec`.

- Opacity groups (2026-11-19): `_simple_web_opacity_root_bounds` counts a box-shadow as a paint item (bg + shadow at 0.5 is a group, `ff7e7e`), matching the raster's `_raster_group_node_ops`. Pinned by `opacity_multi_root_chrome159_spec`.

- Round dots (2026-11-19): `dotted` dots are the circle inscribed in each t x t dash cell (`border_dot_row_spans`, pixel-centre test), on raster and Draw IR. Capture Chrome oracles at 400x300: small headless windows can leave rows unpainted. Pinned by `border_dotted_round_chrome159_spec`.
- Inline span wrap (2026-11-19): a plain inline element (`inline_box_is_plain_element`) that OPENS its line (`inline_x == inline_start_x`) and is wider than it has its box width clamped to the line in the block line loop (layout_engine.spl, before the `text-align` sole-#text block), so its nested #text run wraps (Chrome 159, 120 px: `<span>alpha beta gamma delta</span>` h=36, nested `<b>` too, nowrap h=18). Before, only a `#text` child was clamped, so the span laid out at intrinsic width and overflowed. **Trap / remaining gap:** a span that starts MID-line and is longer than the remainder (`one <span>alpha ... zeta</span> two`, Chrome 3 fragments, h=54) still lays out as a block of line width (h=36): needs the `text_first_dx` first-line inset applied through the span's text child. Per-fragment background/padding is not supported (background paints one rect). Spec: `inline_span_wrap_chrome159_spec`.

- Rounded dashes (2026-11-19): a uniform dashed/dotted border on a rounded box is ONE closed centre-line path from the top-left arc end, clockwise, gap fitted by SelectBestDashGap closed (n gaps for n dashes) -> `border_rounded_dash_spans`, shared by raster and Draw IR. Prove a paint rule in a Python model against every uniform Chrome cell before porting (7505/7505 here). Pinned by `border_dashed_rounded_chrome159_spec`.
- Rounded mixed sides (2026-11-19): same closed dash path, each pixel coloured by its nearest side (diagonal split, ties to the vertical side), solid sides fill their ring part. On Draw IR the box command must paint NONE of such a border's sides (`_html_draw_ir_rounded_dash_box` zeroes its widths), or its solid corners cover the dash gaps. Pinned by `border_rounded_mixed_sides_chrome159_spec`.
- Rounded per-corner dashes (2026-11-19): same closed path, each corner's arc radius r - t/2, straight pieces between the radii; matches Chrome only when every r >= t (r < t corners join differently). Pinned by `border_rounded_per_corner_dash_chrome159_spec`.
- Small dash corners (2026-11-19, measured, unfixed): a single corner with r < t keeps the closed path (first top dash at x = max(r, t/2)); errors stay local and vanish at r >= t-1. When r < t/2, the leg after the corner is painted only on its inner half, with a diagonal join. Several small corners switch the top side to a per-side layout. Tables are in the round-4 bug record.
- Custom-property tables (2026-11-19): the theme sheet has 469 `:root` selectors and about 500 properties. `_css_collect_custom_props`, `_css_collect_scoped_custom_props` and `CssVarResolutionState` now grow with the sheet; the old 200/400 caps silently dropped late `:root` blocks. Trace with `SIMPLE_WEB_STYLE_TRACE=1` (`css-var-unresolved count=`). Trap: in a Simple string, `{--a:x}` is interpolation, so write `{{--a:x}}` in spec CSS.
- Corner AA (2026-11-19): Chrome's corner AA is Skia CPU scanline AAA (diagonal-asymmetric, GPU == --disable-gpu); no coverage formula fits, and a port of Skia's flattening + AAA is required. Check diagonal symmetry before fitting any AA model.

- Raster opacity group layer alpha (2026-11-19): B/W two-pass alpha is exact only for one non-opaque paint per pixel; where paints overlap, paint a third pass over opaque black with all member colours (and image pixels) forced to white at their alpha and read its channel as the layer alpha (`_raster_white_alpha_pass`). Pinned by `opacity_group_chrome159_spec` raster rows.
- `<img>` opacity (2026-11-19): even a lone `<img>` with opacity is a one-member layer in Chrome; composite its pixels with `css_opacity_group_composite_pixel`, never fold opacity into the pixel alpha (one level off). Pinned by `img_opacity_chrome159_spec`.

- Vulkan gray text (2026-11-19): `font_atlas_batch.comp` gray branch = `color.spl` `blend()` image rule (div255r), the `_glsl_blit` twin; regenerate with `glslangValidator -V` + `scripts/tool/spirv-to-spl-words.shs`, split head/tail halves, and pass `check-font-atlas-batch-spirv-pinned.shs`. Metal/CUDA/legacy strings in `common/gpu/font_atlas_composite.spl` still use the old flooring rule.

- Thin dashes (2026-11-19): Blink's dash length depends on DEVICE thickness: t < 3 dash 3t / gap 2t, t >= 3 dash 2t / gap t (measured at 1x: 1px `###..`, 2px `######....`, 3px `######...`, 4px `########....`; at dpr4 a 1px border is 4 device px and uses the thick 8/4). `border_dash_runs` switches ratio on t (raster and Draw IR share it); dotted unchanged. The dash-layout spec's old 1px/2px pins came from a dpr4 render but ran at 1x; they are re-pinned from 1x Chrome, and 1x partial-coverage pixels (`?`) are not pinned. The ratio keys on device thickness: `border_dash_runs(.., device_k)` (Draw IR passes `layout_device_scale()`, raster 1).
- Square dots at 1x (2026-11-19): Chrome 159 draws 2px/3px `dotted` as SQUARE pixel runs on an integer pitch 2t, not fitted fractional dots: n = (L - t + 2) / 2t + 1, interior gaps exactly t, leftover e = L - t - 2t(n-1) goes to the end gaps (first end first, <= 1px each); 3px e=3 grows both end dots to 4px. Same on top/bottom/left/right. 4px/5px stay fitted + AA (fractional centres, e.g. 4px L=200 pitch 7.84). `border_dash_runs` -> `_border_square_dot_runs` for dotted, t in {2,3}, device_k 1 only. Measure many lengths (50..89), not one 200px box: a single length hid the pitch-2t rule. Pinned by `border_dash_layout_chrome159_spec` (1x dotted). 1px (2026-11-19, measured sides 50..60/100/200, full-black, not AA): pitch 2, n = (L+1)/2, flush at the last px; an even L widens the FIRST dot to 2px (`##.#.#`), odd L is plain `#.#.#`; the t=2/3 formula over-counts for t=1, so `_border_square_dot_runs` has a separate t == 1 branch.
- Typed border ring vs the transient cap (2026-11-19): #10343 routed every rounded border through `engine2d_draw_ir_render_typed_border_ring`, whose `engine2d_draw_ir_mask_geometry_safe` area cap (16.7M px) dropped the whole ring for a page-long box at dpr4 (css-layout section 3408 x >4900 device px: border vanished, 3.25 -> 3.74). The ring allocates only its strips, so only the whole-box fallback keeps the area cap; `border_ring_taller_than_cap_spec`.
- Auto-table column split in milli-px (2026-11-19): Chrome shares a table's slack in proportion to FRACTIONAL max-content widths (bold "Feature" 57.797, "Expected" 71.141) and rounds only the cumulative column edges. `explicit_auto_table_column_offsets` now keeps a per-column milli remainder (`col_frac`, from `table_cell_text_frac_milli`: `resolved_font_width_milli - resolved_font_width * 1000` of a cell whose ONLY child is one text run; every other cell stays whole-px) and calls `table_distribute_auto_columns` with min/max/available scaled x1000, then edges `(cum_milli + 500) / 1000`. The distributor's interpolation product is i64 now (milli widths overflow i32). Measured via getBoundingClientRect + screenshot rules (810px table at x=45: columns 377.297/431.703, rules 45/422/854; Base put the middle rule at 423). Pins `table_auto_milli_column_split_chrome159_spec` (3 pages); side effect: the plain UA table's third cell is 19 wide (Chrome snaps 45.6..65.4 to 46..65), re-pinned in `table_ua_cell_padding_and_spacing_spec`. Trap: a table at x=0 or a width where the integer split already rounds right does NOT reproduce it, so the spec needs the fractional left offset (45px wrapper). Cells with inline children (`<code>`) keep the integer width (not carried).

## Trap: `animation` page flipped 2.33/2.40 = Chrome `--virtual-time-budget` vs media controls (2026-11-19)
The Chrome capture, not Simple, varied. Simple PPMs and a fixed Chrome state were byte-identical across runs; Chrome PNGs alternated between two states ~5% of runs (2/40, 2/12 with `--virtual-time-budget=3000`), differing in one 404x48 box at (304,280): the `<audio controls>` shadow UI, either fully laid out (play, 0:00 / 0:00, volume) or collapsed to the slider (8.5k px, which is the 2.33 vs 2.39 gap). Under virtual time the media-controls ResizeObserver layout lands at a racy virtual instant. `--run-all-compositor-stages-before-draw` and `--mute-audio` do not help (3/150, 1/40). Dropping the budget from the CAPTURE gave 150/150 identical (catalog pages have no scripts/timers). The viewport probe keeps the budget (its script is synchronous). Do not add the flag back; to detect this class capture a page 40x and `md5sum`.
- 2026-11-19 `backend_emu_adv.spl` `emu_draw_shadow_rect`: zone clamps run in order (0 <= nz0 <= i0 <= i1 <= nz1 <= rw). A blur wide for its box (no fully covered column) cut by the frame's right edge left an interior run past the row end — wrong pixels, or an index-out-of-bounds on the last row. `box_shadow_frame_clip_spec` crash -> green. Trap: clamp the outer zone first, then the inner one inside it.

## 2026-11-19 layout census: html / css-layout / overview (no layout offsets)

At 1x, all 97 mismatch clusters on html (1.78), css-layout (2.13) and overview (1.13) have
equal Chrome/Simple ink boxes (+-1px heading-top deltas = fractional font y-raster); +-3px
shift search gains nothing in any cluster. Remaining residual is glyph raster, not layout.
Tables and method: `doc/08_tracking/bug/web_render_layout_census_html_css_layout_overview_2026-11-19.md`.

- 2026-11-19 `backend_emu_adv.spl` `emu_draw_shadow_rect`: shadow writes keep the destination alpha (`dst & 0xFF000000`); they wrote alpha 0, so a translucent box over its own shadow composited onto "transparent" and turned opaque white (cpu_simd `FFFFFF` vs Chrome `C3C3C7`). `box_shadow_keeps_dest_alpha_spec` red -> green. Open: Draw IR outer shadow has no knockout under the box; inside a transparent offscreen the shadow stays alpha 0 (needs src-over alpha).
- 2026-11-19 `paint_draw_ir.spl` producer: a typed linear gradient (raw list cleared by the typed projection) on a rounded box is emitted as one `BackgroundGradientLayer` (`linear_gradient_line_q10_at_angle` over the origin box, tiled on it, repeating) plus `background-gradient-layer-clip-radii`, so the rounded layer branch paints and clips it; Draw IR used to paint the box colour only. `rounded_typed_gradient_chrome159_spec` cpu_simd/Vulkan red -> green. Trap: the tile must be the origin box and repeat, or the gradient clamps under a transparent border (Chrome repeats it). Open: raster leaves the border area at the box colour.

- 2026-11-19 `shaders/shadow_rect.comp`: the Vulkan shadow kernel keeps the destination alpha like its CPU twin (it mirrored the old alpha-0 packing). Regenerate with `scripts/tool/gen-shadow-rect-spirv.shs`; `check-shadow-rect-spirv-pinned.shs` guards the blob. Trap: a one-instruction shader edit rewrites most SPIR-V words (offsets shift); prove reproducibility by regenerating the unchanged shader.
- 2026-11-19 outer box-shadow knockout (CSS Backgrounds 3 section 7.1): raster `_paint_box_shadow_outside_box` and Draw IR `_engine2d_draw_ir_render_box` restore the pre-shadow pixels inside the rounded border box when the box colour is not opaque (Draw IR: readback before/after + `draw_image`, gated by `engine2d_draw_ir_has_outer_shadow`). `box_shadow_knockout_chrome159_spec` 0/3 -> 3/3. Trap: unit tests of `paint_box_shadow` probe inside a transparent box, so the knockout lives at the call sites, not in the painter. Open: GPU readback sync on gated boxes. The binary edge was fixed 2026-11-19 (knockout AA edge, below).
- 2026-11-19 raster `fb_style_background_opacity_clip`: a repeating background tiles from the first tile edge at or before the clip box, not from the positioning origin. A transparent border used to leave the border strip unpainted. Pinned by the raster border/padding case in `rounded_typed_gradient_chrome159_spec`.

- 2026-11-19 shadow inside an `opacity` group: `emu_draw_shadow_rect` (`_emu_shadow_px`) and `shaders/shadow_rect.comp` use Chrome src-over for a non-opaque destination (the group's transparent offscreen). They used to mix with the destination RGB and keep alpha 0, so the shadow vanished. Opaque destinations keep the twin integer formula. Pinned by `box_shadow_opacity_group_chrome159_spec` (cpu_simd + Vulkan).

- 2026-11-19 `backdrop-filter: blur()`: Chrome 159 blurs only the backdrop inside the border box, mirrors the box edge, clips to the rounded box, and uses Skia's SVG triple box (sigma >= 2, 8-bit premultiplied; it matches Chrome exactly where a true Gaussian is up to 8 levels off at k=1). Shared kernel `engine2d_backdrop_blur_pixels`; Draw IR reads `backdrop-filter-blur-milli` (device-scaled) in `_engine2d_draw_ir_render_box` before shadows; raster `_paint_backdrop_blur`. Pinned by `backdrop_filter_blur_chrome159_spec` (raster k=1, cpu_simd + Vulkan k=4). Other filter functions are still ignored.
- 2026-11-19 raster `fb_soft_box_shadow`: the shadow's rect mask is blurred with Skia's triple box (sigma = blur / 2) as one `engine2d_blur_step_profile` per axis, over about 3 sigma. The old pixel-edge erf product stopped at 1 x blur and was up to 11 levels dark. Pinned by `box_shadow_raster_falloff_chrome159_spec` (k=1).
- 2026-11-19 Draw IR shadow at 1x: `_emu_shadow_profile` (CPU twin and the Vulkan host-built profiles) now uses `engine2d_blur_step_profile`, shared with the raster, from leaf `engine2d/helpers/blur_kernel.spl` (`draw_ir_box_effects` imports `engine`, so a backend cannot import it directly). Coverage rounding is `(+127)/255` in the twin and in `shadow_rect.comp`; regenerate with `scripts/tool/gen-shadow-rect-spirv.shs`. `box_shadow_raster_falloff_chrome159_spec` covers all three lanes at k=1.

- 2026-11-19 `backdrop-filter` colour functions: Filter Effects 1 sRGB matrices in order, clamped after each (grayscale/sepia use 0.2126, saturate/hue-rotate 0.213), composited over the unfiltered backdrop, with blur first. Helpers `engine2d_backdrop_color_matrices` / `engine2d_backdrop_color_filter_pixels`; pinned by `backdrop_filter_color_functions_chrome159_spec`.
- 2026-11-19 knockout AA edge: `engine2d_draw_ir_shadow_knockout_pixels` and raster `_restore_inside_box` mix corner-band pixels by `rounded_rect_coverage256` (shared `engine2d_mix256`), so the shadow bleeds into the box edge as in Chrome; `backdrop-filter` writes back through the same two, so its clip is anti-aliased too. Trap: pin the shadow's share (with minus without), not the absolute pixel; our rounded-corner coverage is still up to 16 levels off Chrome, which is asymmetric in x/y (open bug). `box_shadow_knockout_aa_edge_chrome159_spec` 0/3 -> 3/3.
- 2026-11-19 readback cost: a Vulkan knockout or backdrop box pays two region reads, and each is a full-frame download (4.6 s at 1200x720 by default, 0.14 s with `SIMPLE_VK_READBACK=native`) plus a crop. The crop is now one span per row (`RenderBackend.read_pixels_region`). Trap: measure Vulkan web perf with and without `SIMPLE_VK_READBACK=native`, or the interpreted unpack hides every other cost.
- 2026-11-20 button content centring: Chrome centres a `<button>`'s content box vertically (taller content keeps the top); `button_content_centre_pass` runs after layout in `web_html_layout_tree` and in the `layout_selected` contain fast path (idempotent). Trap: pin it with a font-free inline-block (`font-size:0; line-height:0`) so text metrics cannot hide or fake the offset.
- 2026-11-20 Backdrop Root (Filter Effects 2): an opacity-100 element with `backdrop-filter` and a backdrop-filtered descendant becomes an opacity group (`_simple_web_backdrop_root_flags`); its own backdrop is split out and painted in the parent before the group (`_simple_web_backdrop_root_split`), and a backdrop over non-opaque layer pixels draws src-over (`_engine2d_draw_ir_render_box`). Chrome nested white glass 250 vs 239 without the root. Trap: an all-white fixture cannot catch a colour-pass alpha bug, so pin a tinted inner panel too (124,181,251). Trap: `vulkan_device_blur_rect_count` stays 0 for CSS `backdrop-filter`, because the blur is host-side over a readback; assert readbacks, never device blur. Raster: a Backdrop Root is a white-alpha group whose alpha pass records each nested filtered alpha and whose colour pass replays it for a premultiplied src-over (`_raster_bdr_mode`); trap: the black/white recovery alone cannot express it (235 vs Chrome 249 premultiplied). Groups with text on a non-opaque root or shadows are not admitted (window fixture unchanged at 555‰).
- 2026-11-19 flex column `min-height: <n>vh`: `col_flex_target_heights` takes the resolved minimum (the style keeps `vh` only as the `min_height_vh` flag, so reading `min_height_px` alone dropped it). `flex_column_min_height_vh_chrome159_spec` 0/3 -> 3/3. Trap: a length stored as a unit flag needs resolving at every reader.
- 2026-11-19 `.widget-panel` fill: layout fills a `widget-panel` to the viewport bottom only in legacy widget chrome (no `<style>`), read from `#root.legacy_widget_chrome` because `<style>` nodes are dropped at parse. Taskbar Vulkan agreement 364 -> 674‰. Trap: a class-name hack in layout must use the same legacy test paint uses, or CSS pages lose their CSS boxes.
- 2026-11-20 Backdrop Root, viewport-sized groups and colour functions: a CSS group whose bounds clamp to the viewport (a big `box-shadow` halo) used to hit `fills_target_exactly` in `_engine2d_draw_ir_render_batch_embedded` and paint unisolated. A nested `saturate()` over the transparent group composited src-over twice (once in `engine2d_backdrop_color_filter_pixels`, once at `draw_image_blend`). Both fixed in `draw_ir_adv.spl`; window fixture Engine2D 556 -> 933‰, raster still 555 (not admitted). Trap: a correct Draw IR dump does not prove the paint isolates the group. Bisect with Chrome pages that add one feature at a time (halo, border, overflow, text, saturate).
- 2026-11-20 raster repeating-background tiles: `fb_style_background_opacity_clip` clips every tile to the background painting area. The repeat grid starts a whole tile left of / above a bordered box, and the ancestor clip alone let those tiles cover neighbours (the taskbar's running panel painted over the pinned buttons). `background_repeat_tile_clip_chrome159_spec` 0/2 -> 2/2; taskbar button pixel now equals Chrome. Trap: a painter that over-draws outside its box is invisible to "which painter covers pixel P" logging; track the pixel value per node instead.
- 2026-11-20 `background-color` after `background`: the shorthand now always applies, and a later `background-color` overrides only the colour (it used to zero the shorthand's gradient). `background_color_after_shorthand_chrome159_spec` 0/2 -> 2/2. Trap: "the last declaration wins" is per longhand; a shorthand-vs-longhand order test must not pick one whole branch.
- 2026-11-20 `::before`/`::after`: generated nodes are APPENDED after the parsed arena (index = structural_id - 1 never shifts); `build_child_index` links `::before` first, and only paint order / hit ties / raster pass 2 walk `html_tree_order`. Trap: a generated box at the arena tail paints after every real box in any index-order pass. The fixed overlay covered the later relative `.app` on raster (window 555 -> 540‰) until pass 2 walked tree order (-> 587‰).
- 2026-11-20 raster overlap rule vs generated boxes: `_raster_opacity_groups` used ARENA index as paint order, but `::before`/`::after` live after the parsed arena, so the window fixture's `body::before/::after{position:fixed;inset:0;z-index:0}` "painted over" the glass and dropped its Backdrop Root (raster window 932 -> 587 permille). Fix: rank by `html_tree_order` when the page has generated content, and skip boxes in a lower root stacking layer (`_raster_root_layer_z`). Trap: any arena-index ordering is wrong once generated boxes exist. Evidence: `backdrop_root_glass_raster_window_shape_content_chrome159_spec` 3/4 -> 5/5; raster window 960 permille. Open: raster still paints a later z-0 generated box over z-1 content outside the group.
## 2026-11-19 — fractional font sizes: hint knots at the float size

- **Cause** (`src/lib/common/encoding/sfnt_glyf.spl`, `_lcd_hint_knots`): the y hint knots were built from the whole `size_px`, so 13.3333 px (UA textarea/`<small>` mono) drew 9-row caps where Chrome draws 10, and 21.3333 px sans started one row low. FreeType's light autohinter scales at the float size; only the 6..14 ppem x-height round-up rule reads the whole ppem.
- **Fix:** `_lcd_hint_knots(…, size_milli)` scales at `size_milli / 1000`; the cache key carries `size_milli`. Whole sizes pass `size_px * 1000`, so their raster is byte-identical (bands 13/16/19 px unchanged).
- **Evidence:** forms-media 1x 2.16 -> 2.15, other 1x and all dpr4 rows unchanged. Spec `test/01_unit/browser_engine/fractional_font_y_raster_chrome159_spec.spl` pins first/last ink rows of 9 bands (fractional + whole) against Chrome on cpu_simd and vulkan.

## 2026-11-19 — row flex text items at exact (LayoutUnit) width

- **Cause** (`simple_web_html_layout_renderer_layout_engine.spl`, row flex auto-width branch): only a `<button>` item carried its fractional width (`form_control_button_frac_delta_milli_px`); every other auto-width item was sized at the whole-px rounding of its text, so the error accumulated along a row. Chrome keeps each item at its max-content width rounded UP to a LayoutUnit (1/64 px, `FromFloatCeil`; `HTML` 16px DejaVu Sans = 43.5547 exact -> 43.5625) and snaps only the edges. Measured: bordered 13px items ended at 110/215/254 vs Chrome 111/216/255, bold 14px padded items one px short from the second edge, `HTML`+`CSS Paint` ended at 118 vs 117.
- **Fix:** `flex_item_text_frac_delta_milli_px` (layout_foundation) gives an auto-width item whose content is ONE text run (whole-px font, unadjusted run, `intrinsic_w` = run + padding + border) its LayoutUnit-ceil remainder (`layout_unit_ceil_milli`); the existing edge-snap path places it. Truncated milli widths without the 1/64 ceil sum 6 items to 357.498 where Chrome has 357.5 -> one px short at the row end. The item's true width is handed to its layout (`item_frac_w_hand_over` -> `box_frac_w_take` -> `box_frac_w_at`) so its label fit test compares exact widths: `CSS Paint` (73.8125) stays on one line in its snapped 73 px box. With no hand-over the `<button>` 1 px slack still applies.
- **Trap:** an item WITHOUT its own remainder (an `<img>` after a fractional text item) must not take the snapped width: its `remaining_w` is the rest of the row, not its size (combo matrix tc-img-shrink0/as-center/order1 went 40 -> 282 px). Such items move only their left edge and keep their own laid-out width.
- **Not covered:** fractional font sizes (13.3333px) carry no `resolved_font_width_milli`, so such items keep whole-px widths (one px off in a 13.3333px `span` row).
- **Evidence:** `test/01_unit/browser_engine/flex_text_item_milli_edges_chrome159_spec.spl` (5 rows, Chrome runs pinned) red on base (3 rows), green on head.  Combo matrix PASS (81 mismatching, unchanged); 1x catalog html 1.78 -> 1.77, css-paint 2.38 -> 2.37, others equal.

## 2026-11-19 — fractional font sizes: exact text width at the 26.6 size

- **Cause:** `Style.resolved_font_width_milli` (read by the row-flex item remainder, the table auto-column split and the mid-line pen origin) was only set for whole-px sizes (`core.spl`: `st.font_size_milli == 0`), and `resolve_font_metrics_with_language_milli` never filled `width_milli`. 13.3333px / 10.6667px items therefore fell back to whole-px text widths: `Evidence` ended at 111 (Chrome 110), a bordered 10.6667px row at 146 (Chrome 147).
- **Chrome rule (measured):** FreeType gets the size in 26.6 fixed point, so advances scale at `floor(size*64)/64`: 10.6667 -> 10.65625, 13.3333 -> 13.328125, 21.3333 -> 21.328125. `v` (1024 units, Liberation Sans) is 341/64 px at 10.6667, not 342/64; `Overview` is 44.4219 (float-size model 44.4541). Whole sizes are multiples of 1/64, so they are unaffected. Chrome resolves sans-serif to an Arial-metric face here (`v` = 8.000 px at 16 px = 1024/2048 units; DejaVu would be 9.47) even though `fc-match sans-serif` names DejaVu Sans.
- **Fix:** the milli resolver reports the reference pen end rescaled to the 26.6 size (kept only when it rounds to the integer `width`); `core.spl` stores it, plus the space width at the same size, for fractional runs too.
- **Residual (not fixed):** regular 18.72px words measure 0.03..0.06 px under the 26.6 model in Chrome (`Overview` 77.953 vs 78.010), while single glyphs match. Cause unknown (not kerning: 16px shows none). The edges in the spec agree either way.
- **Residual (gate):** `advances`/`width` are still rescaled at the float size; only `width_milli` uses the 26.6 size, and it is dropped (-1, base behaviour) when it does not round to `width`. The size ratio is ~0.9990 at 10.6667 px and ~0.9996 at 13.3333 px (~0.05 px per 50 px, ~0.1 px per 300 px), so some runs still fall back and keep the old 1 px error. Paint and wrap are not on the 26.6 size either. Follow-up: rescale the pen boundaries at the 26.6 size too (done below, same day).
- **Spec:** `test/01_unit/browser_engine/fractional_font_size_text_width_chrome159_spec.spl` (flex 13.3333 / bold 18.72 / bordered 10.6667, collapsed table 13.3333; colour runs from a Chrome screenshot).

## 2026-11-19 — fractional font sizes: every advance at the 26.6 size

- **Cause** (`src/lib/nogc_sync_mut/text_layout/font_renderer.spl`): `resolve_font_metrics_with_language_milli` rescaled the 8x reference boundaries by `size_milli / (ref * 1000)` (the float size), and `_lcd_apply_pen_phases` did the same for the paint pens. Chrome hands FreeType the size in 26.6 fixed point, truncated (`SkScalarToFDot6`): 10.6667 px is 682/64, 13.3333 px 853/64. A ~300 px 10.6667 px run came out up to 0.3 px wider than Chrome, so its box and its glyph ink ended 1 px right (3 of 6 long rows). #10491 had only fixed the run's `width_milli`, kept when its rounding agreed with these whole boundaries.
- **Fix:** one helper, `_fr_size_26_6(size_milli) = size_milli * 64 / 1000`; the layout boundaries, the exact width and the paint pens all scale by `s266 / (ref * 64)` through `_fr_scale_round`. The "kept only when rounding agrees" guard is gone: the run END is anchored to the exact pen end (`width = round(width_milli)`, the last advance absorbs the <= 1 px; `_lcd_apply_pen_phases` sets `whole[n]` the same way, so its `advance_widths` check still agrees). Without the anchor the 26.6 scale broke `Overview` at 13.3333 px: 433 ref px -> 55.49 (55) while the exact end is 55.5469 (56, Chrome), so the old guard dropped `width_milli` and the box lost a px. Line height is unchanged (still the float size). Whole sizes never reach this code (the resolver returns early on `size_milli % 1000 == 0`).
- **Evidence:** spec `test/01_unit/browser_engine/fractional_font_size_glyph_advance_chrome159_spec.spl` pins 11 box ends and 8 ink ends vs Chrome 159; base fails 3 + 3 rows, head passes.
- 2026-11-20 line-wrap fit (all font sizes): a line whose whole-px byte-advance sum EQUALS the available width is re-measured exactly (`wrap_back_off_exact`, 26.6 milli width rounded up to a LayoutUnit) and ends at its previous space when it overflows (Chrome breaks `The quick brown`, 117.39 px, in a 117 px box); a space at which the fit loop stops HANGS (`space_hangs`), so a phrase that fits only without its trailing space stays on the line. `line_wrap_layoutunit_fit_chrome159_spec` AC-1 red on base (odd bands 3 lines vs Chrome 2), 2/2 on head. Trap: only the `used == width` line can overflow, because whole-px sums are within 1 px of exact; measuring every line would cost a font resolve per line. Trap: shrink-to-fit boxes (float, inline-block) sized from one run still lay it on one line (AC-2 pins it), so the exact test needs no box LayoutUnit width there.

## 2026-11-20 — a plain inline element that starts mid-line wraps like its text run

- **Cause** (`simple_web_html_layout_renderer_layout_engine.spl`, inline run loop): only a bare `#text` that starts mid-line took the "run owns the line box, line 0 inset by `text_first_dx`" path; a `<span>`/`<b>`/`<a>` starting mid-line was laid out at its pen with its full advance width, so its text ran past a 200 px block to x=399 on one line and the content after it opened a new line. Paint drew the element's background as one rect over its whole box, covering the text before it.
- **Fix:** `inline_sole_text_run` (layout_foundation) picks the one `#text` child of a plain inline element with no horizontal margin/padding/border. The loop wraps that run exactly like a bare run: first word does not fit -> break before the element; otherwise the element's box becomes the line box and `g_text_first_line_dx_pending` carries the inset down to the inner `#text`, whose record now stores the inset it consumed (`run_first_dx`). Content after a wrapped element continues on its last line (the bare-run continuation, keyed on `run_node`). Paint: `_html_draw_ir_inline_fragment_boxes` (paint_draw_ir) replaces the element's box with one box per wrapped line, `bx[run] + text_line_box_dx` by the line's text width, the element's content-area tall, from the run's `by` + k * line-height. Also fixes a wrapping element that OPENS its line (its background was one 200 px strip).
- **Evidence:** `test/01_unit/browser_engine/inline_span_midline_wrap_chrome159_spec.spl` (span/b green backgrounds, black `<a>`, 200 px block, line-height 20; Chrome fragments `getClientRects`), red on base (25 fields), green on head; probes at line-height 30 and 13.3333 px match within 1 px.
- **Not covered:** an element with horizontal padding/border/margin or more than one child, nowrap/pre, centred/right/RTL lines, float-shortened lines, and the raster (`paint()`) lane.
- **Trap (pre-existing, not fixed):** text AFTER a bold/italic inline element is a few px off Chrome even on one line (`Lead <b>bold</b> tail text.` ink ends 128, Chrome 131; `abc <span>x</span> it.` 52 vs 49), so the spec's `<b>` band has no tail.

- 2026-11-20 raster Backdrop Root admission: the window fixture's glass was rejected by FIVE checks at once (root/panel/button shadows, text on a non-opaque root, the panel's `saturate`, `<button>` layer-safety), so lifting any subset left it at 555‰; probe every reject reason before fixing one. Backdrop roots now whiten `box_shadow_raw` colours (`_raster_white_shadow_raw`), apply colour functions to the unpremultiplied blur in the colour pass (`_raster_bdr_color_filtered`), and admit text and restyled `<button>` (`native_frame == 0`). Window raster 555 -> 932‰. Trap: `gradient, colour` backgrounds are NOT `bg_layers_raw` (they land in `background_gradient_from/to`), so they were never the blocker.
## 2026-11-20 — raster lane glyphs from the hinted LCD outline

- **Cause:** the software `raster` lane (`fb_text_ttf_aa_clip_range_adv` -> `_ttf_rasterize_glyph`) rastered the unhinted outline at an `i32` size and placed the baseline with `fb_text_ttf_line_baseline_y` (whole-px ascent, rounded half-leading), so its ink rows missed Chrome at 13.3333 / 21.3333 / 10.6667 / 16 px.
- **Fix:** up to 48 px (Skia `SK_MAX_SIZE_FOR_LCDTEXT`, `FONT_LCD_MAX_SIZE_PX`) and without synthetic bold/italic, the glyph is the exact-area gray scan of the `sfnt_lcd_glyph_outline(…, size_milli)` commands (not the FIR-blurred LCD gray: a 16 px stem never reaches full coverage, which broke an exact-fg-pixel spec); `font_size_milli` rides the glyph cache key; the run baseline is `ly + inline_line_strut_baseline_offset(st)` like the Draw IR lanes.
- **Trap:** do NOT exact-area scan the hinted outline. At 100 px stem-only cap tops (H/I/L) are snapped 0.25 px above the E/F/T bars, and an exact scan inks that sliver as a whole extra row; Chrome's gray text and the 4-row LCD sampler do not. Above 48 px the plain outline stays.
- **Open:** explicit large `line-height` puts raster text lower than Chrome (36 px/50 px: 15..40 vs 11..36), pre-existing.
- **Evidence:** `fractional_font_y_raster_chrome159_spec` AC-3 red on base, green on head; `web_pixel_font_capital_align_no_overlap_spec` 5/5.

## 2026-11-20 — a mid-line run's lead space moves the pen once

- **Bug:** a `#text` run starting mid-line with a collapsible space (` tail `, ` c `) had the space charged twice — the inline loop added it to `inline_x` before the run (layout_engine, `lead_charged` block), and `_lay_inline_text_advance_width_inner` counted it again as an edge space in the box width. Every item after it on the line sat ~4-5 px late (Chrome 159 `A <b>B</b> c <b>D</b>`: `D` at 44, here 49).
- **Fix:** such a one-line run's box is `inline_text_width_after_lead` (exact trimmed width + trailing space, rounded once). `inline_item_width_err_milli` also keeps the exact pen error for a run whose box holds one or two edge spaces (`Lead ` = 35.59 + 4.45 -> 40), so the next run keeps its sub-pixel origin.
- **Spec:** `test/01_unit/browser_engine/inline_tail_pen_chrome159_spec.spl` (base 12 probes off, head 0).
- **Not fixed:** kerning across a trimmed edge space (`A ` is 14.234 in Chrome, kerned A/space; here 15.117 from trimmed `A` + space), so a line of one-letter runs drifts ~1 px.

## 2026-11-20 — text control columns are max(round(a), a) wide

- **Bug:** `form_control_content_w_for_face` always used the ROUNDED OS/2 average width `a` for Liberation Sans `<input>` columns and the EXACT `a` for DejaVu Sans Mono `<textarea>` columns. Chrome 159 uses `c = max(round(a), a)` for both, in device px: 16 px `<input>` (a = 9.273) was 209 here vs Chrome 215, 16 px `<textarea>` (a = 9.633 -> 10) 214 vs 221. Fitted on 12 / 13.3333 / 16 / 20 px, sizes 1..21 and cols 1..40, at k = 1 and 4 — every point exact.
- **Rule:** `<input size=N>` content = `ceil((N - 1) c + round(maxCharWidth))`; `<textarea cols=N>` content = `ceil(N c) + 15k`. The UA 13.3333 px rows (`8N + 17`, `ceil(8.0273 N) + 15`) are unchanged.
- **Spec:** `test/01_unit/browser_engine/form_control_width_dpr_chrome159_spec.spl` (AC-2/3/4/5 red on base, green on head).
- **Trap:** the ratio is not linear in the font size, so fitting one size's widths (as the 2026-11-17 entry did) cannot predict another; measure two sizes whose `a` rounds in opposite directions.
## 2026-11-20 — blurred `text-shadow` on the Draw IR lane

- **Change:** a blurred layer is a text copy with `text-shadow-blur-px`; the executor (`_engine2d_draw_ir_blurred_text_shadow`) draws the run white on black in a CPU offscreen, averages the LCD subpixels into coverage, blurs with sigma = blur/2 (`engine2d_blur_coverage`: Skia triple box for sigma >= 2, else Gaussian), tints, and `draw_image_blend`s it under the text. Both cpu_simd and vulkan take it. The raster routing hold for blurred shadows is gone.
- **Chrome 159 measured:** Chrome's blur extent matches Skia's triple box (blur 8 reaches ~10 px, not a true Gaussian's ~12). Halo rows within 3 per pixel at 1x; dpr4 max channel error 25.
- **Trap:** Engine2D's gray (`set_lcd_text(false)`) glyphs are ~0.4 px high and unhinted vs Chrome's A8 mask; the LCD subpixel mean is the closer mask.
- **Open:** Chrome's mask sits ~0.3 px left for sigma >= 2; the `raster` lane still paints blurred layers sharp.
- **Cost:** a blurred-shadow bare-text page now renders on Draw IR (~4.3 s cold at 1x vs 1.5 s on the raster lane, which drew it wrong); plain pages unchanged (byte-identical, 3.24 s both).

## 2026-11-22 — Skia reference comparison runs (native qualification executable)

- **Gate:** `sh scripts/check/check-skia-web-reference-compare.shs [--scene NAME]... [--out build/test-artifacts/vulkan_2d/<tag>]` with `SKIA_QUAL_BIN` and `SKIA_PROVIDER_SO`. Upstream Skia (Ganesh/Vulkan, pinned `35d5edfa…`) rasterises Simple's web DrawIR on the GB10; the readback SHA-256 must equal the Simple oracle constant read from `src/lib/common/renderdoc/*_oracle.spl`. Measured: web-box 16x16, corpus-case01 and corpus-case06 640x480 all `match`; corpus-case02 FAILs (`edge oracle mismatch`, known bug). Classifier authority: `src/app/ui/skia_reference_compare_receipt.spl`, spec `test/01_unit/app/ui/skia_reference_compare_receipt_spec.spl` (6/6); selftest 9 fixtures.
- **Scope:** Skia leg vs oracle only. The Engine2D physical leg still blocks at device identity (Blocker 9 in `doc/08_tracking/bug/linux_gb10_n2_qualification_executable_blockers_2026-11-18.md`).
- **Native build:** `SIMPLE_NATIVE_BUILD_RUST=1 <seed> native-build ...` compiles the 506-file closure in ~30 s (the interpreted driver took hours). The seed then cannot link Vulkan/provider externs for a non-bootstrap entry (Blocker 8); the bug doc has the manual link recipe and why the Rust archive must come before the core-C one (argv owner).
- **Traps:** the runner accepts only an output dir that is a direct child of `build/test-artifacts/vulkan_2d/` with `[A-Za-z0-9_-]` (else `worker-output-or-provider-domain-invalid`); in a `$(...)` under `set -e`, `cmd; echo $?` never reaches the echo — use `rc=0; cmd || rc=$?`; `vkCreateDevice` on the GB10 is intermittent, so workers are retried (default 3).
- **Lost-half:** merge `e5b290e42a0` also dropped `gpu_provider_device_identity` from `nogc_sync_mut/gpu/provider.spl`; restored, pinned by `provider_spec` (6/6).

## 2026-11-22 — Line-placed form controls hang from the device-px baseline (Chrome 159)

- **Finding first:** the "default controls are 2-3 device rows off at k=4" gap was never a HEIGHT gap. Default heights were already Chrome's (k=4: input / button 85, select 75, textarea 150, checkbox 52). The TOPS were off: every atomic box on a line stayed at k x its CSS top.
- **Chrome (device px, each control alone on a 16px/1.5 Liberation Sans line, k = 1 / 2 / 3 / 4):**
  - line baseline (probed with an empty inline-block): 17 / 35 / 51 / 70. Not k x 17 (34, 51, 68).
  - control baseline from its border-box top: input and button 15 / 30 / 44 / 60; select 14 / 28 / 41 / 55; checkbox, radio, textarea their bottom border edge.
  - so the tops are: input, button 2 / 5 / 7 / 10; select 3 / 7 / 10 / 15; checkbox, radio 4 / 9 / 12 / 18; textarea 0.
- **Rule:** device top = line device baseline - control device baseline. The control baseline is k x (border + padding) plus the control's own DEVICE strut (13.333px `normal`: 12, 24, 35, 48 — 35 at k=3, not 36, the subpixel borrow). A `<select>` has the upper half, rounded up, of its round(1.5k) inner block padding above the label: 1, 2, 3, 3. An auto-height `<button>` is measured from its bottom (its CSS box is 22 px at k=2, 43 device px).
- **Fix:**
  - `form_control_device_baseline_delta` (`..._layout_foundation.spl`): device baseline minus k x CSS baseline. `align_inline_line_device_dy` uses it for the control's ascent / descent and records `line_delta - baseline_delta` per control with `box_device_inline_dy_record`.
  - The entry lives in the device-top table as `DEVICE_TOP_REL + dy`: whole device px RELATIVE to the nearest cursor-placed ancestor. `_html_draw_ir_device_top` (`..._paint_layout.spl`) adds every relative entry on the way up, so the frame and everything it owns move together. `box_device_top_shift` skips relative entries.
  - A `<select>`'s label text gets its own relative entry (`form_control_label_device_dy`, recorded in the form-control branch of `..._layout_engine.spl`): the label sits on the line baseline, the frame one row lower at k=4.
- **Trap — do not read a baseline off glyph rows.** The top row of an `O` differs by one between the two rasterisers; the empty inline-block probe gives the baseline as a number.
- **Trap — k=3 is the scale that tells the rules apart.** At k = 2 and 4 the control's device strut equals k x CSS, so "add the line delta" passes; at k=3 the line delta is 0 and the whole move comes from the control's own strut (44 for 45).
- **Not done (named, not hidden):**
  - `<input type=submit value>` paints no label at all, at any scale (frame only).
  - The value text of a text `<input>` is owned by the input and moves with the frame: one device row low at k=3 only (baseline delta -1), exact at k = 2 and 4.
  - An `<img>` or inline-block on a text line still keeps k x its CSS top; the same rule applies (`bottom_edge_baseline` branch of `align_inline_line_device_dy`) but was left out of this lane.
- **Spec:** `test/01_unit/browser_engine/form_control_height_dpr_chrome159_spec.spl` (4 cases; base 6b508da8f57 1/4 — the 1x guard — head 4/4).
- **Catalog 4x:** forms-media 3.06 -> 3.04 (the checkbox and radio rows 664 -> 666, 793 -> 795 as in Chrome; the styled `padding:8px` controls already matched and did not move).
## 2026-11-22 — media-controls vector parts (animation page lane)

- **Page fact:** the catalog `animation` page has no CSS animation, transition or transform; it is the canvas / svg / audio / video probe tab. Chrome's capture is a plain load-event screenshot and the Simple side a static render, so there is no capture-time mismatch to look for.
- **Change:** `media_control_chrome.spl` (new) rasterizes Chrome's media-controls icons as device-px spans — Material `play_arrow`, `volume_up`, `more_vert` at 20/24 and the 4 px timeline stadium — and `_html_draw_ir_replaced_media_commands` lowers them like the checkbox parts. Audio 300x54: 1,015 -> 467 px off at 1x, 11,629 -> 3,578 at 4x; video 120x150: 388 -> 0, 6,059 -> 25.
- **Chrome 159 measured:** audio icon boxes are 20x20 at x 16 / w-68 / w-36, centred on h/2; play and volume are black at 30 % (disabled without a source), the kebab solid black, the track black at 20 % from x 129.27 (129.08 at 1x) to w-90. Video: track x 16..w-16, y h-24..h-20, kebab centred on (w-24, h-48), both white at 30 %.
- **Open:** the audio `0:00 / 0:00` time text (14 px LCD text at x 48..114) is the rest of the audio residual, and the track's left end follows its advance. A wide video's play / time / volume / fullscreen buttons are not modelled, and a short video's scrim is wrong (Chrome's gradient is not a % of the height).
- **Trap:** a probe page with no text tag takes the 1x `simple_web_layout_render_html_pixels` route, which paints no media controls at all — add a `<p>` or call the device-scale entry point. `position:absolute` audio/video paint nothing.
- **Trap:** Skia's 1x kebab dots are a hair narrower than a circle (side pixels 0x78 vs 0x6f on #f1f3f4): 12 px stay 9 off, one over the catalog tolerance.
- **Handover:** inline replaced boxes after a collapsed space sit one CSS px left (space advance 4 vs 4.45; whole-CSS-px boxes at device scale 4) — red spec `inline_replaced_fractional_x_chrome159_spec.spl`, for the layout lane.
- **Spec:** `test/01_unit/browser_engine/media_controls_paint_chrome159_spec.spl` (0/7 on base, 7/7 on head).


## 2026-11-22 — round horizontal stems keep their natural width (Chrome 159 light autohinter)

- **Measured (pixel attribution, html / forms-media / overview / evidence / tab-bar at 1x):** 95..99% of every page's mismatch sits under a text rect; no layout offset. Inside the text, the heavy deltas were the top and bottom arcs of round lowercase letters (`a e o s c p`): Chrome's arc is about 1.2 px thick below the x-height row, ours was about 1.0 px.
- **Root cause:** `_lcd_hint_knots` warps y through the blue-zone knots, and the overshoot collapses onto the reference below half a pixel. FreeType moves EDGES instead: a curve extremum is a round edge, the outer and inner extremum of an arc are a stem, the outer edge takes the zone fit and the inner edge follows at the natural width. The y warp took the collapsed overshoot (0.16..0.19 px at 16 px) out of the stroke.
- **Change (`sfnt_glyf.spl`):**
  - `_hstem_round_extrema` adds round edges to the stem pairing: an on-curve point with an off-curve neighbour whose two neighbours lie on its near-horizontal tangent (1:14) and continue in the same x direction.
  - `_hstem_knots` builds a glyph's knots from its OWN blue edges and blue extrema (`_hstem_edge_knot`), not from every zone. An `o` has no edge on the flat baseline reference; a knot there squashed the arc between the collapsed overshoot and the inner edge.
- **Spec:** `glyph_round_stem_chrome159_spec` (0/3 on base, 3/3 after).
- **Fixture (Liberation Sans 16 / 13.333 / 18.72 bold / 24 bold, mono 12, 400x100):** 4329 -> 3709 (round stems) -> 3631 (own-edge knots) mismatching px.
- **Catalog 1x:**

  | page | before | after |
  |---|---|---|
  | html | 1.77 | 1.49 |
  | forms-media | 2.15 | 1.78 |
  | overview | 1.10 | 0.89 |
  | evidence | 0.67 | 0.52 |
  | tab-bar | 0.31 | 0.30 |

- **Trap — a mid-quad extremum is not a round edge here.** Only an on-curve extremum point is detected. A curve whose extreme is a control point keeps the blue-extremum knot only (FreeType fits the control point).
- **Trap — the o bottom centre stays off.** Chrome `e7dfc7`, ours `eff7e7` (was `ffffff`): Chrome's bottom arc is heavier on its right half. The stem fit is symmetric, so pin the shoulder pixel (7,17), not the centre.
- **Open, measured, not fixed (page lanes html / forms-media):**
  - **Device scale 4, text pens:** `draw_ir_composition_at_device_scale` multiplies the whole-CSS-px `advance_widths` by k, so a glyph pen is a multiple of 4 device px. Chrome keeps the fractional advance (E 10.672 px -> 42.69 device px): per-glyph offsets of -2..+2 device px on `Examples show`. The grayscale raster also drops the bearing fraction (`_outline_edges(..., bounds.left * scale, ...)`): Chrome's E stem is 21.26..27.22, ours 21..27. Needs a fractional device advance on the Draw IR text command (producer, device-scale pass, Engine2D consumer).
  - **18.72 px bold (h3):** some glyphs (`a`, `p`) sit about 0.2..0.3 px right of Chrome's while `m` matches: a per-glyph LCD phase difference at fractional sizes.
  - **Tool note:** element attribution needs the rect dump in standards mode. Prepending anything before `<!doctype>` puts Chrome in quirks mode and moves every rect about 14 px.

## 2026-11-22 — fractional sizes at Chrome's font-cache-key size; quarter-phase ties (page lane html / forms-media)

- **Measured (Chrome 159, Range rects of `m` runs):** the size Chrome shapes and rasterises `font-size: S` at is `trunc(trunc_f32(S * 100) / 100 * 64) / 64`. Blink keys its font cache on `(unsigned)(size * 100)` in float32 and creates the platform font at that size; Skia then truncates to 26.6. 18.72 (UA h3) is float 18.7199993 -> x100 1871.9999 -> 18.71 -> **1197/64**, not 1198/64. 37.44 -> 2395, 17.72 -> 1133, 19.72 -> 1261, but 20.72 x100 rounds to 2072.0 in float32 and keeps 1326; 13.3333 -> 853, 13.28 (h5) -> 849, 10.72 (h6) -> 686.
- **Root cause of the open "18.72 bold per-glyph LCD phase" item above:** `_fr_size_26_6` scaled every fractional pen by 1198/64, 0.09% long. That crossed a quarter phase on about half of each h3 run's glyphs (ink +0.25..0.31 px right). The bold face was not the cause; 18.72 regular showed the same.
- **Change (`font_renderer.spl`):** `_fr_size_26_6` emulates the float32 key truncation. Spec: `font_cache_key_size_chrome159_spec` (1/4 -> 4/4, then AC-5 4/5 -> 5/5). The LCD outline is rasterised at the keyed size too (`x_milli` = keyed 26.6 size in milli): AC-5 edge pixels go from 16 to 8 levels off, which is exactly at the 8-level tolerance. AC-2 (37.44) allows 2/64 px: Chrome's 39902/64 width is 1.85/64 above the linear 2395/64 model, a residual still unexplained. The old 2396/64 width was 15/64 off.
- **Quarter-phase ties:** at an integer size a pen is a whole number of font units (16 px Liberation: 1/128 px), so pens at k/8 px are exact ties, and Chrome (SkFixed + 1/8, floor to 1/4) rounds them up. The engine summed per-glyph advances that were each rounded to milli-px, so a tie could come out 3 milli short and round down (`p` at 190.622). Fix: `_lcd_apply_pen_phases` snaps integer-size pens to the unit grid (`_fr_units_per_em`). The snap never grows the error. `whole` (the layout pens) is unchanged. Spec: `lcd_quarter_phase_tie_chrome159_spec` (0/1 -> 1/1).
- **Handed off (layout lane), not fixed here:** a run inside an inline element after a collapsible space (`Keyboard samples: <kbd>`, `<kbd>A</kbd> <kbd>B</kbd>`) gets `pen-origin-milli` 0, because the trimmed trailing space breaks `inline_pen_err`. Its glyphs land 0.41 / 0.77 px left. This is 2,050 of the html page's 9,599 mismatching px at 1x. A text run that follows an element keeps its origin. Spec: `inline_element_pen_origin_chrome159_spec` (`@tag:in-development`, 0/2).
- **Trap — monospace here is DejaVu Sans Mono** (1233 units = 9.6328 px at 16 px), not Liberation Mono.
- **Trap — `cols`-style ink-run attribution merges touching glyphs.** Compare per-glyph centroids on a `letter-spacing` fixture instead. A pen error shows as a ±0.25 step, a raster error as an ink-sum change with the centroid unmoved.
- **Remaining 1x text residual (this lane, open):** per-glyph raster shape at 16 px. Word positions match within 0.06 px, while ink runs 0.3..0.5% lighter. The worst glyphs are `a` (top and bottom arc rows), `s`, `o`, `q`, `g` and digits `3 5 6 8 9`, at 20..40 mismatching px per glyph; `i l j t` sit at 0..3.
- **Perf (html 1x, 3 alternations, idle box, same seed binary):** base 40.15 s, round stems 40.50 s (+0.9%), font-cache-key size 40.68 s (+0.45%), final 40.67 s. The tie snap adds nothing measurable. Max RSS is about 800 MB on every commit.

## 2026-11-22 — css-layout page breakdown (lane 4b): no box-layout cause, three text/line causes handed over

- **Result:** on the catalog css-layout page (1x 2.13, 4x 3.18) every box rect matches Chrome; nothing is wrong in `layout_box` / `layout_float` / `layout_table` / `layout_core` / `layout_insets`. No source change in this lane.
- **4x ranking (348,217 px):** section box-shadow missing at dpr4 147.7k (42%); glyph raster residual ~137.5k (39%); `div.scroll` scrollbar + dashes 28.3k (8%); word pen on whole CSS px ~26.3k (7.5%); wrapped line after a `code` line ~6.3k (1.8%); `.badge` ~2k. **1x (14,579 px):** glyph raster 85%, `div.scroll` 11%, section edges 2.5%.
- **New red specs (owner: layout_engine / layout_foundation / layout_text lane):**
  - `dpr4_word_pen_fraction_chrome159_spec` (0/3): at device scale 4 each word starts on a whole CSS px; Chrome keeps the fraction (`b` at 23.344 CSS px = column 98, engine 96).
  - `dpr4_wrapped_line_device_height_chrome159_spec` (1/3): a wrapped block is 96 + 96 device px where Chrome has 97 + 96 (16px monospace `code` on line 1); line 2 and the next block sit one device row high. One-line blocks were already right.
  - `hyphen_break_opportunity_chrome159_spec` (1/3): no break after U+002D inside a word; Chrome breaks `keyword-|number`.
- **Method:** attribute mismatched px to the deepest Chrome rect, then split text into position and raster by the best per-word shift (x in -3..3, y in -2..2 device px). At 1x the best shift is (0,0) for 198 of 200 clusters, so 1x text mismatch is raster only.
- **Trap:** Chrome rects dumped at K=1 are not the K=4 geometry (a `code` line is 24.25 CSS px at K=4); dump rects at the scale you compare.

## 2026-11-22 — pd-layout: wrapped-line device height and hyphen break fixed; dpr4 word pen still open

- **Hyphen break (layout_text):** a break opportunity after U+002D inside a word (Chrome 159 line-break class HY). `hyphen_break_opportunity_chrome159_spec` 1/3 -> 3/3.
- **Wrapped-line device height (layout_engine + layout_foundation):** at k>1 a wrapped run that ends its block, with other boxes on its first line, now takes the multi-line path. Lines 2..n move down by the first line's device-height fraction (`text_device_dy_rest_add`), e.g. a 16px monospace `code` line is 97 device px at k=4, not 96. `dpr4_wrapped_line_device_height_chrome159_spec` 1/3 -> 3/3.
- **Word pen: STILL OPEN; the tried fix regressed and was dropped.** `dpr4_word_pen_fraction_chrome159_spec` stays red (0/3). Tried: at k>1 each non-shaped text command also carried `device-advance-widths` (the run's advances at k x the font size), and the device-scale pass swapped them in. Result: spec 3/3, but the 4x catalog rose on 5 pages: html 2.37 -> 3.02, css-layout 3.12 -> 3.48, css-paint 3.44 -> 4.44, forms-media -> 3.56, animation 3.31 -> 4.38. Cause, measured on the css-layout `Examples show selected values; ...` line (16px sans-serif): with the swap, word ink starts drift steadily right of Chrome (+0, +1, +2, +4 ... +14, +18 device px across one line, about 0.65%). With 4 x whole-CSS-px advances they stay within ±2 of Chrome. Yet `resolve_font_metrics_with_language_milli` at 64px sums to the exact 4 x 16px width (2796 vs 2796.1), so where the extra width enters is NOT localized. The probe passed language `en` and size 64000 directly, while paint passes `_html_text_language(..)` and `font_milli_of(..) * k`; the lane line also ends 18 px past Chrome at its last word start but has the same ink extent, which suggests the tail is clipped at the CSS-width clip rect. Short runs (`a b c`, ±1 px) hide it. **Next:** first re-run the probe with the exact language and size the paint call uses; then render that one line at k=4 and log the advances the raster actually steps by against the `device-advance-widths` it was handed. Extend the spec with a long-line case (word starts at the line end) before retrying. The tried commit is kept locally as branch `wip/pd-layout-word-pen-drift-20261122`.
- **Import rule:** new layout_foundation imports in layout_engine go on their OWN `use` line, because other lanes edit the big shared import line.
## 2026-11-22 — an edge space is measured with its run (letter/space kern)

- **Cause:** metrics are measured over the TRIMMED text and the edge space was charged as a flat `resolved_space_milli`. Chrome shapes run+space as one run, so the (letter, space) kern pair applies (`A ` 14.234 not 10.672 + 4.453; Liberation Sans 16: A -0.883, L -0.602, T/Y -0.289, also on the lead side). `resolve_font_metrics_with_language_milli` already kerns the space, so no font change was needed.
- **Fix:** `Style.resolved_lead_space_milli` / `resolved_trail_space_milli` = width(" "+text) / width(text+" ") minus width(text), computed in the style stage (core.spl) ONLY for a run that has that edge space (not nowrap/rtl/letter-spaced). Used by `inline_text_width_after_lead`, `_lay_inline_text_advance_width_inner`, the lead-charge pen error (layout_engine) and `inline_item_width_err_milli` (kerned-edge candidates).
- **Spec:** `test/01_unit/browser_engine/inline_space_kern_chrome159_spec.spl` (ink-run starts from the Chrome screenshot; red on base from the 4th run).
- **Not fixed:** a text run INSIDE an inline element (`<b>F</b>`) gets no pen-origin (`text_pen_origin_record` only fires for a direct `#text` child), so lines with 8+ alternating runs still drift ~1-2 px; the spec stops at 7 runs.
## Button width without label_slack (2026-11-22)
- `label_slack` (a `<button>` label up to 1 px over the content box stays on one line) is deleted: since the LayoutUnit flex widths (`box_frac_w_*`, `form_control_button_frac_delta_milli_px`) the tab row, AC-11 and every form-control spec stay green without it.
- `button_device_extra_w` (layout_foundation): an auto-width `<button>` at k > 1 is sized in device px from its fractional label, as `select_device_extra_w` is for a select. `Go` is 135.14 / 143.14 device px at k = 4 (default / padded) in Chrome 159, was 136 / 144. Recorded via `box_device_extra_w_record` at the end of the generic block layout; skipped for authored width, `flex-grow`, a flex/grid parent and any button followed by a box (that box keeps its CSS-snapped x, so narrowing opened a 1 px gap and raised tab-bar at 4x 0.20 -> 0.23). Pinned by `button_label_width_chrome159_spec`.
- Still open: boxes after a button keep their CSS-snapped x at k > 1.

## 2026-11-22 — a box taller than the frame lost its box-shadow (Engine2D admission)

- **Was:** `_e2d_box_shadow_call_safe` (`engine2d/draw_ir_box_effects.spl`) bounded the WHOLE blur-expanded shadow rect to 16,777,216 px. A catalog panel is 852 x 16939 CSS px: 15.07M px at scale 1 (just under), 231M at device scale 4, so every page lost both section shadows at dpr4 (flat `238` where Chrome falls `237..225`). About 165k px per page, 43% of the 4x mismatch on css-paint / css-layout / animation. Any page past ~18,800 px loses it at scale 1 too.
- **Rule:** the painter (`emu_draw_shadow_rect`, the Vulkan kernel) reads and writes only the part of the shadow inside the frame, and its profiles are O(w + h). With a known frame the bound is that in-frame part (plus a per-axis sample cap). A caller with no frame (0, 0) keeps the old whole-rect bound.
- **Change:** `frame_w` / `frame_h` (default 0) on `engine2d_draw_ir_typed_shadow_geometry_safe`, `..._legacy_shadow_safe`, `..._render_typed_outer_shadows`, `..._render_legacy_shadow`, `..._has_outer_shadow`; `draw_ir_adv` passes `fb_w` / `fb_h` (render box) and `width` / `height` (fresh-device admission).
- **Pin:** `box_shadow_tall_box_chrome159_spec` (60 x 400000 box, Chrome row 150: `F8 F3 EB E1 D4 C5 B5 A2` left, mirrored right). Base: raster ok, cpu_simd and vulkan 16/16 off. Head 3/3.
- **Trap — a 1x-clean element can be absent at 4x.** The per-element attribution (below) showed `body>main` owning 97,724 mismatched px at 4x and 53 at 1x; that jump, identical on three pages, was the admission cap, not a blur-kernel difference.
- **Method — per-element attribution.** Append a `<script>` that dumps `getBoundingClientRect` of every element and `Range.getClientRects` of every text node into a hidden `<pre>`, read it with `--dump-dom --hide-scrollbars --window-size=900,960`, then give each mismatched pixel (tolerance 8) to the deepest rect over it, text rects first. A best-shift search (+-3 px) per rect separates a position offset from a raster difference.
- **css-paint residual at 1x after this (16,273 px):** ~92% text raster at an exact pen (2.2..2.6 px per px of run width), 8.4% table-cell text at a fractional column edge (`Expected` / `Visible` / `Aligned`, pen 425.36, 7.5..8.5 px per px), 7.3% the 18.72 px bold h3 (pens drift ~1.5 px right by the end of a 271 px line), <1% box edges.
- **Handed to the layout lane (not landed here):** table cell text pen origin. Chrome sizes auto columns in 1/64 px: column i is `floor(width * max_i / sum(max))`, the last takes the rest (measured on 2- and 3-column tables). Red spec `table_cell_pen_origin_chrome159_spec` (1/3 on base).

## 2026-11-23 — the admitted tall box-shadow cost 4x render time 4-5x (perf, byte-identical fix)

- **Was:** after the tall-box admission fix, device-scale 4 pages took 500-560 s (base ~110 s). One `section` (3408 x 67908 device px) cost 280 s and a second 198 s, all in `emu_draw_shadow_rect`, measured with temporary timing:
  `draw` 239 s, `rows` 15.5 s, `read` 3.4 s, `prof` 0.8 s for one 3600 x 3040 region.
- **Trap 1 — `self.buf.write_span` on a FIELD copies the whole surface per call** in the interpreter: 1.4 ms per row at 3600 x 3040, against ~1 us for a local array. Another trap: `SoftwareBackend.draw_image` under an active clip went per pixel (`sw_set_pixel`, ~22 us/px). Fix: each row is one clipped span written into a local `buf`, stored back once; only a mask still goes per pixel.
- **Trap 2 — profiles over the whole box:** `engine2d_blur_step_profile(start, end, lo, hi, ...)` samples only `[lo, hi)` and its result does not depend on that window, so sample the in-frame span only.
- **Change:** `emu_draw_shadow_rect_outside` (hole rect left untouched; `emu_draw_shadow_rect` = no hole). It composites each band with a native row compare and a copy of the previous composed row. `Engine2D.draw_shadow_rect_outside` falls back to the whole shadow on device lanes (Vulkan/CUDA). The Draw IR box passes the border-box rows outside the corner bands (`engine2d_draw_ir_box_straight_rows`) only when the knockout restores them or an opaque plain colour fill covers them.
- **Measured (cpu_simd, interpreter, 7b87b490ae5 -> this):** 4x html 498->114 s, css-layout 540->130, css-paint 557->112, forms-media 517->108, animation 543->108 (base css-paint 114); 1x 40-49 s -> 13-20 s. All ten .ppm frames are byte-identical.
## General dev2 Devanagari shaping (2026-11-22)

- **Was:** only the literal word हिन्दी was admitted to the shaped lane (`_selected_text` in `ot_layout_shaper.spl`, a hard-coded reorder in `_nominal`). Any other Devanagari run had `glyph_run.valid == false` and took the unshaped per-codepoint fallback (`नमस्ते दुनिया` 103 px, Chrome 72.9).
- **Now:** `src/lib/skia/feature/shaper/indic_dev2.spl` shapes any dev2 run the HarfBuzz way; `_resolve_dev2_run` (`ot_layout_shaper.spl`) runs GPOS on its output. Segmentation and both reorderings live in `indic_syllable.spl` (font-free, next section); `indic_dev2.spl` is its only consumer and holds the face probes and the GSUB stages.
  - Stage order, each stage per syllable in lookup-index order: initial reorder -> `locl ccmp` -> `nukt` `akhn` `rphf` `rkrf` `blwf` `abvf` `half` `pstf` `vatu` `cjct` (one stage each) -> final reorder -> `pres abvs blws psts haln rlig calt clig liga rclt`.
  - Masks: `rphf` on the reph Ra+halant, `half`+`blwf` before the base, `blwf`+`abvf`+`pstf` after it; a ZWNJ clears `half` on what precedes it. Masks are restored from the first component after every stage (the GSUB ligature code ANDs component masks; HarfBuzz keeps the first glyph's).
  - Base selection and reph need the face: a consonant is below-base when `blwf` ligates it with the halant (either order), and the leading Ra+halant is a reph only when `rphf` ligates it. Both are probed by running that feature on a two-glyph record list.
  - Known difference: HarfBuzz runs `locl ccmp` before the initial reorder. Not visible in the 42 measured words.
  - `indic_final_order` gets category 0 for a ligated glyph whose first component is a halant, nukta, joiner or matra (rakar = halant + ra via `blwf` is not an explicit halant).
  - Clusters are HarfBuzz level 0 (Chrome's): grapheme start (marks, halant, nukta, ZWJ continue; ZWNJ does not), a ligature takes its smallest component, the final reorder merges pre-base matra..base and syllable start..reph, then a monotone merge. हिन्दी -> 0 0 2 4 4 (`selected_devanagari_spec` Serif witness); `नमस्ते दुनिया` still spaces as Chrome.
  - Final reorder: pre-base matra goes after the last explicit halant before the base (else stays first); reph goes after the first explicit halant before the base, else to the syllable end before anusvara/visarga.
  - ZWJ/ZWNJ that no lookup consumed become the space glyph with zero advance (Chrome shows glyph 3). `र्‍य` consumes the ZWJ in the eyelash ligature.
  - U+0958..095F are split into base + nukta (two items on one source index); न/र/ळ + nukta compose to U+0929/0931/0934 when the face maps them.
- **Fail closed (returns None, fallback as before):** a mark with no base (`indic_syllable` kind 4; Chrome inserts a dotted circle), an unmapped codepoint, a face with `pref` or `init` lookups, or any GSUB stage the validator rejects.
- **GPOS gate removed:** `_gpos_mask` let abvm/blwm start only on codepoints U+093E..094D, which excluded reph, nukta and anusvara glyphs. dev2 now runs every GPOS feature on every glyph, like Arabic. `mark`/`mkmk` are still not in the dev2 GPOS tag list (HarfBuzz applies them).
- **Font facts (NotoSansDevanagari, dev2 dflt; there is no HIN LangSys):** ccmp 217,219; nukt 101; akhn 102,103; rphf 104; rkrf 105,106; blwf 113; half 114-117; cjct 121; pres 40,68,121,41,39,46,85. No locl/pref/pstf/vatu/init/haln. Glyph 506 reph, 508 rakar, 103 halant, 3 space. ई is two glyphs (7 + 506) after ccmp.
- **Measuring Chrome's glyph ids:** `--print-to-pdf`; Skia's PDF Type3 fonts keep the face's glyph ids (`/CharProcs /g<hex gid>`, `/Differences` maps the one-byte codes). Keep a page to 30 words; a second PDF page makes the list harder to read. Text-op x is the pen position including the GPOS x offset.
- **Trap:** the page command width is whole px, floored (72 for Chrome's 72.90625).
- **Cost (seed interpreter):** हिन्दी 8.5 s on base, 8.9 s now; a newly admitted 11-glyph run costs 13.8 s. Each stage call re-validates its lookups.
- **Spec:** `test/01_unit/browser_engine/devanagari_dev2_shaping_chrome159_spec.spl` 8 examples (19 words). Base: 7 of 8 failing.
- **Open:** broken clusters (dotted circle insertion); `init`/`pref`; explicit `font-feature-settings` are ignored for dev2; other Indic scripts.

- **Change:** a blurred layer is a text copy with `text-shadow-blur-px`; the executor (`_engine2d_draw_ir_blurred_text_shadow`) draws the run white on black in a CPU offscreen, averages the LCD subpixels into coverage, blurs with sigma = blur/2 (`engine2d_blur_coverage`: Skia triple box for sigma >= 2, else Gaussian), tints, and `draw_image_blend`s it under the text. Both cpu_simd and vulkan take it. The raster routing hold for blurred shadows is gone.
- **Chrome 159 measured:** Chrome's blur extent matches Skia's triple box (blur 8 reaches ~10 px, not a true Gaussian's ~12). Halo rows within 3 per pixel at 1x; dpr4 max channel error 25.
- **Trap:** Engine2D's gray (`set_lcd_text(false)`) glyphs are ~0.4 px high and unhinted vs Chrome's A8 mask; the LCD subpixel mean is the closer mask.
- **Open:** Chrome's mask sits ~0.3 px left for sigma >= 2; the `raster` lane still paints blurred layers sharp.
- **Cost:** a blurred-shadow bare-text page now renders on Draw IR (~4.3 s cold at 1x vs 1.5 s on the raster lane, which drew it wrong); plain pages unchanged (byte-identical, 3.24 s both).

## 2026-11-22 — Indic (Devanagari dev2) syllables and reordering, font-free

- **Module:** `src/lib/skia/feature/shaper/indic_syllable.spl` — pure codepoints -> `IndicClusters` (no font, no I/O). `indic_clusters` (Devanagari defaults: Ra is the only below-base consonant, `rphf` present), `indic_clusters_with_forms` (face-probed below-base / post-base codepoint sets), `indic_final_order` (post-GSUB permutation for one syllable). Not yet wired into `shaper.spl`; the dev2 GSUB lane consumes it.
- **Model:** HarfBuzz's Indic shaper, same category/position numbers (position 1 reph, 2 pre-base matra, 3 pre-base consonant, 4 base, 8 below, 9 matra, 11 post, 13 modifier). Syllables come from a longest-match over consonant / vowel / standalone / symbol / broken, ties to the earlier kind.
- **Rules worth remembering:** base = last consonant with no below-base form (so `त्र` has base `त`, `प्र` base `प`); reph = Ra + halant at syllable start, at least 3 items, third not a joiner, and another consonant exists; a pre-base matra sorts AFTER the reph and BEFORE the pre-base consonants; HarfBuzz ORs `half|blwf` onto every item before the base, reph and matra included; a ZWNJ strips `half` back to its consonant; `क् ZWNJ` ends the syllable, `क् ZWJ ष` does not.
- **Final reorder:** the matra only moves when an explicit halant survives GSUB before the base (it goes after it and a following joiner); reph goes to the end of the syllable, before position-13 items and before a final halant that follows a matra.
- **Trap:** `Ra + halant + matra` is a BROKEN cluster (longer than the 2-item consonant syllable): a dotted circle is inserted in front, becomes the base, and Ra goes below-base — no reph.
- **Open:** Vedic Extensions (1CD0-1CFF) and A8F2-A8FF are category 0 here; only Devanagari is covered (other Indic scripts need their own base/reph configuration).
- **Spec:** `test/01_unit/lib/skia/indic_syllable_spec.spl` (55 examples; red on base as a missing module).

## 2026-11-23 — dev2 lane A: HarfBuzz clusters, ROUND composite glyphs in shaped runs

- **Clusters:** `indic_dev2_substitute` returns HarfBuzz level-0 clusters (was: every glyph of a syllable at the syllable start, which regressed the Serif `हिन्दी` witness 0 0 2 4 4 in `selected_devanagari_spec`).
- **Shaped run falls back to the raster lane** (symptom: ink x0=21, a matra missing) whenever the run holds (a) a composite flagged ROUND_XY_TO_GRID (4), which `_parse_glyph` (sfnt_glyf.spl) rejected — Noto's ो ौ क़ ज़ (42 43 221 224, flags 550/7). FIXED: the round flag is ignored (FreeType ignores it unless bytecode-hinted). (b) An EMPTY glyph — the space glyph 3 a hidden ZWJ/ZWNJ becomes, or 785, the empty placeholder after the anusvara i-matra 559/564 — because `_stage_selected_glyph_run_active` (font_renderer.spl) rejects any glyph with width 0. NOT fixed: skipping empty glyphs there was tried and backed out — it also stops every Arabic run with a space from falling back, and the shaped path (i) never moves glyph xs for letter-/word-spacing and (ii) ends RTL ink one column short (95 vs Chrome 96): `shaped_run_spacing_chrome159_spec` 6/6 -> 3/6. Precondition to land the skip: spacing applied to shaped glyph xs (paint_draw_ir has the per-codepoint gap and the clusters; RTL gap trails each unit on its visual left) and the RTL 1px ink. Waiting on it: corpus AC-8 (joiners) and सिंह / हिंदी (785).
- **Corpus** (`devanagari_corpus_chrome159_spec`, in-development): glyph ids and widths match Chrome for all 35 words; what stays red is the empty-glyph fallback above, not GSUB. Count is in the lane report (base moved under it).
- **Trap:** the draw-IR glyph ids (`_gids`) can be right while the pixels come from the raster lane — the bare-text pixel route silently keeps the raster frame when a Draw IR text command fails to stage. Compare ink, not just ids.
- **Trap:** `simple run` of a shaping probe grows ~2 GB per word (killed at 6 G after 3 words); probe 2 words per process.
## 2026-11-22 — Control follow-ups at device scale: push-button inputs, atomic inlines, input value glyphs

- **`<input type=submit|button|reset>` "paints no label" was a WIDTH bug.** The label was painted, but centred in a 185 px box: every such input took the 20-column text-field width (`form_control_intrinsic_content_w`) and the text field's 2 px inline padding. Chrome 159 sizes it like a `<button>`: label + `padding: 1px 6px` + 2 px border. getBoundingClientRect at 13.333px Liberation Sans: `value="Go"` 33.78, `type=submit` 57.48 (`Submit`), `type=reset` 50.83 (`Reset`), `type=button` with no value 16. Painted widths at K=1 are the fraction ROUNDED (34 / 57 / 51 / 16), not ceiled as a `<select>` label is.
  - Fix: `input_auto_content_w` (`layout_text.spl`) is used at all three input width sites (`text_control_auto_outer_w`, the intrinsic-width pass and placement in `layout_engine.spl`); `form_control_ua_box_decls` (`core.spl`) adds `padding:1px 6px` for push-button inputs.
  - **Trap:** measure the label with `resolve_font_metrics_with_language_milli(…, 13333)`. Its `width_milli` reads `Submit` 41.481 (Chrome 41.484). The oversampled whole-px measure used for `<select>` reads 41.500 at x10 and x12, which rounds the wrong way (58 for 57).
  - Device widths at K>1 stay K x CSS (Chrome 135 / 230 / 203 device px at K=4 where K x CSS is 136 / 228 / 204). The button lane's `button_device_extra_w` is the model if this is needed.
- **Empty inline-block / `<img>` on a line at K>1:** same rule as #10790's controls. The `bottom_edge_baseline` branch of `align_inline_line_device_dy` now records the box as a line-placed atomic with delta `extra_h`, so it hangs from the device baseline (K=4: 30-69 for 28-67; K=2 one row; K=3 unchanged since 51 = 3 x 17).
- **HELD (branch `work/webrender-input-value-glyph-held-20261122`, needs owner approval): an input's painted value is 13 px, not 13.333.** The Draw IR value command (`_html_draw_ir_input_value_command`) resolves real advances at the float size but carries no `font-size-milli`, so the glyphs rasterise at 13 px: `Go` inks columns 5-18 for Chrome's 5-20 and is one row short at K=4. With the prop added, the value is one device row LOW at K=3. It also needs the strut's device offset that a `<button>` label's `#text` run gets: device strut baseline - K x CSS strut baseline + `text_device_painter_dy`, carried as `device-y-offset`. With both, `Go` in a text field or push button inks Chrome's rows at K = 1..4.
  - **Why held:** `form_control_paint_chrome159_spec` AC-11 pins the styled `Simple` field's FIRST ink row at K=4 as 45. Base hits it only because the 13 px glyph is shorter. Measured ink rows / columns (inside the field, K=1..4):

    | | K=1 | K=2 | K=3 | K=4 |
    |--|--|--|--|--|
    | Chrome | 9-9 11-20 c7-45 | 17-40 c14-91 | 24-60 c21-137 | 33-82 c27-183 |
    | base | 9-20 c7-44 | 17-40 c14-90 | 25-60 c21-136 | 33-81 c26-181 |
    | held fix | 9-9 11-20 c7-45 | 17-40 c14-90 | 23-60 c20-136 | 34-82 c26-182 |

    Bottoms and columns improve, but the TOP row of `S` / `l` is off by one either way. `<button>Submit</button>`, whose text path is unchanged, shows the same top-row miss (K=3 21 for Chrome 22, K=4 32 for 31). The miss is the glyph-top raster, not the input. Repinning AC-11 to the descender row (82) is an owner call.
  - The K=3 "one row low" reported for the text field in #10790 came from that wrong glyph size: 13 px glyphs matched `Hg` at K=3 and missed at K=4.
- **Found, not fixed (1x layout, owner: inline baselines in `layout_engine`):** an `inline-block` whose only child is a BLOCK (`<span style="display:inline-block"><div style="height:10px"></div></span>`) has no line box, so its baseline is its bottom margin edge. Chrome 159 puts it on the text baseline (K=1 rows 100-109 on a line at 93). This engine places it at the line top (93-102), 7 CSS px high, because `bottom_edge_baseline` requires `child_count == 0`.
- **Specs:** `input_button_label_chrome159_spec` (base 0/3, head 3/3; the held branch adds the K=3/4 rows and the K=1 columns), `inline_atomic_device_baseline_chrome159_spec` (base 2/4, head 4/4). Held: `input_value_device_rows_chrome159_spec` (base 2/5, fix 5/5).
## 2026-11-22 — Inline pen error carried across runs, atomic boxes and replaced boxes (Chrome 159)

- **Mechanism:** the inline loop (`layout_with_style_flow`, `..._layout_engine.spl`) keeps the cursor's exact-minus-integer error `inline_err_milli` (valid only while the cursor stays at `inline_err_x` / `inline_err_y`, see `inline_pen_err`). After each item whose width error is known (`inline_item_width_err_milli`), whole pixels of the error move the cursor (`inline_pen_err_carry_px`, to nearest), so the error left stays within half a pixel. The carry runs only after an ITEM, never at a run's lead space (that broke a wrapped run's first-line inset).
- **Run inside an inline element:** `<b>F</b>` got no pen origin (`text_pen_origin_record` fired only for a direct `#text` child), so 8+ alternating runs drifted 1-2 px. The element's one run now records the element's pen origin. Spec `inline_element_run_pen_chrome159_spec.spl` (the 9th run at 110, not 107).
- **Box after an auto-width `<button>`:** the box holds the label rounded UP, Chrome keeps the fraction (`Go` 33.785 px in 34, `Submit` 41.484 in 42): `inline_button_width_err_milli`. A device-sized control (default `<input>` 719 device px at k = 4 in a 185 CSS px box) contributes `box_device_extra_w / k`. At k > 1 an atomic inline box records `box_device_dx` (k x its pen error, nearest device px); `_html_draw_ir_device_dx` (`..._paint_layout.spl`) adds it to the box's subtree commands as the draw-IR prop `device-x-offset`, which `draw_ir_device_scale.spl` applies after scaling and strips (never a CSS length). Spec `button_following_box_x_chrome159_spec.spl` (4 rows incl. input/select/textarea at k = 4).
- **Replaced box sized by a whole-px `width` attribute** (canvas, svg, img, video, iframe, embed, object; no padding/border; laid-out width equal to the attribute) has width error 0, so the collapsed space after it (4.45 px at 16 px sans) keeps its fraction: the animation row's svg / svg / video at 64.45 / 128.9 / 193.34 -> 1x columns 64 / 129 / 193, 4x 258 / 516 / 773 (`inline_replaced_width_is_exact`). Spec `inline_replaced_fractional_x_chrome159_spec.spl` (handover from the animation lane, 0/2 -> 2/2). Any other replaced box (percent / CSS / aspect-ratio width) still ends the error chain (unknown).
- **Not done (named):** the letter/edge-space kern on `direction:rtl` runs needs the kern lane's per-edge-pair `Style.resolved_lead_space_milli` / `resolved_trail_space_milli`; `inline_space_kern_nowrap_rtl_chrome159_spec.spl` is tagged in-development (nowrap AC-1 green, rtl AC-2 17 runs off by 1-2 px). The button lane narrows a button only when nothing follows it; once it lands, narrow every button and check the following box is not shifted twice (`button_following_box_x` + `button_label_width` together).

## 2026-11-23 — Engine2D and Skia now compared on the GB10 (native C-string return decode)

- **Result.** On the physical NVIDIA GB10, the native Engine2D and upstream Skia
  Ganesh/Vulkan produce byte-identical pixels for:
  - web-box: `204df3a7…`
  - corpus-case01: `2f4d3fb1…`, which also equals the oracle.

  `run-web-box` and `run-corpus-case01` PASS. corpus-case06 is still blocked:
  the strict Vulkan lane rejects a clipped plain rect
  (`strict-vulkan-command-preflight-required`, Blocker 10).
- **Root cause of "selected Vulkan physical device identity unavailable".** It
  was not the token or the generation; gdb showed `expected_token=2 ==
  get_device=2`. `rt_vulkan_selected_device_identity_v1` returns `*const c_char`.
  The seed's native codegen decodes such returns only for the names in
  `C_STRING_RETURNING_RUNTIME_FNS` (`codegen/instr/calls.rs`), and this symbol
  was missing from that list. `.split(":")` therefore ran on a raw pointer.
  Fixed in the list and in `runtime_sffi.rs`, pinned by
  `cstring_returns_native_decodes_selected_device_identity_v1`.
- **Trap: an extern `-> text` that "works when interpreted, fails native" is
  this class.** Disassemble the facade: `rt_cstring_to_text` must follow the
  call. Whenever a new `-> *const c_char` runtime export lands, re-run the
  census (Rust c_char returners ∩ Simple `-> text` externs). The pure-Simple
  backend has no equivalent list yet.
- **Trap: `cc` on the GB10 host is GCC.** Build the seed with
  `CC=clang CXX=clang++ AR=llvm-ar` and the `clang -fuse-ld=lld` linker, in a
  private `CARGO_TARGET_DIR`.
- **Executable.** Hand-linked, diagnostic-grade (Blocker 8 is unchanged). The
  final binary is `/home/yoon/skia-n2/artifacts/nb_skiadev_20261123/vulkan_2d_qualification_b113785`
  (`98ea91fe…`). With it, `check-skia-web-reference-compare.shs` reports PASS 3/3; that
  script covers the Skia leg only, and `run-*` covers the Engine2D leg. The
  recipe and sha256 are in
  `doc/08_tracking/bug/linux_gb10_n2_qualification_executable_blockers_2026-11-18.md`
  (2026-11-23).

## 2026-11-23: shaped-run spacing — neutrals next to Arabic, glyph xs carry the gaps

- **Re-verified (no change needed):** fractional letter/word-spacing (landed 2026-11-19) — per-glyph first-ink columns at k=1 match Chrome 159 column-for-column for `letter-spacing` 0 / 0.3px / 0.05em / 1.37px and `word-spacing` 2.5px / 0.3px+0.7px. Chrome Range lefts show the pen accumulates the exact float spacing (`0.3px`: 19/64 after 1 char, 38/64 after 2, 57/64 after 3). Fixed-position grayscale text (2026-11-19) spec 5/5.
- **Open, not this lane (k=4):** at device scale 4, glyph pens inside a run sit on whole CSS px (multiples of 4 device px) with or without spacing: `iiii` Chrome 44 59 73 87 101 vs ours 44 60 72 88 100, `letter-spacing:1.37px` up to 3 device px off. The `_lcd_apply_pen_phases` quarter-pen path returns early above 48 device px (grayscale), and `draw_ir_device_scale` multiplies whole-px advances. Same mechanism as `dpr4_word_pen_fraction_chrome159_spec` (wordpen lane).
- **Chrome 159 rule (measured, Range widths at 2px):** a digit or punctuation mark takes the script of the nearest strong letter (before it, else after it); next to Arabic it takes no gap. U+0020 always takes it. `مرحبا123` +0, `مرحبا 123` +2, `123مرحبا` +0, `مرحبا.` +0, `مرحبا!x` +2, `abcمرحبا` +6, `abc123` +12.
- **Change:** `_letter_gap_skipped` (`simple_web_html_layout_renderer_foundation.spl`) resolves those characters for `spaced_advances_milli`. `spaced_glyph_xs_milli` puts the same gaps into a shaped run's glyph xs. Each gap sits right of its codepoint's glyph and moves every glyph further right. `_html_draw_ir_resolved_text_command` applies it. A shaped run with no blank glyph (no space) is painted from xs, so `مرحباabc` at 2px kept its ink (Chrome x1 +4). This was the precondition deva-A named for its empty-glyph skip.
- **Spec:** `shaped_run_spacing_chrome159_spec` AC-7/AC-8, plus AC-9 at device scale 4 (Chrome k=4 `مرحباabc` ink 84..315 -> 84..331; base +0, head +16). 6/9 on base, 9/9 on head.
- **Open defect, seen at k=4:** `simple_web_layout_render_html_pixels_engine2d_at_device_scale` returns an EMPTY frame (len 0) for `<html lang="ar">` with `مرحبا123` (unshaped Arabic+digits). This happens on base too. Chrome paints ink 85..317.
## 2026-11-23 — Strict Vulkan clips plain rects; case 06 Engine2D = Skia on the GB10

- **Trap:** the strict Vulkan DrawIR lane (`_engine2d_draw_ir_strict_vulkan_primitive_reason`)
  rejected every clipped non-affine command. This happened even though the
  plain-rect kernel already supports a scissor: `_pack_rect_pc` packs
  `clip_*` into push constants, and the GLSL discards outside it.
- **Fix:** admit `clip_rect` on a later plain or fractional RECT, then bracket
  `draw_rect_filled` with `set_clip`/`clear_clip`. A clipped clear, text, edge
  or path, or a negative clip, still fails closed.
- **Spec:** `test/01_unit/lib/gc_async_mut/gpu/engine2d/strict_vulkan_clipped_rect_spec.spl`,
  6/6 on lavapipe. It includes full 640x480 corpus case 06, checked against
  both the CPU engine and the oracle.
- **Trap:** a successful strict readback leaves `fallback_reason` as `""`, not
  `"none"`. Only the submit result uses `"none"`.
- **GB10:** web-box, corpus-case01 and corpus-case06 are all `run-*` pass, with
  Engine2D, Skia and the oracle byte-identical. The binary is
  `nb_vkclip_20261123`, sha256 `e7c05e55…f68e`. The recipe is in
  `doc/08_tracking/bug/linux_gb10_n2_qualification_executable_blockers_2026-11-18.md`
  (2026-11-23, later).

## 2026-11-23 — LCD glyphs through Skia's path route (glyph raster shape, 16 px)

- **Finding (Skia source `~/skia-n2/skia`, checked against Chrome 159 pixels):** Chrome draws LCD glyphs as hinted PATHS, not FreeType LCD bitmaps. `SkScalerContext::GenerateImageFromPath` scales the path 4x in x into an A8 mask; `SkScan::AntiFillPath` always takes the analytic AA (`AAAFillPath`), i.e. exact area per quarter-pixel sample; `pack4xHToMask` turns each 4 samples into R,G,B with one 12-tap FIR per channel (sum 272, /256, clamp 255); the SkMaskGamma preblend and the 5-bit LCD16 pack follow.
- **Change (`sfnt_glyf.spl`, `lcd_s32_tables.spl`):**
  - `sfnt_lcd_outline_raster`: exact-area accumulation (`_lcd_area_*`, font-rs signed area/cover) into 4 samples per pixel, then `_SFNT_LCD_FIR` (Skia's table). Replaces 4 point-sampled sub-rows + a fitted 5-tap FIR on 1/3-px bins.
  - Line ends snap to a quarter row (`SkAnalyticEdge::SnapY`). Quads are chopped at their y extremum and cut into `2^shift` chords from Skia's flatness rule (`diff_to_shift`), inner chord ends snapped. Sixteen fixed chords with snapped ends drew round tops a step heavy.
  - `_hint_commands` puts every hinted point on the 26.6 grid (x too): the 16 px `i` stem (136..316 units) and `l` stem (138..318) are both 69/64..159/64 px in Chrome.
  - `_hstem_knots`: the stem origin is `anchor.pos + (opos - anchor.opos)` in rounded 26.6 integers (FreeType), not one float shift rounded once. That tie decided the 16 px `5` bowl a whole row high.
  - Preblend: Skia's `SkTMaskGamma_build_correcting_lut` (3 luminance bits, gamma 1.2, contrast 0.2125). It replaces the fitted exponent + cubic lift, which compensated the old raster. Contrast fitted jointly on the `l` stem (4 phases) and the `n` stems, 0 of 90 samples off. 0.2 leaves 9 one step light.
- **Evidence:** `glyph_raster_shape_chrome159_spec` 0/3 -> 3/3. 30-glyph fixture (`a s o q g e c d b p u 0-9 i l n m h R S O Q`, phase 0, 16 px): 687 -> 328 mismatching px, ink ratio 0.987 -> 0.999. Same fixture at 11 px x k=4 (44 device px, LCD): 4524 -> 4371. 16 px x k=4 (64 device px, grayscale) is byte-identical. `small_text_vertical_hint` AC-3 is re-pinned to Chrome's measured `6f7777` / `f7ffff`. The old pins were the engine's own values, and the spec text already named Chrome's.
- **Traps:**
  - FreeType 2.13.2 (system `libfreetype.so.6`, scratch probe) is NOT Chrome's oracle. Its ClearType filter fits the `l` stem but its gray raster and filter are wrong for every round glyph: 742 px on the fixture, worse than before.
  - Supersampled AA (`SkScan_AntiPath`) does not fit the `n` stems. Only the analytic model fits.
  - Abs-pos `left: 4.25px` text renders at phase 0 here (layout claim filed). Build phase fixtures with inline runs or letter-spacing.
- **Open:** round TOP arcs. The `a` top-arc underside at 16 px is `afafa7` in Chrome and `bfbfbf` here. The 18.72 px `m` hump tops are too heavy, in base too. The inner edge hints to 7.875 px like FreeType. Chrome's sits slightly lower, likely skrifa's autohinter.
## 2026-11-22 — Devanagari GPOS and shaped-glyph placement (lane B)

- **Oracle for shaped text = Chrome's PDF.** `chrome --headless=new --print-to-pdf` writes each glyph as its own positioned `Tj` in a Type3 font whose `/Differences` names are glyph ids (`/g22A`), so the content stream is HarfBuzz's output: glyph id, pen x (GPOS offset included), y offset. px at 16 px times 62.5 = font units (upem 1000). Scratch decoders were node scripts, not committed.
- **Mark attachment target (the fix, `ot_layout_gpos.spl` `_attach_candidate`).** HarfBuzz walks back for MarkBasePos / MarkLigPos with IgnoreMarks alone, whatever the lookup flag; MarkMarkPos drops the Ignore* bits, keeps the mark filtering set and needs a mark target. Noto Sans Devanagari's `abvm` / `blwm` MarkBasePos lookups have flag 0, so the old "previous eligible glyph" search left every mark behind another mark unattached (reph behind a u-matra: pen 768 where Chrome has 547). No GDEF class table: every glyph stays a candidate, as before.
- **Feature set.** HarfBuzz applies `abvm blwm dist kern mark mkmk` to every glyph of a dev2 run. In this face lookups 11-22 are abvm/blwm, 2/4/5/6 dist, 9 kern, 23-32 mark/mkmk. Most anchors have y delta 0 (outlines are pre-positioned); only stacked below-base forms carry y offsets.
- **Glyph run y rounds, x truncates** (`shaped_run_to_font_glyph_run`). Chrome paints a mark 2.880 px below the baseline 3 rows down and 1.952 px 2 rows down (ink bottoms of ड़ुँ / ऴु / द्धू / पूरा); truncation gave 2 and 1. हिन्दी pens 12.640 / 17.584 paint on Chrome's columns as 12 / 17.
- **`devanagari_pair_adjustment`** moved from `selected_devanagari.spl` to `devanagari_gpos.spl` (half na before da: -49 units, Chrome's 309-unit advance).
- **Specs:** `ot_layout_gpos_devanagari_chrome159_spec` (6, glyph sequences in, Chrome positions out), `devanagari_gpos_spec` (2), `shaped_run_glyph_y_round_chrome159_spec` (3), `devanagari_render_chrome159_spec` (1, हिन्दी live on cpu_simd and vulkan), `devanagari_mark_position_chrome159_spec` (`@tag:in-development`, 9, red by design: the other nine Chrome words asserted unconditionally — explicit run 0/9 because the dev2 shaper emits no glyph run for them yet; delete the tag when the GSUB lane makes all nine green). Trap: a conditional `pending()` + `return` inside an `it` is not counted by the runner (the old render spec read `1 total` for 10 examples) — keep not-yet-shaped words in an in-development file instead. `devanagari_glyph_hint_chrome159_spec` is in-development and red by design since it was written (28..45 vs Chrome 30..45, Latin blue zones), not a rebase regression.
- **Open — हिन्दी ink top is row 28, Chrome 30.** Not positioning (glyph ids, pens, right column, bottom row equal Chrome's; all ys 0). The face carries Latin `x o H`, so `_lcd_hint_knots` warps its Devanagari glyphs with Latin zones; FreeType hints them with Devanagari zones. Red in `devanagari_glyph_hint_chrome159_spec` (`@tag:in-development`), record `doc/08_tracking/bug/web_render_devanagari_latin_blue_zone_hint_2026-11-22.md`.
- **Trap — probing GPOS with `simple run` costs ~6 GB and 25 s per `gpos_apply` on this face** (validation walks every active lookup under the interpreter). The same call inside `simple test` or the renderer is cheap. Probe through a spec.
- **Trap — a two-font oracle page.** With `font: Liberation Sans, <Devanagari face>` the space of `नमस्ते दुनिया` comes from Liberation Sans (4.445 px) and the Range is 73.19; with the Devanagari face alone it is 4.16 px and 72.91.
- **Pre-existing reds, not caused here:** `ot_layout_gpos_spec` 24/28 on the base commit too (three synthetic mark-anchor examples and the Noto Serif lookup 36 ExtensionPos example).

## 2026-11-23 — Devanagari lane B after the dev2 shaper (PR #10934): mark/mkmk, device scale 4

- **mark/mkmk in the dev2 GPOS plan.** `_selected_defaults` (`ot_layout_shaper.spl`) now lists `abvm blwm dist kern mark mkmk` (HarfBuzz's common GPOS features). On Noto Sans Devanagari that adds lookups 23..32 to the plan (17 -> 27 lookups). Lookups are keyed by index with OR'd feature masks (`_active_layout_lookup_indices`), so a lookup two features share is applied once. Spec: `devanagari_gpos_spec` AC-3 (plan-level; the 9 render words and the 35-word corpus give byte-identical results with and without the two features, so no Chrome pixel case for it yet).
- **Status (explicit runs, 2026-11-23):** the nine words' glyph runs equal Chrome's and are pinned LIVE in `devanagari_render_chrome159_spec` (10/10); their 1x ink edges stay in the in-development `devanagari_mark_position_chrome159_spec` (2/9, see its header). `devanagari_glyph_hint_chrome159_spec` 0/1, top row now 29 (was 28) vs Chrome 30 — it was red on the pre-rebase head d0218772158 too (re-run there), so it was never a rebase regression.
- **Device scale 4 (user rule: render specs stay >= 300 dpi).** `devanagari_render_k4_chrome159_spec` (`@tag:in-development`, 0/10, ~3 min) holds Chrome's k=4 ink boxes. Capture recipe: the 1x page with `--force-device-scale-factor=4 --window-size=400,300`; the same capture at factor 1 reproduced the 1x table exactly. Three defects, recorded in `doc/08_tracking/bug/web_render_devanagari_k4_shaped_run_2026-11-23.md`: (1) `glyph_run.xs` are whole CSS px scaled by k (4*floor(p) vs Chrome floor(4p); the Latin control is 2 px short too) — design: carry the 26.6 pen in the payload, snap in device px; (2) the shaped-run ink sits 1 device px high while Latin rows match; (3) a skipped command makes `..._engine2d_at_device_scale` return an EMPTY buffer (हिंदी).
- **Trap — `simple run` probe rendering several words in one process** returned an empty buffer after the first word with `font handle ... is not live` errors; render one word per process. An empty `[u32]` read out of bounds yields 0 in the interpreter, so an ink scan of it reports the whole frame as ink — check `px.len()` first.
## 2026-11-23 — GB10 GPU entries link through a sanctioned lane (Blocker 8)

- **Building a GPU-capable non-bootstrap binary.** There is no hand-link any
  more. Pass:
  - `--runtime-bundle host-gpu-native-all --runtime-path <target>/release`
  - `SIMPLE_NO_STUB_FALLBACK=1` and `SIMPLE_NATIVE_BUILD_RUST=1`
  - a `cargo build --release -p simple-native-all --features vulkan` archive
    in that runtime path.

  The lane fails closed when the archive has no Vulkan runtime or provider
  registry.
- **Trap: an aarch64 seed weak-stubbed libc.** Seeds built before this change
  do it, because the scan list is x86_64-only. The exported stubs crash the
  NVIDIA ICD with SIGSEGV in `eglGetProcAddress`. Check the build log for
  `Generating N stub functions`; a sound GPU link prints none.
- **Trap: the default lane links Vulkan probes silently.** It uses
  `runtime_native.c` weak stubs, so `rt_vulkan_device_count` returns 0 on a
  machine that has a GPU. Assert a real value, not just exit 0.
- **Evidence.** The sanctioned binary reproduces the hand-link hashes exactly
  for web-box, corpus-case01 and corpus-case06. Table and recipe:
  `doc/08_tracking/bug/linux_gb10_n2_qualification_executable_blockers_2026-11-18.md`
  (2026-11-23, Blocker 8).
- **Landing.** Owner accepted the amendment on 2026-11-23
  (`doc/04_architecture/runtime/default_native_runtime_shift_to_c_core_abi.md`).

## 2026-11-23 — GB10 corpus case 02: the Engine2D leg fails natively when `f64call().to_i32()` is used

- **Trap:** natively (seed native-build or `simple run`), `floor_f64(x).to_i32()`,
  or any `<f64-returning call>.to_i32()/.to_i64()`, converts the raw IEEE
  bits (47.0 → 0). The interpreted `simple test` gives the right value, so a
  green interpreted spec proves nothing for this class. Bind the call result to
  a local first (`val f: f64 = floor_f64(x)`) or use `as i32`. Bug:
  `doc/08_tracking/bug/native_call_result_f64_to_int_conversion_bits_2026-11-23.md`.
- **Case 02 effect:** the strict Vulkan affine dispatch box collapsed to
  `(0,0,2,2)`, so the tile and bar were never drawn, which showed up as "edge
  oracle mismatch". It is fixed in `draw_ir_adv.spl` with typed locals. The
  Engine2D rgba on the GB10 is `962ca9e4…c306` and passes the oracle with
  edge_max=1.
- **How to find this class:** build a tiny native probe entry
  (`--runtime-bundle host-gpu-native-all`, 8-30 s) that prints intermediate
  boxes, and compare it with the interpreted spec on the same ICD
  (`VK_DRIVER_FILES=.../nvidia_icd.json` works for specs on this host).
- **Still open:** case 02 `run-*` is blocked by Skia's edge policy
  (edge_excess=4, edge_max=30, the same on macOS and the GB10). This needs an
  owner decision; do not widen the tolerance.
- The worker's oracle-mismatch errors now carry the verdict numbers.
- Spec: `test/01_unit/lib/gc_async_mut/gpu/engine2d/strict_vulkan_case02_edges_spec.spl`.
## Abspos fractional insets (2026-11-23, abspos lane)

- **Cause:** `left`/`top` went through `_decl_signed_int_or_zero` and
  `right`/`bottom` through `parse_int`, so `10.5px` painted at 10, `6.33em`
  at 6 px, and abspos text always started on a whole pixel.
- **Fix, parse:** insets now parse to LayoutUnit milli-px (px/em/rem) in
  decl_apply. `*_px` rounds half up and the remainder goes in the new
  `Style.left_milli`/`top_milli`/`right_milli`/`bottom_milli` fields. They
  default to 0 and are copied wherever `left_auto` is copied: style.spl copy,
  `style_with_height`/`_width`, `tag_defaults`. A field missing from one of
  those rebuilds silently resets to 0.
- **Fix, layout:** `absolute_box_snap` (layout_engine) wraps all four abspos
  call sites. It takes `absolute_child_x_frac_milli`/`_y_` (layout_foundation),
  which mirror `absolute_child_x`/`_y` branch for branch, plus the containing
  block's fraction. It then snaps the box and records the remainder:
  - x goes to `box_line_start_err` (same mechanism as the tablepen lane), so
    the first run starts at the exact pen;
  - in-flow block children inherit it (`<p>` inside an abspos at 200.5);
  - y goes to `g_origin_frac_milli` plus `box_device_top_record`;
  - at k>1, `box_device_dx_record` gets `round(k*exact) - k*x` and the text
    keeps only the leftover.
- **Fix, auto width:** a right-anchored auto-width box subtracts its own
  max-content fraction via `flex_item_text_frac_delta_milli_px`.
  `right:300.25px` puts an `l` at Chrome's 89.19.
- **ICB `bottom`:** an abspos box with no positioned ancestor resolved
  `bottom` against the body's content height, putting the box off-screen. It
  now resolves against the viewport (`abspos_icb_bottom_chrome159_spec`).
- **Translate:** an abspos box with `transform: translate`/`translate:` was
  moved twice, because decl_apply also set `position_relative` and the
  relative pass re-applied `left + translate`. Now the translation folds into
  the abspos insets in milli-px. An `auto` left/top still carries it for
  right/bottom anchoring and the static y.
  `parse_signed_nth_length` split `0.3px` into the numbers 0 and 3; it is now
  `parse_signed_nth_length_milli`.
- **Open, Chrome antialiases translated boxes:** a fractional translation of
  a box edge (`40(179)..60(77)` at k=1) is antialiased, not snapped. Here it
  is snapped. That is paint-transform work.
- **Open, wrapped lines (measured):** only the first line of a run carries
  `pen-origin-milli`. Line 2 of an abspos `width:22px` box at `left:10.25px`
  holding `ll ll ll` has its `l` centroid at 13.011 here and 13.250 in Chrome,
  so it stays on the whole px.
- **Open, wrap decision (observed, cause not investigated):** an abspos
  `width:30px` box holding `ll ll ll` (about 30.2 px) wraps in Chrome and
  stays on one line here.
- **Specs:** `abspos_fractional_inset_chrome159_spec` (k=1 + k=4, centroids
  minus a whole-px reference `l`), `abspos_icb_bottom_chrome159_spec`,
  `abspos_transform_translate_chrome159_spec`.
## 2026-11-23 — rtl Latin runs: edge-space kern, in-box start, line-end space; every auto-width button narrowed at k > 1

- **rtl edge-space kern (core.spl):** `Style.resolved_lead_space_milli` / `resolved_trail_space_milli` are now also measured on a `direction:rtl` run whose bidi visual text equals its logical text (Latin on an rtl line); a run that reorders keeps the flat space.
- **rtl run in its box (`text_rtl_run_starts_box`, layout_text; used by `paint_draw_ir` single-line `single_x` and the CPU raster line loop):** a one-line rtl run of left-to-right text ending in a collapsible space, in a box no wider than its own advance, paints from the box's LEFT edge. Chrome keeps that space right of the glyphs (`A <b>B</b> ...` under rtl: `A` 203, `B` 219, the ltr columns + 203). End-aligning inside the box put every such run 3-4 px late. A box widened past the run (sole `#text` child, stretched flex item) still end-aligns.
- **rtl line-end space (`inline_line_end_space_px`, layout_engine; `align_inline_line_horizontal` now takes `nodes, styles`):** a right-aligned rtl line drops the collapsible space it ends with, so the last glyph ends at the right edge (`A <b>B</b> A ` -> last `A` ends 299). The space is either a Latin run's trailing edge or the lead space the pen took for a whitespace-only run.
- `inline_space_kern_nowrap_rtl_chrome159_spec` 1/2 -> 3/3 (new AC-3: line-end space), in-development tag removed.
- **Not done:** LTR `text-align:right|center` multi-run lines go through the same in-box end alignment (Chrome `A <b>B</b> A ` right-aligned: 260 276 290, here 259 271 289). Not changed, not pinned.
- **Every auto-width button narrowed at k > 1 (supersedes the "skipped for any button followed by a box" clause of "Button width without label_slack" above):** `button_device_extra_w` no longer skips a followed button. The atomic follower's `box_device_dx` is now gated by the LINE's alignment only (`text_run_aligns_line_left(st)`). Before, the box's own `text-align` also gated it, so a button after a button (UA `text-align:center`) never moved: `Go` `Submit` ended at 365, Chrome 364. Where the follower has no exact pen (unknown pen error, centred or rtl line), the inline loop resets the button's extra width (`button_has_inline_follower`), or a 1 px gap opens. `button_follower_device_width_chrome159_spec` 2/3 -> 3/3.
- **Handed over (in-development, `button_follower_text_and_k1_width_chrome159_spec`):** (1) text after a button at k = 4 (Chrome 138 / 156 / 368, here 139 / 155 / 367). `pen-origin-milli` stays in CSS milli-px through `draw_ir_device_scale`, and `_lcd_apply_pen_phases` is skipped above `FONT_LCD_MAX_SIZE_PX` (48 device px), so k > 1 text drops its pen origin. This belongs to the 4x word-pen lane. (2) At k = 1 a button is ceil(label) + padding (`Submit` 58), while Chrome snaps both edges from the fractional pen (`Submit` 0-56, next `Go` from 57).

## 2026-11-23 — filling a box taller than the frame cost 14-24 s per page at 4x (perf, byte-identical)

- **Was:** on 4x css-layout the two section boxes (3408 x 50020 and 3240 x 48428 device px on a 3600 x 3040 frame) cost 27 s and 17 s: background 20 s / 12 s, shadow 5.4 s / 3.2 s, border 2.1 s / 1.7 s (temporary per-phase timing in `_engine2d_draw_ir_render_box`). Every box paid too: a 20 x 20 rounded box 200 ms, a 1596 x 192 border 390 ms.
- **Trap 1 — any `self.buf.write_span(...)` copies the whole field array.** #10928's fix (`var buf = self.buf` then write) still pays one copy per call, because the local shares the field's array (1.77 ms vs 1.86 ms). Only taking the field works: `var b = self.buf; self.buf = []; b.write_span(...); self.buf = b` (3.9 us). Do not call any `self.*` that reads `buf` in between. `SoftwareBackend.sw_buf_write_span` does this for every span primitive. Bug: `doc/08_tracking/bug/interpreter_field_array_write_span_copies_whole_array_2026-11-23.md`.
- **Trap 2 — `mark_span_dirty` per pixel row** was one `mark_dirty` method call per 64 px tile, 308 us for a 3312 px row: more than the fill. It is inlined now, and `draw_rect_filled` marks once per tile row (`sw_fill_rect_rows`, which also reuses one kernel-filled span; the SIMD hit counters still advance once per row).
- **Trap 3 — `read_pixels_region` computes the readback checksum in an interpreted per-pixel loop** (`engine2d_readback_with_identity`): 3.4 s for one 3582 x 3007 shadow band that only wanted the pixels. Use `read_pixels_region_raw` (trait default = `.pixels` of the full read; SoftwareBackend and the cpu_simd wrapper `CpuBackend` override it). cpu_simd's backend is `CpuBackend`, NOT `SoftwareBackend`: an override missing there silently falls back to the trait default.
- **Also clipped to the frame:** translucent `draw_rect_filled` rows, border-ring straight sides (were a 4 x 50000 image), border-ring corner strips wholly off the surface.
- **Pin:** `backend_software_tall_fill_spec` (3600 x 3040 cpu_simd + scalar, base pixel hash 3447947131): cpu_simd 26.4 s -> 0.58 s, scalar 20.2 s -> 0.78 s, against a 3 s budget. The scalar const blend reuses `blend_solid` (~60 us a call) while the destination repeats.
- **4x css-layout box timings after:** section 1 shadow 1.3-1.8 s, background 0.26 s, border 1.8 s; section 2 1.1-2.0 / 0.22 / 1.3 s. Remaining: the shadow band's falloff rows and the ring's per-row `draw_image_blend` (simd scratch + extern per row).
## 2026-11-23 — word pens at device scale 4 (dpr4_word_pen_fraction_chrome159_spec, 5/5)

- **Was:** at k=4 every glyph pen sat on k x a whole CSS px (`b` of `a b c` at device 96, Chrome 98). Chrome keeps the fractional CSS pen and scales it.
- **Model that matches:** resolve the run at k x the font size; its rounded boundaries are round(k x exact CSS pen). Probe over a 13-word 450 px line: equal to round(4 x Chrome Range left) at every word, `und` and `en` alike. Advances are linear (unhinted) at 64 px — hinting was NOT the cause.
- **Trap — Engine2D silently drops advances whose sum != command width** (`_engine2d_draw_ir_text_advances`, no print) and repaints with the face's own per-glyph advances, which drift (+2..+11 device px per line). The first try (0ac1581f05a) hit exactly this: 1807 vs 1808 on the long line. Fix: `_dir_anchor_device_advances` lets the last advance (moves no glyph) absorb the difference; width never shrinks, so the tail ink is not clipped. The consumer invariant is kept.
- **Mid-line runs:** `pen-origin-milli` is CSS milli and was never scaled; with device advances the pass moves x by round(k x origin) and drops the prop (`<code>ab</code> plain`: +3 device px, now on Chrome's column).
- **Measure Chrome ink columns** with `--force-device-scale-factor=4 --screenshot` and a first-column-with-red<128 scan per word band; get word lefts with a Range dump via `--dump-dom`.
- **Cost (css-layout 4x, cpu_simd, 3 alternating rounds, per-phase trace):** the k x size resolve costs ~17 ms per text command (26 commands, 0.44 s) -> document phase median 6.64 s vs 6.21 s base; paint median 95.6 s vs 95.4 s (equal). Net ~0.4 % of a ~110 s render. Whole-catalog simple_ms swings +-12 % round to round under load: compare phase medians, not one catalog run.
- **12 px at k=4 = 48 device px = FONT_LCD_MAX_SIZE_PX:** `_lcd_apply_pen_phases` returns early unless the advances equal its own whole-px pens; k x CSS advances never did, device advances do, so small text at 4x now gets quarter-phase cells (AC-7: all 14 glyph starts on Chrome's, base 3 off).
- **Trap — A/B order bias at 4x:** the SECOND render of a back-to-back pair is ~10 s faster in paint (css-layout: lane-first pairs said lane +1..+16 s, base-first pairs said lane -10..-14 s; per-command text draw 38.0 vs 38.2 s). Alternate WHICH side runs first between rounds, or every A/B is biased toward the second side.
- **Button follower (button_follower_text_and_k1_width_chrome159_spec AC-1):** text after an auto-width button at 4x was 1 device px off (139/155/367 vs Chrome 138/156/368); the pen-origin fold turns it green.

## 2026-11-23 — 4x paint hotspots after the tall fill: clipped text blend, gray LCD quads, shadow band, ring corners (perf, byte-identical)

- **Profile first (per-command timing in the Draw-IR loop, 4x css-layout 65.3 s):** text 38.1 s, rects 6.7 s. Inside text, the glyph quad loop was 31.7 s: grayscale `draw_image_blend` 24.4 s, LCD composite 4.6 s, atlas subrect 2.4 s. The rest of the page (parse, layout, `encode_ppm_p6`) is outside the paint loop: `encode_ppm_p6` alone is ~5.8 s at 3600 x 3040.
- **The "glyph quad reads the whole frame" theory was wrong on cpu_simd.** `emu_draw_image_blend` returns early for backend name `"cpu"` and calls `CpuBackend.draw_image_blend`, so no frame read happens. The real cost: text sets a clip band, and `SoftwareBackend.draw_image_blend` sent every pixel of a clipped image through per-pixel `sw_set_pixel_blend` (~38 us a pixel). The clip is a rectangle, so each row is now one span blended on the taken surface with `blend()`'s opaque-destination rule inlined and an exact (src, dst) memo. Scalar `blend` stays on this path: the SIMD kernel differs from `blend` on translucent destinations (the 3 pre-existing `backend_software_simd` failures are exactly that).
- **The LCD composite returned [] for every quad on these pages**, because the atlas cells carry no LCD coverage (all gray). It walked each pixel first, and the caller read the destination with a checksum. `engine2d_lcd_quad_has_lcd_cell` prescans for one LCD cell and skips both. **Trap — slicing an array parameter:** the first version scanned `atlas_pixels.slice(...)` rows; that raised peak RSS of 4x css-layout from 2.96 to 3.78 GB (bisected per commit with `/usr/bin/time -v`). Index reads in a `for i in a..b` range loop keep RSS flat, and folding the two cell tests into `((cell as i64) + 1) & 0xFFFFFF > 1` made the scan 3x faster. Open question, not changed here: why the cpu_simd atlas has no LCD cells.
- **Shadow band (`_emu_shadow_band`):** falloff columns and varying-destination rows were composed per pixel through `_emu_shadow_px` (~8 us a pixel). Now there is a per-call (cov, dst) memo, uniform 64-px chunks are written as one span, the last falloff segment per band is reused when the coverage row and destination repeat, and the previous row is kept instead of re-sliced.
- **Border ring:** the straight sides were cheap after the take-once `draw_image_blend`. The cost was the corner strips: `_e2d_box_inside_corners/_inner` re-clamped four radii per pixel (~67 us a pixel). The radii are now resolved once per strip, row terms are hoisted, and each corner helper is called only inside its own corner square. Same predicates and same f64 operations.
- **Trap — dirty marking per row:** `draw_image` / `draw_image_blend` now mark a tile row's span once (same tiles).
- **Knockout reads (`knockout_pre/post`) never fire on any of the 8 catalog pages at 4x** (measured per box), so they were left alone.
- **Pins (hash on base 0354c53a8be, wall budget):** `backend_software_clipped_glyph_blend_spec` 10.0 -> 1.16 s (budget 3 s, pixels + damage). `engine_lcd_quad_gray_skip_spec` 2.46 -> 0.13 s (0.3 s). `emu_shadow_band_tall_box_spec` 10.9 -> 1.30 s (1.5 s). `draw_ir_border_ring_tall_box_spec` 0.95 -> 0.34 s (0.5 s).
- **Remaining at 4x (css-layout ~34 s):** text outside the quad loop ~7 s (staging), atlas subrect 2.2 s, grayscale unclipped blend 2.5 s, `encode_ppm_p6` 5.8 s, html page "background" phase 4.2 s.

## 2026-11-23 — table-cell pen origin, raster-lane font-cache-key size, PPM header under the JIT

- **Table cell pen origin:** re-applied `8ab40d65541` (auto table columns in LayoutUnits: `floor(W * max_i / sum(max))`, last takes the rest; `g_table_column_edge_frac_milli` -> `box_line_start_err_record` -> `inline_pen_err(..., line_start_err)`). `table_cell_pen_origin_chrome159_spec` 1/3 -> 3/3, in-development tag removed. Edges are known only when every column's max-content is one exact text run and the table is not compressed; otherwise 0 (old behaviour).
- **Raster lane size:** the one size function is now `sfnt_font_cache_key_size_26_6` (`common/encoding/sfnt_glyf.spl`); font_renderer and `_ttf_rasterize_glyph` (paint_gradients_text) both call it. Chrome paints 18.715 / 18.718 / 18.72 px byte-identically (all key to 1197/64) in gray and LCD; `raster_font_cache_key_size_chrome159_spec`. Open: the raster lane is still ~2690 px off Chrome on a one-line 18.72 px gray run (pen/baseline, not size).
- **Trap — `text.char_at(i) as i64` under jit/cranelift parses a digit** (`"6"` -> 6, interpreter 54). `encode_ppm_p6` wrote `P\x06` in compiled mode; now uses `.bytes()`. In-process specs run on the interpreter lane even with `--mode smf|native`, so the check is a child-process spec (`ppm_header_jit_parity_spec`). Bug: `doc/08_tracking/bug/char_at_as_i64_parses_digit_jit_ppm_header_2026-11-23.md`.
- **4x gap (open, red handover):** the k=4 device-scale lane ignores the table column edge fraction (head == base): `l` cell centroids sit 1.1..2.1 device px off Chrome (`table_cell_pen_origin_4x_chrome159_spec`, in-development, 0/1). The software raster lane has no device-scale entry, so its size fix is pinned at 1x only.
- **Shared mechanism (after #11038):** the abspos lane landed the same `box_line_start_err_*` / `inline_pen_err(..., line_start_err)` plumbing; this lane keeps that single implementation and adds only the table source (`g_table_column_edge_frac_milli` -> `box_line_start_err_record` per auto cell). The abspos block-children propagation also hands a `<p>` inside such a cell the cell's pen fraction.
## 2026-11-23 — Draw IR per-command overhead (unstyled RECT fast path)

- **Where the time went:** each Draw IR command cost ~494 us above a direct `draw_rect_filled` (spec `draw_ir_plain_rect_overhead_spec`, 1500 3x1 rects). Most of it was `_engine2d_draw_ir_render_box` scanning style for shadows/corners/backdrop/glass/gradient/border/outline, even when `computed_style` is empty. The occlusion proof, `write_span`, and the device-scale pass were all ruled out (switching each off on both sides changed nothing).
- **Fix (`draw_ir_adv.spl`):** a RECT with an empty `computed_style` goes straight to `draw_rect_filled` (it still checks alpha). `set_clip` is skipped when the rect lies wholly inside the clip, and the restore is keyed on `clip_set`. `text_paint_clip` is computed only for TEXT. `_engine2d_draw_ir_plain_fill` checks the cheap fields first. Result: 494 -> 142 us/rect. The rest is v4 checks, bounds, coalescing and the backend fill (~71 us/rect, which lives in `backend_software`).
- **Evidence:** 16/16 catalog frames byte-identical to base (1x and 4x), and gates match base. On the catalog, perf is flat (every page within +-1.1% over 3 alternated rounds) because those pages draw few unstyled rects. The gain is on dashed-border scenes: six 1px dashed 800 px boxes, k=1 paint 1374 -> ~580 ms, k=4 paint 3210 -> ~1900 ms. RSS for 4x css-layout is 2.966 GB on both sides.
- **Trap:** the device-scale fast path in `draw_ir_device_scale.spl` only saved 451 -> 381 ms at k=4, so it was not worth its own code path. It was reverted.

## 2026-11-23 — text paint: span coverage kernel, glyph-quad memo, atlas row spans (perf, byte-identical)

- **Profile (4x css-layout, cpu_simd, interpreter; text Draw-IR 12.06 s):** cold glyph raster 5.4 s (alpha kernel 4.7 s), quad blend 2.7 s, atlas subrect 2.4 s, staging 0.8 s, LCD prescan 0.3 s. At 1x the cost is the LCD lane: `_lcd_apply_pen_phases` 1.2 s, LCD raster 0.9 s, LCD composite 1.2 s (its destination read went through the readback checksum).
- **Gray kernel (`_glyf_raster_alpha_rows`):** the 4x4 supersample now adds each inside run between sorted crossings at once (first sample of crossing c = `ceil((8c-1)/2)`, exact in f64) plus a +4/-4 prefix for whole pixels, and gathers all 4 scanlines in one pass over the row's edges. Alpha 4.7 -> 1.1 s. Oracle: `sfnt_glyf_span_coverage_spec` keeps the old per-sample sweep verbatim (crossings on sample x, vertices on sample y, hole, winding 2); mutation-checked (`<`/`<=` in the ceil, `>=`/`>` at y_bottom both fail).
- **Glyph-quad memo (`_draw_glyph_quad_memo`, engine.spl):** a quad over a uniform OPAQUE destination is a pure function of (cells, color, bg, LCD flag); the composed quad is kept (512 entries, <= 64K px), validated by native array `==` on the cells, and drawn with `draw_image` (one span per row; opaque over opaque = copy inside the clip). Consulted before the LCD prescan, so a hit skips that scan too. Eligible only on cpu/cpu_simd/software with no mask (`mask_active`). Uniformity test = `dst == [bg; n]` on `read_pixels_region_raw` (native, ~1 us).
- **Atlas insert:** `_insert_font_atlas_glyph` stored per pixel into the `self.atlas_pixels` field; now take-field + one `write_span` per row.
- **LCD A8 accumulate:** a zero area cell leaves `acc`, so it keeps the previous sample; `(cov*255+0.5) as i64` replaces `_floor_glyf` (value >= 0.5, truncation == floor).
- **Result (3 serial rounds, alternating first side, 4x):** css-layout paint median 13.33 s vs 20.67 s base, html 15.78 vs 22.84 s; document equal (6.8/6.7, 6.0/6.1 s); peak RSS 2.97 GB both. All 16 catalog frames (8 pages x 1x/4x) byte-identical to base 77fd0470d67. Pin: `engine_text_paint_large_glyph_spec` 6.68 -> 3.8 s (budget 5.5 s, hash on base).
- **1x (3 serial rounds, alternating):** post-document time (paint + encode) median css-layout 7.78 vs 8.28 s base, html 8.10 vs 8.56 s: only ~0.5 s of the 4.1 s 1x text paint, because 1x text is the LCD lane and most quads overlap a neighbour (memo declines).
- **Remaining:** cold LCD raster at 1x (`_lcd_area_cells` 0.5 s, filter 0.7 s per css-layout), LCD hinting 0.36 s, `_lcd_apply_pen_phases` 1.2 s, memo `draw_image` ~18 us a row (per-row `_span_copy_safe_count` / `native_pixel_rows_enabled` calls), memo misses where the destination is not uniform (~70 % at 1x: glyph boxes overlap neighbours).

## 2026-11-23 — web render under the seed JIT (`SIMPLE_EXECUTION_MODE=jit`): three seed fixes

- **`any as i64` on one-char text parses a digit.** `char_at` is untyped (ANY), so `"6" as i64` lowered to `rt_any_to_int`, which parses text and gives 6 instead of 54. It now lowers to `rt_any_cast_int`: one code point gives that code point, as the interpreter does. The C twin is in `runtime_native.c`. Spec: `compiler/tests/any_text_cast_jit.rs`. Bug: `char_at_as_i64_parses_digit_jit_ppm_header_2026-11-23.md`.
- **An `if` arm ending in an `if`/`else` statement was typed NIL.** The `[]` sibling then defaulted to `[i32]`, text pointers were narrowed, and italic runs lost their face. `lower_do_block` now types the tail `if` (`hir_tail_if_value_type`). html at 1x went from 4482 differing bytes to 0. Bug: `jit_if_arm_tail_if_stmt_typed_nil_italic_lost_2026-11-23.md`.
- **The take idiom (`var x = self.buf; self.buf = []; ...; self.buf = x`) copied the surface twice per call.** The JIT never frees those copies, so every 4x page was OOM-killed at 8 GB. `array_move.rs` `collect_take_sites` now moves instead. tab-bar 4x JIT: OOM becomes 2.4 GB in 11.5 s. Bug: `jit_take_field_array_idiom_copies_and_leaks_surface_2026-11-23.md`.
- **Result:** all 8 catalog pages give JIT output equal to the interpreter, byte for byte, at 1x AND 4x. Peak RSS at 4x under the JIT is 2.4 to 4.2 GB, except forms-media at 8.34 GB, right at the 8 GB cap: that page has about 1.2 K font-blob copies. Interpreter output is unchanged vs base.
- **Trap — JIT start cost:** every JIT run spends about 9.5 s in `compile_all` (4302 functions; see `SIMPLE_JIT_STAGE_TRACE=1`). Wall time is therefore roughly 11 to 13 s whatever the page. Pages that take under 10 s in the interpreter run slower under the JIT.
- **Trap — attributing leaks:** run with `SIMPLE_JIT_TRACE_ADDR=1` and a scratch `backtrace()` in `rt_array_copy`, then map return addresses to the nearest `[jit-addr]` symbol. `SIMPLE_BIG_ALLOC_MB` hides anything under its 256 MB floor.
- **Open, deferred (needs refcount/ownership):**
  - `val blob = self.selected_outline_blob` copies a 410 K-element font blob in `horizontal_kern_milli` / `get_glyph_advance_milli`.
  - `var out = fb` re-binds parameters in `fb_fill_rows_const`.

## 2026-11-24 — PPM encode and readback checksum reuse repeated rows (perf, byte-identical)

- **Where the time went (4x css-layout, interpreter):** `encode_ppm_p6` took 6.7 s and the final readback checksum took 3.6 s. Measured on real 4x frames: about half the rows equal the row above, and 62 % of mixed 64-px blocks equal the block above. Only about 8 % of pixels are fresh mixed pixels.
- **Encode:** each row is built in a row buffer that still holds the previous row.
  - A repeated row is re-copied with one `write_span`.
  - A block equal to the block above is already in the buffer.
  - Flat rows and flat blocks are pattern spans.
  - Fresh mixed blocks use `for p in seg` with three stores per pixel (cheaper than indexed reads).
- **Checksum:** `engine2d_pixel_checksum(pixels, row_len)` sums per row and per 256-px block, all exact.
  - A repeated row or a block equal to the one above reuses its earlier sum.
  - A flat block is value × count.
  - `CpuBackend` and `SoftwareBackend.read_pixels_with_source` pass the width. Other callers fall back to 256-px rows.
- **Trap — packed `[u32]` frames:** the seed stores big `[u32]` arrays packed (`ArrayStore::Packed`).
  - `.slice`, `.min`, `.max` and `==` on one go through `Deref`, which materializes and caches a boxed `Vec<Value>` view of the whole frame: +0.7 GB peak RSS at 4x.
  - Only indexing, `for` iteration and `write_span` are packed-aware.
  - Copy the row out with `row.write_span(pixels, 0, off, n)`, then slice the local row.
  - The old encode already sliced the frame; that was its 1.2 GB transient.
- **Trap — `[u32].sum()` returns 0 under the interpreter**, but the right value under the JIT. Bug: `doc/08_tracking/bug/interp_unsigned_array_sum_returns_zero_2026-11-23.md`. Once fixed, the checksum drops to about 45 ms.
- **Pins on the 3600x3040 fixture (base 1d407c5f2dd):**
  - `ppm_encode_frame_rows_spec`: 7.9 -> 3.4 s (budget 5.5 s); bytes are hash-pinned and equal a per-pixel reference on a small frame.
  - `readback_checksum_frame_rows_spec`: cpu 3.5 -> 0.9 s (budget 1.8 s), generic 3.4 -> 1.5 s (budget 2.6 s); equal to the per-pixel sum including 0xFFFFFFFF pixels and partial rows.
- **Page wall (3 alternated rounds, medians, on 77244eef35a):**
  - 4x css-layout: 27.9 -> 21.3 s
  - 4x html: 31.5 -> 25.5 s
  - 4x tab-bar: 10.8 -> 7.3 s
  - 1x css-layout: 13.6 -> 13.3 s
  - Peak RSS for 4x css-layout: 2.965 GB on both sides.
## 2026-11-23 — JIT startup: block-entry var sync was O(vars x blocks)

- **Where the ~9.5 s per JIT run went** (tab-bar, `SIMPLE_JIT_STAGE_TRACE=1` + `SIMPLE_NATIVE_BUILD_RUST_TRACE=1`):
  - About 1.9 s before codegen: load 0.36 s, HIR 0.85 s, MIR 0.5 s, all for 9,021 lowered functions. Reachability pruning then cuts them to 4,305.
  - About 9 s in `compile_all`: translate (MIR -> CLIF) 3.8 s, Cranelift define 4.0 s.
  - Rendering itself takes 0.06 s.
- **Root cause:** `sync_vars_to_vregs` did `use_var` on every cross-block Variable at every block entry, with blocks sealed only at the end. That cost vars x blocks: `layout_with_style_flow` (2.2 K x 3.1 K) and `_apply_decls_without_grid_inner` took about 1 s each.
- **Fix:** sync only the block's live-in vregs, and drop stale cross-block values so the terminator sync cannot write them back. Liveness now iterates in reverse order. The JIT keeps a single verify that fails closed, with Cranelift's internal verifier off. Translate went 3.8 s -> 1.55 s and define 4.0 s -> 2.1 s.
- **Result:** catalog JIT wall time went from 11–14 s to 5.5–7 s at 1x and on 7 of 8 pages at 4x. Output is unchanged: all 8 pages match the interpreter byte for byte at 1x and 4x. Clean A/B medians at 1x: tab-bar JIT 5.48 s vs interpreter 4.78 s (the JIT still loses), html 5.74 s vs 14.11 s, css-paint 5.81 s vs 16.61 s. forms-media 4x still sits at the 8 GB cap (font-blob copies): JIT 49.6 s vs interpreter 32.5 s.
- **Trap — repro shape:** a long run of if-expressions such as `s = s + (if x > i: a else: b)`. Plain `val` locals do not create cross-block vregs.
- **Trap — measuring:** print per-function times around `compile_function` (translate / verify / define) in a probe worktree. A whole-run wall time can hide a JIT fallback: the first prototype failed the verifier, the run silently fell back to the interpreter, and it looked slower but correct. Always check for `compile_all:done`.
- **Open — uncalled code:** at least 58% of the remaining compile time (2.1 s of 3.6 s, 2,862 functions) is never called on tab-bar. It is mostly Vulkan / SPIR-V / Metal backend code, reachable only through runtime backend selection. The options are lazy compile-on-first-call stubs or parallel Cranelift codegen; both are recorded as designs in the bug doc. Pruning before HIR lowering would also save part of the 1.35 s spent in HIR+MIR.
- **Open — font-blob copy:** this is deferred to the ownership work. `blob` is passed to user functions (`_gid_warm`, `sfnt_blob_kern_pair_milli_px`, `read_u16_be`), so an in-function borrow rule cannot prove that no call mutates or frees the field's buffer. forms-media 4x still peaks at the 8 GB cap.

## 2026-11-24 — engine acquire (CPU kernel table probes) and the 120deg header gradient (perf, byte-identical)

- **Re-ranked profile on 3a28b397fd7 (interpreter, cpu_simd, ms):**

  | page | total | top phases |
  |---|---|---|
  | 4x html | 25275 | encode 4624, text 4260, box background 4013, style 2885, acquire 1786 |
  | 4x css-layout | 21207 | text 4363, encode 2969, style 2786, layout 2289, acquire 1792 |
  | 1x tab-bar | 4254 | acquire 1647, startup 907, text 712 |

- **Engine acquire + clear (1.65–1.8 s on every page):** this is not the engine or the clear. The first `clear()` of a process runs `SoftwareBackend.ensure_kernel_table()`, which runs 16 timing probes (4 ops x 4 buckets) racing an interpreted scalar oracle against the SIMD-ISA kernel with fixed rep counts.
  - Each probe now times the scalar side until its reps are done or `KERNEL_PROBE_WINDOW_US` (2 ms) has passed, then times the SIMD side for the same rep count. Both loops read the clock once per rep, so the comparison stays fair.
  - The blend probes count their bit-exact pre-pass as rep 1.
  - The gate itself is unchanged: a slot is registered iff the kernel is exact AND faster.
  - Result: 1.62 s -> 0.22 s (`backend_software_kernel_table_first_clear_spec`, budget 0.4 s).
- **Trap — the mask probe races the oracle against itself:** `simd_isa_mask_src_over` calls `oracle_mask_src_over`, so its FASTER bit is noise. It flips between runs on base too, and it can never change pixels.
- **Box background (4x html, 4.0 s):** 3.35 s of it is ONE box, the `linear-gradient(120deg, ...)` header at 3240 x 388, evaluated per pixel in `emu_draw_linear_gradient_stops`.
  - A colour run is only about 14 px wide, so "estimate the run end, then call the per-pixel index a few times" saved only 10 %.
  - What works: per box, give each LUT colour change its exact numerator threshold, i.e. the smallest N with `N * 32768 / len_q16 >= 64b - 32768`, found by binary search on that exact expression.
  - Per row, `N = 2s * px + K` is monotonic, so each run end is one division plus a direct comparison. Each run is one `write_span`.
  - This path applies to boxes of 65536 px or more. Smaller boxes keep the per-pixel walk.
  - Result: 3.36 s -> 0.54 s (`emu_linear_gradient_stops_runs_spec`). The spec compares against the per-pixel walk at 15 angles, including the corner directions, three stop shapes and translucent stops. Interpreter and JIT match base.

## 2026-11-24 — style-phase kern misses and 4x PPM encode (perf, byte-identical)

- **Re-ranked profile on b4595a3c0f4 (interpreter, cpu_simd, `SIMPLE_WEB_STYLE_COUNTERS=1`):** style is ~2.9 s on html/css-layout but only 0.25 s on tab-bar; it scales with text nodes. On 4x html the top style sections are `sec_metrics` 1726 ms (of which `sec_resolve` 1389 ms = font metric resolution), `sec_cascade` 545, `sec_inherit` 417, `sec_select` 246. Inside resolve: 193 uncached measures = 1088 ms, of which 691 kern-cache misses = 603 ms and 235 advance misses = 283 ms. Selector matching itself is small (`sel_match` 116 ms).
- **Kern miss = 0.75 ms of table-directory parsing:** `sfnt_blob_kern_pair_milli_px` ran `parse_offset_table` twice (kern, then head) per pair. `sfnt_blob_kern_face_info` now parses it once and `font_renderer` warms it with the per-face glyph-id slot (`_gid_kern`, same identity key as `_gid_vals`); `sfnt_kern_face_pair_milli_px` is one binary search. 324 distinct Liberation Sans pairs: 434 ms -> 122 ms (`kern_pair_cache_miss_cost_spec`). The remaining ~0.3 ms per miss is the foreign kern call + `cache_identity()` + gid lookup.
- **Trap — `measure_text_width_milli` re-runs the pen walk:** but on the second pass every advance and kern is a cache hit, so it is only ~85 ms of the 1068 ms measure bucket. Not worth a combined API.
- **PPM encode on 4x html (4.6 s):** 3.0 s was the per-pixel stores of 29,051 changed 64-px blocks, yet ~96 % of those pixels equal the pixel above. `rowb` still holds the row above, so a changed block now compares 16-px pieces, then 4-px pieces, against the row above and stores only differing pieces. Real frame: 4.6 s -> 3.5 s; `ppm_encode_sparse_change_rows_spec` 14.8 s -> 12.3 s.
- **Trap — per-element cost model under the interpreter:** a `slice` + `!=` piece compare costs ~10 µs (as much as ~6 pixels of stores), and a `while i < n: row[i]` store loop is slower than `for px in slice`. So a block with no vertical coherence pays MORE: the synthetic `ppm_encode_frame_rows_spec` went 3.8 -> 5.7 s with naive refinement. Mitigation: a 16-px piece that changed in all four 4-px pieces marks the block dense (rest stored directly) and the next 3 changed blocks of the row skip the compares; stores use `for px in piece`. Residual: that synthetic frame is still 3.8 -> 4.1 s (+8 %), while every real catalog frame got faster.
- **Acceptance (vs 54d47e3ab38, 3 alternated rounds, ms):** 4x html 21157/21498/21258 -> 19221/19382/19161; 4x css-layout 19858/19972/20700 -> 18948/19035/19235; 1x tab-bar 2834/2866/2819 -> 2785/2748/2719; 1x css-layout 12073/12085/12090 -> 11273/11467/11893. 16/16 catalog frames byte-identical, RSS flat (2.955 -> 2.961 GB).
## 2026-11-24 — 1x LCD text: parse memo, hint extents, area/filter loops, overlap-patching quad memo (perf, byte-identical)

- **Profile (1x css-layout, cpu_simd, interpreter; text Draw-IR 3.6 s):** cold glyph path 0.93 s, LCD pen phases 1.2 s (of it `_lcd_glyph` 0.8 s), LCD quad composite 0.65 s (380 of 616 quads: their destination is not one color because neighbouring glyph boxes overlap), LCD hinting 0.36 s, LCD area 0.52 s, filter 0.47 s.
- **Triple parse:** a cold glyph parsed the same font directory and outline three times (measure, `sfnt_glyph_gray_row_has_ink`, LCD outline; ~0.8 ms each). `_sfnt_font_memo` / `_sfnt_outline_memo` keep the last blob and serve only a byte-equal blob (native `==` on 277 KB is ~5 us); another blob resets them. 13 resets per page on html / forms-media (3-4 faces alternate), so a single-entry memo is enough. Pin: `sfnt_glyf_parse_memo_spec` (other font, same-length edited unitsPerEm; mutation `==` dropped fails).
- **Hint knots:** every hinted size looked up 7 reference glyphs through the cmap (~7 ms each, 0.35 s per page); extents are kept with the parse memo.
- **Trap — helper calls in hot float loops:** a call costs ~2 us on the interpreter lane vs ~0.3 us for the inline arithmetic (100k-iteration microbench: 246 vs 59 ms). `_lcd_area_line` / `_lcd_area_quad_mono` now write `_floor_glyf` / `_ceil_glyf` / quarter-row snap / fdot8 / bit-length out; truncation is the floor only where the value is known >= 0 (`lo`, `y0` after the `< 0` guard, `cov*255+0.5`).
- **LCD filter:** the 12-tap window slides by 4 (8 taps carried), g pairs summed (symmetric taps), inked extent tracked at coverage changes. Oracle: `sfnt_lcd_raster_filter_spec` keeps the old row loop verbatim, 200 rasters (10 glyphs x 5 sizes x 4 phases); window-shift and first-rise mutations fail it. An over-wide `last` is output-equivalent (pixels outside compute 0), so that mutation survives by design.
- **Quad memo over a non-uniform destination:** the kept quad over bg (top-right destination pixel) is patched where the destination differs, with the composite's own per-pixel rules (LCD s32 tables / gray `blend`); rows equal to bg skip by native compare; any translucent destination pixel declines to the old path. Pin: second case of `engine_lcd_text_paint_small_spec` (stripes + translucent band via `draw_image`; `draw_rect` blends, so its band stays opaque — trap), hash on base; `out[i] = bg` and `blend(.., bg)` mutations fail it.
- **`SoftwareBackend.draw_image`:** `native_pixel_rows_enabled()` read once per call, `_span_copy_safe_count` written out (same clamps); `record_simd_copy_hit` still per row.
- **Result (3 serial rounds, alternating first side):** 1x post-document (paint + encode) median css-layout 6.64 vs 7.70 s base, html 7.13 vs 8.21 s; document equal (5.95/6.04, 5.26/5.26 s); RSS 0.81 GB both. 4x paint median css-layout 12.46 vs 13.05 s, html 15.44 vs 15.94 s; RSS 2.97 GB both. All 16 catalog frames byte-identical to base 398efae3d75. `engine_lcd_text_paint_small_spec` 5.45 -> 3.81 s (budget 4.6 s).
- **Remaining at 1x:** `_lcd_apply_pen_phases` still builds one phase cell per (glyph, phase) cold (~4 ms each, area + filter + outline), staging 0.27 s, deferred-cell resolve 0.25 s, ink receipt band raster 0.1 s.

## 2026-11-24 — gray glyphs above 48 device px: Skia quarter phase + exact-area coverage (4x catalog parity)

- **Cause ranking (origin c576239ba51, 4x):** css-layout 126.5k / animation 126.1k mismatched px; ~74% / ~91% of it was gray text (> 48 device px). The rest: div.scroll scrollbar + dashed border (claimed, scrollbar lane), canvas/svg/media boxes 1 device row low (~6k), missing `0:00 / 0:00` media time (3.5k), list-bullet offset, corners. forms-media 1x: 16 px LCD raster residual on every line (open).
- **Chrome model (measured):** pen at Skia quarter phase `round(4*frac(pen))`, outline keeps its fractional left bearing, coverage = exact pixel area. At k > 1 no hinting; at k = 1 Chrome ALSO hints (slight, y) gray glyphs, so 64 px at 1x keeps other rows — the spec's diagonal case therefore runs at k=4 (`lx`, device pen 54.22). Preblend is negligible for dark ink.
- **Implementation:** `sfnt_gray_glyph_outline` (shared `_glyph_outline(.., gray=true)`: unhinted, `_gray_frame` rows) + `sfnt_gray_outline_frame/raster` (one area sample per px via `_area_cells(.., per_px=1)`, zero-cell skip). font_renderer: `_gray_applies`, gray phase cells `-5 - phase - cell_base`, outlines cached in `_lcd_outline(.., gray=true)`, phase-0 base deferred exactly like LCD cells (`lcd_defer_cells`, `_lcd_frame_glyphs`, fill on resolve), last run advance may mismatch (device-advance anchor).
- **Trap — y-hinted outline:** first cut reused the LCD (y-hinted) outline: every gray glyph one device row high, 7 specs red. Gray needs the unhinted `_gray_frame` outline.
- **Perf traps (interpreter lane):** per-call `blob == memo_blob` compare made an uncached outline 7.5 ms -> cache outlines; per-pixel branches in `_insert_font_atlas_glyph` hoisted; the big one: `_engine2d_glyph_quad_over` built its coverage table per quad — exact-area cells have up to 255 levels, so one `blend` per level per quad doubled draw time (1.47 -> 2.90 s on css-layout). Table now shared per (color, bg). Final alternated A/B: css-layout wall 18.69 vs 18.67 s (paint 8.33 -> 8.17), animation +1.2% wall, RSS flat.
- **Result:** dpr4 catalog overview 0.47->0.22, html 0.79->0.29, css-layout 1.15->0.50, css-paint 1.11->0.32, forms-media 1.09->0.48, animation 1.15->0.40, evidence 0.35->0.10, tab-bar 0.18->0.17; 1x catalog, matrix (81), mandatory specs equal base. Hg 4x vs Chrome mismatch 445 -> 86.
## 2026-11-24 — JIT startup 2: codegen on worker threads (seed, byte-identical)

- **What:** Cranelift codegen (verify + `Context::compile`) now runs on worker threads (`SIMPLE_JIT_CODEGEN_THREADS`, default `min(4, cores)`; 0 or 1 is serial, as are modules under 64 functions).
  - MIR→CLIF translation stays on the main thread, which owns `&mut module`.
  - Results are defined back in submission order, so code layout is unchanged.
  - Block liveness is computed one function ahead on a helper thread.
  - Outlining computes liveness only for functions that own an outlined body.
  - Bug: `doc/08_tracking/bug/jit_serial_cranelift_codegen_startup_2026-11-24.md`.
- **Result (3 rounds, alternating, medians, ms; doc = `compose_shaping`):**

  | page | k | JIT new | JIT base | interp | doc new / base / interp |
  |---|---|---|---|---|---|
  | tab-bar | 1x | 2992 | 5393 | 2948 | 19 / 18 / 653 |
  | evidence | 1x | 3060 | 5587 | 3453 | 10 / 9 / 398 |
  | overview | 1x | 3073 | 5388 | 5147 | 18 / 15 / 699 |
  | html | 1x | 3251 | 5581 | 12253 | 158 / 143 / 5662 |
  | css-paint | 1x | 3386 | 5645 | 14686 | 231 / 201 / 8573 |
  | html | 4x | 3789 | 6129 | — | 178 / 166 |
  | forms-media | 4x | 21857 | 25328 | — | 112 / 102 |

  - JIT startup is cut by ~2.4 s on every page.
  - **Tab-bar 1x is at parity with the interpreter, not under it** (2.96–3.11 s vs 2.94–2.96 s).
- **Correctness:** JIT output is byte-identical to the interpreter on all 8 pages at 1x and at 4x. Interpreter output is unchanged vs base. Strict-vreg runs are clean. Every run reached `compile_all:done`.
- **Trap — window size:** a codegen window of `workers * 4` contexts stalled translation for 190 ms behind bursts of large functions. Use 1,024; it costs ~50 MB RSS.
- **Trap — more workers:** they do not help. Translation (~720 ms, of which block sealing is ~200) is the critical path.
- **Trap — user `fn f32`/`fn i32`:** the JIT calls the cast instead of the user function. Avoid those names in generated tests: `doc/08_tracking/bug/jit_user_fn_named_like_primitive_calls_cast_2026-11-24.md`.
- **Open:**
  - seal blocks once all MIR predecessors are emitted (~200 ms);
  - parallel translation, which needs callees and data pre-declared;
  - HIR Pass 0.5b import-type loads (~370 ms).

## 2026-11-24 — form-control text keeps the line's pen (forms-media 1x 1.11 -> 0.88)

- **Measure the text-only residual on a control fixture before blaming glyph shape.** forms-media 1x's top regions (input `Simple`, select `Alpha`, textarea `Editable text`, the labels after checkbox/radio) were pen and size bugs, not raster bugs: plain `lllll` on a line matched Chrome exactly while the same run inside or after a control did not.
- **Three causes, one per AC in `form_control_text_pen_chrome159_spec`:**
  - `inline_item_width_err_milli` returned UNKNOWN for every atomic box, so the label after a 13 px checkbox/radio lost the line's fraction. A default checkbox/radio is a whole box, so its delta is 0.
  - Control text (input value, a select's option `#text`, textarea `#text`) painted from the integer box column. The inline loop now records the control's `run_pen_origin` at k=1 in the per-node pen table. The input value command and the text children of select/textarea carry it as `pen-origin-milli`.
  - The input value command had no `font-size-milli`, so `_lcd_apply_pen_phases` staged 13 px pens against 13.333 px advances, and every phase was silently dropped. Before this fix, a pen origin on that command changed **zero bytes**. When a pen-origin probe does nothing, trace `size_milli`/`pens_known` in `_lcd_apply_pen_phases` first.
- **Open (not fixed):**
  - At k=4, giving the input value `font-size-milli` puts its first gray ink row at 46 against Chrome's 45 (`form_control_paint_chrome159_spec` AC-11). The prop is therefore scoped to 1x. The gray fractional-size glyph's vertical placement is a separate bug.
  - Multi-line textarea `_line{n}` commands carry no origin.
  - The 16px round-glyph LCD residual (~7 px per round glyph on a whole-px grid; straight glyphs are exact) is analysed but unfixed. A per-point IUP model of weak points only moved a 62-glyph grid from 476 to 458 px.

## 2026-11-24 — vplace: fractional gray glyphs and line-start fraction at device scale

- **Gray glyphs (k=4, above 48 device px) scale y by the float size too.** `_glyph_outline`
  (`src/lib/common/encoding/sfnt_glyf.spl`) used to scale only x by `x_milli`, so a
  13.333 px input value at k=4 was drawn from a 53 px-tall glyph and its first ink row was
  46, one below Chrome's 45. Hinted (LCD/mono) glyphs keep the x-only path. Because the
  root cause is fixed, the input value now carries `font-size-milli` at every k
  (`_html_draw_ir_input_value_command`), and form_control_paint AC-11 passes at 4x.
- **A line that starts at a fractional CSS y now snaps from that start.** The block cursor's
  `cy_frac` was dropped for line-placed boxes, so a canvas or text line under an `<h2>` with
  a 0.25 CSS px residual sat one device row low. `align_inline_line_baselines` /
  `align_inline_line_device_dy` take `line_frac_milli` and `origin_frac_milli`. Add
  `box_device_top_px(k*cy_frac) - box_device_top_px(k*origin_frac)`. Use the delta: the
  container's own residual is already in its device_top, and adding the absolute value
  counts it twice. All 7 call sites in `layout_engine` pass `cy_frac, origin_frac`.
- Re-pinned `device_px_block_height_chrome159_spec` AC-3 against Chrome (k=4, 400x300).
  The `sub` cell is 47/83, not the earlier 48/83, which was the old 53 px glyph. The 14.4px
  cell is now exactly 23/61.
- Specs: `gray_glyph_fractional_size_y_chrome159_spec`, `line_start_fraction_device_rows_chrome159_spec`.
  dpr4 catalog: animation 0.40 -> 0.35, and css-layout, css-paint, forms-media and tab-bar
  each fell by 0.01. 1x is unchanged. Perf: animation k=4 median 15125 -> 14993 ms, RSS flat.
- **Still open:**
  - svg top row is still 1 device row low. `_dir_scale_command` scales `clip_rect`
    without `device-y-offset`.
  - The audio "0:00 / 0:00" label is missing.
  - Animation 4x text has x offsets.
  - A 16px round-glyph LCD residual at 1x is unclaimed.
  - Bug doc: `doc/08_tracking/bug/web_render_device_scale_vertical_row_low_2026-11-24.md`.
## 2026-11-24 — JIT calls a user `fn f32`/`fn i32`/`fn int`, not the cast (seed correctness)

- **Bug:** HIR lowering turned every one-argument call on a cast name (`i8..u64`, `f32`, `f64`, `int`, `float`, `bool`, `text`, `str`, `String`, `char`) into a `Cast` before it checked for user functions. So under the JIT a user `fn f32(x)` returned `17.0`, while the interpreter called the user function and returned `18`.
- **Rule:** the interpreter's decided rule (`builtin_wins_over_user_fn`): a module-level or imported `fn` wins, and only `exit`/`dprint`/`panic` are unshadowable. The spec says nothing about function names; built-in TYPE-name shadowing (`struct text`) is still an open question and was not touched.
- **Fix:** `lower_utility_builtin` skips the cast when `declared_function_returns` holds the name. That map is filled for both the flattened lane and the project lane; `own_declared_function_names` is empty on the flattened lane, so it could not be used.
- **Evidence:** the spec `jit_user_fn_named_like_primitive.rs` was red (171717) and is now green (201918), and a call with no user function still casts. All 8 pages match JIT == interpreter at 1x and 4x, and JIT output is unchanged from before the fix. Failure counts match the base, and `batch_pipeline` and `native_link` pass.
- **Bug record:** `doc/08_tracking/bug/jit_user_fn_named_like_primitive_calls_cast_2026-11-24.md`.

## 2026-11-24 — svgaudio: clip follows device-y-offset; audio time text

- **A command's `clip_rect` now moves with its `device-y-offset`** (`_dir_scale_command`,
  `src/lib/common/ui/draw_ir_device_scale.spl`). Before, an svg snapped up one device row
  kept its viewport clip at k x the CSS y and lost its top row (Chrome inks row 383, we cut
  at 384). Pinned by `line_start_fraction_device_rows_chrome159_spec` AC-4. Only the
  y offset is applied; `device-x-offset` and `device-rect` still leave the clip alone.
  Gates and both catalogs showed nothing that depends on them.
- **`<audio controls>` paints Chrome's `0:00 / 0:00` time text.** Measured by rendering
  candidate spans in Chrome against its own audio control:
  - The face is 14px Liberation Sans in `#1f1f1f`. DejaVu Sans does not match.
  - It is two boxes. `0:00` starts at x 47 and `/ 0:00` at x 78.25 of the content box.
    These offsets reproduce Chrome's 4x pixels exactly (0 px differ). With one run, the
    slash drifts.
  - The line is centred in DEVICE px, with the half px rounding down the page:
    (216 - 63) / 2 = 76.5, so the top is 77 and the baseline 128.
  - Our CSS-centred top plus the device ascent gave 127. `centred_line_device_dy`
    (layout_foundation) computes the difference, and the label carries it as
    `device-y-offset`.
  - The 78.25 start is `pen-origin-milli` 250, which `draw_ir_adv` honours at k=1 as well.
  - Pinned by `media_controls_paint_chrome159_spec` AC-8 (ink box and count at 1x and 4x).
- **The "animation 4x text x offsets" are not offsets.** The largest remaining animation
  regions are text rows, and their ink centroids are within 0.13-0.23 device px of Chrome.
  An isolated `<code>x</code> — partial; …` fixture is within 0.2 px on every line. What
  remains is glyph anti-aliasing, not pen placement. Do not chase it as a layout bug.
- Catalog: 1x animation 0.98 -> 0.92, and dpr4 animation 0.35 -> 0.33. Every other page
  is identical. Perf (animation k=4, 6 alternated rounds): median 15268 -> 15434 ms (+1.1%),
  RSS flat. Earlier 6-round sets read +3.9% at load 12-23; a clip-only vs full bisect
  showed the label costs nothing, so that was host noise. Use 6+ alternated rounds here.
- Method note: measure UA-chrome text by rendering candidate spans in Chrome itself and
  running a box pixel diff (`boxdiff.spl`) against the real control, sweeping font, colour
  and x. That settles the face and the subpixel offsets before any code is written.

## 2026-11-24 — listdisc: disc markers use the device-size font; cluster sweep of css-paint, html, overview

- **Sweep (4x, svgaudio head 3886f381d01, `region.spl`, 32 px tiles).** The text rows are
  glyph anti-aliasing, with centroids within 0.4 device px of Chrome. The non-AA clusters are:
  - **Disc bullets.** In overview's lists, rank 0 is 9,123 px. A 160x64 cluster with a
    centroid of -7..-9 px recurs on every page's feature inventory.
  - **html `<article><header>` gradient bottom edge.** It is 2 device rows short (870 vs
    872), 6,822 px. A standalone header + h3 fixture does NOT reproduce it (4x ends at
    451 on both sides), so the cause depends on context. Open, unclaimed.
  - **overview `code` monospace advances.** The rest of the line shifts by up to 8 px.
    Open, unclaimed.
  - The clip-rect horizontal offset / `device-rect` did not show up anywhere.
- **Disc marker fix** (`_html_draw_ir_list_marker_commands`, paint_layout). Chrome runs
  ListMarker's disc metrics (a = ascent, o = 2a/3, side = (o+1)/2, x = content - o - 7,
  y = text top + 3(a-o)/2) on the DEVICE font.
  - At k=4 a 16px face gives a 58, o 38, a 19 px disc at content - 45, text top + 30.
    The 7 stays unscaled.
  - We had k x the CSS disc: 20 px wide, 19 device px left and 2 rows high.
  - At k>1 the disc is now an overlay rect with `device-rect` and a large radius, which
    the painter clamps to a circle. 1x is unchanged.
  - Pinned by `list_disc_marker_device_scale_chrome159_spec`.
  - The `ol` decimal markers were already within 1 px at both scales.
- **Open from this case:** a `ul` that is a flex item after an `ol` starts at a fractional
  x (Chrome device 741, ours 740). `flex_item_text_frac_delta_milli_px` only covers
  single-text-run items. The spec pins that disc's rows and width but not its x.
- Catalog dpr4 (base 30c19e17c23 -> head):

  | page | before | after |
  |---|---|---|
  | overview | 0.22 | 0.21 |
  | html | 0.29 | 0.28 |
  | css-layout | 0.49 | 0.48 |
  | css-paint | 0.31 | 0.29 |
  | forms-media | 0.45 | 0.43 |
  | animation | 0.33 | 0.31 |

  The 1x catalog is identical. Perf: overview k=4 median 9695 -> 9669 ms over 6
  alternated rounds, RSS flat.
## 2026-11-24 — font-blob copies under the JIT (forms-media 4x)

- **The premise was stale.** The "forms-media 4x is ~22 s and hits the 8 GB cap" numbers came from the Nov-19 blend seed (`cargo-target-webrender-blend`, 60799992 B). That seed predates the 2026-11-23 JIT fixes, and on it html 4x also peaks at 8.36 GB. So the 8 GB was a general JIT leak, not a forms-media one.
- **On a seed built from the current base** (`cargo-target-wr-jitweb-base`, sha256 d9dcc6f7…, built from c8a6a542373; no seed/runtime diff vs 0ddeaad747c), forms-media 4x is one of the pack:
  - JIT: 3.4-3.9 s and 2.2 GB, of which document is ~0.1 s and paint ~0.1 s. The rest is the JIT start.
  - Interpreter: 11.7 s and 0.97 GB.
  - Other pages at 4x under the JIT take 3.3-4.6 s at 2.1-2.2 GB.
- **Where the copies were.** Count them with `gdb -batch` on `break *rt_array_copy`. Decode `len` as `*(u64*)(($x0 & ~7) + 8)` and filter len >= 100000. Map `$lr` to the nearest `[jit-addr]` line (from `SIMPLE_JIT_TRACE_ADDR=1`).
  - forms-media 4x had 799 whole-font copies (LiberationSans 410820 / 414568 B, DejaVuSansMono 343140 B):
    - `horizontal_kern_milli`: 524
    - `get_glyph_advance_milli`: 225
    - `try_load_runtime_ttf`: 24
    - `parse_cmap_format4` / `parse_cmap_format12`: 25
  - All of them come from `val blob = self.selected_outline_blob` or `val blob = font.blob`. An array-typed `val` binding lowers to `rt_array_copy`, while passing the field straight as an argument does not copy.
  - The JIT frees these copies: no RSS growth over 2000 calls. Each one costs ~20 us for 410 KB, so the whole page lost only ~16 ms. The interpreter shares the array and never copies.
- **Fix (font_renderer.spl, blob plumbing only):** both query methods read `self.selected_outline_blob` in place. The fixture's 1000 queries on a 1.7 MB face dropped from 50-60 ms to 0.12-0.2 ms under the JIT. Interpreter time is unchanged (52 ms). forms-media 4x copies went from 799 to 50, all at load or cmap parse. Those 50 are left as they are: ~20 MB transient, about 1 ms.
- **Spec:** `test/01_unit/lib/nogc_sync_mut/text_layout/font_blob_no_copy_jit_spec.spl`, with fixture `test/fixtures/font_blob_copy/kern_advance_loop.spl`. A JIT child must finish 1000 queries in under 5 ms, and its results must equal the interpreter's. It needs a current seed in `SIMPLE_BIN`.
- **Page-level A/B** (3 rounds, alternating which side runs first, 4x, medians, base vs head): page-level deltas are within noise, which matches the ~16 ms the copies cost. All PPMs are byte-identical.
  - JIT forms-media wall: 3.87 vs 3.80 s; RSS 2218 vs 2161 MB.
  - Interpreter forms-media wall: 11.72 vs 11.66 s; RSS 973 vs 971 MB.
  - html and tab-bar: unchanged.
- **Trap:** for any JIT perf or RSS claim, use a seed built from the base you measure. The brief's blend seed predates the take-idiom and liveness fixes, so it inflates JIT RSS 4x and can OOM pages. The class "array field read copies" is tracked for native AOT in `doc/08_tracking/bug/2026-11-24_native_struct_array_field_read_leaks_copy.md`. That bug leaks; under the JIT the copy is freed.
## 2026-11-24 — clip edges follow the box that owns them at device scale (`device-clip`)

- **A Draw IR clip edge moves with the box that OWNS that edge, not with the command
  it clips.** Before this, `_dir_scale_command` moved every `clip_rect` by the
  command's own `device-y-offset` (#11174) and ignored `device-x-offset`. Measured in
  Chrome 159 at k=4 (`clip_device_offset_owner_chrome159_spec`, base 1/5, head 5/5):
  - An `overflow:hidden` box at `left:40.5px` clips its 40px child to device
    162..241 (base 164..243). AC-1 covers this. AC-3 is the `left:200.25px` case:
    801..880, where base gave 801..879.
  - `ab <svg width=40>` with a 60-wide rect: Chrome clips at 169..328, base at
    169..327. This is AC-4, the x twin of `line_start_fraction` AC-4.
  - A child at `left:10.5px` / `top:10.5px` inside an UNSHIFTED `overflow:hidden`
    box keeps that box's clip. AC-2 (x) was already green and guards the naive fix.
    AC-5 (y) was red on base: the #11174 y-add cut the child's last 2 device rows at
    its own offset.
  - Mirroring the y line for x (`clip.x += device-x-offset`) is wrong. It fixes
    AC-1 and breaks AC-2.
- **Mechanism.** `_html_draw_ir_device_clip` (paint_layout) runs after the dy/dx
  passes and does the following:
  - For each node it derives which overflow box set each of the 4 edges of the
    node's `clip_cache` clip. A parent owns an edge exactly when the edge changed
    from the parent's own clip; -1 means the viewport, which never moves.
  - A command edge equal to its owner node's ancestor clip takes that owner's device
    offset. Any other edge is the node's own box (svg viewport, image box) and moves
    with the node: `box_device_dx_total` plus `_html_draw_ir_node_device_dy`, the walk
    factored out of `_html_draw_ir_device_top`.
  - It emits `device-clip` = "dl,dt,dr,db" only when one of the four is non-zero.
    `draw_ir_device_scale` applies the edges and strips the prop. Without the prop
    the clip is k x CSS.
  - k=1 returns before any work, so the 1x output is byte-identical.
- **`device-rect` needs no clip change.** Its dx,dy is a span's offset INSIDE a native
  control, and those commands carry the ancestor clip. Moving the clip by it would be
  the AC-2 error.
- Side effect, measured: the viewport clip no longer moves by a command's dy. On
  css-layout 4x, the last device row (1199) goes from 1284 to 446 px mismatching vs
  Chrome; every other row is identical. Catalog 4x: animation 0.33 -> 0.32 (row
  lowered); all other pages are the same, and 1x is identical. Matrix: 81. Perf on
  css-layout, 3 alternated rounds, wall medians base/head: k=1 13375/12961 ms,
  k=4 35942/32296 ms (noisy host, not slower). RSS is flat at about 2.93 GB / 8.34 GB.
- **Open, unclaimed:** a child with negative `margin-left` inside an abspos
  `overflow:hidden` box lands at +10 instead of -10, at both 1x and 4x. At 1x, that
  page also paints with no overflow clip anywhere (Chrome 40..59, ours 50..89). Only
  the example runner / catalog route shows this. Fixture:
  `<div style="position:absolute;left:40px;top:10px;width:20px;height:20px;overflow:hidden"><div style="margin-left:-10px;width:40px;height:20px;background:#00f"></div></div>`.

## 2026-11-24 — negative horizontal margins; solid-only GPU frame honours overflow:hidden

- **`margin-left:-10px` laid the box out 10px to the RIGHT.** `parse_int` reads only digits,
  so the sign was lost. A plain negative value could not hold it anyway, because a negative
  horizontal margin is already the percentage encoding (`0 - pct`, pinned by
  `css_decl_apply_transform_spec` and `apply_decls_merge_probe_spec`).
  - A literal `-P` px is now stored as `-(MARGIN_NEG_PX_BASE + P)` with base 1,000,000, so
    `-9999px` is still a length.
  - The encoding is set by `horizontal_margin_signed` (foundation_values) and decoded first
    in `resolve_horizontal_margin_px` (layout_foundation).
  - It covers the `margin` shorthand (`margin_token_px`), `margin-left`/`-right` on both
    style paths, `margin-inline` and `margin-inline-start`/`-end`. `-1em` keeps its sign
    as well, because the restore keys on the token's leading `-`.
  - All layout readers already go through `resolve`. The raw readers are only the Draw IR
    `margin-left` prop, the animation computed length, debug probes, and `layout_text`'s
    positive-only min-content add.
  - Mirror of the vertical fix (`margin_token_vh_px`, -1000 vh sentinel).
- **Known gaps:** `-10%` still reads as +10%, and `margin-inline`'s second value still drops
  its sign (`parse_nth_int`).
- **An all-solid page at 1x lost `overflow:hidden` entirely.** Such a page takes the
  GPU-paint solid-only frame (`_web_gpu_solid_only_frame`, no CPU raster and no residual
  blit). Its fill ops (`_web_gpu_solid_fill_ops`) were the full border boxes.
  - The fill ops are now intersected with `paint_clip_at(build_ancestor_clip_cache(...))`,
    the same clip the raster uses. This keeps the offload; disqualifying the frame would
    have dropped it.
  - The spec entry point (`..._engine2d_at_device_scale`) never took this route, so only
    the example runner / catalog 1x path showed it.
  - Rule: any GPU fill shortcut must apply every clip that `paint()` applies.
- Pinned by `negative_horizontal_margin_chrome159_spec` (6 cases at 1x and 4x, base 1/6,
  head 6/6; AC-5, the `10%` guard, stays green).
- Catalogs 1x and 4x are identical to base `39537bbda5f`, since no catalog page has a
  negative margin. The css-layout renders are byte-identical at both scales. Matrix: 81.
- Perf, css-layout, 3 alternated rounds, wall medians base/head: k=1 11729/11680 ms,
  k=4 31339/31259 ms. RSS is flat at about 2.66 GB / 8.33 GB.

## 2026-11-24 monoflex lane: underline thickness, flex-wrap fractional x

- **"Overview monospace `code` advances" was a misread.** DejaVu Sans Mono
  advances already match Chrome at 1x and 4x (identical column-run starts).
  The overview's biggest 4x cluster is the `working anchor` link UNDERLINE.
- **Auto underline thickness is floor(em / 10), min 1** (Chrome 159, measured
  at 16/19/20/24/30/40/50/64 px). The old round(0.0733em) gave 1 row at 20
  and 24 px (Chrome 2), 2 at 30 (Chrome 3) and so on.
- **At device scale k, Chrome computes the underline on the DEVICE font.** A
  16 px link at k=4 is 6 rows at baseline + 4, not 4 x (1 row at + 1). The
  rule now carries `device-rect` (dx 0, device top, run.width * k, device
  thickness) plus the run's `device-y-offset`. Its x extent is unchanged from
  base (it is still off by 1-2 device px on a fractional-x flex link, as before).
- **A flex-WRAP row had no fractional main-axis start.** Only the single-line
  path carried `item_frac_delta_milli`. The wrap placing pass now accumulates
  each auto item's exact-width fraction per line (reset on line break) and
  snaps the next item as `absolute_box_snap` does, except that an exact half
  device px rounds DOWN for the box. That was measured: the `ul` after
  `<ol><li>Ordered item</li>` sits at 145.375 css, and Chrome paints its disc
  at 696 with its text from pen 741.5. `flex_item_text_frac_delta_milli_px`
  also takes the widest block child's single text run, so an `ol` of `li`s
  counts.
- **Open, not fixed:**
  - 19 px underline is one row low (offset formula, not thickness).
  - Chrome's skip-ink gaps are not drawn.
  - A no-wrap `display:flex` row with the same `ol` wraps the `ol` text.
  - html article header 1 row short at 1x: the h3 line box is 28.08 px
    (18.72 x 1.5) but block layout keeps it at whole 28, so the flex header
    is 97.436 -> 97 px where Chrome has 97.52 -> 98 rows.
- Specs:
  - `text_underline_auto_thickness_chrome159_spec.spl`
  - `flex_wrap_list_fractional_x_chrome159_spec.spl`
- Catalog (bfe4baf76e9 -> lane): overview 1x 0.59 -> 0.41 %, overview 4x
  0.21 -> 0.16 %; every other page equal at both scales. Perf, 6 alternated
  rounds at k=4: median document/paint phases equal within noise (overview
  paint 5609 vs 5615 ms, html paint 8732 vs 8755 ms); RSS flat (2.83/2.89 GB).
## 2026-11-24 — HIR import loading re-parsed every module the loader had parsed (seed JIT startup)

- **Profile first.** The time was not where the counts pointed. HIR Pass 0.5b took about 370 ms on tab-bar, with 2,817 `load_imported_types` calls for 369 units. An exclusive profile showed `preregister_imported_type_names` at about 245 ms; the re-export, trait-capture and alias tail was only about 1 ms.
  - Memoizing the 2,612 placeholder scans down to 326 did not change wall time, so it was dropped.
  - The real cost was the first parse of each unit: `IMPORT_AST_PARSES=375`. The module loader had already parsed all of them and never filled the cross-lane cache.
  - Trap: an exclusive label measures where a cost first lands, not why it is there. Read the counters (`SIMPLE_PERF_COUNTERS=1`) before building a cache.
- **Fix:** `module_cache::shared_source_seed` takes the loader's parse. It is used only when the loader's parsed text is byte-identical to `strip_os_when_blocks(raw, cfg_target())`, so the same text gives the same AST. HIR re-parses fell from 375 to 5, saving about 250 ms of tab-bar JIT wall time; RSS is flat.
- **Evidence:**
  - Spec: `compiler/tests/hir_reuses_loader_parse.rs`.
  - 8 pages JIT==interp at 1x and 4x, with the interpreter byte-identical to base.
  - Strict-vreg is clean.
- **Bug record:** `doc/08_tracking/bug/hir_import_reparses_loader_modules_2026-11-24.md`.
## 2026-11-24 — forms-media 4x JIT 24 s was a whole-frame read per translucent rect blend

- **Two lanes disagreed.** This lane measured 24 s; #11183 reported 3.4-3.9 s / 2.2 GB on the same seed (d9dcc6f7).
  - Same seed, same tree, same command: peak RSS is **12.7 GB**, not 2.2 GB, and the 2.2 GB does not reproduce. Backend, wrapper order, size and the catalog route all ruled out (the catalog runs the interpreter).
  - The wall-time gap is the `MemoryMax=8G` cap that `page.sh` sets. Uncapped, the run takes 4.6 s. Capped, the cgroup reclaims and exit stalls (the `wrote` line at ~11 s, exit at 25-76 s).
  - **Trap:** read peak RSS (`/usr/bin/time -f %M` inside the scope) before trusting a wall time from a capped run.
- **Cause:** `emu_draw_rect_blend` called `core.read_pixels()` (the whole 10.9M-px frame) to blend one rect.
  - The `<summary>` disclosure triangle (`_engine2d_draw_ir_path_fill`) blends each anti-aliased edge pixel as a 1x1 rect, so one 44x44 `path` command cost +9071 MB under the JIT.
  - Found with a per-command `/proc/self/statm` probe in `_engine2d_draw_ir_render_command_plan`; `src/lib` needs no build, so the probe is free.
  - gdb conditional breakpoints on `__rust_alloc` were far too slow to be usable.
- **Fix:** read back only the rect, with `core.read_pixels_region_raw(x, y, w, h)` (native on SoftwareBackend/CpuBackend).
  - forms-media 4x JIT (8 G cap, 3-round median): 24.30 -> 3.87 s, 8096 -> 3338 MB, paint 7550 -> 477 ms.
  - Interpreter paint: 10.7 -> 8.8 s.
  - All 32 PPMs (8 pages, 1x/4x, JIT/interpreter) are byte-identical to base.
- **Spec:** `test/01_unit/lib/gc_async_mut/gpu/engine2d/rect_blend_reads_region_spec.spl`: 200 small blends, JIT 6.07 s -> 0.2 ms, JIT == interpreter.
- **Bug record:** `doc/08_tracking/bug/engine2d_rect_blend_reads_whole_frame_2026-11-24.md`.
## 2026-11-24 — forms parity lane (button k=1 width, textarea wrapped lines, hairline corners)

- **Button width at k=1 snaps from its fractional pen.** Chrome holds the label's
  max-content width as a LayoutUnit (1/64 px, ceil), then pixel-snaps the right
  edge half-up from the button's LayoutUnit start. `inline_button_k1_snap_px`
  (layout_foundation) records -1/0 per button into `g_box_device_extra_w` on
  every k=1 pass. The layout box stays 58 px, because geometry specs pin it.
  `_html_draw_ir_k1_button_boxes` (paint_layout) narrows only the Draw IR paint.
  Trap: float vs LayoutUnit differ by 7 milli-px on `OK` (21.257 -> 21.2656),
  which sits on a .5 boundary, so do this in LU, not f64.
- **Wrapped textarea lines lost their raster props.** The `_line{n}` commands
  (`_html_draw_ir_wrap_extra_line_commands`) dropped `font-size-milli` (13 px
  glyphs instead of 13.333), text-lcd and spacing, and the owner textarea's
  `pen-origin-milli`. Shared helper: `_html_draw_ir_text_raster_props`.
  Soft-wrapped lines only. Hard `\n` in a value (drawn as .notdef) and a long
  value dropping the control to the next line are handed over:
  `textarea_value_line_breaks_chrome159_spec` (@tag:in-development).
- **A 1 device px rounded border is a Skia AA hairline, not a ring.** Blink
  strokes the rrect inset 1/2 px. Skia draws a stroke of 1 device px or less
  with SkScan_Antihair:
  - conic weight 0.7071, chopped into quads with tolerance 1/4;
  - `2^level` lines per quad;
  - a 16.16 two-row alpha spread;
  - 26.6 end-cap scaling.

  Chrome's radius-5 corner reads 41 162 231 / 45 222 62 26. The model gives
  39 161 231 / 42 220 61 24. The exact-area model does NOT fit: (1,1) is 0.55
  exact vs 0.18 in Chrome. Blink also shrinks the background half a border
  width inside an opaque border (bleed avoidance), so a filled button's colour
  never reaches the corner's outer pixels. Code:
  `engine2d_draw_ir_render_hairline_rrect_border` and
  `engine2d_draw_ir_render_shrunk_rrect_background` (draw_ir_box_effects).
  This is the generic div/input/button path, not form-specific. At k=4 the
  border is 4 device px, so it stays on the ring path.
- **Seed trap:** `x.ceil().to_i64()` chained returns the f64 BITS
  (4607182418800017408 for 1.0); `val c = x.ceil(); c.to_i64()` is right.
  Hand-rolled `_e2d_hair_ceil` avoids it.
- **Forms-media "0.08 px high" regions (x 528-740) are underscores.** The ink
  centroid shift is confined to `owner=simple_web_html_…` runs. A 16 px
  Liberation Sans `_` is 1.25 px in Chrome (row solid + the row below at
  191), and Simple drops the partial bottom row. That is the glyph raster
  frame (sfnt_glyf), handed over as `underscore_bottom_row_chrome159_spec`.
  Method: per-x-band ink-weighted y centroid (`cent.spl`), then a scaled
  Chrome-over-Simple crop PNG to read the text.
- **Perf trap (hairline/background):** the first cut cost +45% on forms-media 1x
  (7.3 -> 11 s). `_e2d_box_ring_side` builds a full `[u32]` image per rect, so
  using it for a section's ~850 px wide background bands cost the most. Fills
  of one colour go through `draw_rect_filled`. The corner tables are computed
  once per radius (top-left) and mirrored to the other three corners; that
  matches Chrome, whose corners mirror exactly. Only pixels the arc crosses are
  supersampled. Bisect a regression by `if false and …`-guarding one branch
  and re-timing; don't guess.

## 2026-11-24 lineheight lane: fractional number line-heights in block layout

- **Cause:** `style_line_h` floors a number line-height to whole px, so an h3
  line (18.72 x 1.5 = 28.08) and a 15px/1.3 line (19.5) lost their sub-px
  part. The block cursor already carries a milli residual (`cy_frac`); the
  line box just never fed it at k=1. At k>1 only the whole device px
  (`device_excess`) was fed.
- **Fix (smallest subset):**
  - **Strut-only lines in a block container.**
    `align_inline_line_baselines` now adds `line_h_sub_px_milli`: the
    sub-px part of the (device) line height, at k=1 and at k>1.
  - **Blocks whose only content is one n-line text run** (`pre`, wrapped
    text) add n x `line_h_frac_milli`. Chrome stacks n exact lines: 3 x 19.5
    is 58.5, not 57.
  - **Snapped device bottoms.** The block and flex paths now record
    `box_device_extra_h` as round(k x bottom) - round(k x top). The old value
    was round(k x (bottom - top)). Every non-control, non-text box paints it
    as `device-extra-height`. Before this, at k=4 a box was k x its CSS
    height from a snapped top, which left white rows between 19.5 px boxes.
    The flex container auto height records the same value: the article
    header is 390 device rows, as in Chrome.
- **Spec:** `block_fractional_line_height_chrome159_spec.spl`. It covers the
  stack edges at k=1 and k=4, pre/wrapped blocks at k=1 and k=4, and the
  header at k=1.
- **Out of scope, not done:**
  - text y of lines 2..n inside a wrapped run
  - lines taller than their strut (mixed sizes, atomics)
  - px / `normal` line-heights
  - inline-block heights
  - flex-wrap line heights
- **19 px underline (open):** sizes 12-36 at k=1 and 48-144 at k=4 were
  compared with Chrome. Ours is off at 19 (one row low), 21-23 (one row
  high), and device 76 / 104 (one row low). No linear round/floor of
  em, thickness and ascent fits all 50 sizes (best 46/50). Liberation
  Sans has post underlinePosition -67 and thickness 150 (upem 2048); FreeType
  shifts the position to -142. The next step is reading Blink's
  `ComputeUnderlineOffsetAuto` and its LayoutUnit baseline, not more fitting.
- **Gates and catalog:** gates equal base (88 specs + matrix). Catalog
  9ad6ef27f18 -> lane:
  - 4x: html 0.28 -> 0.22 %, evidence 0.10 -> 0.03 %, tab-bar 0.16 -> 0.13 %;
    the other pages are equal.
  - 1x: every page is equal at two decimals.
- **Perf:** 6 alternated rounds at k=4. Medians: overview doc 830/830 and
  paint 5473/5474 ms; html doc 5350/5368 and paint 8522/8528 ms. RSS is flat
  (2.91/2.89 and 2.96/2.95 GB).
## 2026-11-24 — textarea value lines (hard newlines, long-value line fit)

- **Only `white-space:pre` split at newlines.** The text branch of
  `layout_with_style_flow` called `compute_preserved_newline_ranges` for
  `pre` only. A textarea value is `pre-wrap` (`white_space_newline`), so it
  fell through to plain word wrap, and each `\n` was drawn as a .notdef box.
  `compute_newline_wrap_ranges` now ends a line at every kept newline and
  wraps each segment on its own. The `\n` bytes belong to no range. This
  also covers `pre-wrap` / `pre-line` blocks, which had the same .notdef bug.
- **A textarea's max-content width is its control width.** The inline line
  loop's wrap check takes `intrinsic_text_width` of the item, and for a
  textarea that walked its value text. A 71-column value therefore predicted
  a ~500 px box and dropped the control to the next line.
  `_lay_intrinsic_text_width_inner` returns `text_control_auto_outer_w` for a
  textarea.
- Still open: Chrome clips a textarea's overflowing value at the padding box
  (UA `overflow:auto`). Simple draws extra lines below the control. Fixture:
  `Notes <textarea>lllll` x 12, rows 3-4 of the value.
- Trap: a landing lane's worktree can be reset under you (squash + delete)
  while you prototype in it. Prototype only in your own new worktree.
## 2026-11-24 — seed: chained `x.ceil().to_i64()` returned f64 bits; `[v; n]` fill already fixed

- **Chain cast:** a float math method's MIR dest has no vreg type, so `to_i64`/`to_int` defaulted the receiver to I64. That sent the raw f64 register to `rt_to_int_dynamic`, which returned the IEEE bits (`4607182418800017408` for 1.0).
  - `to_i32`/`to_u8` and a bound local were always right.
  - Fix: both cast sites (`closures_structs.rs`, `methods.rs`) take `from_ty` from the Cranelift value type when it is F32/F64.
  - The interpreter's chained arm also lacked `sqrt`/`trunc`/...; `x.ceil().sqrt()` errored. It now delegates to `handle_float_methods`.
- **`[full; len + 1]` wrong in default mode** was a stale binary. Fixed on `release/1.0.0` by `74454b58b2fd`. Check a repro binary's mtime against `git log` of the suspect lowering before filing.
- **Spec:** `compiler/tests/float_chain_repeat_engines.rs`, run on the interpreter, the JIT and native cranelift; `main` returns a failure mask.
- **Bug records:**
  - `doc/08_tracking/bug/float_method_chain_to_i64_returns_bits_2026-11-24.md`
  - `doc/08_tracking/bug/array_repeat_nonliteral_fill_computed_count_2026-11-24.md`

## 2026-11-24 — Seed: a float into an int slot is a type error

- **Change:** the seed's HIR type checker now rejects an `f32`/`f64` value in an integer argument or return slot. You must write `as iN` / `.to_iN()` explicitly. int→float widening is still allowed.
- **Trap:** a HIR type error makes the JIT `run` silently fall back to the interpreter (`[jit-fallback]`). Use `SIMPLE_JIT_STRICT=1` to see it as a failure.
- **Sweep:** checked 48,515 `src/` and `test/` files. 10 call sites in 2 files were fixed: `progress_bar` / `progress_bar_html` in the `coverage/stats render_adapter`, which were also passing the wrong number of arguments. The 8 web pages were unaffected.
- **Bug record:** `doc/08_tracking/bug/float_passed_to_int_typed_param_or_return_engines_disagree_2026-11-24.md`.

## 2026-11-24 — shaped (Arabic, Devanagari) runs at device scale 4

- **A blank k=4 frame means one skipped command.** `simple_web_layout_render_html_pixels_engine2d_at_device_scale` (and the 1x engine2d entry) return `[]` when `skipped_command_count != 0`. 1x only *looked* fine because `simple_web_engine2d_render_html_pixels` falls back to the raster lane, which paints unshaped per-codepoint glyphs. Probe the device-scale entry at k=1 too: if it is blank there as well, the bug is not in the scale path.
- **Three causes, one per AC in `shaped_run_device_scale_chrome159_spec` (base 0/6, head 6/6):**
  - `_stage_selected_glyph_run_active` declined a whole run on any 0-size glyph. That covered the Arabic space (every multi-word `lang="ar"` run) and Noto Devanagari's empty 785 (हिंदी). It now skips a glyph only when `_selected_glyph_is_blank` proves a clean measure with no coverage (meta[7]=310031, meta[0..1]=0, meta[5]=0). A glyph whose raster failed still declines the run.
  - `_arabic_run_supported` admits only letters and spaces, so `مرحبا123` / `مرحبا.` had `glyph_run.valid=false` but still requested shaping. Paint now emits them as resolved per-codepoint commands.
  - Shaped glyph xs were whole CSS px x k. Resolve now keeps each glyph's pen in 1/64 px (`ResolvedFontMetrics.glyph_pens_64`). Paint emits `device-glyph-xs` = floor(k x pen) and `draw_ir_device_scale` swaps it in. All ten devanagari_render_k4 words now have Chrome's exact ink x (base: 7 of 10 off).
  - **Perf trap:** do NOT shape the run again at k x the size to get device pens. That doubled the document phase on a shaped page (intl k=4: 125 s vs 64 s) for a byte-identical frame.
- **Fix the 1x regression the blank-frame fix exposes.** Once shaped runs really paint, they lose Chrome's quarter-px subpixel phase: `shaped_run_spacing` AC-1 went 96 -> 95. Base was green only by accident, through the unshaped raster lane. The fix:
  - paint derives the nearest quarter px from the same 1/64 pens;
  - it emits `glyph-pen-q4` at 1x only, with spacing applied at 4x scale through `spaced_glyph_xs_milli`; the device pass strips the key;
  - the stager draws an LCD-size glyph at its whole-px pen plus a `_lcd_glyph` phase cell, using a distinct atlas codepoint `-2-phase`.
  - Results: `devanagari_mark_position` 4/9 -> 8/9, `devanagari_corpus` 7/11 -> 10/11.
- **Oracle trap: the fallback font list changes the space.** With `Liberation Sans, Noto Sans Arabic`, Chrome takes the space from Liberation (run 77.375). For Arabic, name ONLY the Arabic face (run 77.09375, which matches the shaped_run_spacing oracle).
- **Spec trap: base runs need the spec copied into the base worktree.** A spec resolves `src/lib` from its own file's project, so running head's spec from a base cwd tests HEAD's code.
- **Open — the vertical baseline belongs to the layout lane.** Devanagari is 1 device row high (178 vs 179) and Arabic 1 row low (209 vs 208). Simple's baseline is device_dy (+1, the strut's half-leading) plus the face ascent. Chrome applies the half-leading only when the strut's ascent dominates. Numbers: `doc/08_tracking/bug/web_render_devanagari_k4_shaped_run_2026-11-23.md`.
- **Open — itemisation of neutrals:** `مرحبا123` reverses the digits, and Chrome takes them from Liberation. This belongs to the layout/shaper owner.
## 2026-11-24 — JIT parallel MIR->CLIF translation (seed)

- **What changed.** For JIT modules of 64 or more bodies, translation now
  runs on the codegen workers against a frozen declarations/`func_ids`
  snapshot. The calling thread replays each body's declarations in order, so
  ids, CLIF and code equal the serial loop. Code: `codegen/xlate_view.rs` and
  `common_backend.rs` `compile_bodies_xlate_parallel`. Bug doc:
  `doc/08_tracking/bug/jit_serial_cranelift_codegen_startup_2026-11-24.md`.
- **Trap.** A worker's `M` is `XlateModule`, not `JITModule`. Any lowering
  gated on `type_name::<M>()` must use `xlate_view::is_jit_module`. The
  vtable receiver guard silently dropped on 74 bodies before this was fixed.
- **Trap.** Serial JIT runs in separate processes do not produce matching
  code digests. To check identity, use `SIMPLE_JIT_XLATE_VERIFY=1`, which
  recompiles serially in-process and prints `mismatches=N`.
- **Default.** The worker cap is now 8 (it was 4). At 4 workers the new loop
  lost to base.
- **Numbers.** Tab-bar 1x, idle host:
  - JIT is 2.90 s (base 3.01 s), interpreter 2.59 s, so the JIT is still
    above the interpreter;
  - the body loop is ~0.65 s;
  - the front end is ~2.2 s and is the next target.
## 2026-11-24 — horizontal margins carry a unit (`margin_l_pct` / `margin_r_pct`); one resolver

- **Both sentinels are gone.** `0 - pct` (percentages) and `-(MARGIN_NEG_PX_BASE + P)`
  (negative px) used the sign as a unit tag, so `-10%` had no encoding and read as +10%.
- `Style.margin_l` / `margin_r` is now always a signed number. Two bools beside it,
  `margin_l_pct` / `margin_r_pct`, say whether it is a percent.
- Every reader goes through `resolve_horizontal_margin(value, is_pct, containing_w)`
  (layout_foundation; the old `resolve_horizontal_margin_px` was renamed at all 29 sites).
- Why a unit tag and not a struct: the ~50 existing assertions on `margin_l` as an `i32`
  stay untouched. Only two specs that pinned the encoding itself changed (25% is now
  `margin_l = 25` with `margin_l_pct = true`).
- **`margin-inline` tokenizes.** It now splits with `ws_tokens`, and each side goes
  through `margin_token_px`, so the second value keeps its sign (`10px -10px`). The old
  `parse_nth_int` dropped that sign.
- **Release leak fixed.** The gpu_web layout adapter (`_web_layout_horizontal_margin`)
  decoded the negative-px sentinel as a ~1000010% length. It now takes the pct flag, and
  the layout hash includes both flags.
- `layout_text` min-content adds a margin only when it is positive and not a percent.
- Pinned by `margin_typed_horizontal_chrome159_spec`:
  - AC-1 to AC-7 are pixel checks at 1x and 4x against Chrome 159.
  - AC-8 and AC-9 are style-level checks on the dispatch path and the full path.
  - Base 1/7, head 9/9.
- **Open:** `-10%` of a 215px container is -21.5px. Chrome paints 74 device px at 4x; we
  lay out in whole px and paint 76. AC-2 pins only 1x.
- Catalogs 1x and 4x are byte-identical to base `41f38e23d7b` (16/16 PPMs). Matrix: 81.
  - Pre-existing reds are identical on base: `definition_list_rendering_spec` 0/1,
    `declarations_coverage_closure` 2, `decl_apply_coverage_closure` 1,
    `gpu_paint_economics` 1.
- Perf, css-layout, 6 alternated rounds, wall medians base/head:
  - k=1: 11856 / 11726 ms.
  - k=4: 31490 / 30402 ms (each side has one outlier, 81.5 s and 20.5 s).
  - RSS medians: k=1 2.63 / 2.67 GB, k=4 8.38 / 8.33 GB.
  - The route-stage counters read 0 on this route, so there is no document/paint split.


## 2026-11-24 — abspos wrapped lines: exact LayoutUnit fit, line 2..n pen origin, exact device width at k > 1 (abspos-wrap lane)

Three causes, none specific to absolutely positioned boxes. Measured with Liberation Sans 16px/20px against Chrome 159 at 1x and 4x.
- **Fit (all boxes with an exact width):** the one-run fit test in the `#text` branch (`run_fits`, layout_engine) compared the WHOLE-px run width with the box. `ll ll ll` is 30 whole px but 30.21875 exact, so a `width:30px` box kept it on one line where Chrome breaks it. That covers abspos, in-flow and float boxes. The old wiki claim that "only the `used == width` line can overflow" holds for the multi-line wrap loop, not for this pre-test.
  - **Fix:** the test now goes through `box_frac_w_at`, the same channel the flex row uses. `text_container_frac_w` walks from the run through plain inline parents and in-flow auto-width blocks that fill their parent, up to the first box with a recorded exact-width remainder.
  - It uses that box only when the run was laid out across the box's whole content width (`node_w == content`). A mid-line run gets its own whole-px width as its box: `aa <b>bold text</b> cc <span>dd ee</span> ff` in 70 px moved `ee ff` down a line before this guard was added.
  - **Who records a remainder:** an authored px/em width records `Style.width_milli`. That is a new field holding the exact width floored to a LayoutUnit minus the floored `width_px`, so `30.2px` gives 187 and `30.25px` gives 250. It is -1 when the width has no exact form (percent, an em rounded to 0.1 em, or a width rewritten by `style_with_width`, aspect-ratio or a transform).
  - An abspos box records `absolute_width_frac_milli`. A single-run shrink-to-fit box uses LayoutUnit-ceil(max-content), capped at the exact available width (`left:370px` leaves 30, and the 30.21875 run wraps). A left+right stretched box uses `-(left_milli + right_milli)`. Anything else stays unset and keeps the old whole-px test.
  - **Copy-site trap:** like `left_milli`, the new field must be copied in style.spl, `tag_defaults`, `style_with_height` and `style_with_width`.
- **Line 2..n pen (k = 1):** only the first line carried `pen-origin-milli`. The inline loop now records `g_text_rest_pen_origin_milli` (LayoutResult `rest_pen_origin_milli`), which is the box's line-start error. It is recorded only for left-aligned lines not shortened by floats. `_html_draw_ir_wrap_extra_line_commands` pushes it on every `_line{n}` command.
  - `left:10.25px` gives line 2 at -49.739 against Chrome -49.739 (base -50.000).
  - At k = 4 the device column already carried the fraction, and that is unchanged.
- **Device width (k > 1):** an abspos box with a known remainder records `box_device_extra_w = round(k(fx + frac)) - round(k fx)`. Paint now applies `device-extra-width` to absolute boxes as well as form controls.
  - Shrink-to-fit `Hello world` at `left:10px` paints 40..356, matching Chrome (base 40..355).
  - `width:30.2px` paints 640..760 (base 640..759).
- **Spec:** `abspos_wrapped_lines_chrome159_spec` went from 0/4 on base to 4/4 on head. 35 neighbouring abspos / float / flex / button / pen-origin / wrap specs give results identical to base. The 1x catalog is byte-identical to base on all 8 pages.
- **Open:** the multi-line wrap loop (`wrap_back_off_exact`) still ignores a box's remainder, so a run that wraps in a `30.25px` box fits each line against 30. Floats and inline-blocks sized shrink-to-fit still paint k x whole px at k > 1; only abspos boxes record the device width.

## 2026-11-24 — exact width remainder: wrap loop, float / inline-block device width, em width decimals (exactwidth2 lane)

Spec: `test/01_unit/browser_engine/exact_width_remainder_chrome159_spec.spl` (0/4 on 48d45e53a68, 4/4 after).
Three open items from the abspos-wrap lane, all measured against Chrome 159 (Liberation Sans 16/20, k=1 and k=4).

- **Wrap loop remainder.** `run_fits` already compared a one-line run with the box's exact width (`box_frac_w`). The multi-line loop (`_lay_compute_style_wrap_ranges_first_inner` + `wrap_back_off_exact`) still fitted against whole px, so `ll ll ll ll ll ll` in a `width:30.25px` box gave 3 lines; Chrome gives 2 (`ll ll ll` is 30.21875).
  - The loop now takes a signed per-line remainder in milli-px. The greedy pass takes every byte whose whole-px sum may still fit: `sum*1000 < width*1000 + frac + 1000`.
  - `wrap_back_off_exact` measures exactly every line whose sum is within 1 px of `width + frac`. With frac 0 it is byte-identical to the old rule (only `sum == width` is measured).
  - Entry point: `compute_style_wrap_ranges_exact(txt, first_w, max_w, frac, first_frac, st, cpl)`. The plain wrappers pass 0.
- **Mid-line first line.** A run after an inline sibling gets `first_frac = box frac + line_start_err - run_pen_err`. It is handed over by `g_text_first_line_err_pending`, which works like `g_text_first_line_dx_pending`. Without it, `<span>ll</span> ll ll ll ll ll` still took 3 lines.
- **Device width at k>1.** The abspos rounded-right-edge path now covers three more box kinds:
  - In-flow and float boxes with an authored width record `device-extra-width = round(k * width_milli)`, at the `box_frac_w_set` site in flow.
  - Auto-width floats and inline-blocks with one text run record `round(k * (exact max-content - whole))`, via `shrink_box_device_extra_w`, which reuses `flex_item_text_frac_delta_milli_px`.

  Two gates were changed to go with it:
  - `paint_layout` now consumes `device-extra-width` for every non-`#text` box.
  - `inline_item_width_err_milli` reads the extra width only for form controls (`form_control_tag`), so inline-block pens are unchanged.

  The trap: the frac is signed. Float `ipsum` is laid out 43 px but is 42.6875 exact, so it is -1 device px (171 at k=4); `Hello world` is +1 (317).
- **em widths.** `_decl_width_length_px` reads the full decimal for `width` only. `6.33em` at 16 px is 101.28, floored to a LayoutUnit, giving 101.265625 and so 101 px; `parse_decimal_x10` gave 100. Margins and heights keep `_decl_font_relative_length_px`, because the fracmargin lane owns em margins.
- **Open:**
  - At k=1 Chrome paints a fractional width as round(right) - round(left): `2.55rem` is 41 px and `4.04em` is 65 px. This renderer floors k=1 widths (40 / 64). The abspos `width:30.75px` box has the same gap.
  - The authored and shrink device widths assume a whole-px left edge. A fractional x would need its error, as `absolute_box_snap` has.


## 2026-11-24 — line box of a fallback-face run (`line-height: normal`), and the underline baseline

- **Chrome's rule, measured (Chrome 159, k=1 and k=4):** a `line-height: normal`
  line box is the UNION of the primary font's strut and every face the run
  actually uses. Each face gives its own ascent and descent, rounded at the used
  size (device size at k > 1), plus half its line gap (floored above, the rest
  below). Line = max(ascents) + max(descents). There is no subpixel "borrow" for
  the fallback face: Noto Sans Devanagari at 16px k=4 is 59 + 26 = 85, while the
  borrow would give 86. A fixed `line-height` (px, number, em, %) keeps the
  strut only: a `line-height:40px` Devanagari block is exactly 40.
  - 16px Liberation Sans + Noto Sans Arabic: 22 + 12 = 34 (k=4: 88 + 47 = 135).
    The baseline is 22 below the line top.
  - + Noto Sans Devanagari: 14 + 7 = 21 (k=4: 85). The baseline stays on the
    strut (14, k=4: 59).
  - A wrapped Arabic paragraph is n x 34, but n x 33.75 at k=4: the exact device
    line, not k x the CSS line.
- **Where it lives:**
  - Resolve keeps the shaping face's `[ascent, descent, gap, upem]` units
    (`ResolvedFontMetrics.used_face_units`). The cascade copies them to the
    #text `Style` ONLY when they differ from the primary face's
    (`browser_face_line_units`).
  - `style_used_face_line(st, k)` (layout_text) is the one union helper, behind
    `style_line_h`, `inline_line_strut_baseline_offset(_device)`,
    `style_device_line_h_milli` and `line_h_frac_milli`.
  - The #text top under a union line is baseline − content-area ascent, not
    the even half-leading split.
- **Trap — used face == primary face.** A `font-family: Noto Sans Devanagari` run
  is shaped by its own primary face. Unioning it with itself grew the k=4 block
  from 83 to 84 rows, because the strut side has the borrow and the used side
  does not. Hence the units-inequality filter.
- **Trap — em/percent line-heights** set `line_height_em_milli` while
  `line_height_px` stays 0. Test both before treating a style as `normal`.
- **Paint:** the selected-run stager hangs a shaped run from the SHAPING face's
  hhea ascent. `_html_draw_ir_resolved_text_command` moves the command by
  (primary − used) ascent at CSS scale. At k > 1 it adds the device remainder
  as `device-y-offset`; `_html_draw_ir_text_with_device_dy` now SUMS that with
  layout's offset, because `_dir_device_y_offset` reads only the first prop.
- **Underline (lineheight2's finding, confirmed):** the rule hung from Liberation
  Sans's 905/1000 for every family. It now hangs from the run's used face
  (fallback) or the primary face's own ascent. Chrome 159 at 16px:
  - Arabic 91 (= 68 + 22 + 1);
  - DejaVu Sans 46 (ascent 15);
  - Liberation Mono 121 (ascent 13).

  For Liberation Sans the 4x and 1x catalogs and html.html are byte-equal to
  base. 905/1000 and the face's 1854/2048 can still round apart at some sizes
  (for example 174 device px: 157 vs 158), so that claim is per measured size.
- **Fixed line-height:** the paint correction also applies there (the run is
  still shaped by the fallback face). At k=4, Arabic ink under `line-height:20px`
  and `1.5` is exactly Chrome's (136..206, 544..614; base was 30 rows low), and
  every underline matches. Devanagari under `line-height:40px` at 1x is one row
  high (80 vs 81) on head and base alike: pre-existing, open.
- **Not the line box (hand-off spec `glyph_vertical_raster_phase_chrome159_spec`,
  in-development):** with the line box right, one ink edge per run is still one
  row off. k=4 Devanagari head-line row 330: Chrome coverage 19, Simple 192. The
  outline sits about 0.7 device px lower, which fits Skia's slight-hinting
  y-snap. `devanagari_mark_position` AC-9, corpus AC-10 and `devanagari_glyph_hint`
  are the same class at 1x; all are unchanged from base.
  - Carrying mark ys in 1/64 px (`device-glyph-ys`) had no measured effect on
    these words, so it was reverted. AC-9 and corpus AC-10 are not mark-y
    rounding either: `द्धू`'s uu-matra has y 1.952 and the payload already carries 2
    (yet the ink bottom is 49 vs Chrome 50); `कृ` has all-zero ys and is 2 rows
    low at the bottom. Both are raster-side.
  - The DejaVu 40px underline at k=4 is 1 row low (738 vs 737) with the text
    baseline right: the shared `1060/10000` offset term.
- **Open:** an inline `<span>` holding a fallback-script run gets no union (only
  #text styles carry the units). A face whose USE_TYPO_METRICS typo ascent
  differs from hhea would split the paint correction (units) from the stager. A
  mixed `Hx مرحبا` text node (Chrome: 34) was not rendered in Simple. Also open:
  (hhea). Both Noto faces have typo == hhea.

## 2026-11-24 — underline gap and wrapped / taller line tops (lineheight2)

- **Auto underline position is thickness-only.** Chrome 159 puts an auto
  underline at baseline + max(1, ceil(thickness / 2)) with the UNFLOORED auto
  thickness font-size / 10 (`_html_draw_ir_underline_gap`). It ignores the
  font's `post` underlinePosition: Liberation Sans (-67/2048), Serif (-123) and
  Mono (-393) leave the same gap below the baseline (H bottom) for 12..36 px
  (their rows differ only by ascent), and an authored 3px
  thickness is baseline + 2 at every size. The old round(0.106em - t/2) curve
  fit 44/50 sizes; this rule fits all 50 (12..36 at k=1, 48..144 device at k=4).
  Pinned by `text_underline_position_chrome159_spec.spl`. Trap: our baseline
  still uses Liberation Sans' 0.905em ascent for every family.
- **Read Chrome's exact line tops instead of inferring from ink.** Add a script
  that writes `Range.getClientRects()` tops into a `<pre>` and run
  `chrome --headless --dump-dom` (with `--force-device-scale-factor=4` for the
  1/256 px LayoutUnits at k=4). That is how 28.5938 (22px/1.3 line) showed up.
- **Line box arithmetic (Blink):** above = A + floor((lh - (A+D)) / 2) in whole
  px, below = lh - above keeps the LayoutUnit fraction; the line is max above +
  max below. `inline_line_below64` carries the fraction into
  `height_frac_milli` for lines a bigger number line-height box made taller.
- **Lines 2..n of a wrapped run** are painted from the run's box (`by + j*lh`),
  so their exact tops live in `LayoutResult.line_y_steps` (3 per node: per-line
  frac, start residual, milli offset beyond the first line's baseline shift),
  read by `text_line_frac_dy`. The offset uses the line's baseline
  (`InlineLineAlignment.baseline`) minus the run's strut ascent, NOT `by - cy`:
  the run box sits one px below that on a span line. It replaces the old
  device-only `text_device_dy_rest_add`. Wrapped inline-element background
  fragments use the same steps at k=1.
- **A wrapped run that ends its block now takes the `run_first` path at k=1
  too** when other boxes share its first line, and an empty trailing line keeps
  its strut fraction (`align_inline_line_baselines` early return).
- Residual (not fixed): lines with a bigger inline at k=4 still land 1..4
  device rows early, as on base; inline background fragments at k>1 still
  step k x whole CSS px. Measured: catalogs 1x/4x and gates equal base;
  perf medians within 1.7% (overview doc 840/826), RSS flat.

## 2026-11-26 — k=1 fractional-width boxes paint round(left)..round(right) (edge-round lane)

**Spec:** `test/01_unit/browser_engine/fractional_width_edge_round_k1_chrome159_spec.spl` (0/4 on base, 4/4 after).

At device scale 1, Chrome 159 snaps both edges of a box to the nearest pixel.
- `width:2.55rem` is 40.796875 px and paints 41 px.
- `width:30.5px` at `left:120.25px` paints columns 120..150.

This renderer floored every k=1 width.

**Mechanism.** The k>1 `g_box_device_extra_w` table now fills at k=1 too.
- abspos: `snap(fx + w_frac) - sx` in `absolute_box_snap`.
- authored-width in-flow / float / inline-block boxes: `box_device_top_px(width_milli)`.
- auto floats / inline-blocks: `shrink_box_device_extra_w`, now k>=1.

At k=1, paint applies the table in `_html_draw_ir_k1_snapped_boxes` (renamed from `_html_draw_ir_k1_button_boxes`), which shifts `bw` by the extra.
- Auto-width buttons keep their old rule: narrowing only.
- Form controls and `#text` are excluded.

**Auto-width child.** An auto-width block child that fills a block parent with an extra copies the parent's extra, at every k. Chrome paints the child of a `width:40.5px` block 41 px at k=1 and 720..881 at k=4; base painted 720..879.

**Not covered.**
- A fractional in-flow margin's k=1 edges belong to the fracmargin lane (`box_x_snap`, which records only at k>1).
- The authored-width path still assumes a whole-px left edge.

## 2026-11-26 — 4x pixel compare de-JITted on seed1126 (pixdiff lane)

- **Symptom.** On seeds built at or after `b52cbe7a2b7`, `pixel_diff.spl` takes about 12 min and 5.4 GB for one 4x page. The blend seed takes 1.2 s and 0.95 GB. stderr shows `[jit-fallback] unresolved external symbol 'rt_array_is_byte_packed'`, so the whole differ was running on the interpreter.
- **Cause.** `b52cbe7a2b7` changed `jit_import_resolves` to require membership in `RUNTIME_SYMBOL_NAMES`. The MIR emits `rt_array_is_byte_packed` as the layout probe for every hoisted `[u8]` loop (`lowering_stmt.rs`). The Cranelift backend always lowers it inline, but the name was in neither the list nor `is_inline_lowered_byte_accessor`. The cause is the seed, not `src/lib`: the blend seed runs the same src at full speed.
- **Fix.** The name is added to `is_inline_lowered_byte_accessor` (`codegen/instr/calls.rs`).
- **Checks.** `jit_hoisted_u8_read_slot_layout.rs::hoisted_u8_loop_runtime_calls_resolve_without_dlsym` is the Rust test. The `check-chrome-catalog-pixel-diff.shs --selftest` 1 Mpx fixture runs with `SIMPLE_JIT_STRICT=1` and a 30 s bound.
- **Trap.** If a 4x compare suddenly takes minutes, grep its stderr for `jit-fallback` before suspecting the differ.
## 2026-11-26 — device line fraction below taller lines; inline element line tops and device box (lineheight3)

Spec: `test/01_unit/browser_engine/inline_element_line_tops_chrome159_spec.spl`.

- **At k > 1 Chrome's line boxes are device LayoutUnits.** A 22px/1.3 span
  line at k=4 is 114.39 device px, not 114. `align_inline_line_device_dy`
  truncated the descent to whole device px, so the 0.39 was lost on every
  such line and the block cursor drifted 1 row per two taller lines. It now
  keeps the descent in milli device px and returns the milli excess; the
  caller divides by k for `height_frac_milli`. `line_h_sub_px_milli` is the
  k = 1 path only now (at k > 1 the device fraction already covers it).
- **A span wrapping the block's only run is a sole run.** The sole-run branch
  at the end of `align_inline_line_baselines` required `nodes[0]` to be the
  `#text`; a `<span>` over the run (`inline_sole_text_run`) wraps exactly like
  the run, so it now records line steps on the run inside it. Without it the
  span's lines, text and the block stepped 19 px instead of 19.5 at 1x too.
- **Inline element box at k > 1 = device content area** (`text_device_content_area`):
  from the run's device text top plus (painter ascent - device face ascent),
  A + D of the device face tall (15px Liberation Sans at k=4: 67 rows, k x CSS
  gave 68 from one row higher). Applied to wrapped fragments
  (`_html_draw_ir_inline_fragment_boxes`) and unwrapped elements
  (`_html_draw_ir_inline_element_box`); boxes with vertical padding/border keep k x CSS.
- **Measure tops with Chrome's own rects, not pixels alone.** `--dump-dom` with
  a script writing `Range.getClientRects()` and `getBoundingClientRect()` tops
  at `--force-device-scale-factor=4` gave 115.6953 for the third div, which
  pinned the 462.78 device row the cursor had to reach.
- **Trap:** a fixture copied from another spec can differ in its last block's
  font; take every oracle from the capture of the exact page the spec renders.
## 2026-11-25 — fractional horizontal margins (%/em) keep their sub-pixel part

- **Two root causes, both measured against Chrome 159 at k=1 and k=4:**
  - **Parse:** `12.5%` went through `parse_int` (12), and `0.4em` went through
    `_decl_font_relative_length_px` (6 px).
  - **Layout:** block flow placed the box at `ix + cml`, in whole px. So -10% of 215 px
    (-21.5) painted from device 76 at k=4 where Chrome paints 74. Nested `0.4em` margins
    summed to 12, where Chrome has 12.8 -> 13.
- **Found on the way: `em` in the `margin` shorthand and in `margin-inline(-start/-end)`
  was read by `parse_int`.** `margin:0 1.5em` was a 1 px margin; Chrome paints from 64,
  we painted from 41. Every horizontal-margin path now goes through
  `_decl_horizontal_margin_px` (decl_apply), which resolves em/rem. `margin_token_px` is
  deleted.
- **Carrier:** `Style.margin_l_milli` / `margin_r_milli` hold the token's fractional
  number, mirroring `margin_t_milli`:
  - a percentage in milli-percent (`12.5%` -> 12500);
  - a length in milli-px on the 1/64 grid (`0.4em` -> 6390);
  - 0 when the token is whole.
  `resolve_horizontal_margin_milli(value, is_pct, milli, w)` gives the exact value. The
  whole-px `resolve_horizontal_margin` is unchanged, so its 29 readers do not move.
- **Block flow (layout_engine, block child loop):** when a margin has a fraction, no auto
  margin applies and no float sits beside the box:
  - `box_x_snap` (factored out of `absolute_box_snap`, one implementation for both)
    snaps the left edge and records the remainder as the line-start pen error, plus the
    device x shift at k>1;
  - an auto width spans to the snapped right edge;
  - at k>1 an auto width also records `box_device_extra_w`
    (`round(k*right) - round(k*left) - k*w`). Paint now applies `device-extra-width` to
    any non-text box, not only form controls.
  Whole-px margins take the old path unchanged.
- **Open:**
  - flex, grid and float margins still use whole px;
  - the gpu_web adapter's `LayoutLength` holds only whole px or whole percent, so the
    fraction is not passed to it (the milli fields are in the layout hash).
- **Pinned by `fractional_horizontal_margin_chrome159_spec`:** 10 cases, base 0/10, head
  10/10. The page with text (AC-7) keeps the k=1 raster route covered alongside the
  all-solid GPU-paint route. `layout_renderer_value_parsers_spec` now pins the new
  helpers.
- **Catalogs** at 1x and 4x are byte-identical to base, 16/16 PPMs (no catalog page has
  a fractional horizontal margin). Matrix: 79.
- **Perf**, css-layout, 6 alternated rounds on seed1126b, wall medians base/head (busy host, rounds 3-6 noisy):
  - k=1: 4094 / 4160 ms;
  - k=4: 3841 / 3778 ms;
  - RSS medians: k=1 2.36 / 2.36 GB (5 rounds at load < 8, head first on odd rounds, one warmup per side; a noisy first run read 2.32 / 2.41), k=4 2.34 / 2.33 GB.

## 2026-11-26 — devanagari_render_k4 AC-3/4/6/7 are glyph raster

- **Rule out position first.** Dump the draw IR text command (`glyph_run.glyph_ids`,
  `xs`, `ys` and the `device-glyph-xs` prop) and compare it with Chrome's
  `--print-to-pdf` glyph table. Then check that the baseline edge row (the
  row below the last solid one) matches. If both match, the remaining
  one-row edges are raster.
- **Trap: a row of exactly 192 at k=4 is one of four vertical samples.** The
  gray path above 48 px is a 4x4 kernel (16 levels). Chrome's analytic
  coverage of about 0.2 gives 202-206 there, so the spec's < 200 ink rule
  flips on a coverage difference of less than 0.05.
- **Trap: an edge 0.4-0.7 px higher in Chrome** with an equal baseline is
  y-hinting (slight autohint) that Simple's unhinted gray path does not do. It
  is not a layout `device_dy` problem.
- **Ownership:** the gray path above 48 px is excluded by the lcdround claim,
  so file a HANDOFF in the claims file rather than leaving it implied.
## 2026-11-26 — union line box for inline-element text and mixed-script text nodes (span-linebox lane)

- **An inline element holds every face its text uses.** `Hx <span lang=ar>مرحبا</span>`
  under `line-height: normal` has the same 34 px line (k=4: 135) and baseline 22
  as a bare Arabic block. `inline_box_shifted_ascent/descent` (and the `_device`
  twins) now take the union strut of a direct `#text` child whose style carries
  `used_face_units` (`style_used_face_line(st, 1).len() == 2`). Check
  `used_face_units.len() > 0` first: every Latin #text goes through that loop.
- **The span background is still its own content area** (17 px, k=1 38..54) inside
  the 34 px line. The inline clamp in layout_engine also accepts a box as tall as
  `inline_element_union_text_line_h`, so the span is not treated as wrapped.
- **Mixed text node in a `lang=en` page** (`Hx مرحبا`): Chrome falls back per script
  to Noto Sans Arabic. Simple picked the bundled face by `lang` (Noto Sans SC), could
  not shape the run, and returned `font-shaping-unavailable`. Now
  `_resolved_font_script_language` (font_renderer) hands an Arabic (Devanagari) run
  the `ar` (`hi`) face when the page language is written in another script, `und`
  included, before the candidate lookup. Trap: a "retry after failure" version gave
  the same pixels but paid a cold 2.6 s Noto Sans SC load first (the front cache made
  repeats free, so a per-call cache would not have helped). Choose the face up front.
- **Devanagari under `line-height:40px`** is NOT a line-box bug: the ink bottom
  matches Chrome at k=1 (145) and k=4 (585), and the top AA row is off by one in
  opposite directions. Interior coverage rows match the normal-line-height block
  shifted by 66 rows on both sides; that block has the same extra top row at 63, outside
  its own background, so a per-block ink probe misses it. It is raster phase, pinned as AC-10/AC-11 in the in-development
  `glyph_vertical_raster_phase_chrome159_spec.spl` (raster lane).
- k=4 span backgrounds use Chrome's device content area (green since #11895, see the
  2026-11-26 span device content area section). Pinned by
  `inline_element_used_font_line_box_chrome159_spec.spl` (5/5 head, 0/5 base).
- Perf (k=4, 3 alternated rounds, seed1126b, interpreter): intl / stack / html flat, md5
  equal. The span page wall is 26.00 -> 25.97 s (doc 22531 -> 23580 ms because the run is
  now shaped, paint 2366 -> 1327 ms) and RSS 1958 -> 1125 MB, because the Noto Sans SC face
  is never loaded for an Arabic run.

## 2026-11-26 — span background at device scale (span device content area lane)

- `inline_box_device_content_area_chrome159_spec.spl` is green on origin `269d1b561bb`
  with no code change: the lineheight3 lane (#11895) made k=4 span backgrounds the
  device content area (Liberation Sans 64 px: 58 + 14 = 72 rows from the device
  baseline). Chrome 159: Arabic span 150..221, Devanagari 256..327, Latin
  `Hx <span>Hxgl</span>` 121..192 (now AC-2). Tag removed.
- Trap: check an in-development spec on current origin before starting a fix lane;
  a neighbouring lane can close it.
## 2026-11-24 — small rect fills: per-call cost in backend_software (8x4: 140 -> ~62 us opaque, 243 -> ~70 us translucent)

- **Measure inside a function, never in a top-level `if true:` block.** A call made from top-level script code cost 20-40 us in the interpreter; the same call from inside a `fn` cost ~3 us (method) / ~12 us (cross-module). Top-level probes overstate every call by ~10x.
- **What a small fill cost (interpreter, cpu_simd, 3600x3040):** an interpreted call is ~3-4 us and a statement ~0.5-1 us, so the cost is the NUMBER of calls, not array copies (take/write/restore of the surface is ~2 us).
  - Opaque 8x4 (~140 us): `span_batch_new` + `span_batch_push` + `simd_span_batch_execute` built an 8 px `[colour; 8]` span for ~68 us; per-row hit counters ~4 us a row; one `mark_span_dirty` call per tile row ~10 us; `color_a` cross-module ~4 us.
  - Translucent 8x4 (~240 us): `sw_hline_blend` per ROW, ~60 us each (`_clip_span`, `native_pixel_rows_enabled`, `sw_span_scratch`, the extern, `sw_buf_write_span`, `mark_span_dirty`). The extern itself is ~1 us.
- **Fix (`backend_software.spl`, byte-identical by construction):**
  - `sw_fill_rect_rows` keeps the last kernel-filled span (`_fill_memo_span`, `_fill_memo_lookups`) and reuses it for the same (colour, count): both providers write `[colour; count]`. `fill_hits` still advance once per row and `simd_batch_hits` by the recorded lookup count per row. `kernel_table.lookups` advances only on a real dispatch.
  - A translucent `draw_rect_filled` (mask off, SIMD spans on) clips x once and calls `_sw_blend_const_rect_rows`: rows are gathered into one scratch (at most `SW_FILL_CONTIGUOUS_CHUNK_PIXELS`), blended by ONE `rt_engine2d_simd_blend_const_span_u32` call (a per-pixel kernel), and written back. `alpha_hits` still advance once per row. `SoftwareBackend.draw_rect_blend` routes there.
  - Dirty tiles are marked per touched tile inline (same set as `mark_span_dirty` per tile row). `has_alpha` is `color < 0xFF000000u32`.
- **Pinned by** `test/01_unit/lib/gc_async_mut/gpu/engine2d/backend_software_small_fill_cost_spec.spl`: frame hash, dirty-tile hash and fill/alpha hit counts (cpu_simd and software give the same hash) including a repeated same-colour run (the memo-hit path), plus same-process RELATIVE timing (a repeated opaque fill <= 0.8x an alternating one, a translucent rect <= 0.6x its 4 rows; head 0.47x / 0.31x, base 1.0x / 1.09x). Absolute us budgets flake on the shared box.
- **Not changed, side finding:** `Engine2D.draw_rect_blend` on the CPU lane goes through `emu_draw_rect_blend`; before the rect-only readback change it cost ~21 ms per 1x1 call at 4x (whole-frame `read_pixels`). `_engine2d_draw_ir_path_fill` calls it for every edge pixel. Re-measure it after the rect-only readback change.
- **Open:** each fill still pays ~4 us a row for `record_simd_fill_hit`/`record_simd_alpha_hit` (a bulk counter needs a new public API), plus Engine2D dispatch ~12 us (the `if val Some(...)` backend chain plus `_vulkan_primitive_target()`).
## 2026-11-26 — catalog triage + hidden scrollbars (`work/webrender-catalog-triage-20261126`)

- **Triage tooling.** A clustering probe over `<page>.chrome.png` vs
  `<page>.simple.ppm` (8 CSS px cells, 8-neighbour components, per-region
  Simple-extra / Simple-missing ink) separates three signatures. Sparse dots on
  glyph edges are glyph raster (lcdround / gray-raster lanes). A full red/blue
  outline pair along a text line is a pen-x shift, which is layout/shaping. A
  solid block is a box/paint feature.
- **Largest unowned region: the css-layout `.scroll` scrollbar.** Every
  Chrome-vs-Simple harness captures Chrome with `--hide-scrollbars`. Measured on
  Chrome 159, that flag paints no track/thumb AND reserves no 15 px gutter: the
  content keeps its full width, the same as `scrollbar-width:none`. Simple
  painted a 15 x 88 px scrollbar: 1350 of 6952 mismatching px at k=1 and 21525
  of 52352 at k=4.
- **Fix.**
  - `scrollbar-width:none` now also skips the block-layout gutter
    (`layout_engine` `scrollbar_gutter`) and the k=1 raster scrollbar pass
    (`paint_raster`). Draw IR already honoured it.
  - `SIMPLE_WEB_HIDE_SCROLLBARS=1` (`web_hide_scrollbars_enabled`, read in
    `_normalize_final_overflow_axes` for non-visible overflow only) makes every
    scrollport `scrollbar-width:none`.
  - `check-chrome-catalog-pixel-diff.shs` sets it on the Simple side. The
    default is unchanged; the AC-5 guard checks that it still has the 15 px
    gutter and scrollbar.
  - Spec: `overflow_scrollbar_hidden_chrome159_spec.spl`.
- **Catalog:** css-layout 1.01 -> 0.82 (k=1) and 0.47 -> 0.28 (k=4). No other
  page moved. Both baseline rows were lowered.
- **Follow-up (not done):** the other `--hide-scrollbars` parity specs
  (`test/02_integration/rendering/chrome_vs_simple_*`) do not set the env yet.
- **Next unowned class:** 4x pen-x drift along the first line of the inventory
  rows (`— partial; values=...`) and in `<code>`/monospace runs
  (`Tab, ArrowR...`). It shows full outline pairs while the second line shows
  only raster dots, so it is a pen/advance issue and not raster.
- **Review fixes (same lane).**
  - `_web_document_cache_key` names `SIMPLE_WEB_HIDE_SCROLLBARS`. Without it a
    hidden-scrollbar frame was served from the default frame's cache entry;
    AC-6/8/9 fail on the old key.
  - `_tile_paint_ops` pass 5 skips `scrollbar_width_none`.
  - The env is read once per style pass.
  - Negative ACs cover `overflow:hidden`, `visible` and `scroll`, an `auto` child
    of a `scrollbar-width:none` parent (not inherited), and `none` with no
    overflow.
  - The vulkan 4K css-layout row went 0.41 -> 0.39 (baseline 2.09 -> 0.39).

## 2026-11-26 — k=4 mid-line run start on the quarter device px (`work/webrender-4x-pen-x-20261126`)

- **Symptom:** at 4x the first line of every catalog inventory row
  (`<code>align-content</code> — partial; ...`) and the html `<kbd>` sample
  showed full red/blue outline pairs. Best whole-device-px alignment was (0,0),
  so the shift was sub-device-px.
- **Diagnosis:** a red marker centroid after N glyphs (`redx` probe) showed that
  glyphs INSIDE a run matched Chrome to 5 milli-px; only a run that starts
  mid-line was off. Chrome on Linux turns on subpixel positioning above DSF 1
  and starts such a run on the quarter device px of its exact pen. The device
  pass (`draw_ir_device_scale.spl` `_dir_scale_command`) folded
  `round(k x pen-origin-milli)` into x and dropped the rest, so every such run
  started on a whole device px.
- **Fix:** keep the sub-device-px rest as `pen-origin-milli` in DEVICE milli-px.
  The stager's `_lcd_apply_pen_phases` (gray cells above 48 px) then takes the
  quarter phase from origin + exact pen. Spec:
  `inline_run_start_quarter_phase_k4_chrome159_spec.spl`.
- **4x catalog** (one run, base 909d71684e9 with the hidden-scrollbar fix):

  | page | before | after |
  |---|---|---|
  | overview | 0.21 | 0.07 |
  | html | 0.28 | 0.10 |
  | css-layout | 0.28 | 0.18 |
  | css-paint | 0.29 | 0.14 |
  | forms-media | 0.43 | 0.27 |
  | animation | 0.31 | 0.14 |
  | evidence | 0.10 | 0.03 |
  | tab-bar | 0.16 | 0.13 |

  The 1x catalog is unchanged.
- **Scope of the pin:** only k=4 gray cells (glyphs above 48 device px) are
  pinned by the spec. An LCD-size run at k=2 still goes through the
  device-milli rest, but `_lcd_apply_pen_phases` can decline the phase there.
  That case has no Chrome oracle yet.
- **Known limit (follow-up):** exact device quarter TIES. RUN n=4 (174.375) and
  n=12 (459.125) miss by one quarter because `pen_origin_milli` sums
  milli-rounded advances (43.592 vs exact 43.59375), and Chrome rounds the
  exact float up. Snapping to LayoutUnits does not help: DejaVu Sans Mono
  `x<code>Tab</code>` sits on a half LayoutUnit (2361.5/64) and Chrome uses the
  float there. The real fix is exact font-unit pen origins in layout.
## 2026-11-26 — paint-region: 1x disc list markers use Chrome's measured coverage

- **Survey (1x, origin 113d9f09559, 20 px tiles).** css-paint has 6,498 mismatched px and forms-media 5,749. Almost all of it is text raster (owned by lcdround and gray-raster). The regions that are not text:

  | region | page | px |
  |---|---|---|
  | `disc` bullets (5x5) | every inventory, ~7-14 per bullet | 56 css-paint + 42 forms-media in view |
  | radio ring (13 px) | forms-media | 74 |
  | checkbox ring | forms-media | 25 |
  | table grid, card edges, frame | css-paint | 0 |

  The radio is the biggest single region. The disc is the biggest recurring class, so this lane took the disc.
- **Chrome rule.** At 1x Chrome's disc is Skia's oval. It is fatter on the diagonals than an exact circle, and at odd sides it is heavier at the bottom and right: a 5 px disc has top corners `dd` and bottom corners `c2`.
  - An exact-area circle model, with 4, 8, 16 or 64 sub-scanlines and several sample offsets, still misses about 35 of 126 px across sides 4..7.
  - We painted a rounded square with radius side/2, which is 2 at side 5: 14 of 25 px off per bullet.
- **Fix.** `chrome_disc_spans` in `form_control_chrome.spl` carries Chrome's measured coverage for sides 4..7, which covers 12px..24px faces. It lowers through `_html_draw_ir_chrome_span_commands`, the same span path as the native controls.
  - Other sides keep the rounded box.
  - k > 1 is unchanged.
  - Only Draw IR paints list markers; the staging raster does not.
  - Pinned by `list_disc_marker_device_scale_chrome159_spec` AC-3.
- **Open, unclaimed.** A `ul` with its own 20px or 24px font-size sits 4 or 12 rows higher than Chrome at 1x. The li text moves with the marker, so it is the list block's em margin, not the marker.
- **Known gap (review 2026-11-26).** `Style` only tracks `list_style_none`, so a `square` or `circle` list marker still paints the disc. It did before this change too, as a radius side/2 box; it now gets the disc coverage. Fixing it needs `list-style-type` parsed into `Style`, which touches the decl_apply, declarations and style-copy paths. Not done here.
- **Tables are faithful, not mirrored.** Row 4 of the 7 px table is left-heavy while rows 2 and 5 are right-heavy. That is Chrome's own capture (`3b .. 42`), not a typo. AC-4 pins the 4 px and 7 px discs.

## 2026-11-26 — Vulkan vs CPU parity on the Chrome catalog (lavapipe, seed1126b)

- **Pixels: Vulkan == CPU, byte for byte, on all 8 pages at 1x and 4x.** Before
  the fix 15/16 PPMs were `cmp`-identical and forms-media 4x was killed at
  1132 s; after it, 16/16, so Vulkan-vs-Chrome equals CPU-vs-Chrome: 1x overview
  0.39, html 0.71, css-layout 1.01, css-paint 0.95, forms-media 0.84,
  animation 0.90, evidence 0.32, tab-bar 0.24; 4x 0.16 / 0.22 / 0.47 / 0.29 /
  0.43 / 0.31 / 0.03 / 0.13. Provenance checked, not assumed:
  `readback_source=device_readback`, `font_readback=device_readback`,
  `font_device_executed=true`, `cpu_fallback=false` (probe through
  `simple_web_layout_render_html_readback_engine2d_result`). The 2026-11-14
  "69 px on overview" CPU/Vulkan difference is gone. No Vulkan-only pixel
  divergence existed, so no RenderDoc frame was needed.
- **Perf defect found and fixed: Vulkan `draw_rect_blend` read the whole frame
  back per call.** It flushed (`_flush_for_host_fallback("rect-blend-host-readback")`)
  and ran `emu_draw_rect_blend`, whose `read_pixels_region_raw` is the TRAIT
  DEFAULT on Vulkan — a full device readback + checksum, then a crop. The
  2026-11-24 region-read fix only helped SoftwareBackend. forms-media 1x: 28
  readbacks, 126 s of which the timed buckets covered 16 s; 4x did not finish
  in 1132 s. Now unmasked translucent rects go to `draw_rect_filled`'s
  alpha<255 lane (device `SRC_OVER_SOLID`); masked ones keep the host path (the
  native composite has no mask plane). forms-media 1x 125.9 -> 26.7 s, 4x
  DNF -> 133 s (interpreter, the gate's mode); frames unchanged. A non-mask
  native decline now goes through the image-blend fallback and so sets the
  sticky `cpu_fallback` provenance, which the old path did not. Spec: `backend_vulkan_blend_cpu_parity_spec.spl`
  ("Vulkan draw_rect_blend composites on the device", 4 flushes -> 0).
- **A/B (interpreter, Vulkan, 1x, median of rounds 2-4, alternating):** forms-media
  147.0 -> 30.1 s; css-paint 33.1 -> 33.9 s (0 calls into the changed path, so
  noise: pairs +0.8 / -11.3 / +0.5 s); RSS flat ~1.09 GB. CPU JIT 4x flat
  (forms-media 3.98 / 3.98 s, css-paint 3.96 / 3.92 s), frames identical.
- **Pre-existing, not this change:** `backend_vulkan_mask_plane_spec` fails 25/26
  ("preserves thick-run alpha overlap ...") identically on base `b53118edcfc`.
- **Find it again:** `SIMPLE_VK_ORDER_TRACE=1 SIMPLE_VK_TIMING=1` on the page
  driver; a `vk-timing` table that sums far below the wall plus repeated
  `flush site=_flush_for_host_fallback:*` / `readback-entry` lines = a host
  fallback reading back the frame.
- **Remaining Vulkan cost (not fixed):** `font_atlas_pack_u32_to_u8` is 14-19 s
  per 1x page under the interpreter (the gate runs `SIMPLE_EXECUTION_MODE=interpreter`);
  `SIMPLE_VK_FONT_UPLOAD=u32` is the existing opt-in that removes it.
- **seed1126b Vulkan is interpreter-only:** under `SIMPLE_EXECUTION_MODE=jit`
  strict mode refuses ("simple_runtime was compiled without" Vulkan) -- a JIT
  timing that looks 30x faster rendered nothing. Read `backend_reported=` and rc.
- **Gate traps:** this aarch64 host needs `CHROME_NO_SANDBOX=1` (Chrome aborts
  and the gate reports "viewport probe returned no inner height"); the gate does
  not record RSS — wrap `SIMPLE_BIN` with `/usr/bin/time -a -o LOG -f "%e %M %C"`.

## 2026-11-26 — parity specs never found Chrome off the default paths (`work/webrender-parity-wmaqua-20261126`)

- **Symptom:** `wm_aqua_chrome_vs_pure_simple_parity` panicked with
  `array index out of bounds: index is 16020 but length is 0`. 16020 is
  `(20,20)` on 800 px, the first `_pixel_at` in `_assert_aqua_theme_pixels("chrome", ...)`,
  so the empty buffer was the CHROME capture, not a Simple frame.
- **Cause:** `compare_view_find_browser("")` (`src/lib/nogc_sync_mut/ui/compare_view_host.spl`)
  only tried four fixed install paths. This host's Chrome is Playwright's
  Chromium, so it returned `""` and `process_run("")` gave `code=-1` with no
  stderr. `expect` does not stop an `it`, so the spec went on to index the empty frame.
  The same lookup made `complex_layered_interactive` fail at
  `expect(browser_bin != "")` and made `text_orientation_layout_parity` pass
  vacuously through `[parity-skip]`. **No `chrome_vs_simple_*` spec had
  compared against Chrome on this host before this fix.**
- **Fix:** look up `SIMPLE_COMPARE_VIEW_BROWSER`, then `CHROME_BIN` (the
  catalog gate's name), each only when the file exists, before the install
  paths. An explicit argument still wins. `wm_aqua` now `fail()`s with the
  reason and returns, instead of panicking.
- **Result with Chrome found** (with and without the #11963 scrollbar wiring,
  identical): wm_aqua 2/2, complex_layered 2/2, text_orientation 3/3,
  examples 7/8 (the hero-centring geometry, fixed in its own lane).

## 2026-11-26 — a line-end space hangs on centred / right-aligned lines (`work/webrender-parity-examples-20261126`)

- **Symptom:** `chrome_vs_simple_web_examples_parity` failed "centered hero
  buttons": on `examples/06_io/ui/sample_page.html` the button group started at
  x=252, Chrome 159 at 254 (group midpoint 397 vs 400).
- **Diagnosis:** neither the inline-block gap nor the button width. The newline
  after the last `</a>` is a whitespace-only `#text` run, and it handed its
  space to the pen, so the centred line measured 296 px instead of Chrome's 292.
  Fixtures: `ib` + space centred 148 (Chrome 150), right 296 (300); a text
  run's own trailing space (`<b>Hello </b>`) was already right.
- **Fix:** `align_inline_line_horizontal`
  (`simple_web_html_layout_renderer_layout_engine.spl`) hangs the whitespace-only
  runs at a ltr centre/right line end too, via `inline_line_end_space_px(...,
  ws_runs_only: true)`. The rtl right case keeps the text-edge term. Spec:
  `inline_line_end_space_align_chrome159_spec.spl`.
- **Known limits:** a right-aligned trailing space after a TEXT element ends
  1 px short (pen milli carry: 39.12 + 4.45 -> 44 charges 5, the hang returns
  4); a space collapsing across an EMPTY inline (`ib <span></span> `) still
  counts once. Matrix 79/979 and the 1x catalog equal base.

## 2026-11-26 — radio/checkbox 1x: no author box under a checkable; Chrome's checked coverage

- **Chrome rule.** Chrome 159 paints a checkbox or radio from its native parts only. The catalog's `padding:8px; border:1px solid #94a3b8; border-radius:5px` on `input` changes nothing: plain and styled controls are pixel-identical at k=1 and k=4.
  - We painted the author border and background under the parts. The forms-media radio was 48 px off at 1x; the styled radio was 336 px off at 4x.
  - The checkbox's square border hid under the fill and ring, so it was 0 px off there.
- **Fix, box.** Both lanes now skip the author box for `input[type=checkbox|radio]` when not in widget mode:
  - Draw IR: `_html_draw_ir_widget_suppressed_box(..., true, false)`, the same call as the native frame.
  - Staging raster: `paint_bg` and `paint_border` gain `not checkable`.
- **Fix, checked parts.** At k=1, the checked 13 px controls use Chrome's measured coverage. The tables were derived from the spec's `CB_ON_REF` and `RD_ON_REF`: the red channel of the #0075ff accent over white.
  - Checkbox: a fill grid, where only the corners are partial, and a mark grid painted over it.
  - Radio: one ring-plus-dot grid over the white fill. Its ring rows equal the existing unchecked hairline table, so only the dot was off.
  - Skia's small stroke and dot are bolder than the 8x8-supersampled exact area, which explains the old 25 and 26 px.
  - Disabled controls, other sizes and k>1 keep the vector shapes.
- **Pins.** `form_control_paint_chrome159_spec`:
  - AC-2 now requires 0 px off (was < 26 and < 27).
  - AC-12 checks the styled controls against Chrome at k=1.
  - AC-13 checks that the styled controls equal the plain ones at k=4.

## 2026-11-26 — checkable author-box skip: every raster pass, outline kept, `appearance:none` kept

- **Trap: the raster has four box passes.** These are normal flow (pass 1), relative-root (pass 2), abspos z<=0 and positive z.
  - A rule added to `paint_bg`/`paint_border` in pass 1 alone misses every control under a `position:relative` or `z-index` ancestor.
  - The shared predicate is now `checkable_author_box_hidden(nd, st)` in `paint_raster.spl`. All four passes, the raster checkable parts and the Draw IR twin (`_html_draw_ir_commands`) call it.
- **Trap: `_html_draw_ir_widget_suppressed_box(cmd, true, _)` also zeroes outline and box-shadow.** The outline phase reads that suppressed command, so a focus ring was lost in Draw IR only.
  - Checkables now zero just the background (`whole_box=false`) plus the four border widths (`_html_draw_ir_border_zeroed`).
- **`appearance:none`.** `Style.appearance_none` is set after the cascade for `input`. It comes from `_appearance_none_authored` in `core.spl`, which takes the winning `appearance` or `-webkit-appearance` value.
  - Such a checkbox keeps its author box and draws no native parts, as in Chrome: the 30x16 toggle pill is 336 px in both paths.
  - Drawing the native parts on it was a pre-existing bug, fixed in the same predicate.
- **Pins.** `form_control_paint_chrome159_spec` AC-14 (positioned ancestors, Draw IR == raster), AC-15 (outline = Chrome's 152 px in both paths) and AC-16 (pill, no #767676 part).
- **Open (not fixed):**
  - A checkable inside an inline `label`/`span` wrapper sits 3 px lower than Chrome: y=13 vs 10.
  - The raster's 8 px-radius rounded box differs from Draw IR by 44 px, the same on a plain `span`.
## 2026-11-26 — UA `margin-block: 1em` resolves against the element's own font-size

- **Symptom.** A `ul` with its own `font-size:20px` sat 4 rows higher than Chrome at 1x, and a `24px` one sat 12 rows higher. The error accumulates through margin collapsing between adjacent lists.
- **Cause.** `tag_defaults` writes a fixed 16 px block margin for p, pre, ul, ol, menu, dl, blockquote and figure. It also runs before the author cascade, so neither an inherited nor an own font-size reached the margin.
- **Chrome 159 measurements at 1x, after a 24 px spacer:**

  | Element | Chrome top y |
  |---|---|
  | `ul` at 13px | 37 |
  | `ul` at 20px | 44 |
  | `ul` at 24px | 48 |
  | `p` at 20px | 44 |
  | `ol` inheriting 20px | 44 |

  The block after a 24px `ul` is at 108 (48 + 36 + 24).
- **Fix.** After the whole cascade, `_ua_em_block_margin` (`core.spl`) sets each block margin to the final `font_size`, plus `font_size_milli` when the size is fractional.
  - It applies only when no origin declares `margin`, `margin-block`, `margin-top`/`margin-block-start` or `margin-bottom`/`margin-block-end`.
  - It is skipped for a nested list, which `nested_list_ua` already zeroes.
- **Pins.** `nested_list_container_ua_margin_spec` AC-9..AC-12. AC-12 is the control: an authored `margin-top:16px` stays 16.
- **Open:**
  - Vertical writing modes still write top/bottom (marked `# ponytail:`).
  - The heading margins (0.67em etc.) have the same fixed-at-UA-size shape, so `h1{font-size:20px}` keeps a 21 px margin. Not measured yet.
## 2026-11-26 — fractional margins in flex, grid and float items (frac-margin-flex lane)

**Spec:** `test/01_unit/browser_engine/fractional_margin_flex_grid_float_chrome159_spec.spl`
(1/15 on base `329e5ea3b3c`, 15/15 on head). 27 Chrome 159 cases at k=1 and k=4:
row flex (`10%`, `0.4em`, a sibling's margin-right, two accumulating margins,
flex-grow / flex-end / center free space, row-reverse, nested in a `10%` block),
column flex (explicit width, stretched auto width, center, flex-end), a grid item in a
template column, left / right / two left floats, an auto-width text float; guards for
rows where something else takes the free space (`flex:1`, `margin-left:auto`,
`space-between`, a definite-basis grower), a whole-px float pair in a new BFC, a
stretched templated grid item and opposite-signed fractions.

**Root cause.** The block-child path (2026-11-25 section) was the only one that read
`margin_*_milli`. Flex, grid and float placed items at whole-px margins, so `10%` of
205 px (20.5) painted from 60 (Chrome 61) and `0.4em` (6.390625) from device 184 at
k=4 (Chrome 186). The row-flex pen `frac_adj_milli` snapped only in CSS px and
recorded no device column.

**Fix (all in `layout_engine.spl`, every new record gated on a non-zero fraction):**
- `margin_l_err_milli` / `margin_r_err_milli`: the milli-px `resolve_horizontal_margin` drops.
- Row flex: the measuring loop sums the dropped fractions (`margin_err_total`); the pen
  starts at the container's `box_line_start_err_at(i)`. Whatever takes the free space
  gives the total back: an end / center offset (center by half), every grower its
  flex-grow weighted share (through `item_frac_delta_milli`), auto margins evenly. The
  item moves to its device column through `box_x_snap`. Gated on ANY fraction
  (`margin_has_frac`), not the sum, so opposite-signed fractions cannot switch it off;
  space-* and shrinking rows keep whole px. Invariant: the last item's right edge plus
  its margin lands on the content edge at k=1 and k=4. Row-reverse snaps the reflected edge
  `2*err0 - pen - width_frac + ml_err - mr_err` (physical margins are not swapped).
- Column flex, grid items: exact left edge per alignment through `box_x_snap`; a stretched
  auto-width item also snaps its right edge and records `box_device_extra_w`.
- Floats: `box_x_snap` on the margin fraction; `g_float_frac_i` / `g_float_frac_err`
  remember the last left float's exact right edge (rewritten for every left float, 0
  when whole, cleared by `float_ctx_truncate`) so the next left float against it starts
  from 92.78, not 92. A first version recorded only fractional floats and kept the index
  across truncation, so a later float at a reused index could inherit a stale fraction.

**Traps.**
- `1.5em` at 16 px is a whole 24 px: a "fractional em" fixture needs `0.4em` / `1.3em`.
- A template-less `display:grid` already matched Chrome on base; only a templated grid
  reaches the grid-item path.
- `free -g` "free" is not the memory gate: `memwait.shs` reads the available column.

**Open (ponytail):** space-between / -around / -evenly and shrinking rows keep whole-px
margins; multi-line (wrap) rows and the shrink-to-fit / intrinsic measuring passes still
use whole-px margins; row-reverse moves only the left edge; float_ctx keeps whole px
(one left float remembered, right floats not).

**Gates (seed1126b):** 16 specs green; matrix 79; catalogs 1x worst 1.01, 4x worst 0.47,
byte-identical to base 16/16 (no catalog page has a fractional flex/grid/float margin).
**Perf** (css-layout, seed1126b, load < 8, warmups discarded), medians base / head:
- 6 alternated rounds: k=1 2967 / 2916 ms, RSS 2.39 / 2.38 GB; k=4 3084 / 2998 ms.
- k=4 RSS is bimodal on both sides (about 2.31 or 2.49 GB per run): the 6-round
  medians read 2.33 / 2.40, so it was rerun with 7 rounds, head first on odd
  rounds: 2.43 / 2.38 GB, 3138 / 3140 ms. The new paths are integer arithmetic only.
Perf above was measured on the first fix (`c0dd41e24dd`); the follow-up only adds
per-row booleans and gated per-item integer shares, so it was not rerun. Gates and
both catalogs were rerun on the follow-up: unchanged, still byte-identical 16/16.

### 2026-11-26 — second review of frac-margin-flex (worse-than-base cases inside fractional rows)

Spec now 21 ACs (16/21 on `374b401e7ed`, 21/21 after):
- **Exact overflow:** the gate used whole-px free space while the exact margins are larger
  (two `width:88px; margin:0 3.3%` items end at 202.6 of 200; flex-end with 1px whole and
  -0.2px exact free space started left of ix). The row now needs
  `main_free_space*1000 >= margin_err_total`, else base output. Chrome shrinks these
  items (147..232 vs base 146..233); still open.
- `safe-center` / `unsafe-center` give the fraction back like `center` (the parser
  normalises `safe center` to `safe-center`, as `row_flex_distribution` matches).
- A grower's give-back never cuts below its min-width floor (`w_floor_px`); measured red
  at 346..544 (Chrome 346..545).
- A row-reverse grower snaps both edges (`rev_right`); `frac_snapped` keeps the forward
  pen on the whole width.
- `box_x_snap_clear` before each gated path (only where the style has a fraction), so a
  second layout pass at another width cannot reuse a stale dx / line-start error / width.
- **Found by the byte-identity AC:** `_decl_horizontal_margin_px` read em through a
  one-decimal parse, so `0.375em` was 4px and `0.625em` 9px (Chrome 6 / 10). The whole px
  now comes from the same exact parse as `margin_*_milli`. Trap: a fixture of `0.4em`
  hides this (one decimal is enough there).

Gates (seed1126b): 16 specs green, matrix 79, catalogs 1x worst 1.01 / 4x worst 0.47,
byte-identical to base 16/16. Perf css-layout (load < 8, warmups discarded), base / head:
6 rounds k=1 3126 / 3207 ms, k=4 3190 / 3209 ms; RSS k=1 read 2.41 / 2.48 GB (per-run
spread 2.30..2.59 on both sides), rerun 7 rounds head-first-on-odd: 2.359 / 2.375 GB
(+0.7%), 3026 / 3057 ms.
## 2026-11-24 — 1x LCD round glyphs: Skia analytic AA scan converter (lcdround lane)

- **Root cause.** Chrome 159 rasterises a hinted LCD glyph by scaling its path 4x in x
  into an A8 mask of width 4W-8 (`x' = 4(x*scale + phase) - 4(x0+1)`) and filling it with
  `SkScan_AAAPath` (analytic AA, 16.16 fixed point, quarter-row strips, per-strip alpha
  truncation, real-blitter writes for whole rows, saturating SafeRLE runs for partial
  rows). The engine used an exact-area float accumulator over the same chords: straight
  stems matched, every curved glyph was a step heavy at the crest. Measured on 16 px Sans:
  328 mismatching px with the engine, 117 with the same outline through real Skia (the
  residual is the hinter: 46 with FreeType's light autohint outline through Skia).
- **Fix.** `src/lib/common/encoding/sfnt_glyf.spl` section "Skia analytic AA LCD mask":
  a port of setLine/setQuadratic (quick inverse `4194304/x`), chopQuadAtYExtrema,
  combineVertical, the non-convex walker (SafeRLE, or the mask plane when
  `irw<=32 && align4(irw)*irh<=1024`), the convex walker and `blitFatAntiRect`. All
  float steps go through f32 (`((v as f32) as f64)`). Byte-exact against libskia on
  Sans 16, Serif 12/13.333, Mono 11, Bold 44, all four quarter phases.
- **Phase shift-invariance.** mask(q) == mask(0) shifted by `q - 4(x0_q - x0_0)` samples
  (verified on 1320 glyph-phase cases). `_lcd_aaa_phase0` memoises the phase-0 mask per
  outline; `sfnt_lcd_outline_raster` reads the mask row in place (rows padded by 16 zero
  samples each side) through the pack4xHToMask FIR. Gray path untouched (hash identical).
- **Interpreter cost trap.** In the interpreter a statement / array index costs ~0.5 us
  and a call ~2.4 us, so the walker had to be inlined (put/span/update_quad/f32 casts)
  to keep `engine_lcd_text_paint_small_spec` under its 4.6 s budget: 3.10 s -> 1.74 s
  for 248 glyph-phases; spec 4.24-4.27 s at load 2 (4 runs, base 3.5 s), 4.5 s at load 17,
  and it failed the budget once inside the lane-gates run (load ~19).
- **Hinter residual (AC-1), fixed.** FreeType's light autohint merges same-direction
  segments closer than `min(stdw/5, 16/64 px)` into one EDGE at the position of the first
  segment in outline order (`af_latin_hints_compute_edges`): an `r`/`n` arch crest on the
  x-height overshoot joins the flat stem top on the x-height reference. `_hstem_knots` now
  builds the same edges (`reps`), pairs stems through them, and pins a merged segment's own
  points with spike knots. `fractional_glyph_raster_chrome159_spec` AC-1 back to 2/2.
- **Devanagari: font-level gate.** FreeType hints Noto Sans Devanagari in its `deva_dflt`
  style (blue zones 896 / 622 headline / 0 / -268, x-height scale 1.02400 -> 1.02882); for
  gid 34 (u-matra) its edges carry no blue edge and the stem lands at -2.92/-4.08, while
  the Latin-only hinter puts the bottom at -4.19, so the AAA mask inks one row below Chrome.
  The exact-area mask stayed under the ink threshold there. A font that maps U+0915 keeps
  the exact-area mask (`slo_area`, `_lcd_area_font`, memoised per font: an uncached cmap
  lookup costs ~3.5 ms per outline). The cmap lookup only runs when OS/2 `ulUnicodeRange1`
  bit 15 (Devanagari) is set; Liberation and DejaVu skip it. Upgrade path: deva-style knots, then drop the gate.
  `devanagari_mark_position_chrome159_spec` (in-development) 8/9 = base 8/9 (AC-9 fails on
  both).
- **Mask memo key.** `_lcd_aaa_phase0` is keyed by `slo_key` (font identity as in the hint
  cache, glyph id, size, x size, gray): the old content key looped over every command and
  formatted eight floats per raster call.
- **Numbers (2026-11-26, base 44e0bdc201f, seed fb80903917d6 both sides).** Lane specs
  equal base, `lcd_round_glyph_aaa_chrome159_spec` 4/4 (absent on base), combo matrix 79
  mismatching both sides. 1x catalog base -> head: overview 0.39 -> 0.24, html 0.71 -> 0.38,
  css-layout 1.01 -> 0.63, css-paint 0.95 -> 0.45, forms-media 0.84 -> 0.41, animation
  0.90 -> 0.42, evidence 0.32 -> 0.18, tab-bar 0.24 -> 0.23. 4x catalog passes at or under
  every baseline row (gray path). Perf (interpreter, 1x, 6 alternated pairs, load 5-12,
  medians): forms-media 7561 -> 7815 ms (+2.2 % wall, +2.3 % CPU; pairs -0.2..+4.0),
  css-layout +1.9 % (clean pairs -0.7..+1.9); RSS flat (866 -> 868 MB). Pipe bench (186
  outlines, 372 rasters): outline 1.136 -> 1.19 s, raster 1.348 -> 1.414 s.
- **Perf pass (same day, byte-identical: 8/8 page PPMs, pipe hash, gates, both catalogs).**
  The stem width `stdw` was looked up through an uncached cmap on every hint-cache miss
  (~3.5 ms per font+size); it is now memoised per font (`_lcd_stdw`). Walker: edge-build
  helpers inlined into `_aaa_push_line` / `_aaa_set_quad`, a dedicated mask-plane block in
  `_aaa_trap_row`, the raster scan limited to the path sample bounds, the bbox via native
  `min`/`max`. After: forms-media +1.33 % wall (+1.39 % CPU), css-layout +1.12 % (+1.14 %),
  8 alternated pairs after a discarded warmup, load <= 6; RSS 867 -> 871 MB. Pipe raster
  1.414 -> 1.33 s (base 1.348). Tried, no gain, not kept: a no-merge fast path in
  `_hstem_knots`, hoisting `val`s to `var`s, `Array.fill_span` for blitFull, a glyph-id memo.
- **Open.** `engine_lcd_text_paint_small_spec` passes
  its 4.6 s budget on a quiet host and failed it once under load 20+.

## 2026-11-26 — seed: packed arrays no longer expanded by slices / read-only extern args

- **Cause of the u32 font-upload RSS (+6..18%):** `ArrayData` stores big
  in-domain word arrays PACKED (`Vec<u32>`), but its `Deref` builds and KEEPS a
  boxed `Vec<Value>` view (~80 B/element). `a[i:j]` (`slice_collection(&arr)`)
  and the gpu extern readers `strict_i64_values` / `strict_owned_bytes`
  (`items.as_slice()`) went through `Deref`, so the first call expanded the
  whole 1M-word atlas: +80 MB peak.
- **Fix (Rust seed):** slice via `slice_collection_by(len, get_value)`; extern
  readers iterate `values_iter()`. Read-only, owned results -- no change for
  externs that mutate or retain an array. Test:
  `compiler/tests/packed_array_extern_and_slice_no_materialize.rs`
  (`ARRAY_MATERIALIZE_ELEMS` delta: 2,097,152 -> exactly 0 for each program,
  and a store + slice after the extern call).
- **Probe (1M words):** extern call +80 MB -> +12.7 MB (the transient
  `Vec<i64>` + bytes); 64K slices +71 -> +4.5 MB. Per-call cost on repeat calls
  rises ~4 ms per 1M words (no cached view any more).
- **Vulkan A/B on the fixed seed (interpreter, 1x, median rounds 2-4, all
  cpu-identical):** u32 RSS now BELOW the byte path -- css-paint -2.0%,
  forms-media -12.6%, html -5.3%, overview -12.6%; wall still ~2x faster
  (load 25-35 during the run, so wall numbers are noisy).
- **Base vs fix seed A/B** (same build command, `--features vulkan`; base =
  touched files at `7035e24b267`, 84,815,608 B; fix = `7c21fdde199`,
  85,201,400 B; interpreter, 1x, rounds 2-4, alternating; frames identical
  across seeds in every config): Vulkan u32 RSS css-paint 1222 -> 1046 MB,
  forms-media 1120 -> 921 MB; Vulkan bytes and CPU RSS flat. CPU time
  (user+sys, medians) CPU css-paint 18.32 -> 18.41 s, forms-media 10.10 ->
  11.87 s (pairs +1.8/+5.4/-4.6 s: noise); Vulkan bytes css-paint 40.31 ->
  38.07 s, forms-media 31.92 -> 31.22 s. Load 15-45 from other sessions, run
  spread up to +-30%, so a 2% wall claim cannot be certified on this host.
- **Still per call:** the extern copies ~8 MB (`Vec<i64>`) + 4 MB (bytes)
  transiently per 1M words; the retained 80 MB view is what is gone.
- **Remaining `Deref` readers** in `interpreter_extern/` (14 sites, 10 files):
  `simd.rs` `unpack_u32_array` / `unpack_u64_array`, `sffi_array.rs:163`,
  `dynamic_sffi.rs`, `arm_loader.rs`, `net_tls_client.rs`,
  `process_owned_v3.rs`, `wsffi.rs`, `sdn.rs`, `file_io.rs`, `torch.rs`.
- **Trap:** `SIMPLE_MEM_TRACE` / `ARRAY_MATERIALIZE_ELEMS` names any other hot
  path that is not packed-aware; a framebuffer-sized count is the signature.
- Pre-existing lib failures, identical on base `7035e24b267`:
  `value::tests::shared_text_unicode_index_and_slice`,
  `object_cache_slice_tests::reused_objects_are_byte_identical_to_a_cold_build_of_the_same_world`.

## 2026-11-26 — fractional-margin follow-ups (frac-margin-flex2 lane)

Three follow-ups to the frac-margin-flex review, each red spec first:

- **Snap records are cleared on every pass.** Row flex, column flex, grid and
  float items called `box_x_snap_clear` only when the current pass was
  fractional, and the block-flow whole-margin branch reset only the line-start
  error (not device dx / extra width). Shrink-to-fit containers (float,
  inline-block, table cell, auto flex item, auto grid track) measure their
  content intrinsically, so the probes never re-laid an item at another width
  in a full `layout()` (same-box re-layouts exist: the beside-float trial, the
  column `natural_first` pass, the grid second pass); `layout_selected` (`contain: layout` relayout) starts
  from the previous layout's tables: an item whose `10%` margin went 20.5px ->
  20px kept device dx -2 at k=4. All five sites now clear unconditionally,
  always BEFORE the item's own layout (the item's self-records, e.g. a
  fractional `width` extra, are written after). Spec:
  `test/01_unit/browser_engine/fractional_margin_stale_snap_record_spec.spl`.
  Trap: a single-column `grid-template-columns:auto` grid item goes through
  the block-flow snap site (line ~4961), not the grid one.
- **Block-flow multi-decimal em margins match Chrome.** The `#11896`
  `_decl_horizontal_margin_px` fix (0.375em -> 6px, 0.25em -> 4px) was checked
  on 9 block rows (0.25/0.375/0.3125/0.15/1.33/2.25+0.75/0.625/13px 0.35/
  -0.625em) at k=1 and k=4: all match Chrome 159 (AC-24 in
  `fractional_margin_flex_grid_float_chrome159_spec.spl`). No catalog page
  carries a multi-decimal em margin.
- **Exact-overflow rows shrink.** When whole-px margins fit but the exact ones
  overflow (two `width:88px; margin:0 3.3%` items in 200px: 202.4px), Chrome
  shrinks definite-size items by the exact deficit, weighted by flex-shrink x
  base width, never below min-content / min-width, and the row has no free
  space left to justify (flex-end / center start at 0). `margin_shrink_row`
  does that through the fractional pen (`shrink_share_milli` lowers
  `item_frac_delta_milli`; the pen drops `justify_start_offset`). Row-reverse
  works through the same give-back. Rows with auto-size, growing or
  auto-margin items keep base output (ponytail). A row whose WHOLE margins
  already overflow (`shrink_deficit > 0`, e.g. 0.4em margins on 88+103px) is
  still the whole-px shrink path: Chrome 570..959 vs head 568..959 at k=4.

Found while probing, not fixed (separate lanes): an `inline-block` holding a
row flex with a `%`-margin item paints the item 1px wide (Chrome 44..79, head
40..40), and a `grid-template-columns:auto 1fr` auto track takes the whole
width when it holds a row flex (head 61..100, Chrome 44..79).

Gates at head 60e24d81a52 (seed1126b, sha256 fb80903917d6d5f5, rebased on
52462c0321e): 30 lane/neighbour specs green except `containment_contain_spec` (b),
which fails identically on base 52462c0321e (Dict demo, unrelated); matrix 77
mismatching (ratchet PASS); catalogs 1x worst 0.44 / 4x worst 0.27, byte-identical
to base 8/8 at both scales. Perf (measured before the shrink review commits, which
touch only exact-overflow rows) css-layout (load
< 8, warmups discarded), base / head medians, 6 alternated rounds: k=1 3566 / 3614
ms, RSS 2.356 / 2.381 GB (+1.1%); k=4 3557 / 3324 ms, RSS 2.379 / 2.426 GB (+2.0%,
per-run spread 2.27..2.52 on both sides); k=4 rerun 7 rounds head-first-on-odd:
3148 / 3235 ms, RSS 2.394 / 2.402 GB (+0.3%). The change allocates nothing new
(lazy tables, scalar locals).

Second pass on the shrink path (review): a shrunk item's content was laid out
at its unshrunk base (a `width:100%` child painted 148..235 vs Chrome 148..232),
and an item at its floor dropped its share instead of handing it on. Floored
items (`flex_zero_basis_floor_w`: min-width, or visible min-content) are now
frozen in a pre-pass over candidate rows only, and the content width is the
snapped width at k=1, the exact width rounded up at k>1 (a filling child ends
1 device px late at k=4: 591..934 vs 591..933, pinned in AC-25). Not covered:
the flex-wrap row path (`fc_wrap` snap records, line ~2956) still has no
unconditional clear.

Third pass (review): the floor freeze is now the CSS Flexbox 9.7 loop, not one
pre-pass. An item whose share would cross its floor freezes AT the floor (a
min-width:87px item of base 88 takes 1px, not 0), and the rest of the deficit
is shared again until no new item freezes (AC-27, SHRINK3). A fractional
`min-width` (87.5px) is still parsed to whole px, so Chrome 186..535 vs head
186..533 at k=4 on that row. The stale-record spec now also covers a
templated-grid item (`tgriditem`, the grid snap site at line ~2441), red when
that clear is conditional.

## 2026-11-26 — measured line-end hang; a space across an empty inline (`work/webrender-parity-lineend-space2-20261126`)

- **Follow-up to #11979.** `inline_line_end_space_px` guessed what the closing
  whitespace-only runs charged: a rounded space (4 px, but the pen carried 5
  after `<b>Hello</b>`: 39.12 + 4.45 -> 44) and a `k == 0` test, while the pen
  charges on `inline_x > inline_start_x`. A line whose first item is zero-wide
  was over-credited (Chrome 200/400, here 202/404).
- **Fix:** the layout loop measures it. `line_end_hang` adds each closing
  whitespace-only run's pen delta (lead space plus milli carry), is cleared by
  any item that moves the pen and at every line reset, and is passed to all six
  `align_inline_line_horizontal` call sites. rtl right adds only the last run's
  trailing edge (`inline_line_end_text_edge_px`).
- **Space across an empty inline:** an empty plain inline (`<span></span>`) is
  0 wide as in Chrome (its 1 px layout box is zeroed before the pen takes it),
  and a lead space where the pen has not moved since a space was put in it
  (`last_space_pen_x`: after a whitespace-only run's charge or a run ending in a
  collapsible space) only drops from the run's box, the pen stays. Chrome 159:
  `ib <span></span> x` 144/288, `x <span></span> ib` 156.
- **Catalog check:** element geometry on all 8 catalog pages is unchanged
  against #11979's tree (0 of 1582 boxes moved); the 1x catalog equals base and
  the 4x catalog equals the dpr4 rows, so no row moved.

## 2026-11-26 — line-end space review fixes (zero-width atomics, bordered empty inline, white-space)

- **Any item except a whitespace-only `#text` and an empty plain inline ends
  the hang and the collapse.** This includes a 0 px inline-block. Before the fix:
  - `ib z` right/centre kept the interior space in the hang;
  - `x z y` lost its second space.

  Chrome 159 results:
  - `ib z` centre 148, right 296;
  - `ib z ib` puts the second `ib` at 109.
- **An "empty plain inline" needs zero padding, border and margin.** A
  `border-left:1px` divider span keeps its 1 px (Chrome 159: next box at 101).
- **`white_space_spaces_kept`** is a new Style flag, set for `pre`, `pre-wrap`
  and `break-spaces`. It is NOT set for `pre-line`.
  - `white_space_newline` cannot tell `pre-line` apart, and `pre-line`
    collapses spaces and hangs them.
  - Kept spaces neither collapse nor hang. Chrome 159: centred pre-wrap `ib ` at
    148; pre-line at 150 and 104.
- **Pen-error carry past exact-width atomics.** `inline_item_width_err_milli`
  returns 0 for:
  - a non-replaced inline-block whose box equals a whole-px `width` (with
    `width_milli == 0` and no padding or border);
  - an empty 0 px plain inline.

  Without this, two 4.45 px spaces around an atomic rounded to 108, not 109.
- **`text_ends_with_collapsible_space`** reads the last byte with
  `byte_len`/`byte_at`. It no longer copies with `bytes()`, because it runs per
  text run in the inline loop.
- **Fallback face and wrapped runs:**
  - an unresolved `font-family` `xx <span></span> ib` puts `ib` at 20, matching
    Chrome (base gave 25);
  - a wrapped run ending in a space matches Chrome.
## 2026-11-27 — auto-width inline-block holding a row flex (inline-block-flex lane)

Bug `web_inline_block_flex_percent_margin_item_1px_2026-11-27`. An auto-width
inline-block's width came from `intrinsic_text_width` alone, which walks inline
content and never enters a block child. A block child with its own `width`, a
column flex and a grid hid it: their items keep their width when the box is
laid out at the 1 px prediction. A ROW flex shrinks its items into that 1 px
(flex-shrink: 1), so Chrome's 40..79 painted as 40..40. Fix: the auto-width
inline-block also takes `flex_item_max_content_width` when wider, as a float
already did. Trap: `flex_item_max_content_width` returned the WIDEST child of a
row flex container; it now sums its items' outer widths plus column gaps (two
items 30 + 40: Chrome 70..109, the max gave 58..79). Spec:
`test/01_unit/browser_engine/inline_block_flex_container_width_chrome159_spec.spl`
(8 Chrome 159 cases, k=1 / k=4).

Gates (seed fb80903917d6d5f5) at faf1ed3af73 on 0b32251071c: 30 specs green,
matrix 77 (ratchet PASS), catalogs 1x worst 0.44 / 4x worst 0.27, byte-identical
to base 8/8 at both scales. Perf css-layout, 4 alternated rounds, base / head
medians: k=1 3090 / 3090 ms, RSS 2.449 / 2.368 GB; k=4 3349 / 3217 ms, RSS 2.356
/ 2.426 GB. Per-run RSS spread is 2.32..2.58 GB on both sides (noise); the
change allocates nothing.

Review fix (same lane): the row-flex sum added an input / select / textarea
child's horizontal margins a second time (the atomic-box rule just above
already adds them), 7px too wide for a `0 3px 0 4px` checkbox; it now reuses
that rule's condition (AC-6). The sum lives in `flex_item_max_content_width`,
so it applies to EVERY caller: floats, table cells
(`layout_foundation.spl` ~1378 / ~2883) and flex / grid item bases
(`layout_engine.spl` ~813), not only inline-blocks. Found while capturing:
a checkbox WITHOUT `box-sizing:border-box; padding:0; border:0` is predicted
4px wider than Chrome's 13px (UA border counted into its max-content); AC-6
pins the border-box form, the default-UA gap is unfiled.
## 2026-11-27 — `auto` tracks in grid-template-columns (grid-auto-track lane)

- **Bug:** `web_grid_auto_track_takes_full_width_with_flex_item_2026-11-27`.
  `auto 1fr` / `1fr auto` / `auto auto` / `100px auto` grids painted their
  items full width and stacked.
- **Root cause:** not the flex item. `normalized_grid_track_list`
  (`..._declarations.spl`) rejected the whole list on any `auto` token, so the
  template reached layout as `""` and the grid fell back to block layout. Any
  grid with an `auto` column was affected, flex child or not. Trap: patching
  the column-size code alone has no effect, because the template is already
  empty by the time layout runs.
- **Fix:** the normalizer keeps `auto`. `grid_track_sizes` still reads a list
  holding `auto` as no tracks (`[]`), so rows and every other reader see what
  they saw before. `grid_template_auto_track_count` admits a template with
  `auto` beside other readable tokens. Once the items are placed,
  `grid_explicit_auto_column_sizes` makes each auto track as wide as the
  widest margin box of a span-1 item in it. `fr` tracks then share the free
  space; with no `fr`, the auto tracks share it equally (justify-content:
  normal), accumulated so the rounding sums exactly.
- **Spec:** `test/01_unit/browser_engine/grid_auto_track_template_chrome159_spec.spl`,
  8 cases, 5 ACs, Chrome 159 at k=1 and k=4 (for example `auto 1fr` holding a
  40px flex item is 40..79 / 160..319). Red on base 0/5, green 5/5.
  `layout_renderer_background_and_grid_decls_spec.spl` pinned
  `"auto 10px" -> ""` as its example of an unsupported track. It now pins
  `auto` as kept and uses `min-content 10px` for the rejection case, which is
  still unsupported.
- **ponytail limits** (in the comment at the wiring site): a lone `auto`
  template, grids that need implicit columns (`grid-auto-flow: column`,
  `grid-auto-columns`, or items placed past the explicit lines) keep the old
  block path. `repeat()` expands before tokenizing, so `repeat(3, auto)` takes
  the new path as `auto auto auto`, as the CSS spec says it should. `minmax(<length>, auto)`
  would reduce to a bare `auto` and lose its floor, so `grid_expand_track_functions`
  leaves it unreduced and the list is rejected (block path; upgrade: carry it
  as `<N>auto`, as `normalized_grid_auto_track` already does for auto rows).
  A spanning item does not widen an auto track. Upgrade path: size explicit
  and implicit tracks in one pass and distribute spanning items (CSS Grid
  12.5.2).
- **Gates:** matrix ratchet PASS (77). Catalogs 1x 0.44 / 4x 0.27,
  byte-identical to base. primitive-api PASS.
- **Perf** (css-layout, cpu_simd, seed sha256 fb80903917d6d5f5, size
  68229376, base `3543da84e51`, alternated rounds after warmup, medians
  base -> head, ms):

  | run | rounds | k=1 | k=4 |
  |---|---|---|---|
  | 1 (load spikes, one 5762 ms head outlier) | 4 | 3144 -> 3122 | 3380 -> 3533 |
  | 2 | 4 | 2935 -> 2976 | 3116 -> 3222 |
  | 3 (load < 8, final head) | 7 | 3069 -> 3031 | 3262 -> 3185 |

  In run 3, 4 of 7 k=4 pairs had head faster; in runs 1-2, 3 of 8 did. Head
  is not consistently slower; the spreads overlap. k=4 RSS medians were -0.8%,
  -2.0% and +4.4% across the three runs, with spreads overlapping (base
  2.27-2.49 GB, head 2.35-2.61 GB in run 3), so that is noise too. On this
  page the added work is one template token count per grid. Output PPM is
  identical at k=1 and k=4.
- **Product CSS survey:** `src/app/ui.web/html_css.spl` and
  `src/os/compositor/wm_scene.spl` carry about 30 column templates with `auto`
  (`minmax(0, 1fr) auto`, `32px 1fr auto`, `34px 1fr auto auto`,
  `1fr 1fr 1fr auto`, ...). All of them fell back to block layout before. A
  6-case probe page (Chrome 159, k=1 and k=4) matched Chrome exactly on 5 of 6
  at head; base was wrong on all 6. The sixth,
  `auto auto minmax(96px, 0.7fr) minmax(140px, 1fr) auto` (WM titlebar),
  stays on the block path on both sides because a fractional `0.7fr` rejects
  the whole list (`normalized_grid_positive_int`). That gap is separate and
  unfiled. `simple_web_window_renderer_spec` (28) and
  `web_wm_modern_shell_spec` (5) pass on head and base, and the
  `layout_stress.html` render is byte-identical.
- **Review follow-ups (2026-11-27, coordinator + Fable on `b364ddde305`):**
  - *Rows:* `normalized_grid_track_list` is shared, so keeping `auto` also
    stored `grid-template-rows: auto 20px` where base left it unset.
    `apply_grid_decls` now leaves a row list holding `auto` unset; columns are
    unchanged. Spec: `grid_auto_rows_gpu_admission_spec.spl`. Trap: the
    review read this as a GPU-admission regression, but on this seed **no
    grid is ever GPU-admitted**. `_web_layout_append_tracks` reads
    `"40px".to_i64()` as 0, so every px/fr template is UNSUPPORTED_TRACK on
    base too. The spec therefore pins the stored value and parity with a
    px-rows grid, not admission (filed
    `web_gpu_layout_grid_px_tracks_never_admitted_2026-11-27`).
  - *Deficit (CSS Grid 12.4-12.7):* an auto track's base is now its widest
    min-content margin box (`flex_item_min_content_w`). It grows toward
    max-content (`row_flex_item_auto_intrinsic_w`) in equal increments while
    free space lasts, freezing at the limit. A bare `Nfr` is floored at
    min-content; `minmax(0, Nfr)` at 0. fr expansion freezes a track whose
    floor beats its share. Chrome distinguishes the two fr forms (case 1 vs 2
    of `grid_auto_track_deficit_chrome159_spec.spl`: fr at 120 vs 0), so
    `grid_expand_track_functions` emits `0+Nfr` for `minmax(0|0px, Nfr)`.
    `normalized_grid_track_list` keeps the mark only in a list holding
    `auto` and strips it otherwise, so `repeat(3, minmax(0, 1fr))` is still
    `1fr 1fr 1fr`. `parse_int("0+1fr")` and `to_i64` read it as 0, so every
    other reader still rejects such a list as it rejected the `auto` token.
    Trap: `parse_int` skips leading non-digits (`"z1fr"` reads as 1), so the
    mark must start with a digit.
  - *Stretch:* the auto stretch uses the `stretch_auto` condition of
    `grid_column_sizes_with_implicit` (`flex-start | normal | stretch`);
    `justify-content: start` leaves the tracks at their content.
  - *Probe trap:* at `font-size:0` the engine still advances a space by 4px
    where Chrome advances 0, so wrapping probes use inline-blocks with no
    white space between them. Both break between adjacent inline-blocks.
  - *Filed, not fixed:* `web_grid_area_item_bypasses_auto_track_implicit_gate_2026-11-27`
    (`grid_item_line_extents` skips `grid-area` items) and
    `web_grid_fractional_fr_track_rejects_template_2026-11-27` (`0.7fr`,
    which hits the WM titlebar template). Not reproduced: a percent-padding
    basis issue. `auto 1fr` and `1fr auto` deficit items with `padding-left`
    10% / 20% match Chrome exactly at head.
  - *Gates at the follow-up head:* 17 specs pass (including the deficit,
    rows, decls, WM window renderer and modern shell specs). Matrix ratchet
    PASS (77). Catalogs 1x 0.44 / 4x 0.27, byte-identical to base.
    primitive-api PASS.
  - *Perf* (seed sha256 fb80903917d6d5f5, size 68229376, 5 alternated rounds
    after warmup, medians base -> head). `css-layout.html` has no auto column
    template, so it does not reach the new pass; the A/B there is against
    `3543da84e51`. The product-template page `wm/p.html` does reach it, and
    its A/B is against `b364ddde305`.

    | page | k=1 ms | k=4 ms | k=1 RSS GB | k=4 RSS GB |
    |---|---|---|---|---|
    | css-layout | 3244 -> 3051 | 3135 -> 3158 | 2.49 -> 2.41 | 2.45 -> 2.49 |
    | p.html | 2841 -> 2789 | 2872 -> 2827 | 2.44 -> 2.41 | 2.42 -> 2.38 |

    Output PPMs are identical on both pages at both scales.
  - *Content floor = automatic minimum (`a9ac5ee056e`):* the floor of an auto
    or bare-fr track is `flex_zero_basis_floor_w` (CSS Grid 6.6), not raw
    min-content. Chrome gives `1fr auto` with a 120px box in a `min-width:0`
    or `overflow:hidden` fr item fr = 0 / auto = 200, and with
    `min-width:50px` fr = 50 (deficit spec AC-7/AC-8, red first). Raw
    min-content would overflow there, which is the class of the deficit
    review item. The product page `p.html` stays byte-identical. A recursive
    reader survey of `src/` found no other stored-template parser besides
    `gpu_web/layout/adapter.spl`.

## 2026-11-27 — line-end space follow-ups (empty inline boxes, sub-px margins, nowrap)

- **Spaces collapse across ANY empty inline, whatever its padding, border or
  margin** (CSS Text 3 §4.1.1). The tracker is the `after_space` flag, not a
  pen-x match, because a margin or border moves the pen.
  - `empty_inline_box` is transparent to the collapse.
  - The 1px box is zeroed for an empty inline with no padding and no border
    (`empty_unpadded_inline`).
  - Only `empty_plain_inline` (no margin either) is transparent to the hang.
  - Chrome 159: `ib<span margin-left:5px></span>ib` puts the second box at 105;
    `ib <span border-left:1px></span> ib` at 105.
- **Pen-error carry:**
  - an empty inline's box is exactly its padding + border, so
    `inline_item_width_err_milli` returns 0 for it;
  - margins add `margin_[lr]_err_milli` into the carry (`margin-right:0.7px`
    then ` z `: 110).
- **Open gap: the `margin-right:0.6px` tie.** Chrome gives 110 because it
  accumulates the space as 285/64 = 4.453 (100.59375 + 8.906 = 109.5). Simple
  carries 4.445 and gives 109. Closing it needs LayoutUnit text advances.
- **`inline-size` after `width`** now sets `width_milli` and `width_parsed_v`
  from the inline-size (`decl_apply.spl`). Before, `width_milli` stayed stale
  or became -1, and the exact-width carry was lost.
- **nowrap collapses and hangs** (Chrome 159: nowrap centred `ib ` at 150;
  `ib <span></span> ib` at 104).
  - Only `white_space_spaces_kept` (pre, pre-wrap, break-spaces) blocks the
    collapse and the hang.
  - A nowrap whitespace-only run measures its space into its box, so after a
    space it gets `out_bw = 0`.
- **k = 4 oracle.** The spec's `_last_red_k4` helper reads the last red device
  column on a 420x40 CSS page at scale 4. Chrome is screenshotted with
  `--force-device-scale-factor=4` and row 40 is scanned.


## 2026-11-26 — textarea value clipped at the padding box (1x and 4x)

- **A textarea is a clipping box.** Chrome's UA sheet gives `<textarea>`
  `overflow:auto`, so a value taller than its rows is cut at the padding box.
  Simple's `Style` has no overflow flag for it, and setting one would also
  change layout (baseline, BFC). Paint-only fix: `build_ancestor_clip_cache`
  (paint_raster) treats a `textarea` parent like an overflow box
  (`_clips_children`), and `_has_child_clip` keeps the clip cache on when a
  page has a textarea but no overflow box.
- **4x trap: the clip's bottom edge must follow the box's device height.**
  The first fix cut line 3 at device row 220 while Chrome keeps its ink to
  row 225. Clip rects are CSS px x k, but a form control's device height is
  not k x its CSS height (`device-extra-height`). `_html_draw_ir_device_clip`
  (paint_layout) now adds `box_device_extra_w_at` / `box_device_extra_h_at`
  of the clipping box to its right / bottom edge.
- Spec: `textarea_value_clip_chrome159_spec` (1x border row + blank row
  below; 4x blank row below + kept line-3 ink as an over-clip guard).
  Fixture diff vs Chrome (12 x `lllll`): 1x rows 56+ now exact; 4x
  12888 -> 6960 px.
- **Review follow-up (same day): the edge shift is textarea-only and clamped.**
  Chrome 159 at 4x clips an `overflow:hidden` 100.25x10.5px box at device
  row 82 / column 441; Simple drops the fraction in layout (row 80 / column
  440) with or without the shift, so no oracle backs shifting other overflow
  boxes. `_html_draw_ir_far_edge_delta` grows only a textarea-owned edge, and
  clamps it to the device edge of the clip enclosing the textarea: a `rows=10`
  textarea in an `overflow:hidden` wrapper 1px taller painted its value 9
  device rows past the wrapper (each clip edge has one owner). Gap pinned by
  `overflow_hidden_fractional_clip_4x_chrome159_spec` (in-development).
- **Review follow-up 2 (2026-11-27): the clamp limit carries no `a_extra`.**
  The enclosing clip's edge, as applied to its own non-textarea children, is
  `k x edge + moved` only, so adding the owner's device size delta let a
  textarea value paint that many device px past the wrapper. Chrome never
  needs it: an `overflow:hidden` box clips every descendant at one edge. No probed
  page (integer wrapper, auto wrapper, a .5px spacer) produced a nonzero
  owner delta, so the drop is untested either way.
  Spec now asserts the wrapper cases (Chrome 159, `textarea_value_clip` AC-4..6):
  1x `rows=10` textarea with a 2px red bottom border in a 153px wrapper keeps
  rows 150-151 red, 152 yellow, 153 blue (base painted line 11 over the border
  and strip, red on base); at 4x the device-taller textarea and a non-textarea
  block are cut on the same row (612 / 1304 blue); an auto-height wrapper gets
  no ink below its edge. AC-6 is a sensitivity guard, not red on base: with
  the clamp removed it fails with ink on rows 608-629.
- **Trap — #12099 moved every textarea after inline text to the next line.**
  The inline-block shrink-to-fit measurement (`flex_item_max_content_width`)
  read a textarea's VALUE as its max-content, so `Notes <textarea>` with a
  12-word value wrapped below `Notes` (y 32, Chrome 8) and the clip specs
  sampled the wrong rows. Replaced elements and form controls
  (`grid_item_is_replaced`, except `button`) now skip it (AC-3, Chrome
  x=56.25 y=8).
- Open: at 4x Chrome's textarea is 630 device px (157.5 CSS) with a 63 px line
  pitch and its auto-height wrapper grows to 634; Simple keeps 604 and a 60
  px pitch. Bug `textarea_4x_device_height_not_in_ancestor_2026-11-27`.
## 2026-11-26 — checkable / UA-margin follow-up: appearance keywords, tile occluder, headings

- **`appearance` keywords (Chrome 159, 1x).**
  - Only `none`, `initial` and `unset` drop a checkbox's native control. The initial value is none; the UA sheet sets auto.
  - `-webkit-appearance:checkbox`, `revert`, `textfield`, `radio` and an invalid value keep it native.
  - `_appearance_keyword` in `core.spl` returns 1 for none, 0 for auto and -1 for invalid. An invalid value falls through to the next origin.
- **Tile lane.** `_tile_box_op` no longer marks a checkable with an opaque author `bg` as a T3 occluder. The fill is never painted, so a red block under a 600 px radio was culled (2500 px).
- **Draw IR.** `_html_draw_ir_author_box_zeroed` also empties `background-layers-raw`, matching the raster's dropped `paint_bg`.
- **UA em margins.** `_ua_em_block_margin_ratio` covers p/pre/lists/blockquote/figure at 1em, and h1..h6 at .67/.83/1/1.33/1.67/2.33em of the element's own font-size. The result is floored to 1/64 px, which reproduces the old UA-size heading values exactly.
  - Chrome, 20 px heading: 13.4 / 16.6 / 20 / 26.6 / 33.4 / 46.6 px.
  - `revert`, `revert-layer` and an invalid value are not an authored margin (`_margin_value_authored`). A stylesheet `margin:0` is.
- **Trap.** `unit` is reserved and cannot be a parameter name: `fn f(unit: text)` fails to parse with "expected identifier, found Eq".
- **Heading font-size.** `tag_defaults` h1..h6 are now 2 / 1.5 / 1.17 / 1 / .83 / .67em of the inherited font. Chrome 159: under a 20 px parent the h1 is 40 px, and the margins start at 27 / 25 / 23 / 27 / 28 / 31 px (pinned by `heading_ua_margins_chrome159_spec` AC-5).
- **Bug filed:** shard `doc/08_tracking/bug/db/unit_identifier_expression_statement_parse_error_2026-11-26.sdn` (write with `bug-db-shard.shs write <id> <merged>`; the seal needs `SIMPLE_BIN` exported).
- **Pins:**
  - `form_control_paint_chrome159_spec` AC-17..19.
  - `heading_ua_margins_chrome159_spec` AC-4.
  - `nested_list_container_ua_margin_spec` AC-13..17.
- **Margin validity is a CSS number plus a known unit (2026-11-27).** `_margin_value_authored` once used a short unit list that rejected `0.0`, `-0`, `+0`, `.0` and dvh/svh/vb/cap/cqw, which handed back the UA 1em where base kept the authored value. A first fix ("any letter run is a unit") went too far: it kept `5pxx` as 5 px (Chrome drops it: 44 vs 29), and a lone `.` counted as a digit, so `.`, `+.`, `1.2.3px`, `1e` and `5.px` were kept too. A token is now a real CSS `<number>` (`[+-]? (D+ (.D+)? | .D+) ([eE][+-]?D+)?`) whose suffix is `%`, a unit in `_CSS_LENGTH_UNITS`, or nothing when the number is zero. The table holds the absolute, font-relative (incl. `r*`), viewport (incl. sv/lv/dv) and container `cq*` units; Chrome 159 accepts all 49 of them (probed in one page). `5x`, a resolution unit, is dropped. Pinned by AC-15..19 of `nested_list_container_ua_margin_spec`.
  - `std.common.css.length` was checked for reuse: its `_unit_scale` has no dvh/svh/cqw/cap either, so it would reproduce the same regression.
  - Open: unit RESOLUTION is separate and still wrong for some units. At 400x300, `2vb` gives 26 and `1cap` gives 25 (Chrome 30 and 38), and `1e1px` resolves to 1 px (Chrome 10), `-.5em` to -5 px and `-0.5em` to 0 (Chrome -10 for both, font-size 20px). Base behaves the same.
  - `!important` is pinned: a stylesheet `margin-top:0 !important` beats an inline 30px (AC-17), and `appearance:none !important;appearance:checkbox` keeps the pill (form_control AC-17).
## 2026-11-27 — grid `minmax(<length>, Nfr)` floors and grid `justify-content`

- **Floor token.** `grid_expand_track_functions` writes `minmax(Lpx, Nfr)` (whole px L > 0) as `L+Nfr`; `minmax(0, Nfr)` stays `0+Nfr`. `normalized_grid_track_list` strips only a token-leading `0+` (the old `replace("0+", "")` would turn `120+1fr` into `121fr`).
  - `grid_track_sizes` (`grid_floored_fr_track_sizes`) and `grid_explicit_auto_column_sizes` freeze a floored track at L when its fr share is smaller (CSS Grid 12.7.1). Floors may overflow the container.
  - Rows drop the floor (`grid_track_list_without_floors`): row fr sizing has no available height and the row floor is not measured. The GPU adapter reports a `+` token as unsupported.
- **`justify-content` on grid columns** (`grid_justify_content_offsets`): center / end / space-between / -around / -evenly give a lead offset plus a widened gutter. A spanning item spans the widened gutters. With an `fr` track and free >= 0 nothing moves (the free space is only rounding); implicit `grid-auto-columns` fr counts only when the grid has implicit columns.
  - Overflow (free < 0, Chrome 159): center, unsafe-center and end shift by the negative free space, overflowing both sides. safe-center and space-* fall back to start.
  - `web_styles_with_painted_percent_padding` finds an item's column with the same lead and widened gutter. Before, `20px 100px` centred resolved the item against the 100px column.
  - GPU adapter: a grid whose `justify-content` is not start-like is `LAYOUT_GPU_ADMISSION_UNSUPPORTED_TRACK`. Trap: the adapter reads tracks with `to_i64`, which gives 0 for `40px`, so today NO stored grid template is admitted to the GPU lane at all.
- **Chrome 159, 200 px grid at x=40.** `minmax(120px,1fr) 1fr` -> col 2 at 160. `1fr minmax(80px,1fr) 1fr` -> 60/80/60. `40px 40px` space-around -> col 2 at 170. `auto auto` (30, 40) center -> col 2 at 135.
- **Measuring trick.** Chrome `--headless=new --dump-dom` on a page whose script writes `getBoundingClientRect()` into `document.title` gives exact edges without a PNG decoder. Whole-px edges make the k=4 run exactly 4x.
- **Pins:** `grid_minmax_floor_justify_content_chrome159_spec` AC-1..6; `grid_justify_content_followup_chrome159_spec` AC-1..5 (second freeze pass, gaps, overflow, painted percent padding, GPU admission).
- **Open.** Free space is whole CSS px, so an odd centring remainder lands half a px early at 4x. `left` / `right` ignore `direction`. A non-px or fractional minmax floor is still dropped.
- **Open (4x paint), bug `web_4x_percent_padding_content_box_clip_ignored_2026-11-27`.** At k=4 the device-scale paint path ignores percent padding under `background-clip:content-box`, even on a plain block: a 20px box with padding-left:50% paints from 320 device px (Chrome 360).

## 2026-11-27 — shared CSS length core (`css_length_milli`)
- There was no shared length resolver: vertical margins read `svg_number_milli`
  (no exponent, no sign), horizontal margins went through `_decl_inset_exact_milli`,
  padding had its own integer-px `_padding_length_px`, width used
  `_decl_font_relative_length_px` (`parse_int` digit scrape). `1e1px` read as 1,
  `-.5em` as -5, and `calc(...)` as the first digit run.
- Now `css_length_milli(tok, font_px, allow_bare)` in
  `simple_web_html_layout_renderer_decl_apply.spl` reads the full CSS <number>
  grammar (`e` is an exponent only before `[+-]?digit`, so `1em`/`2ex` keep
  their unit) with px/em/rem, plus `css_calc_length_milli` (+ - * /, nesting,
  whitespace required around + and -). `%`, `vw`, `var()`, `min()` inside calc
  are VALID but unresolved -> CSS_LENGTH_NONE -> the caller's legacy reading
  (e.g. `width:calc(100% - 20px)` still reads 100). Margins, padding and width
  call it; shorthands split with `css_value_tokens` (paren-aware only when the
  value has `(`). `_margin_value_authored` rejects an invalid calc so a UA
  em margin survives `calc(1px +)` (Chrome 159).
- Encodings respected: negative vertical margins are whole px with milli 0 (a
  negative `margin_*_milli` means percent); a negative padding calc clamps to 0,
  a negative padding length rejects.
- Still on the legacy readers: height, min/max sizes, flex-basis, insets
  (`_decl_inset_exact_milli` guards `(` — no Chrome rows yet), and absolute
  units (pt/in/cm) inside calc.
- Spec: `test/01_unit/browser_engine/css_length_number_calc_chrome159_spec.spl`
  (26 rows, inline + style-rule paths, measured Chrome 159.0.8154.6).
- Trap: `.w{height:60px;padding-top:1px}` stacks at a 61px pitch — measure
  absolute getBoundingClientRect() values, do not derive them.
## 2026-11-27 — forms-media 4x: `<summary>` label pen and textarea device line

- **Survey (4x, base f43f68c218e, 8 CSS px cells).** forms-media had 30,324 mismatched px.
  - The `Disclosure widget` summary row (CSS y 366..391) held 11,695 of them (39 %). The triangle matched column for column (device 180..214), but from `D` onward the label sat 19-20 device px right of Chrome's.
  - The `Notes` textarea value held 2,497. Its box matched (border rows 1075..1078 / 1269..1272), but the text was one device row high.
- **Summary marker rule (Chrome 159, `--dump-dom` at k = 1..4).** The symbol is reserved at the ZOOMED font size, but the inside marker's `0.4em` end margin uses the CSS font size. Each part is truncated to 1/64 device px on its own: `advance_device = trunc64(0.66·fs·k) + trunc64(0.4·fs)`.
  - 16 px: k=1 16.9375, k=2 13.75, k=3 12.6875, k=4 12.15625 CSS px.
  - At k=4: 20 px 15.19921875, 24 px 18.23828125, 13 px 9.875.
  - **Fix.** `summary_marker_inline_milli(fs, k)` (layout_foundation) returns that advance in milli CSS px. At k > 1, `inline_base_x` takes its floor, and the remainder (`summary_err`) is added to `line_start_err` only while `cy` is on the summary's first line (`summary_line0_y`). k = 1 keeps `summary_marker_inline_width`.
- **Textarea device line (Chrome 159, 13.333px DejaVu Sans Mono at k=4).** Value lines stack at the face's DEVICE `normal` line: 63 px, baseline 50 below the line top.
  - The value is laid out by `layout_with_style` outside the inline baseline pass, so no device-dy was recorded. The painter's ascent at the 53 px device size is 49, so the first line sat one row high, and lines 2..n stepped k x 15 = 60.
  - **Fix.** `textarea_value_device_lines_record` (layout_foundation, called after the textarea label layout in layout_engine) records the strut delta + painter term as device-dy for every line, plus a per-line `line_y_steps` step of (63 - 60)/k = 750 milli CSS px.
  - Rows are now 51 / 114 / 177 (Chrome 51 / 114 / 177; was 50 / 110 / 170).
  - Open: the `<input>` value shows the same one-row-high first line at 4x (490 vs Chrome 491, probe `font-family:monospace` input). It is not fixed here.
- **Pins.**
  - `summary_marker_advance_dpr4_chrome159_spec`: AC-1 checks the 4x `H` first ink at 70/83/97/60 (was 89/107/124/76). AC-2 checks 1x at 22/27/31/19.
  - `textarea_value_device_line_dpr4_chrome159_spec`: AC-1 and AC-2 cover 4x, AC-3 is the 1x guard.
  - 20 related textarea / form-control / dpr4 / summary specs give the same results as base. `details_summary_rendering_spec` is 0/2 on base and head, for a pre-existing reason.

## 2026-11-27 — k>1 collapsed table rules on Chrome's fractional column edge (`work/webrender-csspaint-20261127`)

- **Symptom:** on the 4x `css-paint` catalog the largest single region was the
  table (1,539 px). Row scans at device row 490: Chrome's inner column rule is
  1665..1668, Simple's 1664..1667. Cell text already matched (pen origin).
- **Cause:** Chrome's auto column edge is 416.87109375 CSS px (LayoutUnits). It
  paints the 1px collapsed rule centred on it (416.371 -> device 1665.48 ->
  1665). Layout puts the cell on the whole-px column and keeps the remainder only
  as the cell's line-start pen error (`box_line_start_err_at`), so the box
  commands scaled to 4 x 416. At 1x Chrome also rounds to 416, so only k > 1
  was wrong.
- **Fix (paint side, `paint_layout`):** `_html_draw_ir_cell_device_edges` turns
  the cell's recorded edge error into device px (`box_device_top_px(err x k)`)
  for its left edge. The right edge uses `box_right_edge_err_at`, which the
  table records from the next column's edge (`auto_column_edge_frac[next_columns]`)
  next to the line-start error. That makes layout the single source for both
  edges, and a short row keeps its rule on the column edge. A first version
  re-derived the right edge from the adjacent sibling cell in paint, and a
  2/1/2-cell table drew its rule at 1665 / 1664 / 1665 (AC-6, red on
  `5eeffda24db`). It applies only to collapsed tables at k > 1. Only the cell's own box
  command gets `device-x-offset` / `device-extra-width`. The text children are
  not moved: they already carry the pen origin. The pushed x offset folds in
  `box_device_dx_total`, because the scaler reads the first `device-x-offset`.
- **Spec:** `table_collapsed_rule_fractional_edge_4x_chrome159_spec.spl`. It
  covers W=810 (+1 device px), W=760 (+2), W=600 (negative: the edge rounds onto
  the whole px), k=1 (negative), and a 3-column table whose middle cell moves
  both edges (AC-5; red on base). The helper is called only for table-cell
  nodes at k > 1.
- **4x catalog:** css-paint 16,133 -> 15,173 px (0.14 -> 0.13). html stays 0.10.
- **Not covered:**
  - Separated-border tables (`border-collapse: separate`) at k > 1. Chrome's
    cell box also sits on the fractional edge there; no oracle has been
    measured yet.
  - Mixed odd outer / even inner collapsed border widths, where the half-border
    origin differs by 0.5 px.
- **Next unowned on css-paint 4x:** about 14k of the remaining 15k px are
  glyph-edge AA dots at an aligned position (the best whole-device-px shift is
  (0,0)). Simple is missing roughly 4x more ink than it adds, e.g. 757 px on
  each repeated `No complete rendering claim` line. That makes it a gray-glyph
  coverage/gamma question, not a pen question. A smaller case is the table
  `Aligned` cell (579 px): after `Al` the glyphs carry a sub-device-px drift
  (the `l` band is best at dx = 0 / -1 mixed), while `Visible` matches.

## 2026-11-27 (follow-up) — calc() operand kinds, constants, depth, clamp
- calc() operands now carry a kind: number, length, or UNKNOWN (a function
  such as `var()`, `min()`, `atan2()`, or a unit other than px/em/rem). UNKNOWN
  is compatible with both, so `calc(var(--n) * 1px)` stays a valid AUTHOR
  margin; before, it was INVALID and `_ua_em_block_margin` wrote the UA 1em
  over it on p/h1-h6/lists. Function names may contain digits (`atan2`).
- Constants `pi`, `e`, `infinity`, `-infinity` resolve (`nan` reads 0); a
  division by zero is +-infinity. calc() evaluates in micro units with f64
  multiply/divide (`calc(48px * 0.6667)` = 32, not 31).
- Depth cap = Chrome 159's: 100 levels (`calc(` is 1; 99 nested parens OK,
  100 dropped). An invalid calc() margin reads 0 (dropped), not a digit scrape.
- Every length clamps to +-33554431 px (`CSS_LENGTH_MAX_MILLI`, Chrome's
  LayoutUnit max) inside `css_length_milli`, and sub-pixel milli slots that
  would not fit i32 read 0 (`_css_milli_slot`).
- Open (layout_engine, handed to the layout lane): the block cursor wraps i32
  milli-px for a vertical margin above ~2147483 px — base too,
  `margin-top:30000000px` lands at y -64587. The spec therefore pins the
  vertical clamp through the debug `margin_t` field, not y.
- Spec: `test/01_unit/browser_engine/css_calc_operand_clamp_chrome159_spec.spl`.
- Review fix (same day): only FUNCTIONS and non-length dimensions (`deg`, `s`)
  are UNKNOWN. `%` and every unit in `CSS_LENGTH_UNITS` (moved from
  renderer_core.spl to decl_apply.spl so both read one table) stay unresolved
  LENGTH, so `calc(10% * 10%)`, `calc(1px * 1vw)`, `calc(1vw + 2)`,
  `calc(5 / 1vw)` are still dropped (Chrome 159 keeps the UA 16px on a <p>).
  `_css_number_scaled_at` stops multiplying at `limit / 10`; it used to wrap
  so `calc(1e13px)` read 1 px.

## 2026-11-27 (follow-up) — 4x animation 0.14 -> 0.15 was a real regression (svg viewport clip)
- Not a capture flake: Chrome's `animation` PNG hashed identically in every
  run and Simple's frame is byte-identical per sha. Raw mismatch 15997 px at
  fc31db2cc8d (#11961, the commit that set the 0.14 row) vs 16795 px at
  current base: a 798 px move. The % is TRUNCATED (pixel_diff.spl
  `mismatch * 10000 / n`, n = 3600x3040), so 0.14 = 15322..16415 px and
  0.15 starts at 16416; old sits mid-band, new is 380 px past it.
- First-parent bisect: #12165 (`ed7d786ee15`). It made
  `_html_draw_ir_device_clip` return unless `clip_cache.has_node_clips`, so
  on a page with no overflow box the svg viewport clip (the command's own
  box, which moves with the shifted svg) stayed k x its whole-CSS-px box: the
  svg rect lost its right two device columns and top row.
- Fix: the pass also runs when any box is device-shifted (the pre-#12165
  condition), alongside `has_node_clips`. Spec:
  `test/01_unit/browser_engine/svg_viewport_clip_no_overflow_box_4x_chrome159_spec.spl`.
- Method trap: compare RAW `mismatch_px` (pixel_diff.spl prints it; the
  catalog script prints only the rounded %), and hash the frames, before
  calling a 0.01 move noise.

## 2026-11-27 — device-px dashed borders re-landed (csslayout lane)

- **Top css-layout cause at 4x was the `div.scroll` 1px dashed border.** A
  band census (32 device rows, `attr.spl band`) on release/1.0.0 `f43f68c218e`
  gave 20078 mismatching px; the dashed top/bottom/side bands held ~7.3k of
  them, every dash edge a red/blue pair (dash phase off by one device px). The
  rest is glyph raster (the "Examples show ..." and inventory rows) and the
  `.badge` pill/text sub-px offset.
- **Fix = the idle scrollbar-20261123 lane's dash half, re-landed.** That
  branch had the work since 11-24 with no PR; it stopped on an open paint-perf
  cost. Taken over (claim in `pagediff_claims.txt`), dash part only, with
  `cherry-pick -x`:
  - `0d57b390ac6`: dash i starts at i * (L - dash) / (n - 1) in DEVICE px; a
    partly covered end pixel gets its coverage as alpha (horizontal: exact
    fraction; vertical: share of four sub-scanline centres, Skia supersample).
    `border_dash_aa_runs` / `border_color_at_coverage` in `paint_primitives`.
  - `2e6da522668`: one Draw IR rect per side carrying `dash-runs`
    (`"<vertical>,<off>,<len>,<argb>..."`, device px from the side origin);
    `draw_ir_adv` paints each run as a fill. A styled rect is never an
    occluder (`_engine2d_draw_ir_plain_fill` needs an empty
    `computed_style`), and the opaque-box qualifiers reject the unknown key.
  - No scrollbar code: the catalog hides scrollbars
    (`SIMPLE_WEB_HIDE_SCROLLBARS`), so the classic-scrollbar half buys nothing
    on the gated surfaces.
- **Specs** (from that lane, dash part only):
  `border_dash_device_aa_chrome159_spec` (Chrome 159 measured profiles, k=1
  raster + cpu_simd, k=4 cpu_simd) 0/3 -> 3/3;
  `border_dash_edge_batch_perf_spec` (six 800px dashed boxes, FNV pins + 3.5 s
  budget) 0/1 -> 1/1 (k1 1019 ms, k4 1304 ms); its k=1 software-raster case (below) 0/1 -> 1/1, so 2/2.
- **Catalog:** css-layout 1x 0.43 -> 0.35, 4x 0.18 -> 0.11 (20078 -> 12782
  px; no 32-row band rose). Other pages unchanged; matrix 77. Vulkan 4K
  (lavapipe, `--backend vulkan`, 3840x2160) css-layout 0.39 -> 0.22.
- **k=1 raster trap (fixed here):** the k=1 raster painted each dash run
  through `_fb_border_side_clip`, a framebuffer-returning call that costs
  ~2.7 ms in the interpreter whatever the run size. The coverage-alpha ends
  triple the run count, so a 900x760 page of six 800px dashed boxes went
  12.4 s (base) -> 31.9 s. `_fb_dash_side_runs_clip` stores every run of a
  side in one pass (same `blend_opacity` rule, pixels hash-pinned): 0.5 s.
  Spec: `border_dash_edge_batch_perf_spec` raster case, 12392 ms -> 378 ms.
  Routing only the tiny AA spans to the scalar blend twin inside
  `fb_blend_const_row_opacity` did NOT help (36.6 s): the per-call cost is the
  framebuffer round trip, not the extern.
- **Perf** (seed1126b, 3 alternated rounds after a warm-up, medians base ->
  head; wall s, document / paint ms at k=4): css-layout k=1 10.70 -> 10.82,
  k=4 flat within noise (rounds base 26.2/29.4/21.0 s, head 33.1/20.4/20.1 s;
  doc 7488 -> 7071, paint 8976 -> 8923 medians; host load 9-26); six-dashed-box page k=1 17.8 -> 2.4, k=4 7.8 -> 7.2
  (doc 745 -> 267, paint 2647 -> 1576). RSS +0.2 .. +1.3 %.
- **animation 4x 0.15 vs row 0.14** is base drift: base f43f68c218e measures
  0.15 too and the Simple frames are byte-identical.
- **Who executes `dash-runs`:** only `draw_ir_adv`. The SimpleOS host-GPU
  daemon (`src/app/simpleos_gpu_host/daemon_runner.spl`) replays the decoded
  composition through `engine2d_draw_ir_adv_fresh_device_composition_with_images`;
  its wire format is the `draw_ir_sdn` record, which carries `computed_style`
  (`_draw_ir_sdn_emit_styles`). The `device-rect` key of the old per-run k>1
  form is read only by `draw_ir_device_scale`. An executor outside Engine2D
  that fills RECTs by colour would paint the side solid: add the key there
  first.
- **Review fixes (Fable, 2f7e1140095):**
  - Inside nested opacity groups the side command also carries
    `css-opacity-group-nest`; the `len == 1` test sent it to the solid-rect
    branch. `draw_ir_adv` now looks `dash-runs` up by key (spec: nested
    opacity case, red 4/5 first).
  - `_simple_web_opacity_fold_command` (budget-demoted single-command
    opacity roots) now scales every run colour too (red 5/6 first).
  - Fresh-device preflight admits `dash-runs`: it renders through the same
    command loop.
  - **Still refused, by design of those lanes:** strict Vulkan
    (`_engine2d_draw_ir_strict_vulkan_primitive_reason`: opaque, style-free
    rects only) and upstream Ganesh (`provider.spl`: style-free; v2 also
    opaque). The coverage-alpha dash ends are translucent, so no encoding of
    Chrome-exact dashes passes them; base's whole-px opaque dash rects could.
    Their callers are qualification / WM producers
    (`vulkan_2d_qualification`, `wm_compare/strict_semantic_*`,
    `ui_showcase/hosts/host_2d_vulkan`), not the web catalog. The web
    opaque-box qualifier already refused base's dashes (clipped overlay rects
    without the required paint keys), so nothing changes there.

## 2026-11-28 — "svg 3 device rows high at 4x" is the block cursor dropping an authored height's fraction

- **The svg is not the cause, and the catalog `animation` svg was never off.** On
  base `d40623d3f59` its rect is 76800 px at x 678..1157, y 1179..1338 in both
  frames (1x: 169..288 / 295..334) and nothing in the box differs by more than 3.
  A whole-px svg on the baseline, with or without text, and with
  `vertical-align: top/bottom`, matches Chrome, as do canvas and inline-block
  twins (each case in its own block, k=4).
- **Cause:** a block that follows a sibling with an authored fractional `height`
  started at the sibling's whole-px height. `height: 10.25 / 10.5 / 10.75px` put
  the next block, its line and any svg on it 1 / 2 / 3 device rows high at k=4,
  and one CSS px high at k=1 from .5 up. A text-only block moved the same way.
  The block's return said "an authored height ends at start + h exactly" and
  handed back the start fraction, while paint already extended the box's own
  bottom by the fraction (`authored_height_frac_milli`), so only the box itself
  was right.
- **Fix (layout_engine block return + block cursor):** the end residual of an
  authored-height box is start + its sub-pixel part. The parent cursor takes the
  whole px once the residual reaches half a px. At k=1 the box itself takes the
  snapped px (10.5px from a whole-px top is 11 rows in Chrome), so no seam row
  opens above the next block. `authored_height_frac_milli` and
  `layout_root_font_px` moved from paint_layout to layout_foundation; one copy.
- Spec: `test/01_unit/browser_engine/block_after_fractional_height_chrome159_spec.spl`
  (1/6 -> 8/8; k=4 and k=1, Chrome values in its header).
- **Clamp trap (review catch):** `height:10.75px; max-height:10px` is 10px in
  Chrome. `h == explicit_h` does not see that clamp (max 10 is not below the
  whole-px 10), so the fraction is dropped when `max_height_px <= height_px`,
  in layout and in paint's `_html_box_device_extra_h` (it used `<`). AC-8.
- **Floats still drop the fraction** (on base too): a 10.75px float paints
  1400..1439 at k=4, Chrome ..1442, and a `clear:both` sibling starts at 1440,
  Chrome 1443. Bug: `doc/08_tracking/bug/db/web_render_float_fractional_height_dropped_2026-11-28.sdn` (fixed).
- **Not covered, measured in the same sweep (k=4, unowned):**
  - a flex container or form control with an authored fractional height (other
    return paths);
  - fractional `padding` (`padding-top: 2.5px` is 2 px: 2 device rows short);
  - `height: 0.65em` at 16px paints 36 device rows, Chrome 42;
  - svg-specific, red handoff spec
    `svg_fractional_size_and_middle_4x_chrome159_spec` (in-development, 1/5):
    a viewBox-derived height is rounded to whole px (`width=49`, 4:1 is 12 px,
    Chrome 12.25; `width=50`, 3:1 is 17 px, Chrome 16.667; at most 2 device
    rows); `width="40.5" height="20.3"` is 160 x 80 device px, Chrome 162 x 81;
    `vertical-align: middle` is 1 device row high.
- **Separate regression found on the way (not fixed here):** 4x `animation` raw
  mismatch went 15997 -> 18267 px (0.14 -> 0.16) between `17351eb0855` and
  `589d7493a0c` (13 first-parent commits; #12215, W5-5 layout fixes, is the only
  one touching render paths). First-parent bisect on raw `mismatch_px`; frames
  at `17351eb0855` and `95ed8f463d6` are byte-identical. The two Simple frames
  differ in 2985 px on three feature-list text rows (device y 1984..2052,
  2304..2367, 2736..2783); ink boxes are unchanged, so it is a pen sub-pixel
  phase change in those lines, not a row shift.
- Method: give every case its own fixed-height block and a unique background
  and fill, then read first..last device row per colour in both frames. One
  page with stacked cases hides which case moved, because the error accumulates.
## 2026-11-28 — text `<input>` value on Chrome's device line at k>1 (`work/webrender-input-row-20261128`)

- **Finding first.** On the catalog forms-media page the `Name` value is NOT a row high at 4x: Chrome and Simple both ink rows 528..577, and shifting Simple by -1/0/+1 rows gives 1465/1101/1519 mismatched px in that crop (0 is best). What is left there is column/AA edge difference (glyph raster). The one-row-high value is real for other inputs (the `font-family:monospace` probe of the 2026-11-27 note).
- **Rule (Chrome 159, UA control font 13.333px, k = 2..4).** The value's `normal` line is the face's DEVICE line, centred in the DEVICE content box with the half px rounding down the page, and the text hangs from the device strut baseline: `baseline = (k x content_h + extra_h - L_dev + 1) / 2 + strut_dev`, with no centring term when the box is not taller than the line.
  - Simple centred in CSS px, multiplied by k, and added the painter's ascent at the rounded device size, with no device correction.
  - DejaVu Sans Mono k=4: line 63, strut 50, painter ascent 49: one row high (330 vs 331).
  - `height:40px` Liberation Sans k=4: 4 x 13 = 52 vs (160 - 61 + 1) / 2 = 50: two rows low. `height:41px` is 52 on both sides.
  - Liberation Sans k=3: strut 35, painter 36: one row low, every auto-height sans input.
  - Liberation Sans auto height k=4: 48 and 48. That is why the catalog page already matched.
- **Fix (paint side).** `input_value_line_device_dy(st, content_h, extra_h)` in layout_foundation returns Chrome's baseline minus the painter's; `_html_draw_ir_input_value_command` pushes it as `device-y-offset` (it sums with the box's device top in `_html_draw_ir_device_top`). `extra_h` is `box_device_extra_h_at(i)`. Flat, password and overlay paths are untouched; k=1 returns 0.
- **Pin.** `input_value_device_line_dpr4_chrome159_spec`: 4x abspos cells, 4x in-flow label lines, 3x, 2x, and a 1x guard. Red on base 4/5, green 5/5.
- **Open, not fixed here.**
  - Author font size inputs are excluded (`style_is_ua_control_font` guard): a 16px Liberation Sans input is 19 CSS / 76 device px tall here, 18 / 74 (k=2 37, k=3 55) in Chrome, so the formula on Simple's line moves the value the wrong way. Fix the control's `normal` line first (layout), then drop the guard. Base rows there: 16px k=4 614 vs Chrome 615; 20px monospace k=2/3 one row low.
  - In-flow `height:40px` input on a label line: value one row low at 1x (151 vs 150), 2 device rows at k=4 after this fix (605 vs 603). Line/box placement, layout-owned.
  - k=3 40 px DejaVu Sans Mono `E` is one row taller at the top than Chrome's (rasterizer); the spec pins that cell by its last row.
  - The default UA input paints a dark bottom-border run Chrome does not (1x rows 239..240).
  - Arabic value (DejaVu Sans fallback) at k=2 is one row high (164..189 vs 165..190) and at k=4 inks 330..379 vs 328..380; a CJK value is not on Chrome's rows at any k, 1x included. Glyph extents / fallback face, not this rule.
  - An author `font-size:13.333px; line-height:1.2` is taken for the UA font by `style_is_ua_control_font` and gets the `normal` line. Recorded, not fixed.
- **Review follow-up (same branch).**
  - The offset goes through `_html_draw_ir_add_device_dy`, not a second `device-y-offset` prop: `_html_draw_ir_resolved_text_command` already adds one for a fallback face, `_dir_device_y_offset` reads the first and `_html_draw_ir_device_top` the last, so one was lost. Arabic value at k=3: 247..284 with two props, 246..284 (Chrome) summed.
  - Button-type values (`submit`, `button`, `reset`) and placeholders share the command and the rule. Chrome agrees at k = 2..4 (k=3 submit 46..73, button 247..274, reset in 40px 495..522; placeholders by baseline row), so the scope stays; AC-6 pins them.
  - Baseline: dpr4 forms-media row lowered 0.27 -> 0.19, the value base and head both measure. The drop is from earlier landed work, not this change.

## 2026-11-28 — lead-space run: exact advance for the run, LayoutUnit snap for what follows

- **Rule.** Chrome snaps an inline ITEM's width up to a LayoutUnit (1/64 px); glyphs inside the
  item sit at float advances. A run that opens with a collapsible space after an inline element
  (`<code>x</code> — partial`) is one item: its first glyph starts at the item start plus the
  EXACT space advance, and only the pen after the run takes the snap. A whitespace-only node
  between two elements is an item of its own, so its space is snapped (bug
  `web_render_space_layoutunit_tie_2026-11-27`).
- **Trap.** PR #12215 put `layout_unit_ceil_milli` on the lead space before `run_pen_err` was
  read in `layout_with_style_flow`. The run moved by at most 8 milli-px, but at k=4 that crosses
  a quarter-device-px phase on some rows: catalog animation 4x went 15997 -> 18267 px (3 of 22
  inventory rows), with every 1x page and every spec green. The engine now keeps the raw lead
  for the run's pen origin and adds the snap remainder (`lead_snap_milli`) to `inline_err_milli`
  just before the item-width carry.
- **Probe.** `inline_lead_space_run_pen_phase_k4_chrome159_spec.spl`: em-dash darkness centroid
  (green `<code>` so it has no weight) and a red marker after the run, 22 rows, Chrome k=4.
  Give each row `height:24px`: a `<code>` in a 24px line grows the line box in Chrome and the
  rows drift.
- **Not measured.** Chrome snaps the whole item once; Simple adds a snapped lead to a separately
  snapped run width. The two differ by under 1/64 px and no row here tells them apart.
- **k == 1 is the other way (measured).** With the exact lead at k=1 the 1x catalog rose (html
  0.30 -> 0.36, css-paint 0.41 -> 0.44, animation 0.37 -> 0.41): there the run starts on a whole
  px and the snapped lead breaks the rounding tie Chrome's way. So the exact lead is `k > 1`
  only; k=1 keeps #12215's pen byte for byte. Run BOTH catalogs for any pen-carry change.

## 2026-11-27 — gray glyphs above 48 device px: Skia analytic AA at one sample per pixel (`work/webrender-glyph-coverage-20261127`)

- **Premise check.** "Simple text is lighter than Chrome" is not a global ink
  deficit: total darkness Simple/Chrome is 1.001..1.005 on every catalog page at
  1x and 4x. At 4x the mismatching px lean lighter (60/40) because round
  shoulders lose ink while counters gain it. Gamma, preblend and stem darkening
  were NOT touched (each would move total ink the wrong way).
- **Root cause (4x, all body text: 16px x k4 = 64 device px, gray).** Chrome
  fills a gray glyph's path with `SkScan_AAAPath` exactly like its LCD glyphs,
  minus the 4x horizontal scale and the FIR (`GenerateImageFromPath`, A8:
  translate by the mask origin). `sfnt_gray_outline_raster` used the float
  exact-area accumulator (`_area_cells(.., 1)`).
- **Proof (libskia harness, 13 glyphs `o e a s c g 8 S O R m n H`, 16px k4,
  tolerance 8):** engine vs Chrome 454 px; libskia AAA of the engine's OWN gray
  outline at the same quarter phase vs Chrome **0 px**; engine vs libskia 1815.
  So outline, phase and bearing were already right; only the fill differed.
- **Trap — "exact area" is not Chrome.** The true-curve exact area (no snapping,
  finer chords) is FURTHER from Chrome: 1167..1628 px on the same fixture
  (engine vs libskia 4710..6519). Skia's quad edges (forward differencing,
  quarter-row snaps, few chords) bulge outside the true curve; only a port of
  the walker reproduces it. Do not "improve" the fill toward the ideal area.
- **Fix (`sfnt_glyf.spl`).** `_lcd_aaa_mask(.., per_px, rec)`: per_px 4 = LCD
  (unchanged), per_px 1 = gray (`x' = (x*scale + phase) - x0`).
  `sfnt_gray_outline_raster` reads that mask. Byte-exact against libskia:
  1312 masks (Liberation Sans 64, Sans Bold 72, Serif 96, DejaVu Sans Mono 56;
  41 glyphs x 4 phases x 2 record orders), max delta 0.
- **Phase replay (perf).** At one sample per pixel a quarter phase is a
  sub-sample shift, so the LCD phase-0 mask memo does not carry over. The WALK
  does: a phase moves every x by one fixed amount and leaves strips, edge order
  and y alone. The first phase drawn records each trapezoid row raw and
  unclamped (`_gray_aaa_recs`, by `slo_key`); other phases replay them shifted
  (`_gray_aaa_replay`) and redo only the clip clamps, the previous-span right
  end, the real-blitter test `nrb` and the per-pixel coverage.
  - Trap: record UNCLAMPED x. A clamped left edge replayed at another phase
    put `&` phase 3 column 0 at 255 instead of 247.
  - Only the non-convex SafeRLE walk records. Rect, convex and mask-plane
    (`irw <= 32` and area <= 1024) routes stay direct; the replay re-checks the
    mask-plane rule at its own phase.
- **Same-pipeline perf work (pixels identical).** Cell copy mask -> `[u8]` as
  one native `write_span` per row (the per-pixel copy was a fifth of a cold
  cell); `_aaa_flush` skips untouched samples four at a time;
  `_insert_font_atlas_glyph` reads gray atlas words from a 256-entry table,
  four pixels a step. Tried, no gain: `fill_span` for whole-pixel runs.
- **Interpreter cost of a cold 64 px cell:** exact-area 5.4 ms; AAA direct
  ~12.5 ms (walk 5.2, trapezoid rows 3.8, flush 1.2, record 0.8, build 0.8);
  AAA replay ~6.8 ms. A 4x catalog page draws ~180..195 gray cells from
  ~83..96 outlines (2.2 phases per outline).
- **1x residual is not this (catalog only).** The catalog has no k=1 text above
  48 CSS px, so its 1x frames are byte-identical base vs head. Any k=1 text
  above 48 px (a 64px heading) DOES take this gray path and changes. Catalog
  1x body text is LCD (<= 48 device px) and its
  mask is already byte-exact libskia for the engine's outline; 1x PPMs are
  byte-identical base vs head on all 8 pages. What is left at 1x is the slight
  autohinter's outline (see the lcdround entry), layout and box AA.
- **Tools kept in the lane scratch (not in git):** `skgray.cpp` (libskia A8
  path fill of a dumped outline), `graydump.spl`, `cm.c` (mask vs mask, mask
  vs Chrome crop with phase and offset search).
- **Perf follow-up (2026-11-27/28, owner: specialise first).**
  - Quiet-host split (css-paint 4x, load 7-8, in-process timers): gray raster
    0.96 -> 1.64 s, atlas insert 0.34 -> 0.185 s; the whole-run CPU delta
    matches it. Earlier +6..13 % rounds were load 16-20 noise, not GC or atlas
    growth.
  - Where it goes: the FIRST phase of each outline (83 of 181 cells) pays the
    walk: per 64 px glyph 86 strips for ~46 rows, 268 edge steps, 24 quad
    updates, 103 trapezoid rows. No allocation or f64 in the hot loop; it is
    interpreter statement count. Strip count is Skia's quarter-row stepping
    and cannot drop without losing byte-exactness.
  - `_aaa_trap_row_gray`: `_aaa_trap_row` without the mask-plane block and the
    convex accumulate branch, the row check hoisted to one test per call.
    Used by the recording walk and by `_gray_aaa_replay`; derived line for
    line, so a change to one must be made in both. A record is taken only on
    the non-convex walk (`convex` paths never record).
  - The walker itself was NOT duplicated: its clip clamps are live (edge x
    between strips goes 1/65536 px outside the frame), so a copy would only
    drop the `rec_on` tests, ~2 of ~22 statements per edge step.
  - Also: `_aaa_flush` walks a touched run without the group test, the
    saturation test is hoisted out of the interior loop, replay updates
    `prev_rite` on whole-row strips only.
  - If more is needed: the walker as a seed kernel (like the blend spans), or
    measure on the JIT lane once a JIT seed can load the tree.
  - Guard: `sfnt_gray_aaa_replay_spec` pins the recording pass and every
    replayed phase byte-equal to a record-free fill through the unspecialised
    `_aaa_trap_row` (no libskia needed). `_gray_aaa_recs` is bounded by 512
    outlines and by `_GRAY_AAA_REC_SLOT_BUDGET` (2,000,000 i64 slots).
  - Final quiet-host A/B (load < 8 at each pair, 4 alternated rounds, seed
    fb80903917d6): css-paint 4x -0.4 / +2.0 / +2.8 / +2.5 % (mean +1.7 %),
    html 4x +3.2 / +1.7 / +1.9 / +8.9 % (mean +3.9 %, median ~+2.5 %).
    In-process on css-paint: gray raster 0.97 -> 1.61 s, atlas insert
    0.34 -> 0.19 s, net +0.48 s (~2.4 %). Still at or just over the 2 % line.

## 2026-11-28 — tab bar: a row of auto-width `<button>` flex items on Chrome's exact edges and label pens (`work/webrender-tabbar-20261128`)

- **Symptom.** tab-bar was the one catalog page the 4x glyph work did not move (0.13 at 4x, 0.23 at 1x). Not raster: split by layout vs paint, every difference above AA level was one of three geometry causes, all in "auto-width `<button>` items of a row flex container".
- **How it was split.** Row scans of the two frames for runs of the exact border colour give the 14 box edges; per-label ink boxes with a -3..3 px shift search give the label pen. 1x boxes were already equal; 4x boxes differed on 8 of 14 edges; labels whose exact left edge is whole (`Overview` 57.0, `CSS Paint` 297.97) had only AA-level deltas, every other label was 1..2 px off.
- **Chrome 159 (`getBoundingClientRect`, same CSS as the catalog):** tab lefts 0 / 81.5625 / 143.855 / 241.004 / 328.512 / 444.895 / 530.18 CSS px at k = 4, label left = tab left + 9 exactly. k = 1 widths 73.547 / 54.297 / 89.125 / 79.5 / 108.359 / 77.281 / 72.844, k = 4 widths 73.5625 / 54.293 / 89.148 / 79.508 / 108.383 / 77.285 / 72.848: the label is shaped at the DEVICE font size (13.3333 px x k, FreeType 26.6 size), so the k = 4 width is not the k = 1 width.
- **Cause 1 (1x and 4x, most of the pixels): label pen.** The flex row already carried each button's fractional left (`frac_adj_milli`) but only snapped the box; the label started at the whole-px pen. `run_pen_origin` also refuses any centred line, and a button is `text-align:center`. An auto-width button has no centring slack, so its label starts at the box's exact left + border + padding. Fix: the row now places a button through `box_x_snap` at every k (records `box_line_start_err`), and `flex_row_button_label_at_edge` lets the label take that error as its pen origin.
- **Cause 2 (k > 1): item edges were k x the whole-CSS-px edges.** The device records were gated off for form controls in the flex row, and the button's own layout reset `box_device_extra_w` to 0 (`button_device_extra_w` returns 0 under a flex parent). Fix: a button item records round(k x exact right) - round(k x exact left) in the row, and its own layout leaves that record alone (`button_in_flex_row`).
- **Cause 3 (k > 1): label width.** `form_control_label_width_milli_px` measured at an oversampled size and floored to 1/64 CSS px, i.e. the k = 1 width. At k > 1 it now resolves the label at the device font size (`resolve_font_metrics_with_language_milli`, `num x 1000 x k / den`) and ceils to a LayoutUnit of a device px. This applies to every button label at k > 1, not only flex items; the existing button specs (`button_follower_*`, `button_label_width`, `form_control_width_dpr`) are unchanged.
- **Result (base 4b3a7b2f457 -> head, seed1126b):** tab-bar 1x 0.23 -> 0.02, 4x 0.13 -> 0.01. The other seven 4x frames are byte-identical to base and the other 1x rows measure the same; matrix 77. Perf, 4 alternated rounds, median ms: tab-bar 4x 5620 -> 5397, tab-bar 1x 2520 -> 2537, forms-media 4x 20866 -> 20766; RSS equal.
- **Spec:** `test/01_unit/browser_engine/flex_row_button_tabs_chrome159_spec.spl` (14 border columns and 14 label ink columns at k = 1 and k = 4; red 1/4 on base, green 4/4).
- **Traps.**
  - A label-ink threshold of 128 put Chrome's `F` stem column (113, 118, 130) on one side and Simple's (109, 114, 126) on the other. That is 4 levels of AA, not geometry; the spec uses 160 like the other button specs.
  - On a 33 px tall button with a 5 px radius, row 28 is already inside the corner at k = 1; scan edges on row 26.
  - 1x "LCD raster" attribution on this page was wrong for 5 of 7 labels: check the pen (ink first/last column) before blaming coverage.
- **Open (not done here).**
  - Label of an INLINE (non-flex) auto-width button still starts at the whole pen; only flex-row items got the exact pen.
  - Reversed and wrapped flex rows keep the old button placement (the new paths are gated to a plain `nowrap` row), as does a button with a `min-width` (centring slack) and a centred row (`justify-content:center` is a whole-px offset).
  - What is left on tab-bar is AA level (max delta 72): glyph edge coverage at 53.33 px and the 5 px corner arcs.
## 2026-11-28 — 1x catalog breakdown by cause; LCD pens as exact unit sums (`work/webrender-1x-lcd-20261128`)

- **Breakdown (1x, base 4b3a7b2f457, 17,108 mismatching px over 8 pages).**
  - Text vs non-text (Chrome re-captured with `*{color:transparent}`; a text px is one that
    changes, dilated 3x2): 96..100 % text on every page (css-layout 104 px, animation 16 px
    non-text).
  - Fill, FIR, preblend, composite: ~0. The engine's own outline through libskia
    (`SkScan_AAAPath` 4x + `pack4xHToMask`) against the engine's render: 3 px of 1,760 ink px.
    `#172033` text mismatches like black (165 vs 160 px): gamma / contrast are not a cause.
  - **Hinted outline: the biggest cause, ~55..60 %** (components of 15 px or less: 53..68 % on
    the six content pages). Chrome 159 hints through Skia's Fontations backend (skrifa
    autohinter, `SkFontHinting::kSlight` -> light, forced for glyf). FreeType's
    `FT_LOAD_TARGET_LIGHT` outline through libskia reproduces Chrome at 16 px: Regular a..z
    3 px, A..Z 2, digits 0; Bold a..z 2, A..Z 1 (engine: 76, 57, 83 on the Regular glyphs at
    Chrome's own phases). **It does NOT at 13 and 14 px** (Regular, 26 glyphs a line: 34..53
    px, e.g. `A` 9, `T` 4; the engine has 47..112 there). FreeType and skrifa differ at those
    sizes or the probe does; settle that before using `ftpath` as the oracle below 16 px.
  - **Quarter phase of a pen: ~10..15 %.** One glyph at the wrong phase is 60..100 px
    (a glyph with a hinter residual is 3..12). Fixed here for in-run drift and the k=1 lead.
  - **Placement outside a run: the rest.** tab-bar is 97 % `<button>` label phase (flex item x
    is whole px, Chrome's is fractional); css-layout has one 514 px component, the `absolute`
    pill 1 row low. Both are layout.
- **Trap — the outline has to be exact to 1/64 px, not close.** `o` at 16 px differs from
  FreeType by at most 1/64 px in y on seven points and still mismatches 8 px: Skia's quad
  chord count and quarter-row snaps flip on a 1/64 px change. Two measured sources of that
  1/64: (1) an implied on-curve point must be the TRUNCATING midpoint of its two hinted 26.6
  controls (`FT_Outline_Decompose`), not a midpoint in font units hinted on its own (124 such
  points in a..z; alone worth 77 -> 73 px); (2) points between edges need FreeType's integer
  arithmetic (`af_glyph_hints_align_strong_points`: `FT_MulFix(u - before.fpos, scale)`;
  weak points: IUP per CONTOUR). The engine maps every point through one global knot map in
  f64: `e`'s left extremum goes through the crossbar knots and lands 0.34 px low.
- **Design for the outline (not done).** Port `af_latin` vertical hinting as integer code
  beside `_hstem_knots`: point flags and directions (`af_glyph_hints_reload`), segments, edges,
  blue edges, `af_latin_hint_edges`, then align edge / strong / weak points, x by `FT_MulFix`,
  midpoints after hinting. Oracle per glyph and size: `ftpath` (below) must match point for
  point at 0/64; then `orc` against a Chrome capture must report 0.
- **Fix (pens).** At an integer size a pen is a whole number of font units. The engine summed
  advances each rounded to milli-px and snapped the SUM to the unit grid, which holds only
  while the drift is under half a unit (3.9 milli at 16 px): about ten glyphs.
  `_lcd_apply_pen_phases` now snaps each STEP (advance + kern, off by at most 1 milli) and
  keeps the pen as a count of 1/steps_per_px px, where 1/steps_per_px = gcd(1/64 px, size/upem
  px) is the grid an in-run Chrome pen sits on (16 px at 2048 upem: 1/128 px). The quarter is
  `floor((8 d + D) / 2D)` over exact pen + milli origin: an exact tie stays a tie and rounds
  up. The origin takes its nearest grid step (measured: 1x html 0.29 with it, 0.32 without).
  LCD runs only: a GRAY run (all 16 px text at k=4) keeps the old sum snap, because with the
  exact grid one k=4 row of `inline_lead_space_run_pen_phase_k4_chrome159_spec` AC-2 moved a
  quarter device px (its origin carries a 13.33 px mono `<code>`, which is not on that grid). Letter- / word-spaced and
  fractional-size runs keep the milli path.
- **k == 1 lead space is exact now too** (`layout_with_style_flow`), and that alone is NOT a
  gain: Chrome's pen is ceil64(item) + exact lead; the engine had exact item + ceil64(lead)
  and now has exact item + exact lead. Each is right on the lines whose item parity suits it.
  Fixture `<li><code>button|audio|a|kbd</code> — ...` (4 lines, mismatching px): base 934,
  snapped lead with exact pens 1052, exact lead with exact pens 1050, each wrong on two
  lines. It was switched because with the snapped lead forms-media rose 0.39 -> 0.42; with the
  exact lead no catalog page rises. No AC pins it. The item ceil below settles it.
- **Off-grid runs keep the old path.** A step that is not a whole number of the face's units
  (fallback glyph, no-glyph estimate) would add its rounding to every later pen, so such a run
  keeps the sum snap and the milli quarter (`on_grid`).
- **Open, layout owner:** the item before a run is not rounded up to a LayoutUnit
  (bug `web_render_inline_item_layoutunit_ceil_pen_2026-11-28`, red in-development spec
  `inline_item_layoutunit_ceil_pen_chrome159_spec`). Single-glyph phase misses left on the 1x
  catalog: html 3, forms-media 4, animation 1; a trial ceil removed one on each page.
- **Numbers (seed1126b, interpreter).** 1x base -> head: overview 0.17 -> 0.16, html 0.30 ->
  0.29, css-layout 0.41 -> 0.40, css-paint 0.41 -> 0.35, forms-media 0.39 -> 0.34, animation
  0.37 -> 0.34, evidence 0.18 -> 0.08, tab-bar 0.23 -> 0.23. 4x: every page on its row.
- **Tools (lane scratch `lcd1x/`, not in git).** `ftpath` (FreeType hinted outline, 26.6),
  `orc` (outline -> libskia LCD mask -> best phase / offset against a black-on-white Chrome
  band, per glyph; `ORC_LUT` = measured raw-coverage -> Chrome level table, a pure function
  over 7,731 samples), `od.sh` (engine outline vs FreeType point by point), `pd` / `cc` /
  `blobs` (text vs non-text, component sizes, per-glyph mismatch). Build against
  `~/skia-n2/skia/out/simple-upstream-ganesh-vulkan` (libskia + libfreetype2).
  - Trap: `SkFont::getPath` returns the UNHINTED outline; load through FreeType directly.
  - Trap: libskia's own FreeType LCD (`FT_Render_Glyph`) is not Chrome's raster; Chrome is
    `GenerateImageFromPath` because Fontations sets `computeFromPath`.
- **After the rebase on 8b2da8a67a1 (tab-bar fix in): the k=1 lead was decided by an A/B.**
  1x catalog with the pen fix in, mismatching px: exact lead 13,762, snapped lead 14,275
  (exact / snapped: overview 0.16 / 0.16, html 0.29 / 0.27, css-layout 0.40 / 0.37, css-paint
  0.35 / 0.40, forms-media 0.34 / 0.42, animation 0.34 / 0.32, evidence 0.08 / 0.08, tab-bar
  0.02 / 0.02). Exact kept; bug shard `web_render_k1_lead_space_run_start_tie_2026-11-28`
  updated. The `<li><code>` fixture is still worse than upstream (1050 vs 934 px) until the
  item ceil lands.
- **Bug shards:** `web_render_lcd_hinted_outline_not_freetype_exact_2026-11-28` (the af_latin
  port, the 13/14 px oracle question, the tools) and
  `web_render_inline_item_layoutunit_ceil_pen_2026-11-28` (layout hand-off).


## 2026-11-28 — fractional float bottoms, fractional svg sizes, `middle` on the device row (`work/webrender-frac-float-svg-20261128`)

- **Scope.** None of these cases is on a catalog page; the proof is three Chrome-measured specs at k = 1 and k = 4: `float_fractional_height_clear_chrome159_spec` (1/10 -> 10/10), `svg_fractional_size_and_middle_4x_chrome159_spec` (1/8 -> 8/8, in-development tag removed), `svg_fractional_size_interactions_chrome159_spec` (3/9 -> 9/9).
- **Float (layout_engine).** The float context kept whole-px bottoms. `g_float_y1_frac` now holds the milli-px a float's exact margin-box bottom lies past `g_float_y1` (the float's returned end residual plus its bottom margin's fraction). Readers: `clear` on a block, a formatting-context root's auto height, a float moved down to another float's bottom. The float's top takes the cursor residual and its top margin in milli px and hands it to the float as its origin. Line boxes still read whole px, so text beside floats did not move.
- **svg size.** One channel, three sources. (1) `presentational_attr_decls` truncated `width="40.5"` to `40px`; an svg's plain decimal now maps to `40.5px` and takes the authored-size path. (2) The replaced-box branch returns before the block return, so no fractional height was ever recorded for a replaced box: it now keeps the fraction of an authored or viewBox-ratio height (`svg_exact_content_size_milli`, 1/64 grid) as device extra height at k > 1, the snapped px at k = 1, and an end residual for the block cursor / float context. (3) The `<rect>` shapes were whole CSS px; with a fractional size they go on the device grid from the box's snapped origin at the exact scale (`device-rect`).
- **`middle`.** `align_inline_line_device_dy` skipped middle boxes, so they sat on k x the CSS-snapped top: 1 device row high for 40x20, 3 for 40x21, svg and inline-block alike. Device top = floor((64 x device ascent - k x half x-height64 - 32 x device margin box + 32) / 64), against the ascent of the baseline-aligned boxes only (a top-aligned box on the same line must not raise it).
- **Chrome facts worth keeping.**
  - A replaced box's origin is pixel-snapped; its content keeps the exact scale from that origin. `width=50 viewBox="0 0 3 1"` at k = 4: box top 723.375 -> 723, content 66.625 rows: rows 723..788 full, row 789 blended. A row/column scan for the exact colour is therefore one px short of the box on the anti-aliased side: print the RGB at the edge before pinning.
  - Half-px rule at k = 1: a box that starts on a whole px (a block, or an inline box taller than the strut) rounds its height half up (20.5px paints 21 rows); a box hanging from the whole-px baseline snaps its top, so the half stays out (12.5px paints 12 rows).
  - A float's own box was already right at k = 4. It looked 3 rows short only because the block cleared 3 rows high painted over it. Put a gap (a bottom margin) between the two before blaming the float's height.
- **Traps.**
  - A headless capture with `--window-size=400,100` came back with everything below the first box blank; 300 px high is the floor that works.
  - `tail -N` on a probe's output hides `print` debug lines of the first (k = 4) render; the k = 1 lines survive and make it look like the code path is not taken at k = 4.
  - A `width` / `height` attribute reaches layout as `st.width_px` / `st.height_px`, never as an attribute: `attr_value(node.attrs_raw, "width")` branches in the replaced path are dead for sized elements.
- **Open (bugs filed).** Float painted under a later block's background (`web_render_float_painted_under_later_block_background_2026-11-28`); text on a `top` / `bottom` line 2 device rows high at k = 4, inline-block `12.5px` below the strut at k = 1, `clear` with a top margin larger than the float, svg edge px not blended, `<br clear>` whole px (`web_render_fractional_layout_followups_2026-11-28`).
- **Review catch (clamps).** Layout dropped the fraction under a min/max clamp but the svg paint path recomputed the exact size from the style, so `height:20.75px; max-height:20px` with a viewBox scaled to 20.75 and started 2 device rows low. An overflowing `<rect>` with no viewBox cannot show a scale error; a clamp case needs a viewBox whose rect fills it. The clamp now lives in `svg_exact_content_size_milli`, read by both sides (interactions spec AC-9).

## 2026-11-28 — inline item width: LayoutUnit ceil from font units, once per item (`work/webrender-inline-ceil-20261128`)

- **Rule.** Chrome stores a text item's width as `LayoutUnit::FromFloatCeil` of its exact advance
  sum and starts the next item there. An item is everything one text node puts on the line: its
  lead space, the run, its trailing space. Glyphs inside the item sit at float advances. So the
  pen after `<code>a</code>` (9.6328125 px) is at 9.640625, and the run after it starts at that
  plus the EXACT lead space.
- **A LayoutUnit is 1/(64 k) CSS px at device scale k.** Chrome lays out in zoomed px
  (zoom-for-dsf). At k=4 `x` + nine `a` (88.0859375 CSS px) is 22550/64 device px and is not
  rounded at all. A 1/64 CSS px ceil there moved the next item a quarter device px right
  (`inline_run_start_quarter_phase_k4_chrome159_spec` AC-1 row 9). With an integer font size and
  integer k on a 2048-upem face the k=4 ceil is a no-op; it only acts on fractional sizes.
- **Never ceil a milli width.** `button` (16 px DejaVu Sans Mono) is exactly 3699/64 px. Its milli
  width reads 57.797 (or 57.798 as a sum of milli advances) and a ceil of either is 3700/64. The
  width now also travels in 2^-20 px from the run's font-unit sum:
  `FontRenderer.measure_text_width_exact` -> `ResolvedFontMetrics.width_q20` ->
  `Style.resolved_font_width_q20` / `resolved_space_q20` / `resolved_lead_space_q20` /
  `resolved_trail_space_q20`. -1 means no unit sum (shaped, off-grid, spaced runs); such a run
  keeps the old carry (exact milli width, lead space ceiled on its own).
- **Where.** `inline_item_width_err_milli(..., lead_milli)` in layout_foundation takes the ceil in
  every text branch (one run, edge spaces, kerned edge spaces, nowrap collapsed lead) through
  `layout_unit_ceil_q20_milli`. `layout_with_style_flow` passes the lead it charged; the separate
  `lead_snap_milli` is gone.
- **Milli is too coarse for a tie: round the item width UP to milli, at every k.** A
  quarter-device-px tie is an odd multiple of 1000/8k milli-px (31.25 at k=4), and Skia rounds a
  tie up. Whatever feeds the pen must not land under it: the item width is rounded UP to milli
  from the LayoutUnit value, and at k > 1 the lead space (`lead_space_exact_milli`) too. With
  nearest rounding `x<code>abcd</code>l` (pen 186.125 device px) went a quarter low, and two
  forms-media inventory rows went from 71 to 992 mismatching px (4445.3125 milli lead read as
  4445). k=1 needs it as well: nearest put a space item at 4453 (true 4453.125), and
  `ib`(margin-right:.6px) sp `z` sp `ib` (109.5 px, Chrome 110) at 109
  (`inline_line_end_space_align_chrome159_spec` AC-20). Rounding up at k=1 left the LCD specs and
  the shard fixture (804) where nearest had them; 1x catalog html measured 0.26 (0.25 with
  nearest, 0.29 on base), the other pages equal.
- **Probe.** `inline_item_layoutunit_ceil_pen_chrome159_spec` (nowrap, one-run branch) and the
  shard's `<li><code>button|audio|a|kbd</code> — ...` fixture (normal wrap, lead-charged branch;
  they are different paths, check both). Fixture, mismatching px per line: 202 270 260 318
  (1050) -> 202 212 197 193 (804).
- **Open (not caused here, pre-existing origin error).** Text after an inline `<button>` at k > 1:
  the pen after the button is taken from its device-snapped width
  (`box_device_extra_w_at / k`), Chrome's is the button's LayoutUnit width. Glyphs of
  `Not exercised` (forms-media, after `Exercise controls`) that sit on a tie flip with any
  sub-milli change of the space item: 4x band y=1360..1440 is 1526 px on base and 1947 here,
  while the `Name` row above it gained 80. Page total stays 0.05. Bug
  `web_render_k4_button_follower_pen_from_device_width_2026-11-28`.
- **Perf trap: the units-per-em memo was one entry.** `measure_text_width_exact` asks the
  face's upem once per measured run; a page alternates faces (regular, bold, mono), so
  `_fr_units_per_em` missed on almost every run and re-read the font blob and its table
  directory: html 1x layout +5.1 % interpreter dispatches (21.85 M -> 22.96 M), css-layout
  +1.6 %. It is a per-face `Dict` now (`_fr_units_per_em_known` answers before the blob is
  read): html +0.9 %, css-layout +0.8 % for layout alone, and a full html render is +0.07 %
  at 1x because the draw path stopped re-parsing too. What is left is the per-glyph unit loop.
- **Measuring on a loaded host.** With load 20-30 a wall-clock A/B of a 5 s layout swings
  +-25 % between rounds. `SIMPLE_INTERP_PROFILE=1 SIMPLE_INTERP_PROFILE_OUT=<file>` prints the
  interpreter's `Expr` dispatch histogram at exit; the total is identical run to run, so it
  bisects a regression hunk by hunk in one run per side. It does not see native cost (a blob
  copy, a wider struct clone): confirm with an alternated wall A/B when the host is quiet.
- **Rebased on ba32f7509eb's milli item ceil (2026-11-28).** Upstream landed the same
  once-per-item ceil from milli widths (`inline_item_width_err_milli_with_lead`,
  `lead_item_exact_milli`). Both are kept: the font-unit (`*_q20`) ceil when the run has a
  font-unit width, upstream's milli ceil otherwise. Its `_text_pen_milli` snap loop took each
  step against an already-snapped boundary; fixed in its own commit (long-run and target specs).
  With the per-face upem memo that loop no longer re-parses the face per run: layout-only
  dispatches vs 8fac9c07e44 are html -3.3 %, css-layout -0.1 %.
- **In-place snap trap.** A loop that rewrites `boundaries[i]` while reading
  `boundaries[i + 1] - boundaries[i]` mixes a snapped and an unsnapped sum; keep the previous
  raw value in a local.

## 2026-11-28 — catalog ratchet bound is noise-sized: max(0.02, 5% of row) (`work/catalog-tolerance-20261128`)

- **Rule.** `check-chrome-catalog-pixel-diff.shs` fails a page above `row + max(0.02, 5% of the row)` (bound included, compared in whole 1/10000 points). The flat `+0.25` it replaces was larger than most rows: it passed css-layout 1x at 0.40 on a 0.35 row and would have passed any 4x page (rows 0.00 to 0.05) at 0.27.
- **Noise behind the bound.** Three serial 1x runs on one binary (seed1126b, `f4993f775b8`) gave the same value on all 8 pages. The 557 full-catalog logs then in the scratchpad hold 39 distinct 1x vectors and 52 distinct 4x vectors; every change between neighbours traced to a code change (the html 0.29 / 0.32 / 0.29 and 4x html 0.03 / 0.02 flips in `lcd1x` were edits between runs). The widest same-code spread on record is animation 3.47 to 3.59 (3.4% of the row), from before the capture dropped `--virtual-time-budget`. So 0.02 is two display steps, and 5% only matters for rows above 0.40 (today the 4K Vulkan lane).
- **A page above its row is a regression until proven otherwise.** css-layout 1x reads 0.40 on a 0.35 row and now FAILs. It is not host drift: on the same binary and host, `cc85cd23dda` (parent) measures 0.35 and `589d7493a0c` (merge of PR #12215, `work/w5-5-layout-engine-chrome159-20261127`) measures 0.41; the LCD pen lane later took it to 0.40. The row stays 0.35.
- **Traps.**
  - Float awk gets the boundary wrong (`0.35 + 0.02` is not `0.37`); keep the integer compare.
  - A row or measurement that is not a plain decimal is an offender (`<page>:unreadable`), not a silent zero.
  - Do not edit the script while a catalog run is using it: `sh` reads it incrementally.
## 2026-11-28 — 1x LCD outline: integer `af_latin` port (`work/webrender-af-latin-hint-20261128`)

- **What changed.** The knot hinter (`_lcd_hint_knots`, `_hstem_knots`, `_hint_commands`; about 590 lines of f64 in `sfnt_glyf.spl`) no longer hints Latin fonts; it stays for fonts behind the Devanagari gate only (below). `src/lib/common/encoding/sfnt_af_latin.spl` is an integer port of FreeType's Latin autohinter in light mode (`afhints.c` / `aflatin.c`): face metrics (standard width of `o`, the six Latin blue zones), scaled metrics (x-height fit of the scale, fitted blues), then per glyph `af_glyph_hints_reload` (directions, weak points), segments, links, edges, blue edges, `af_latin_hint_edges` and edge / strong / weak point alignment. `_glyph_outline` feeds it the raw glyf points (`SfntGlyfOutline.sgo_points`: x, y, tag; composites transformed and rounded) and decomposes the hinted points like `FT_Outline_Decompose` (`_af_commands`: an implied on-curve point is the truncating midpoint of its two HINTED controls).
- **Oracle question settled: FreeType's light autohinter IS Chrome at 13, 14 and 16 px.** The "34..53 px at 13 / 14 px" of the previous lane was the probe, not the hinter: `orc` compared a window 3 px around each glyph blob, and at 13 px the LCD fringe of the NEXT glyph falls inside it for narrow-bearing glyphs (`A T V W Y k f j t`). With the window at 1 px (`ORC_PAD=1`, scratch `afl/orc2`) the FreeType outline through libskia reproduces the Chrome capture with 0 mismatching and 0 non-exact px on a..z, A..Z and 0..9 at 13, 14 and 16 px, and on a..z at 11, 12, 15, 18, 20 and 24 px (one non-exact px at 20). Light and forced-autohint loads are byte-identical.
- **`orc` is blind below about 10 px and to shifts under about 1/10 px.** At 8..10 px the glyph blobs of a spaced row merge and the blob-to-character map slips (it reported 320..680 px there, and `^` / `_` as wrong at 10 px while the page pixels are identical to Chrome's). A 6/64 px vertical move of the dot of `i` changes no output level (the raw-coverage -> level table sends thin coverage to 0). Below 11 px, and for any single-glyph question, compare the PAGE render to the capture (`afl/dl`, `afl/px`).
- **The port equals FreeType 2.14 point for point, except where 2.14 has something Chrome does not.** `afl/cmp.sh` (engine outline vs `ftpath`, command by command at 0/64): 90 printable ASCII glyphs x 19 sizes (6..32 px) x 8 Liberation faces (Sans Regular / Bold / Italic, Serif Regular / Bold / Italic, Mono Regular / Bold), plus 36..48 px and the fractional sizes 853, 896, 1197 and 1216 /64: equal on 101 of the 152 face-size cells; on the other 51 only `i` and `j` differ, by the lift of the dot that 2.14 has and Chrome does not (6..61/64 px, mostly at 6..13 px).
- **Other fonts.** DejaVu Sans, DejaVu Sans Mono and Mono Bold (10..20 px, FreeType with the autohinter forced, `CMP_MODE=auto`): equal but for the same `i` / `j` lift. Every glyph id of nine fonts (the three DejaVu faces and DejaVu Serif, Kacst Book (Arabic), Lohit Assamese, three Liberation faces: about 23,700 glyphs) builds at 13 and 16 px without a hang or an index error (`afl/gall.spl`).
- **FreeType 2.14's diacritic adjustment database is NOT in Chrome 159 (skrifa).** 2.14 (`afadjust.c`) moves an accent or the dot of `i` / `j` up until a whole pixel separates it from the base glyph, stretches tildes and switches blue alignment off under `Ç` / `ç`. Chrome's 8 px `i` has the dot against the stem (2.14 lifts it 40/64 px: a whole row), and a row of accented letters (`é è ê ë á à â ä å í ó ö ú ü ñ ã õ É È Å Ö Ü Ñ ø Ø`, 8..20 px) matches Chrome WITHOUT the database (0..16 mismatching px a row, all cedilla or run-end columns; base 120..540). A first version of the port carried the database and matched FreeType on 84 of 95 Latin-1 glyphs; it was removed. The mandatory spec that caught it: `browser_renderer_spec` / `simple_web_renderer_spec` (8 px text).
- **Chrome-vs-FreeType facts the port depends on.**
  - **x-height threshold is 40/64 at every size.** FreeType's `increase-x-height` (52/64 for 6..14 ppem) is off by default (`AF_PROP_INCREASE_X_HEIGHT_MAX` 0), and Chrome agrees: 8 px `x` is 4 rows, 6 px 3. The old "refuse a round-up that grows the em 1.25 px" rule was this threshold seen from the other side. The fitted blue is the zone's SHOOT (the round `o` top), not the flat `x` top.
  - **The scale change is refused when it moves `max(upem, blue ascenders, -descenders)` by 2 px or more** (`-128 < dist < 128` in 26.6), not when the cap height moves.
  - **`^ _ `` ~` and the other `af_latn_nonbase_uniranges` glyphs take no blue zone** (`_` then sits on a half-pixel centre instead of the descender zone); a glyph selected by index gets the mark through the cmap (`_af_glyph_nonbase`).
- **Catalog (seed1126b, interpreter), base 85ea9caddc5 -> head.** 1x: overview 0.16 -> 0.02, html 0.29 -> 0.05, css-layout 0.40 -> 0.12, css-paint 0.35 -> 0.00, forms-media 0.34 -> 0.04, animation 0.34 -> 0.02, evidence 0.08 -> 0.00, tab-bar 0.02 -> 0.00. 4x: every page unchanged (0.03 0.02 0.02 0.01 0.05 0.02 0.00 0.01): at k = 4 text is above the LCD cutoff and takes the unhinted gray outline. Combo matrix 77 = base.
- **After the rebase on 3cb5a3d3eeb the same head measures higher, with the base.** 1x base -> head: overview 0.17 -> 0.03, html 0.30 -> 0.06, css-layout 0.40 -> 0.12, css-paint 0.40 -> 0.06, forms-media 0.38 -> 0.08, animation 0.37 -> 0.05, evidence 0.18 -> 0.10, tab-bar 0.02 -> 0.00. The rows are min(row, measured), so evidence stays 0.08. What rose between the two bases (evidence 0.08 -> 0.18 on the base alone) is not the hinter.
- **After the second rebase, on a3b55a1bc49 (inline item LayoutUnit ceil in), the 1x pages measure 0.02 0.02 0.09 0.00 0.04 0.00 0.00 0.00** (rows before: 0.16 0.26 0.35 0.35 0.33 0.32 0.08 0.02) and the rows are those values; 4x equals the rows of that base. Both pins hold there (rtl ink 86, darkest pixel 0xFF4B3E5A).
- **Two engine-state pins moved.** `simple_web_renderer_spec` "uses explicit line-height for wrapped text layout" pins the darkest ink pixel of an 8 px page: 0xFF483751 -> 0xFF4B3E5A, which is Chrome's own value (whole image vs Chrome 77 -> 4 px). `browser_renderer_spec` "renders direction rtl Latin text ..." pins non-white ink counts: rtl 87 -> 86 (Chrome 87; owner decision 2026-11-28) while the line's mismatch against Chrome fell 88 -> 84; what is left there is the rtl run's pen phase (`web_render_rtl_run_pen_phase_residual_2026-11-28`); the owed quiet-window wall-clock A/B has its own shard, `web_render_af_latin_port_wall_clock_ab_owed_2026-11-28`.
- **Interpreter cost: field arrays, not records.** The first port kept each point as 13 slots of one flat array (`p[i * _PS + _P_FX]`) and cost 3.1 ms a glyph against about 1.5 ms for the knot hinter. Measured per operation on the interpreter lane: a store through two module constants 0.52 us, through literals 0.26 us, into a one-field array 0.16 us; a call of a one-line helper 1.1 us more than the inline expression; `push` 0.35 us an element against nothing for `[0; n]`. One array per field, `[0; n]` allocation, inlined `abs` / `FT_MulFix` in the per-point loops and interpolating `py` against `oy` in place (FreeType copies both to `u` / `v`) brought a whole outline build (parse memo, hint, decompose, frame) from 4.05 ms to about 3.0 ms a glyph against 2.5..2.9 ms on the base (62 glyphs at 13 and 14 px, interpreter, minimum of eight alternating runs at head bbbc1cf0e87). Trap: an element of a nested array is a COPY (`val a = bundle[0]; a[7] = 1` does not write the bundle), so the field arrays are separate parameters.
- **Perf was argued from counts, not from page wall time.** The box ran at load 20..30 (other lanes, bootstraps): the same page took 3.2, 6.7 and 9.6 CPU-seconds in three rounds, on both sides, so an alternating page A/B cannot resolve 2 % (4 rounds, medians: total -5.8 %, single pages -31 %..+17 %). What is stable: outline builds a page (a temporary `print` in `_glyph_outline`: evidence 40, tab-bar 54, overview 74, css-paint 98, animation 102, css-layout 103, html 113, forms-media 139) times the build cost above (+0.5 ms): 20..70 ms on pages of 3..20 s, 0.3..0.9 %. RSS equal (about 870 MB both sides). Interpreter dispatch counts (`SIMPLE_INTERP_PROFILE=1`, whole 1x render, head against base 3cb5a3d3eeb): html 223,697,890 -> 224,324,954 (+0.28 %), css-paint 350,726,239 -> 351,168,972 (+0.13 %).
- **Devanagari-gated fonts keep the knot hinter.** With the Latin port on Noto Sans Devanagari, `devanagari_mark_position_chrome159_spec` (in-development) fell from 8 of 9 to 6 of 9: the low u-matra (glyph 702, unhinted y -3.41..0.26 px at 16 px) is centred on a half pixel by the Latin stem rule (-3.16..0.98) and its last ink row is lost (AC-8, AC-10); the knot hinter had it at -4.16..0. No hinting at all gave 4 of 9 and `devanagari_render` 9 of 10; the port without blue zones 4 of 9. FreeType hints these glyphs in its `deva` style (own blue strings, top-to-bottom edge order, matras as non-base), which is the real fix; until then `_glyph_outline` sends an `_lcd_area_font` font through the old knots, and its outlines are identical to the base (all 1,110 glyphs of Noto Sans Devanagari at 13 and 16 px, `afl/gall.spl` checksums).
- **Not ported / open (bug shards).** The superscript / subscript styles `latp` / `latb` and every non-Latin style (Cyrillic, Greek, Devanagari keep the Latin zones or the area mask) (`web_render_af_non_latin_styles_not_ported_2026-11-28`). The cedilla of `ç` / `Ç` is the one accent that still differs from Chrome (7 px a glyph at 16 px; FreeType 2.14's rule for it is not Chrome's either) (`web_render_af_cedilla_hint_differs_from_chrome_2026-11-28`).
- **Found on the way: the last ink column of a run's last glyph is not painted** (base too), nor the left fringe column of its first glyph (`A` at `left:10px` loses x = 9). After the port these are the whole residual: the lane's fixture has one such px per row, and the previous lane's glyph fixture (`fx2.html`: a..z, A..Z, 0..9 at 13 / 14 / 16 px and Bold, through the page path with glyph-index selection) went from 621 mismatching px to 8, all of them first or last ink columns. It comes back when more text follows in the run; a wider box does not bring it back. Red in-development spec `lcd_run_end_ink_column_chrome159_spec`, shard `web_render_lcd_run_end_ink_column_not_painted_2026-11-28`.
- **Tools (lane scratch `afl/`, not in git).** `orc2` (`orc` plus `ORC_PAD`, `ORC_XH` = FreeType `increase-x-height`, `ORC_V` per-pixel dump), `cmp.sh` / `cmp2.sh` / `cmpf.sh` (ASCII / Latin-1 codepoint range / fractional size against `ftpath`, exact), `sweep.sh` (sizes x faces), `dl` (mismatch count and list for a row band), `px` (ink grid, Chrome | engine), `nw` (non-white counts), `reg` (region mismatch, summed delta, darkest pixel), `prof.spl` (per-phase microseconds of the hinter on the interpreter), `ab.sh` (alternating page A/B).
  - Trap: `go` and `pass` are reserved words; a variable of that name is a parse error that names only the token.
  - Trap: a `c = c + 1` one level too shallow closes the `while` above it and spins without output; the 900 s probe timeout hid it for three minutes.
  - Trap: `bug-db-shard.shs check` passes a shard that has lost its `bugs_active` table (a greedy rewrite of the log rows ate it here); after editing a shard by script, count its tables and its active row.
  - Trap: a newer FreeType is not a better oracle. Check the feature against a Chrome capture at the smallest size first: a rule that moves a contour by a whole pixel shows there and nowhere else.

## 2026-11-28 combo-matrix 77 -> 130 regression (#12385)
- Culprit: 3822f0bdb58 (commit 5358ad442c6) ceiled EVERY `#text` piece in
  `_lay_flex_item_max_content_width_inner` (layout_text.spl). Inline pieces of one line
  (`ab <code>cd</code> ef`) are not boxes; ceiling each grew shrink-to-fit tables/buttons
  by up to 2 px (tt-td-*-w/-p, tt-*-button-c, tc-button-*-t, ln-tt-*: 68 new ids).
- Fix: ceil only when `row_flex` (each text child is its own anonymous flex item).
  Pinned by the "split inline text" case in overlay_inline_css_layout_parity_spec.spl.
- Trap: a matrix width creeping by exactly 1-2 px across every button/td cell is a
  per-piece rounding change in max-content, not a font change. Bisect with a mini page
  through `layout_geometry_diff.spl simple-geom` (~2 s) before running the full matrix (~25 min).
## 2026-11-28 — gray AAA: narrow glyphs replay their walk too (`work/webrender-glyph-raster-cost-20261128`)

- **Measured cause (bugs `web_render_4x_run_phase_glyph_raster_cost_2026-11-28`, `web_4x_gray_glyph_aaa_first_phase_walk_interpreter_cost_2026-11-28`).** A temporary print per `sfnt_gray_outline_raster` call on html / css-paint / animation 4x: calls == distinct (outline, phase) cells (391 / 322 / 239), no memo drops. The phase-cell cache does not repeat work; a new quarter phase costs one replay. The repeat was elsewhere: 69 / 67 / 52 calls were full re-walks, mostly because a narrow glyph (ir width <= 32, padded area <= 1024: most 64 px lowercase) takes `_lcd_aaa_mask`'s mask plane, which was never recorded.
- **Fix.** The mask-plane walk records like the SafeRLE one (`_aaa_walk` writes those rows through `_aaa_trap_row`, which has the mask plane), and `_gray_aaa_replay(.., mask)` replays a record into either blitter: clip irl..irr and `_aaa_trap_row` for the mask plane, 0..aw and `_aaa_trap_row_gray` for SafeRLE. The walk depends on the blitter only through the head sentinel's left-clip x; `_aaa_walk` drops a record whose edge-order test reaches that sentinel left of the sample bounds, so a kept record from one blitter replays into the other (Nunito 65 px `e`/`x`, 73 px `z`/`J`, 55 px `bdgpqEL` flip blitter between phases).
- **Trap: convexity is not translation-invariant.** After the f32 point rounding, Nunito `.` at 64 px is convex at phases 1..3 only and `I` at 60 / 69 px at some phases. A convex phase takes `_aaa_walk_convex`, so a replay there is wrong (13 bytes off on `.`). `_gray_aaa_convex_at` re-tests single-contour paths at the target phase; rectangles are never recorded (mask plane draws them with `_aaa_fat_rect`). Html 4x after: 182 first walks, 190 replays, 19 re-walk calls over 18 unrecorded outlines (6 convex, 6 fat rect, 6 aborted records); the after-split was measured on html only.
- **Gain is small.** Interpreter dispatches at 4x: html -0.15 %, css-paint -0.08 %, animation -0.32 %, evidence -1.85 %, tab-bar -1.73 %; 1x: html +0.01 %, forms-media +0.04 %, css-layout -0.03 %, the rest within noise (same-code repeats differ by ~2k); the 1x pages have a few gray (large) glyphs and the per-replay convex test costs a little more there than it saves. html 4x user CPU and max RSS: no regression (within noise, 3 alternated rounds). All 16 PPMs byte-identical. A cold 64 px first walk is ~124k dispatches: points 2k, edge build 20k, sort 6k, edge stepping 49k, rows + flush 47k; a replay ~80k, almost all row writes. Nothing there repeats, so trimming statements does not pay (dropping the accumulator clamps saved 2.6 % of a replay); the seed-kernel or JIT options in the first-phase bug remain the real fix.

## 2026-11-28 — button / input-button label width and pen at device scale (`work/webrender-button-label-cluster-20261128`)

- **Spec:** `test/01_unit/browser_engine/button_input_device_width_chrome159_spec.spl` (rewritten with Chrome 159 columns at k = 1 and 4; the old assertions were not measured, and one of them, "no device-extra-width on a grown / min-width flex button", contradicted Chrome).
- **Huge fonts.** `_measure_button_label_width_milli` oversampled a 200 px label at only 2x (cap 512) and rounded the run to a whole px, so `Go` was 267, not 266.797. A capped oversample now takes the run's exact `width_milli` as a LayoutUnit of a device px. Chrome sizes a 200 px label identically at k = 1 and k = 4.
- **Input buttons.** `inline_item_width_err_milli_with_lead` had no `<input type=submit|button|reset>` branch, so the pen after one was whole px (k = 1) or taken from its device-snapped box (k = 4). The label helpers live in `layout_text.spl` (`input_button_label_text`, `input_button_label_exact_milli`).
- **Right edges at k > 1.** An atomic button / input-button on a line now records its device extra width as `round(k x exact right) - snapped left - k x bw` (`inline_control_device_delta_milli`), not a width rounded on its own: after a 108.383 px input, a 108.383 px button spans 434..867 device px, not 434..868.
- **Follower pen at k > 1.** `inline_button_width_err_milli` used the k = 1 label width. Chrome shapes at the device size (`Exercise controls` 119.5078 at k = 4 vs 119.4844). The column-level ink threshold (160) cannot see this; dark-run starts (green < 128) per device row can (AC-5).
- **Wrapped rows at k = 1.** The wrap loop now records `inline_button_k1_snap_px` for an auto-width button, as the nowrap row does.
- **Still open.** Sized / grown / min-width flex items (div or button) drop the row's exact carry (`web_render_flex_button_device_width_gate_mismatch_2026-11-28`, numbers in the shard). Glyph runs above ~512 device px paint shrunken or not at all (`web_render_glyph_run_over_512_device_px_not_painted_2026-11-28`).
- **Probe recipe.** Chrome: headless `--force-device-scale-factor=k --screenshot` plus `--dump-dom` with a load script that writes `getBoundingClientRect` into a `<pre>`. Decode the PNG with `std.common.image.png_decode` in the probe (the playwright ffmpeg has no PNG decoder). Render Simple only as tall as the bands you measure: it shrinks the canvas, not the resolution.

## 2026-11-28 — CSS comments in rule bodies, the fractional follow-ups (`work/webrender-css-comment-frac-20261128`)

- **CSS comments (`core_css_rules`).** The rule scanner splits a `<style>` sheet on `{` `}` `;` and never removed `/* */`, so `{/* a:1;b:2 */}` leaked `b:2`, a comment before or inside a selector made the selector fail, and a comment inside a value broke it. `_css_strip_comments` now replaces each comment with a space before the custom-property pre-pass and before the rule scan (CSS Syntax 3: comments are consumed before tokenizing). It is quote-aware (a `/*` in `"..."` / `'...'` is string content) and a sheet without `/*` is returned untouched. Pinned by `css_rule_body_comment_chrome159_spec` (0/5 -> 5/5; values from `getBoundingClientRect`).
- **Fractional follow-ups, re-measured on base `2bc96bcf7de` before fixing.** Items 1 (text on a `top` svg line), 2 (12.5 px inline-block below the strut), 6 (clamped svg width) and 7 (text in a `middle` box) already matched Chrome at k=1 and k=4; only the shard's numbers were stale (measured at `8b2da8a67a1`). Re-measure before fixing a shard written on an older base.
- **Item 3 was a crash, not a geometry bug.** The clearance code for a `clear` block that is the first in-flow child of a box without top border / padding read `st.contain_layout` / `st.contain_paint`, which `Style` does not have. The interpreter only reports a missing field when the line runs, so every such page stopped with `semantic: undefined field 'contain_layout'` and the parent-collapse logic beside it was never exercised. Containment is an attribute in this engine (`node_contain_layout`, `contain_value_contains_paint`). With the read fixed the existing logic matches Chrome (k=4 rows 123..162).
- **Item 5: `<br clear>`.** `presentational_attr_decls` had no `clear` mapping (HTML UA sheet: `left` / `right` / `all` / `both`); it is checked only for `<br>`, outside the per-element prefilter. The cleared line also took the float's whole-px bottom; it now takes `float_ctx_clear_bottom_frac` like a cleared block (k=4: 692 -> Chrome's 695).
- **Item 4: viewBox edges of a whole-px svg.** The coverage path (fill the fully covered device px, blend the edge px) ran only for a fractional used size. A whole-px box whose viewBox puts a shape edge between CSS px (`min-height:17px` on 3:1) now takes it too, and the edge blend also runs at k=1 (Chrome blends there: row 70 `fa2afa`, Simple `fa2bfa`).
- **Pins:** `fractional_layout_followups_device_rows_chrome159_spec` (all 7 items, k=1 and k=4; red on base: the item-3 page does not render).
- **Probe recipe without sips / magick:** `decode_png_to_argb` reads Chrome's screenshot in a scratch `.spl`, and the same query set runs on `simple_web_layout_render_html_pixels_engine2d_at_device_scale`. Calibrate on a known row first (middle 40x20 = 13..92 at k=4).
- **Side effect of the clearance fix:** `svg_fractional_size_interactions_chrome159_spec` (0/9 -> 9/9) and `float_fractional_height_clear_chrome159_spec` (0/10 -> 10/10) were red on base because every case in each file shared the crashing page path. The older `fractional_layout_followups_chrome159_spec` stays 3/5: AC-1 and AC-3 pin Draw IR props (a `device-y-offset` the text command never carries; a 330 + 3/4 split where the lane emits 331 - 1/4). Both land on Chrome's device rows; pin device rows, not the internal split.
- **Name check before writing a spec:** `ls test/... | grep <name>` first; the Write tool replaced an existing spec of the same name here (caught by `git status` showing `M`, not `??`).
- **Review fixes (same lane).** (1) The whole-px svg coverage path is gated to `fractional or (edge_frac and radius == 0 and opaque)`: a rounded (`rx`) or translucent rect sent there lost its partly covered edge px at k=1 (Chrome `f744f7` / `eba1eb` at x=2 of `rect x=3.4` in a 16 px `0 0 24 24` svg); pinned as item 4 of the device-rows spec, red with the wide gate. (2) `_css_strip_comments` now skips a backslash-escaped quote, ends a bad string at its newline (CSS Syntax 4.3.5) and does not open a comment inside an unquoted `url(...)` (4.3.6); AC-6 of `css_rule_body_comment_chrome159_spec`. (3) CSS `contain: layout` (and `strict` / `content`, which imply layout and paint) is a `Style` field and blocks parent-child margin collapse and clearance through the parent; `css_contain_layout_margin_chrome159_spec`. The HTML `contain` attribute is still read too (Chrome ignores it; not pinned).
- **Trap: a spec string literal can lose its escapes.** In a long CSS literal with several `W-STR-BRACE-001` groups, every `\n` from a group holding `\"` to the end of a later group stayed undecoded, so the renderer saw a different sheet and the spec failed for a reason outside the code under test. Print the literal from a probe spec when a CSS spec fails oddly; write such groups as `{{ ... }}` pieces. Filed: `doc/08_tracking/bug/str_literal_brace_group_with_escaped_quote_skips_escapes_2026-11-28.md`.
- **Second review pass (2026-11-28 evening).** The three FIX items were already in the code; the pass added specs that a mutation turns red, because the first cases passed with the feature broken (`height` came last, so a leaked declaration lost anyway). AC-7 / AC-9 now leak a `width:40px` inside the comment: `_css_byte_escaped` forced false turns AC-7 red, ignoring the bad-string newline turns AC-9 red; AC-8 covers `url(//x/*y.png)`. The svg gate widened to `fractional or edge_frac` turns the rounded / translucent item-4 case red, and that case passes on base. `css_contain_layout_margin_chrome159_spec` AC-3..5 pin `strict` / `content` / `paint` (Chrome: `contain:strict` with no height is 0 tall, size containment) and the value helpers directly, since `overflow_hidden` from paint containment alone already blocks the collapse.
- **Trap: mutation-test a new parser spec.** Put the probe declaration where a mis-parse changes the box (a leaked width), not last in the rule; otherwise the spec is green with the fix removed.
- **Owner note.** Upstream's bug row for `css_rule_body_comment_decl_leak_2026-11-28` says the earlier p3-sweep fix was postponed by owner directive ("css html fixes to postpone"). The merged row keeps that log line beside this lane's.

## 2026-11-28 — Draw IR paint order: atomic inline / flex / grid units and layers on the Appendix E scopes (`work/webrender-float-paint-order-20261128`)

- **Base.** `ba32f7509eb` gave `_html_draw_ir_node_paint_order` CSS 2.2 Appendix E scopes: `scope_blocks`, `scope_floats`, `scope_inlines`, with a float or an opacity/backdrop group as a sub-scope (`_html_draw_ir_emit_scope`). That fixed `web_render_float_painted_under_later_block_background_2026-11-28`. This lane adds to the same design; it does not replace it.
- **Chrome 159 (measured, k = 1 and 4, `float_paint_order_chrome159_spec`, 12 cases; 6 failed on the base).**
  - An inline-block pulled over a float by a negative margin paints over the float; so does the inline-block of an EARLIER block when a later float is pulled up over it. A 20px inline-block in a 10px block paints over the next block's background. So `inline-*` belongs to Step 7, not Step 4.
  - Two grid items, or two flex items, the second pulled 60px over the first: the second item's background covers the first item's text. An item paints as one unit.
  - An `opacity:0.5` block paints over a later block pulled up under it (`#55aa00` = green over yellow): a block-level opacity box is a layer (Step 8), not a Step 4 block.
- **Added** (`simple_web_html_layout_renderer_paint_layout.spl`; no layout change).
  - A sub-scope is now anything with `scope_self[i + 1] == i`. An atomic inline (`display: inline-*`) and a flex or grid item (`_html_draw_ir_lays_out_items` on the parent) open one and are listed in `scope_inlines`, so each paints whole at its tree slot in Step 7. A flex or grid item ignores `float`.
  - `_html_draw_ir_emit_scope` skips block-level groups in the Step 4 loop and emits them after the inline content; an inline group still paints at its slot. Each group stays one contiguous run.
- **Workaround (named fix).** A block-level form control (`_html_draw_ir_is_form_control_box`) is a sub-scope listed in `scope_inlines`, in tree order. It must be a sub-scope: listed alone, a `display:block` `<button>` painted its background over its own block child (Chrome 159 paints the child on top; AC-13). Its value text carries no font identity, and Engine2D `draw_text` paints such a run with the face the previous text command selected (also across frames). Emitting a `display:block` input before the page's text made the CPU frame of `direction_rtl_bidi_order_chrome159_spec` differ from the Vulkan frame by 132 px (AC-6), and its AC-1..3 index text commands by position. Bug `engine2d_plain_text_inherits_selected_face_2026-11-28`; drop the form-control test once the value run has its own face.
- **Not changed (open).** A block inside an inline box paints in Step 4. A transformed box is not a layer. A non-positioned layer and a z-auto positioned box are not interleaved in tree order. Flex / grid `order` does not reorder painting. Hit-testing without generated content breaks ties by arena order. `z-index` on a static flex or grid item is not honoured. An opacity box inside a float or unit stays in that unit. An inline-level opacity group paints at Step 7. A `display:block` form control overlapped by a float now paints over the float (the deliberate trade above). A negative `z-index` is parsed as positive (`parse_int` drops the sign; bug `web_render_negative_z_index_parsed_positive_2026-11-28`), so the absolute / fixed exclusion from flex / grid items is unreachable and unpinned.
- **Traps.**
  - An inline-block is NOT a probe for "item text over the next item": on the scope design before this change it was a Step 4 block and already painted under the later item. Use real text and count pixels that are not the covering colour.
  - Use a solid `vertical-align:top` inline-block as the "inline content" probe for float cases: its rows are exact at k = 1 and 4, where glyph ink is not.
  - Chrome's `opacity:0.5` green over white is `#7fd47f` on most columns but `#7ed47e` on some at k = 4; pin the float column, not the block column, inside an opacity group.
  - `diff a b | cut ... && echo SAME` prints SAME on a difference (the status is `cut`'s). A keyword sweep for float / opacity specs misses what an order change breaks: also run specs that mention `draw_ir`, `outline`, `z-index`, `scrollbar`, `::before`, `overflow`.
  - Wall clock and user CPU are noise at host load 15-30 (css-layout medians moved -1% to +6% between identical runs); compare `SIMPLE_INTERP_PROFILE=1` dispatch totals instead.
  - On seed `wr-seed1126b`, `float_fractional_height_clear_chrome159_spec` (0/10) and `float_paint_stacking_order_chrome159_spec` (1/3) fail on semantic errors on base and lane alike (`Style` has no field `contain_layout`; `DrawIrComposition` has no field `commands`): compare failing test names and expected text, not just counts, before calling them "equal to base".
  - Perf of the unit recursion (`order` passed by value through `_html_draw_ir_emit_scope`): a Draw IR render of 200 / 800 inline-blocks costs +15.8k / +62.6k interpreter dispatches over base (about 79 per unit, linear), wall within 1 %, RSS equal. Measure through `simple_web_layout_render_html_pixels_engine2d_at_device_scale`: `examples/06_io/ui/web_render_page_ppm.spl` on such a page showed lane = base within 200 dispatches, i.e. it never reached this code.

## Negative z-index paint order — 2026-11-28 (work/webrender-negative-z-index-20261128)

- **Bug** `web_render_negative_z_index_parsed_positive_2026-11-28`: `z-index` was read with `parse_int`, which skips a leading `-`, so every negative-z box opened a positive context and painted on top. Both z-index sites (`declarations.spl` and `decl_apply.spl`) now call `parse_signed_leading_int(value.trim())`. `parse_int` keeps its unsigned contract: 164 callers, none of which gained or lost a sign. Same-class sign drops remain at `text-indent`, `outline-offset` and the logical insets (`inset-*-start/end`), which are unfixed.
- **Paint step** (CSS 2.2 Appendix E Step 3): `_html_draw_ir_opens_context` takes every positioned box. `_html_draw_ir_emit_scope` sorts a context's child contexts once (ties in tree order), emits the `z < 0` prefix right after the context root and before Step 4, and emits the rest where it did before.
- **Trap — the document has no root node.** Context 0's html/body boxes are ordinary Step 4 blocks, so a negative context painted before them is covered by body's white fill. When context 0 has a negative child, the leading `#root`, `html` and `body` blocks are emitted before Step 3; `body` only when `html` has no background, meaning body's is the propagated canvas one. The tree has a `#root` node ahead of `html`, so a scan that expects `html` first stops at once.
- **The `is_item` absolute/fixed guard (#12425) is still unreachable.** Unreachable by construction: an absolute or fixed box always opens a context. A mutation run that removed the clause stayed green, but the source was restored 30 s into the run, so that run is not evidence. AC-5 pins the behaviour, not the line. With only the sign fix and no paint step, AC-3 and AC-5 pass and AC-1, AC-2 and AC-4 fail.
- **Still open:** `z-index:auto` on a positioned box is stored as 0 and opens a z=0 context, so a negative child of a `position:relative` wrapper paints over the wrapper's background, not under the parent context.
- **Spec:** `test/01_unit/browser_engine/negative_z_index_paint_order_chrome159_spec.spl` (k=1 and k=4, Liberation Sans on both sides, Chrome 159 window 400x300, PNG read back through a canvas page). 0/5 on base `1f1ebb62124`, 5/5 on the lane.
- **Gates vs base:** 1x catalog rows are equal, the matrix is 74 on both sides, and interpreter dispatches are forms-media +0.004 % and html +0.001 %. No catalog page uses a negative z-index.
- **Also checked:** AC-6 pins the 1x catalog entry (`simple_web_render_html_to_pixels_with_engine2d_backend`). `overlay_zindex_list_img_raster_spec` (6/6) and `simple_web_html_layout_renderer_coverage_spec` (37/39) are equal on lane and base; both use `z-index:-1`. `style_property_id.spid_parse_int` (the hot-slot path) was already signed. The 4x catalog rows are equal on both sides.
- **Trap, caught in review:** if `body` or `html` is an opacity/backdrop sub-scope (a Step 8 layer), the early push must stop there. Otherwise the layer is emitted twice. AC-7 and AC-8 pin this. Still open: opacity < 1 is not a stacking context in Draw IR. Chrome paints a negative child inside the 50 % group (k=1 column 50: `#7ed47e` 0..19, `#d47e7e` 20..39); Simple paints it opaque under the group. When a context root's deferred outline meets a negative child, it is flushed before the child rather than in the outline phase.

## Negative CSS lengths — 2026-11-29 (work/webrender-css-negative-lengths-20261129)

- **Bug** `web_render_negative_css_lengths_parsed_positive_2026-11-29`: same root as the negative z-index bug. `parse_int` skips a leading `-`, and `decl_apply.spl` used it for `text-indent`, `outline-offset`, `inset-inline-start`, `inset-block-start` and the start components of `inset` / `inset-inline` / `inset-block`. They now use `_decl_signed_int_or_zero` (whole px, unit-blind, as before). `parse_int` is unchanged (164 callers).
- **Audit — already signed:** `margin*` (`_decl_*_margin_*`), `top`, `left`, `order` (`_decl_signed_int_or_zero`), `letter-spacing`, `word-spacing` (`_decl_signed_spacing_milli`), `translate` (`parse_signed_nth_length_milli`), `z-index`, `text-underline-offset`.
- **Trap — do not sign `right` / `bottom` / end insets.** `Style.right_px` / `bottom_px` use `-1` as `auto` and layout tests `>= 0` (`layout_foundation` ~3346..3686), so a signed `-20` would read as auto. Needs `right_auto` / `bottom_auto` flags like `left_auto`; pinned red by the in-development hand-off spec `negative_end_insets_chrome159_spec.spl` (with Chrome 159 rows).
- **Gap — `text-indent` on an atomic inline.** text-indent is applied only at text paint (`line_base_x = text_x + st.text_indent_px`), so a first-line inline-block ignores it (Chrome x 20..49, Simple 40..69 with `padding-left:40px;text-indent:-20px`). Same hand-off spec.
- **Not fixed — `background-position` negative lengths.** `_background_position_value` encodes keywords / percentages as -1000..-1100, and the two-url layer plan re-reads its fields with `parse_int`; a sign fix there needs an encoding change.
- **Spec:** `test/01_unit/browser_engine/negative_css_lengths_chrome159_spec.spl` (k=1, k=4 and the 1x catalog entry; Liberation Sans both sides; Chrome 159 window 400x300, PNG read back through a canvas). Base 0aed24ae8f3 0/8, lane 8/8. The text-indent probe is the ink extent of `HHHH`: base is exactly Chrome + 40 px, so the glyph raster already matches.
- **Gates vs a fresh base worktree (0aed24ae8f3, same seed):** mandatory specs, negative z-index, float / RTL order and `negative_offset_and_order` equal on both sides; matrix 74 / 74; 1x and 4x catalog rows identical; interpreter dispatches forms-media +0.006 %, html +0.0004 %, 1x PPMs byte-identical. No catalog page uses a negative text-indent, outline-offset or logical inset.
## 2026-11-28 — Glyph runs above 512 device px paint (2048 cap + atlas tiles) (`work/webrender-glyph-run-512-20261128`)

- **The limit was the device FONT SIZE, not the run width.** A 636 device px wide run at 512 device px (128px at k = 4) painted exactly as Chrome; 544 device px (136px at k = 4) and 530px at k = 1 painted no ink. About 25 gates said `font_size > 512`: the Draw IR font-size parse (`_engine2d_draw_ir_text_font_size` returned **12** above it), `font_render_config_valid`, the FontRenderer glyph / staging / metric gates, the layout resolver `_resolve_font_metrics_with_language_config_uncached` (a k = 1 run above 512 then had no advances and took the 5x7 bitmap fallback), and the SFNT raster, measure, outline, advance, line-metric and kern entries (`sfnt_glyf.spl`, `sfnt_kern.spl`).
- **Fix.** One bound: `FONT_RENDER_MAX_SIZE_PX` (`text_layout/font_types.spl`) and `SFNT_RASTER_MAX_SIZE_PX` (`common/encoding/sfnt_kern.spl`, imported by `sfnt_glyf.spl`), both 2048. A Draw IR size above it paints AT 2048, never at 12 px. Sizes <= 512 take the same code path as before.
- **Second cap: the 1024 x 1024 glyph atlas.** `_stage_text_active` resets the atlas once on overflow, then used to stage an invalid batch (ink dropped). Now it sets `staged_atlas_overflow`, and `Engine2D._draw_text_atlas_tiles` redraws the run as tiles: per glyph, per <= 512 px window, `FontRenderer.set_atlas_tile` + a normal `stage_text_with_advances_configured` (same pens) on a fresh atlas, one quad per batch. Tile passes take the phase-0 cell (no deferred cells, no quarter-phase pass). A 1500px `G` at k = 1 (980 x 1063 px glyph) matches Chrome's columns and ink count.
- **Chrome 159 (`glyph_run_over_512_device_px_chrome159_spec`, ink box of `<span style=font-size:Npx;line-height:1>Go</span>`):** 128@k4 x 25..661 y 75..437; 136@k4 x 27..702 y 79..464; 500@k1 x 25..645 y 74..427; 530@k1 x 26..684 y 79..454; 800@k1 x 40..1033 y 118..684; 1500 `G`@k1 x 75..1054 y 222..1284; `Hamburg on` 136@k4 (ten 544 device px glyphs, more than one atlas: drawn in tiles, verified) x 44..2958 y 64..571. Simple is within 1 px and 1 % ink on all of them (136@k4 and `Hamburg on` are exact boxes). Before the line-metric gates were lifted the 1500 `G` sat 6 rows high and the 800px span box was 900 tall, not 894: the SFNT line metrics were capped too. Base: 2/7, lane 7/7.
- **Above 2048 (open).** `G` at 515px k = 4 (2060 device) paints at 2048: x 103..1439 y 304..1753 vs Chrome 103..1448, 305..1763. At k = 1, 2100px gets no layout advances (the resolver stops at 2048) and paints the 5x7 bitmap fallback: present but blocky.
- **Tile fallback scope (open).** Only `draw_text_with_advances_configured` falls back to tiles. The shaped and glyph-run stagers and `draw_text_configured` lifted their size gates but still drop a batch that overflows the atlas (as before). `staged_atlas_overflow` is cleared only in `_stage_text_active`.
- **Split out:** a 200px `<button>` label is 5 CSS px low at EVERY k (k = 1: Chrome y 48..189, Simple 53..194) — a layout cause, `web_render_button_huge_font_label_5px_low_2026-11-28`. The spec pins that label by size only.
- **Traps.**
  - `env_get("X") ?? "Go"` in a probe gave "" (not "Go") for an unset variable on seed `wr-seed1126b`: the page lost its text and looked like a paint regression. Test the value against "".
  - `perl -i -p script.pl file` reads `script.pl` as an INPUT file; use `perl -i -p -e 'do "./script.pl"' file`.
  - The blend seed cannot run `bin/simple test` on base `bb987d874a9` (`unknown decorator @representation_boundary` in `test_runner_client.spl`); use `wr-seed1126b`, which `lane_gates.shs` already uses.

## Percentage-width buttons and input buttons — 2026-11-29 (`work/webrender-button-percent-width-20261129`)

- **Bug** `web_render_input_button_percent_width_ignored_2026-11-28` (now `fix-implemented-verification-pending`). On base `94af735ea66` the filed 8 px box no longer reproduced; what remained was a set of `%` paths that each resolved the sentinel (`width_px < 0`) wrongly. Spec: `test/01_unit/browser_engine/button_input_percent_width_chrome159_spec.spl` (3 pages, k = 1 and 4, Chrome 159 window 400x300, same sans-serif face; base 0 of 3, lane 3 of 3).
- **Flex row: the percentage was applied twice.** The row loop set `remaining_w` from the percentage but handed `layout_with_style` the sentinel, which resolved it again against the item's own width: `width:30%` in a 390 px row was 30% of 117 px, for every item kind (a `<p>` too). Now `flex_item_percent_used_outer_milli` resolves it once (content-box frame added, `%` max-/min-width clamped exactly from the RAW style, because `flex_item_percent_style` floors them), the item is laid out with that definite width, its milli remainder rides `item_frac_delta_milli`, and at k > 1 it records its device width. The free-space measure enters a `%` item at its clamped hypothetical size (`width:80%;max-width:25%` no longer forces a shrink). Wrapped rows measured a `%` item as the whole line (`if cst.width_px < 0: iw`); now its used width.
- **Trap — `<= 0` auto-width gates admit the `%` sentinel.** `plain_button_item`, `auto_button_err_total`, `wrap_frac_delta`, the `layout_with_style` button device-extra tail and the inline auto-button / input-button err paths all tested `width_px <= 0` (or `min/max_width_px <= 0`) for "auto", so a `width:30%` or `max-width:10%` button took the auto button's label-fraction snap. Use `== 0`.
- **Block line: a sized control is exact.** `sized_button_outer_milli` (px + LayoutUnit remainder, or `%` of the block parent's content width) makes the pen error carry past a sized button / input button, so the auto input after a `width:30%` button ends at 199.5 (column 199), not 198. At k = 1 an input button or sized button may paint 1 px WIDER (`inline_control_k1_snap_px`; paint `_html_draw_ir_k1_extra_w` now takes the signed snap for buttons and input buttons, an auto `<button>` still only narrows); at k > 1 `inline_control_device_delta_milli` gives a sized one k x its exact width (99.9 px is 400 device px).
- **Measure `%` against px twins.** Replacing every percentage by its px value gives identical Chrome pixels, so a row that stays red with px is not a percentage bug. Filed that way: `web_render_sized_button_label_center_subpixel_2026-11-29` (a sized control's label is centred at a whole px, up to 1 CSS px left of Chrome), `web_render_flex_row_input_button_and_fraction_follower_2026-11-29` (an auto input-button flex item drops its label remainder; at k = 4 the item after a fractional one lands on round(CSS x)), `web_render_form_control_px_width_max_width_gaps_2026-11-29` (px `max-width` on controls and fractional px widths in a flex row).
- **Trap — `--dump-dom` lays out at a different viewport.** The rect probe (`document.title` from a script, `--dump-dom`) laid the block page out ~485 px wide even with `--window-size=400,300` (30% came back 145.5). Take block-line widths from the screenshot; only rects inside a fixed-width container are usable.
- **Trap — the opposite overreach: `== 0` on min/max.** Rewriting `min_width_px <= 0 and max_width_px <= 0` to `== 0` in the inline auto-button / input-button pen checks made every `%` min/max non-auto, even one that does not clamp: `<button style="max-width:50%">Go</button>` lost its 0.785 px label remainder (next edges 95 131 for Chrome 94 130 at k=1), and `min-width:2%` opened a 2 device px gap at k=4. A `%` min/max is auto exactly when it does not clamp: `auto_width_min_max_unclamped` (layout_foundation) compares the laid-out box with the `%` of the block parent's content width, and every changed site (two pen checks, `inline_control_device_delta_milli`, the `layout_with_style` button device-extra tail) uses it. Pinned by spec AC-4 (BP_CLAMP). Review follow-ups on the bug shard: a border-box `width:20%;padding:0 50px` flex item is not floored at padding+border (pre-existing), and an abs-pos `left:40.25px;width:30.5px` button now paints col 70 like Chrome (base 69).

## CSS length units in text-indent / outline-offset / logical insets — 2026-11-29 (work/webrender-css-length-units-20261129)

- **Bug** follow-up (d) of `web_render_negative_css_lengths_parsed_positive_2026-11-29`: these read only the first digit run (`text-indent:2em` was 2px, `10%` 10px, `calc(100% - 10px)` 100px).
- **Reuse, no new parser.** Insets (`inset-*-start/end`, `inset`, `inset-inline`, `inset-block`) go through `_decl_inset_exact_milli` like `left`/`top` (`_decl_start_inset_px_milli` / `_decl_end_inset_px_milli`, end sides keep the `>= 0` guard) and now fill `*_milli`. `text-indent` uses `css_length_percentage_milli`, a sibling entry of the calc core: `%` operands resolve against `g_css_calc_percent_basis_px`, and calc() is evaluated at basis 0 and 100 px (it is affine in `%`) to split `[milli-px, percent x 1000]`.
- **text-indent `%`** is of the BLOCK'S OWN content width (Chrome 159: `10%` on a 200px block in a 300px parent is 20px). Carried as `Style.text_indent_pct_x1000` and resolved at paint by `text_indent_exact_milli` (nearest non-inline ancestor); inherits as a percentage (`inherit_from`, `copy_from`, `inherited_digest`, the layout_foundation style rebuilds).
- **Sub-pixel.** Chrome rounds `text-indent:10.5px` to x 11 at k=1 and keeps 42 device px at k=4: whole px round half up, rest `Style.text_indent_milli`, emitted as `device-x-offset` on the first-line text command (subtree dx folded in — the scaler reads the FIRST one). `outline-offset` is TRUNCATED to device px (2.5px is 2 at k=1, 10 at k=4): `Style.outline_offset_milli` -> Draw IR `outline-offset-milli` -> `_dir_scale_style` writes `trunc(k x exact)`.
- **Not fixed — `%` insets** (`left:10%` too): decl_apply resolves insets before the containing block exists. Needs a percent carrier resolved in layout_foundation's `absolute_child_x/y`; new bug `web_render_percent_insets_resolved_as_px_2026-11-29`, in-development hand-off spec `css_length_percent_insets_chrome159_spec.spl`.
- **Spec:** `test/01_unit/browser_engine/css_length_units_chrome159_spec.spl` (k=1, k=4, 1x catalog entry; Liberation Sans both sides, root 20px so rem != em). Base ae3f8f0631f 0/8, lane 8/8. Only `css-paint` uses one of these (`outline-offset:8px`, whole), so catalog rows are unchanged.

## 2026-11-29 — huge font caps unified, linear atlas tile plan (`work/webrender-huge-font-caps-20261129`)

Bug `web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29` (follow-up of the 512 → 2048 lift).
- **One cap.** Every font-size gate above 512 px now reads `FONT_RENDER_MAX_SIZE_PX` (2048; `SFNT_RASTER_MAX_SIZE_PX` in `common/`, pinned equal by the spec). Sites: `decl_apply` computed `em`/`rem`/`%`/fractional size, `engine.draw_text_bg`, `draw_ir_adv` fresh-device admission, paint `_ttf_effective_milli`, `sfnt_font_cache_key_milli_px`, `FontRenderer._lcd_apply_pen_phases` and `resolve_font_metrics_with_language_milli` (these two move together: paint takes its fractional pens from that layout model).
- **Trap: decl_apply DROPPED a computed size above 512 px** — a `40em` / `600%` / `700.5px` element silently kept its inherited size (integer `NNNpx` was never capped). Now clamped to the cap.
- **Kept:** the `ref > 512` reference-grid clamps (font_renderer `_lcd_apply_pen_phases`, `resolve_font_metrics_with_language_milli`) — the reference size only sets grid precision. `FORM_CONTROL_MEASURE_MAX_PX = 512` (layout_text, consumed in layout_foundation) is untouched (other lane's file).
- **draw_text_bg** with the pure-Simple outline face: `horizontal_line_metric` answers 0 without an SFFI rasterizer, so the background was `font_size` tall; it is now ascent + descent each rounded (Chrome's inline content area: Liberation Sans 600 px = 543 + 127 = 670). This applies at EVERY size, not only above 512: Chrome 159 measured 17 / 44 rows at 16 / 40 px k=1 and 72 / 179 at k=4, all ascent + descent at the device size (base painted 16 / 40).
- **Atlas tile fallback is linear.** `FontRenderer.stage_atlas_tile_plan` stages the run ONCE in `tile_plan_mode` (every glyph quad at its final, advance-shifted pen, no atlas cell); `stage_atlas_tile(entry, tx, ty, w, h)` crops one window of one plan entry onto a fresh atlas, keeping the entry's full glyph across its tiles. Entries are the STAGED quads, so a tile can no longer pick the wrong glyph when the layout is not one entry per codepoint (the old loop counted codepoints `gi` against layout index `i`; latent with the pure-Simple fallback layout, which is one entry per codepoint). Measured glyph-cache lookups (the spec's atlas-tiled 1800 px `Hamburg`, 7 glyphs): 994 → 70, pixels identical (ink 2944615 both sides). Wall time did not move: rasterising the glyphs dominates and no cache eviction was observed at 1800 px.
- **Not fixed:** at k=4 a CSS size above 512 px is above 2048 device px and still paints at the cap; a fractional em box width at k=4 (`.5em` of 700.5px = 350.25 CSS) lays out at 1400 device px against Chrome 1401 (layout, not this lane); `height:.1em` on a huge-font block fills the viewport (also on base; bug `web_render_em_height_on_huge_font_fills_viewport_2026-11-29`).
- **Spec:** `test/01_unit/browser_engine/huge_font_caps_unified_chrome159_spec.spl` (k=1 glyph boxes, k=4 em boxes, k=4 tiled fractional and non-ASCII runs, draw_text_bg at 600 px, tile-run lookup bound).
## Percentage insets and negative end insets — 2026-11-29 (work/webrender-percent-insets-20261129)

- **Bugs** `web_render_percent_insets_resolved_as_px_2026-11-29` and follow-up (a) of `web_render_negative_css_lengths_parsed_positive_2026-11-29` (both `fix-implemented-verification-pending`).
- **Percent carrier.** `Style.left_pct` / `top_pct` / `right_pct` / `bottom_pct` (percent x 1000, signed) hold a plain `%` inset of an absolute or fixed box; its px / milli are 0 so a translation decl_apply folds in survives (`_decl_start_inset_parts`). `style_with_resolved_percent_insets` (layout_foundation) ADDS basis x pct, LayoutUnit-floored, and clears the slots. `absolute_percent_inset_style` picks the basis the placement code already measures from: the parent's padding box (`containing_w + pad_l + pad_r`, `content_height_limit + pad_t + pad_b`), the viewport for fixed and for a box with no positioned ancestor. It is applied once where `cst` is built at the four abs sites in layout_engine (block flow, column flex, both row-flex loops), so `absolute_child_x/y`, `absolute_outer_width`, `absolute_child_style`, the frac-milli helpers and `absolute_box_snap` all see resolved px.
- **Auto-height containing block.** At placement the padding box of an auto-height block is only its padding, so `_adjust_positioned_container_abs_bottom_children` re-resolves a `%` top (and a `%` bottom with top auto) against the final padding box: Chrome 159 `top:10%` in a 60 px auto block is 6 px.
- **Signed end insets.** `right` / `bottom` keep `-1` as the stored auto (draw IR, animation computed values unchanged); `Style.right_auto` / `bottom_auto` (from `_authored_inset_auto`, which gained an `axis_index` so `inset-inline: a b` reads `b` for the end side) say a NEGATIVE value is set. Every layout test `right_px >= 0` / `bottom_px < 0` is now `right_inset_set()` / `not bottom_inset_set()` (foundation, layout_engine, `gpu_web/layout/adapter.spl`). `right:auto` was read as `right:0` (parse_int of `auto`); it is -1 now.
- **Trap — every new Style field needs the four copy sites:** `Style.copy_from`, `tag_defaults` (declarations), and the two post-assignment blocks after the giant `Style(...)` clones in layout_foundation (`style_with_width` is one, and every `style_with_resolved_percent_*` goes through it). The decl_apply constructor line is left untouched: the pct slots are set on the returned object.
- **Measuring.** Chrome rects via a `srcdoc` iframe of 400x250 (`getBoundingClientRect`, `--dump-dom`): the iframe IS the viewport, so `position:fixed` and ICB percentages are exact, unlike the top-level `--dump-dom` viewport (~500x213 here).
- **Specs.** `css_length_percent_insets_chrome159_spec.spl` 0/2 -> 2/2 (in-development tag removed); new `abspos_percent_insets_containing_block_chrome159_spec.spl` (right/bottom %, negative %, padding box, logical end, auto-height, fixed; AC-3/4: auto-sized boxes from four % insets or `inset:10%`, explicit `auto` longhands / shorthand at the static position, negative `left` %) 0/4 -> 4/4; `negative_end_insets_chrome159_spec.spl` 0/3 -> 2/3, then split: the right/bottom cases are enforced in `negative_end_insets_rb_chrome159_spec.spl` (2/2), only the text-indent AC-1 stays in development.
- **Not fixed.** `position:relative` `%` insets keep the legacy px reading and relative `right`/`bottom` stay ignored (`relative_layout_result` has no containing-block size): bug `web_render_relative_percent_insets_resolved_as_px_2026-11-29`, in-development spec `relative_percent_insets_chrome159_spec.spl` (0/2). calc() insets. A negative `text-indent` does not move an inline-block (negative_end_insets AC-1, which keeps the spec in development).
- **Gates vs a fresh base worktree (8f654546173, seed wr-seed1126b):** mandatory specs and every `*position*` / `*inset*` / `*absolute*` / negative-length / units / z-index / float / RTL order spec equal on both sides except the three above; matrix 74 -> 73 (`cc-po-absolute-pct-t` left the baseline); 1x and 4x catalog rows identical (no row to lower); interpreter dispatches html +0.026 %, forms-media +0.049 %, and both pages render byte-identical PPMs. The failing ACs of `simple_web_renderer_spec`, `abspos_fractional_inset`, `abspos_transform_translate` and `float_paint_stacking_order` are the same names AND values on both sides.

## Abspos containing block = nearest positioned ancestor — 2026-11-29 (work/webrender-abspos-containing-block-20261129)

- **Bug** `web_render_abspos_containing_block_is_direct_parent_2026-11-29` (`fix-implemented-verification-pending`). An abspos box was placed, sized and `%`-resolved against its DIRECT PARENT; CSS 2.2 10.1 uses the padding box of the nearest ancestor that is positioned OR transformed (Chrome 159: a static `transform:translateX(0)` box counts), the viewport rect for the ICB and for `position:fixed`.
- **Predicate.** `style_establishes_abs_containing_block` (layout_foundation) — non-static position or a non-`none` `transform` / `translate` / `scale` / `rotate`. `absolute_has_positioned_ancestor` and `absolute_containing_block_rtl` use it too. Containment (`contain: layout`) is not modelled.
- **Sizing, top-down, O(1).** `layout_with_style` saves / sets / restores `g_abs_cb_node` around every box that establishes a containing block; the four abs placement sites call `abs_cb_containing_width` (CB padding width from `out_bw[cb]`, which the CB's own flow wrote before its children), so `width:%`, `left+right` stretch and the shrink-to-fit cap see the real block. Trap: `w` passed to `layout_with_style` is the AVAILABLE width, not the box's border width — read `out_bw[cb]`.
- **Position, one post-pass.** `abspos_containing_block_pass` (end of `web_html_layout_tree` and of the `layout_selected` subtree relayout, after the button centre pass): preorder over nodes with a per-node nearest-CB table, O(n). For a non-fixed abs box whose CB is not its parent (or is the ICB) each axis with a non-auto inset is moved against the CB's FINAL padding box (`%` re-resolved there); a both-auto axis keeps the static position. A fixed box is put back where it was placed (`abs_fixed_placed_record`), undoing the drag of a later ancestor move (relative offset). The sub-pixel part goes through `box_x_snap` / `box_device_top_record` again — without it k=4 was off by 1 device px for `%` insets that had been resolved against the wrong basis.
- **Spec** `abspos_containing_block_ancestor_chrome159_spec.spl` (Chrome 159 via 400x250 iframe): px/% through 1 and 2 static boxes, right/bottom, static position, fixed in a relative box (was not painted at all: dragged off-screen by the relative shift), transformed static ancestor, abs-in-abs behind a wrapper, left-only, `width:50%`, left+right stretch, bottom/`%` top against an auto-height block, the literal reported probe (in-flow relative box), a flex-container CB, ICB `right` / `width:50%` under a margined static wrapper. Red 0/6 on base e0de1598836, green 6/6.
- **Matrix** 73 -> 68; 7 abs rows left the baseline (`tc-{span,li,td,button,img}-abs-*-t`). 1x and 4x catalog rows equal to base (none moved, none lowered); interpreter dispatches html 1x +0.07 %, forms-media 1x +0.05 %. `layout_selected` resets the fixed-placement table before its subtree relayout, so only fixed boxes it re-placed are restored.
- **Not fixed.** Vertical sizing through static boxes (`height:%`, `top+bottom` stretch) still uses the parent's height; `overflow:hidden` on a static box between the abs box and its CB still clips it; fractional CB origins are not carried into the moved box; an ICB right-anchored auto-width box drops its auto-width fraction; a fixed box under a transformed ancestor still uses the viewport.

## Relative `%` insets and relative `right` / `bottom` — 2026-11-29 (work/webrender-relative-insets-20261129)

- **Bug** `web_render_relative_percent_insets_resolved_as_px_2026-11-29` (`fix-implemented-verification-pending`). A `position:relative` `left:10%` moved 10 px whatever the containing block, and relative `right` / `bottom` were ignored (`relative_layout_result` only read `left_px` / `top_px`).
- **Carrier.** `decl_apply` now keeps a `%` in `Style.*_pct` for a relative box too (`_decl_start_inset_parts(.., position_absolute_v or position_relative_v)` at all 16 inset parse sites). A static box still gets the legacy whole-px reading; nothing reads it.
- **Resolve.** `relative_percent_inset_style(st, cb_w, cb_h, cb_rtl)` (layout_foundation) runs where each flow builds the child style: block flow (`layout_with_style_flow` else-arm; `cb_h` only when the parent has `height_px > 0`, never `content_height_limit`'s `min-height` fallback), flex (`flex_item_percent_style`, the column else-arm, and the reverse-column `flow_y`, which re-reads raw `styles[rc]`), and grid (width only, `cb_h` 0; a template-less grid has no sized track, `grid_child_width` is 0, so it falls back to the content box `iw` — the review caught x=180 vs Chrome 200, pinned AC-9/10). An auto-height `cb_h` turns a `%` top / bottom into `auto` (`top_auto` / `bottom_auto` set), so the opposite side applies.
- **Offset.** `relative_offset_x` / `relative_offset_y`: `left` beats `right` and `top` beats `bottom` unless the winner is `*_auto`; the `*_px` slots also carry a `translate` decl_apply folded in, so `left_px` is added even when `left` is auto. Trap: never test `left_px != 0` or `right_px >= 0` for "is set" — `left:0;right:30px` must keep `right` out (pinned). Under an rtl containing block (block flow only) `right` wins: `left` is dropped only when `transform_raw` and `translate_raw` are `none`, because the folded translation cannot be split back out. `rtl_row_flex_item_offset` uses the same helper.
- **Trap — `transform` promotes a static box to the relative lane** (`decl_apply` sets `position_relative_v` so the translation moves it). Such a box must not pick up its own `right` / `bottom` (Chrome ignores insets on a static box): the promotion zeroes `right_*` / `bottom_*` (pinned, AC-7/8). Its `left` / `top` are still folded in with the translation, as on base (pre-existing, not fixed).
- **Spec** `relative_percent_insets_chrome159_spec.spl` 0/2 on base -> 10/10, in-development tag removed. Chrome 159 at k=1 and k=4: definite / auto-height `%`, `right`/`bottom` `%`, `right:10px`, `bottom:10%`, negative `%` on both sides, `left`+`right` / `top`+`bottom` both set, `left:0;right:30px`, rtl right-wins, a flex item `%`, static vs relative box with `transform` + `right` / `bottom`.
- **Gates vs a fresh base worktree (494e05c65cb, seed wr-seed1126b):** the 4 mandatory specs and every `*position*` / `*inset*` / `*relative*` / `*abspos*` spec, negative z-index, float / rtl order, decl-apply coverage and transform specs equal on both sides (the same 9 failing test names on both sides). Matrix 68 -> 66 PASS (`cc-po-relative-pct-t`, `cc-po-relative-rb-t` left the baseline). 1x and 4x catalog rows identical to base (none moved, none to lower). Interpreter counters (every non-`_NS_` row of `SIMPLE_PERF_COUNTERS`): max delta html +0.09 %, forms-media +0.06 %; html and forms-media 1x PPMs byte-identical.
- **Not verified.** rtl right-wins inside flex / grid (`cb_rtl` false there), flex `%` top / bottom resolve against `content_height_limit` including its `min-height` fallback, grid-area `%` top / bottom (treated as auto, Chrome uses the area height), flex `min-height`-only containers (lane y=15, Chrome 5, base 25), a static box with a transform folding its own `left` / `top` (`web_render_static_transform_folds_left_top_inset_2026-11-29`), and `gpu_web/layout/adapter.spl` (separate engine) still reads `left_px` raw.
## 2026-11-29 — end-anchored rtl line takes Chrome's exact LayoutUnit pen (`work/webrender-rtl-pen-phase-20261129`)

- **Symptom:** rtl `ABC` (8 px, 96 px div) painted every glyph 0.45 px right of Chrome 159 at 1x and 4x (bug `web_render_rtl_run_pen_phase_residual_2026-11-28`). The engine's rtl ink was its ltr ink shifted by exactly 80 px (320 device px).
- **Cause:** `_html_draw_ir_aligned_line_x` right-aligns by the WHOLE-px width (byte advances, 16). Chrome uses the exact width rounded up to a LayoutUnit: `Range.getClientRects` gives A 79.546875, B 85.3125, C 90.65625, run 16.453125 (`96 - 16.453125`). Get per-glyph pens with `--dump-dom` and a `<script>` writing the rects into a `<pre>`; column sums alone cannot tell exact from LayoutUnit-ceil.
- **Fix (paint_draw_ir):** `_html_draw_ir_rtl_end_pen_milli` = whole-px width x 1000 minus `layout_unit_ceil_milli(exact width)` of the drawn substring, pushed as `pen-origin-milli` on the single line, the wrapped first line and each `_line{n}` command. The command x stays whole-px. Skipped when a layout pen origin is already present, for ellipsis, `text_rtl_run_starts_box`, letter/word spacing, a face that is not the run's resolved face, or |d| >= 1 px.
- **Result (mismatch px > 8 levels vs Chrome, base -> fix):** rtl `ABC` 82 -> 20 (1x), 765 -> 235 (4x); wrapped `ABC ABC ABC` in 40 px 253 -> 0, 2404 -> 1181. The ltr floor is 29 / 319, so what remains is glyph coverage. Spec `rtl_run_pen_phase_chrome159_spec` 0/4 -> 4/4. Pin `browser_renderer_spec` rtl ink 86 -> 88 (Chrome 87).
- **Not fixed:** ltr `text-align: right` / `center` use the same whole-px anchor. Ltr right `ABC` measures 82 / 765, the same as rtl before the fix. Extending the helper to them needs its own catalog A/B.
- **Review fix (same lane):** the end pen applies only when the line's box is wider than its whole-px width, so the run really was end-anchored. Without that guard, an inline `direction:rtl` span on an ltr line moved 0.45 px left (Chrome does not move it); AC-5 pins it against a plain `<span>`. Caret, selection, hit-test and the CPU raster path still use the whole-px anchor (shard log row 2).

## 2026-11-29 — overflow clip follows the containing-block chain (`work/webrender-abspos-overflow-clip-20261129`)

- **Symptom:** an abspos box whose containing block sat above a static `overflow:hidden|auto|scroll` box was still clipped by that box. A `position:fixed` box was clipped by every overflow ancestor too. This was the gap left open by the abspos containing-block lane (bug `web_render_abspos_containing_block_is_direct_parent_2026-11-29`).
- **Cause:** `build_ancestor_clip_cache` (`paint_raster`) built each node's clip from its DOM parent's clip. That one cache feeds Draw IR, the raster lane and hit testing.
- **Fix:** each node takes its clip from a clip SOURCE (CSS 2.2 11.1.1):
  - an in-flow box: its parent;
  - abspos: the nearest ancestor for which `style_establishes_abs_containing_block` holds;
  - fixed: the nearest ancestor for which the new `style_establishes_fixed_containing_block` holds (transform / translate / scale / rotate), else the viewport.
  
  It is still one O(n) forward pass. `PaintClipCache.sources` stores the chain, and two consumers walk it instead of `nodes[].parent`: `_html_draw_ir_clip_edge_owners` (k>1 device-clip edges) and `_html_draw_ir_effective_clip` (tall pages).
- **Spec** `abspos_overflow_clip_containing_block_chrome159_spec.spl`, measured on Chrome 159 at k=1 and k=4: red 0/2 on base, green 2/2. It covers static hidden/auto/scroll clippers (not clipped), positioned clippers (clipped), fixed in a positioned hidden box, and the nested chain static hidden > relative > static hidden > abs. The probe red boxes overflow only the clipper's left/top, so no scrollbar can cover them.
- **Gates vs a fresh base (829cdba8e22, seed wr-seed1126b):**
  - the 4 mandatory specs and every `*overflow*` / `*clip*` / `*abspos*` / `*position*` / `*fixed*` / `*scroll*` / negative z-index / float paint-order spec give equal counts;
  - matrix 66 / 66;
  - 1x and 4x catalog rows identical;
  - dispatches html +0.17 %, forms-media +0.12 %.
- **Not covered:**
  - Every probe coordinate is an integer, so the k>1 edge-owner path is unexercised.
  - The transformed-ancestor `fixed` branch is untested.
  - The scroll extent (`descendant_bottom`) still propagates abspos overflow through the DOM parent, so a static `overflow:auto` box may scroll for an abspos child whose containing block is outside it. Not probed.
  - Chrome's other fixed-CB triggers (filter, contain:paint, will-change) are not modelled.
- **Review follow-up (same lane):**
  - The spec gained four reviewer controls: a truly relative containing block (not clipped), abs inside a relative hidden box (clipped to it), and in-flow and relative children of a static hidden box (still clipped, already green on base).
  - **Trap:** the clipper's margin-top should collapse through a relative 180x65 parent (Chrome 159 puts the parent at y 30). Simple does not collapse it. The control makes the parent a `flow-root` so it tests the clip only; this is logged on the shard for the layout lane.
  - **Filed P3** `web_render_fixed_in_transformed_box_layout_uses_viewport_2026-11-29`: paint clips a fixed box to its transformed ancestor, but layout still places it against the viewport. Measured at k=1: a fixed box inside a transformed `overflow:hidden` box paints nothing (Chrome draws it at 110..129).
- **Second follow-up (same lane):** reverted the transformed-ancestor clip source for fixed boxes.
  - Layout still places a fixed box against the viewport, so clipping it to a transformed `overflow:hidden` ancestor made it disappear. Base also paints nothing (measured ink 0), because its DOM-parent clip removes the box too.
  - Every `position:fixed` box now takes the viewport clip, and `style_establishes_fixed_containing_block` is gone.
  - **Rule:** paint and layout must agree on a fixed box's containing block; change both together (P3 shard).
  - Spec AC-5/AC-6 pin the ink: 400 at k=1 and 6400 at k=4, Chrome 159. Red on base, green on the lane: the box now paints, though misplaced.
## 2026-11-29 — right / end / center-aligned lines take Chrome's LayoutUnit pen (`work/webrender-align-pen-phase-20261129`)

- **Symptom:** the follow-up of the rtl pen lane above: ltr `text-align: right` / `end` / `center` and rtl `center` still aligned the line by its WHOLE-px width, so `ABC` (8 px) sat up to 0.5 px off Chrome 159 at 1x and 4x (bug shard `web_render_rtl_run_pen_phase_residual_2026-11-28`, log row 3).
- **Chrome rule (measured with `Range.getBoundingClientRect` per glyph):** right = box minus the exact width rounded up to a LayoutUnit (96 px box -> A 79.546875); center = `floor((box*64 - ceil64(exact)) / 2) / 64` (96 px box -> 39.765625, odd-slack 95 px box -> 39.265625). Each wrapped line takes its own pen (40 px `ABC ABC ABC` right: line 1 5.53125, line 2 23.546875).
- **Fix (paint_draw_ir):** `_html_draw_ir_rtl_end_pen_milli` is renamed `_html_draw_ir_aligned_pen_milli` and resolves `start`/`end` by direction like `text_line_aligned_x`; it returns the right or center delta for ltr and rtl. Same call sites, same `box_w > line_w` guard, plus `_html_draw_ir_box_sized_to_text`: no pen when the owner is an auto-width button / inline-block / float / abspos AND the box is within 1 px of the exact width. Chrome makes such a box the exact width, so it has no slack (forms-media buttons, 1x 0.04 -> 0.11 without it). Trap: a plain "slack < 1 px" guard is wrong -- an authored 17 px box around 16.45 px text has 0.55 px of real slack and Chrome uses it (rtl start 17 px: 26 / 235 with the pen, 84 / 775 without).
- **Fix (layout_engine, one clause, own commit):** ltr `text-align: end` did not widen a sole `#text` run to the line box (the widening clause listed only center / right / rtl start), so layout shifted the run by whole px and paint never saw the slack. It now widens like `right`.
- **Result (mismatch px > 8 levels vs Chrome, base -> fix, 1x / 4x):** ltr right `ABC` 82 -> 20 / 765 -> 235; ltr end same; ltr center 96 px 65 -> 0 / 650 -> 234; 95 px 87 -> 0 / 674 -> 234; wrapped right 253 -> 0 / 2404 -> 1181; wrapped center 191 -> 0 / 2077 -> 1061; rtl center 65 -> 0 / 650 -> 234. rtl left is start-anchored (29 / 319, the floor). Spec `test/01_unit/browser_engine/text_align_pen_phase_chrome159_spec.spl`: base 1/8 -> 8/8.
- **Trap:** a multi-run aligned line (`hi <span>ABC</span> yo`, right) is placed by layout (`align_inline_line_horizontal`, whole-px `free_w` shift) and each run box is its own width, so the guard keeps it on base pixels (AC-8). It is still 196 / 2015 px off: the gap before the span is 1 px wider right-aligned than left-aligned. Chrome shifts the whole line by one LayoutUnit offset; modelling that belongs in layout.
- **Trap:** never edit the lane worktree while its catalog runs. Every page render reads `src/lib` as source, so the 4x run mixes old and new code. Stop the lane run and restart it.
- **Not fixed:** caret, selection and hit-test (`text_line_aligned_x`) and the CPU raster path still use the whole-px anchor for these alignments.
- **Gates vs a fresh base worktree (829cdba8e22, seed wr-seed1126b):** the 4 mandatory specs, `rtl_run_pen_phase`, `direction_rtl_bidi_order` and all 57 `*align*` / `*text*` / `*button*` / `*pen*` specs under `test/01_unit/browser_engine` give the same results on both sides (no exact-count pin moved); matrix 66 / 66; 1x and 4x catalog rows equal (none fell at 2 decimals); interpreter dispatches html +0.024 %, css-paint +0.008 %.
- **Review fix — text-indent (same lane):** the pen used to stack on `_html_draw_ir_text_indent_device_dx` at k>1, so a fractional indent counted twice (right + `text-indent:3.5px` 4x: base 495, lane 791). The pen now aligns the exact width in the exact line box (content minus the LayoutUnit indent, line 0 only) and carries the indent's sub-px rest itself; the caller drops the device offset whenever the pen is non-zero. Chrome: right ignores the indent (A 79.546875), center is `indent + floor((box - indent - W)/2)` (41.515625), and an rtl indent insets the line END (rtl start: A 76.046875). The engine had put the rtl indent on the left (`_html_draw_ir_indent_lead_px` now gives 0 for rtl). Base -> fix, 1x / 4x: right indent 82 -> 20 / 495 -> 235, center indent 84 -> 0 / 339 -> 234, rtl indent 106 -> 0 / 951 -> 235, and the 17 px ltr right / center boxes (center used to draw flush left) 84 / 88 -> 26 / 27 and 775 / 670 -> 235 / 234. Spec AC-9..AC-12.
- **Still open on both trees:** letter/word-spacing aligned lines (the pen skips them), the lone-span right line (82 / 765) and the multi-run span line (196 / 2015).
- **Gates after the review fix (fresh base 595300c516e, seed wr-seed1126b):** the 4 mandatory specs, the 57 align / text / button / pen specs (incl. `rtl_run_pen_phase`, `direction_rtl_bidi_order`, `browser_renderer`) equal on both sides; matrix 66 / 66; 1x and 4x catalog rows identical; dispatches html +0.026 %, forms-media +0.021 %.

## 2026-11-29 — a transformed box is the containing block of `position:fixed` (`work/webrender-fixed-in-transform-20261129`)

- **Bug** `web_render_fixed_in_transformed_box_layout_uses_viewport_2026-11-29` (`fix-implemented-verification-pending`). Supersedes the two notes above that say a fixed box under a transformed ancestor still uses the viewport and that `style_establishes_fixed_containing_block` is gone: it is back, and layout and paint now agree on it.
- **Predicate.** `style_establishes_fixed_containing_block` (layout_foundation): a non-`none` transform / translate / scale / rotate. `style_establishes_abs_containing_block` is now "positioned or that". Filter, contain and will-change are not modelled.
- **Layout.** `layout_with_style` saves / sets / restores `g_fixed_cb_node` next to `g_abs_cb_node` (`fixed_cb_ancestor_of` seeds it for a `layout_selected` relayout). Sizing at the four abs sites goes through `fixed_cb_padding_box`: `abs_cb_containing_width`, `abs_cb_containing_height` (replaces the four `if cst.position_fixed: viewport_h` lines) and `abs_percent_inset_style_cb` (`%` insets for a fixed box under a transformed box), so `inset:10%`, four-inset stretch and `height:%` size against the real block. Position: `abspos_containing_block_pass` keeps a `fixed_cb` table and moves such a fixed box exactly like an abs box against that padding box; a fixed box with no transformed ancestor is still restored to its viewport placement.
- **Paint.** `build_ancestor_clip_cache` takes a fixed box's clip source from its nearest transformed ancestor (`fixed_cb[]`), else the viewport.
- **Spec** `fixed_in_transformed_containing_block_chrome159_spec.spl`, Chrome 159 screenshots at k=1 and k=4 (bbox + pixel count): translated static ancestor, transformed `overflow:hidden` clip, `%` insets + `width:%` (both ltr ends), `inset:%` / four insets / `height:%` sizing, and a no-transform control (relative `overflow:hidden` in between: viewport, unclipped). 2/10 on base cc570ce078c, 10/10.
- **Trap — class-rule transform.** With the transformed wrappers styled by a CLASS rule, the second element the rule matches had `transform_raw` none in `styles[]` (a temporary print in the pass), so its fixed child fell back to the viewport. Inline styles are fine; P5 is written inline. Filed `web_render_class_transform_lost_on_second_matching_element_2026-11-29`.
- **Gates vs a fresh base worktree (cc570ce078c, seed wr-seed1126b):** the 4 mandatory specs and all 27 `*fixed*` / `*abspos*` / `*position*` / `*transform*` / `*overflow*` / `*clip*` specs under `test/01_unit/browser_engine` give identical counts on both sides; matrix 66 / 66; 1x catalog rows identical; 4x catalog rows identical (animation max_delta 213 -> 214, mismatch 0.02 both); html and forms-media 1x PPMs byte-identical; interpreter dispatches html +0.08 %, forms-media +0.06 %.
- **Not covered:** a fixed box whose transformed containing block is an auto-height ANCESTOR (not the parent) sizes `height:%` against the parent until that ancestor's `bh` is written; scroll of a fixed box inside a transformed box (it should scroll with the page); Chrome's other fixed-CB triggers.
## 2026-11-29 — P3 text paint: run-box clip, spaced aligned pen, cedilla (`work/webrender-p3-text-paint-20261129`)

- **Run start/end ink column (bug `web_render_lcd_run_end_ink_column_not_painted`):** the cause was neither the LCD cell width nor the run bitmap. `_engine2d_draw_ir_render_text_into_state` (draw_ir_adv.spl) clipped every resolved-advance run to a band of its laid-out width, so ink past the advance box was cut: the 1x LCD fringe at both ends, and at any scale an overhanging outline (`f` hook, `j` descender; 4x `j` lost device columns 38..39).
  - **Fix:** the band (added 92b33870986 for degraded runs painted in a wider face) applies only to a run with no `font-identity`. A run in its measured face is not clipped, as in Chrome 159. The bitmap-fallback band and the shadow mask pad are unchanged.
  - **Result:** spec fixture mismatch px (> 8) 1x 11 -> 0, 4x 263 -> 248. `lcd_run_end_ink_column_chrome159_spec` 0/3 -> 3/3 (k=1 and k=4, out of in-development).
  - **Pin moved:** `browser_renderer_spec` ltr `ABC` ink 84 -> 88 (Chrome 86), while its mismatch against the Chrome capture fell 29 -> 25. An ink COUNT is not a parity measure; re-pin it from a capture diff.
- **Letter/word-spaced aligned lines:** Chrome 159 aligns the exact width WITH spacing (letter-spacing after every character, the last one included; word-spacing per space), ceil to a LayoutUnit. `ABC` 8 px `letter-spacing:1.3px` right in 96 px: A at 75.640625 = 96 - ceil64(16.453125 + 3.9).
  - **Fix:** `_html_draw_ir_aligned_pen_milli` no longer skips spaced lines; it adds `spaced_extra_milli` (foundation, same Arabic no-gap rule as `spaced_advances_milli`).
  - **Result (1x / 4x):** ls right 91 -> 0 / 718 -> 341, ls center 54 -> 0 / 634 -> 295, ws right 90 -> 20 / 766 -> 291, ws center 90 -> 0 / 691 -> 333 (left-aligned ls floor 25 / 325). Spec `text_align_spacing_pen_chrome159_spec` 0/5 -> 5/5.
- **Cedilla (still open):** U+00E7 / U+00C7 are composites (c / C + cedilla gid 122, dx 268 / 510, flags 0x1107). U+00E9 has the same composite shape and matches Chrome, so flattening alone is not the cause. Next step is in the shard log.
- **Trap:** `systemd-run --user --wait --pipe` does not pass the caller's environment. `PAGE_DEVICE_SCALE=4 systemd-run ... simple run web_render_page_ppm.spl` silently renders at 1x. Put the variables after `env` inside the unit command.
- **Gates vs a fresh base worktree (413477a5ac9, seed wr-seed1126b):** the 4 mandatory specs, `sfnt_gray_aaa_replay` and all 94 `*lcd*` / `*glyph*` / `*font*` / `*text*` / `*align*` / `*rtl*` / `*af_*` specs under `test/01_unit/browser_engine` and `test/01_unit/lib/common/encoding` give the same results on both sides except `lcd_run_end_ink_column` (0/1 -> 3/3). Matrix 66 / 66. 1x catalog: forms-media 0.04 -> 0.03 (baseline row lowered), the rest equal. 4x catalog identical. Interpreter dispatches: css-paint -0.21 %, html -0.18 %.
## 2026-11-29 — form-control sizing and label placement (`work/webrender-p3-form-controls-20261129`)

- **Spec:** `test/01_unit/browser_engine/form_control_sizing_label_chrome159_spec.spl` (7 ACs, k=1 and k=4, Chrome 159 measured). Base 0/7, lane 7/7.
- **Padding+border floor (AC-1):** a border-box `width:20%;padding:0 50px` button in a flex row was narrower than its padding+border frame. `flex_item_percent_used_outer_milli` and `sized_button_outer_milli` (via `sized_control_floor_milli`) now floor at the frame; `css_outer_width` floors a non-zero border-box width at the frame. A width of 0 stays 0 so percent callers can add on top.
- **px max-width keeps its sub-px part (AC-2/3):** new `CssStyle.max_width_milli`, parsed in `apply_authored_style_metadata`. A flex item with a fractional px width or a clamping max-width takes the new `flex_item_px_used_outer_milli` branch (exact outer, carried into `frac_adj_milli`), like the percent branch.
- **Followers of an input button (AC-4):** an auto-width `<input type=button>` in a flex row carries its label's sub-px width (`flex_input_button_label_frac_delta_milli`). At k>1 it is carry-only (`item_carry_only_milli`): adding it to the width widened the box by one device px. `frac_left_device` snaps a follower's left edge whenever a fractional carry exists.
- **Input label pen (AC-5/6):** `_html_draw_ir_input_label_pen_milli` pushes `pen-origin-milli` for button-kind inputs: LayoutUnit centring slack minus the engine's whole-px dx plus `box_line_start_err`. It skips boxes with a `box_frac_w`/`box_device_extra_w` record — the record already moves the box, and adding the pen double-counts.
- **Huge-font controls (AC-7):** the UA line-height sentinel 1.2 (`FORM_CONTROL_UA_LINE_HEIGHT_RATIO`) was kept when an author set only `font-size`. Chrome uses `normal` there, so the label sat 5 px low at 200px. Declarations now switch to `line_height_after_normal_keyword` when the font size changes with no `line-height`/`font` decl.
- **Still open:** `<button>` (not input) label centring and k=4 `x` labels at 1 device px (`sized_button_label_center_subpixel`); a k=4 flex:1 grow share rounds whole px (1164/1200 vs Chrome 1163/1199, `flex_button_device_width_gate_mismatch`); new shard `web_render_button_overflow_label_start_aligned_2026-11-29` — Chrome start-aligns an overflowing label, Simple centres it.
- **Trap:** changing the `<button>` aligned pen the same way as the input pen made it worse; the `<button>` path goes through layout's inline line, not `_html_draw_ir_input_value_command`.

## 2026-11-29 P3 layout / transform cluster (work/webrender-p3-layout-transform-20261129)

Spec `test/01_unit/browser_engine/layout_transform_inset_em_height_chrome159_spec.spl` (14 ACs, Chrome 159 bbox + pixel count at k=1 and k=4, 0/12 on base 8356cf1bcdb).
- **Cascade memo drops fields `Style.copy_from` does not list.** A memo hit (`web_style_cascade_memo_lookup`, keyed by the matched-rule decls) copies field by field; `transform_raw` / `translate_raw` / `scale_raw` / `rotate_raw` were missing, so every later element a class rule matched lost its transform (containing block of fixed boxes, Draw IR transform props). Any new cascade-set `Style` field MUST be added to `copy_from`. `contain_size` / `contain_layout` / `contain_intrinsic_*` had the same gap; added after review. `parse_line_height_value` had the same leading-dot bug as `parse_decimal_x10` (`line-height:.5` was 5.5); fixed.
- **(2026-12-30) The fold described below is gone from the release line.** `8249d66a404`
  paints transforms as one affine per subtree (`simple_web_paint_transform.spl`);
  layout keeps the untransformed box. `main` still has the layout-time version
  (`_post_layout_transform_pass`, `size_fold_*`, `transform_fold_*`), so a merge of
  main can bring it back: remove it, or a percentage translate is applied twice.
- **Translation fold is per declaration block.** decl_apply folds `transform` / `translate` into `left_px` / `top_px`; the cascade runs one block per source (rules, inline, important), so an inline `left` used to overwrite a class-rule translate and a second transform added onto the first. Now every block undoes the previous fold (`Style.transform_fold_dx_px` / `_dx_milli` / `_dy_px` / `_dy_milli`, `transform_fold_promoted`) and folds again; only the block that declares `transform` / `translate` parses it, later blocks reuse the stored amount (`transform_fold_tx_milli` / `translate_fold_tx_milli`, ...) because `width_v` may already be scaled by `scale()` and a `%` would re-resolve against it. A static box folds from zero insets (Chrome ignores its `left` / `top`). A Style field-list copier that drops the fold fields degrades to the old (base) behaviour, never a double fold.
- **`parse_decimal_x10(".1em")` was 11.** `parse_int` skips a leading non-digit run, so the fraction digit became the whole part; `.1em` height on a 600px font was 660px. The whole part is read before the dot now.
- **`fixed_cb_padding_box`** uses the transformed box's definite px height while `bh[T]` is unwritten (`height:%` of a fixed box in an abs box in a transformed box). An auto / `%` height transformed box still falls back to the abs parent (Chrome 10..69, Simple 10..39; open in the fixed-in-transform shard).
## 2026-11-29 — HTML `dir` attribute sets direction (`work/webrender-rtl-align-start-20261129`)

- **Symptom (P3 `web_render_dir_attr_rtl_ignored`):** `<div dir="rtl">` with `text-align:start` or no text-align painted at the LEFT edge, and with `end` at the right. CSS `direction:rtl` was already correct. The engine never read the attribute.
- **Fix:** `presentational_attr_decls` (core.spl) emits `direction:rtl` / `direction:ltr` for `dir=rtl` / `dir=ltr`, as Chrome's UA sheet does (`[dir=rtl i] { direction: rtl }`). It is applied below author rules like the other hints. The `html_has_presentational_attr` prefilter admits `dir`. `dir=auto` is not modelled.
- **Result (mismatch px > 8, 1x / 4x):** start 159 -> 20 / 1244 -> 235; no text-align the same; end 163 -> 29 / 1262 -> 319. The CSS-direction control stays 20 / 235. Spec `rtl_dir_attr_align_start_chrome159_spec` 0/4 -> 4/4.
- **Trap:** test rtl with BOTH the attribute and CSS `direction`. They are separate code paths, and only the CSS one was covered.

## 2026-11-29 — P3 layout follow-ups (nbsp line, fixed `%` in transform, scale/rotate compounding)

- **scale / rotate are a cascade-time size hack and must not compound.** Each
  decl_apply block restores the pre-resize size from `Style.size_fold_w/_h`
  (when `size_fold_on`) and re-applies the last-declared transform
  scale/rotate and `scale`/`rotate` property amounts once (stored in
  `size_fold_tscale/_trot/_pscale/_prot` for blocks that do not redeclare
  them). Any new cascade-set Style field must also go into `copy_from`, or a
  cascade-memo hit drops it. `parse_scale_pct` still uses `parse_int`:
  `scale:1.5` reads as unscaled (open gap).
- **Fixed `%` size in a transformed box:** the transformed ancestor's height
  is unknown while its fixed descendant lays out, so
  `fixed_cb_percent_size_pass` (layout_engine, before
  `abspos_containing_block_pass`, both main and `layout_selected`) resizes a
  childless fixed box against the final padding box. A fixed box with
  children keeps its in-flow size.
- **nbsp-only line (held, two halves):** the html parser's Unicode `trim()`
  strips U+00A0, so the text node vanishes; an ASCII-only trim fixes the
  height, but a lone U+00A0 then paints a `.notdef` box in the text paint
  path (glyph lane). Hand-off spec
  `test/01_unit/browser_engine/nbsp_only_line_height_chrome159_spec.spl`
  (`@tag:in-development`).
- Chrome-159 trap: compare scale against `transform-origin:0 0`, and a
  60x20 rotate(90deg) against `transform-origin:10px 10px`, or the box does
  not land where the layout-time swap puts it.
## 2026-11-29 — form-control follow-ups (`work/webrender-p3-form-followups-20261129`, stacked on 007d5a931bd)

- **Spec:** `test/01_unit/browser_engine/form_control_followups_chrome159_spec.spl` (5 ACs, k=1 and k=4, Chrome 159 chrome-headless-shell-1255). Base 0/5, lane 5/5. Since 2026-12-23 AC-1 is in `form_control_submit_rows_chrome159_spec.spl` and fails at k=4 for the 14px submit (row 349 is missing), see `web_render_submit_14px_label_row_off_by_one_at_scale_4_2026-12-23`.
- **Author-sized submit one device row high at k=4 (AC-1):** the previous lane gave an author `font-size` control the `normal` line (line_height_px 0), but `input_value_line_device_dy` still applied only to the UA 13.33px font, so the value kept the painter's rows. It now also applies when `line_height_px == 0`. 14 / 16 / 20px submits ink 310 / 304 / 293..349 like Chrome.
- **Overflow is start-aligned (AC-2, AC-4):** `text_line_aligned_x` start-aligns a line wider than its line box (CSS Text 3). This fixes the padding-floored `width:20%;padding:0 50px` button (`Go` at 52, was 44) and the `max-width:10%` `Exercise controls` button.
- **0 px content box (AC-3):** `_html_draw_ir_has_input_text` dropped every input whose content box was 0 px wide. A button label is clipped to the padding box, so it now needs only a non-empty padding box (`x` inks 236..240).
- **Sized `<button>` label centre (AC-5):** `_html_draw_ir_aligned_pen_milli` adds the owner's exact content width (`sized_button_outer_milli` in a block line, `box_frac_w` in a flex row, where it can be negative: -100 for 99.9 px in a 100 px box) to the LayoutUnit box. The pen limit rises to 1.5 px only when that remainder is non-zero.
- **Trap:** `simple run` and `simple test` can disagree on a page: the run-mode probe showed the 14/16px submit high on the base, while the spec on the base failed only at 20px. Pin with the spec.
- **Still open:** at k=4, input-button `x` / `Go` labels ink 1 device px left of Chrome, although the pen matches the LayoutUnit maths (glyph quarter-phase in the engine2d stager, text-paint lane). The k=4 flex grow-share whole-px edges (`flex_button_device_width_gate_mismatch`) were not attempted. In flex rows, stretched `<button>` labels sit 2 rows high at k=4.

## 2026-11-30: warm-frame cost map (html catalog, interim seed, interpreter)

- Warm frames reuse the cached document (`_simple_web_layout_draw_ir_cached`,
  ~0.3 ms); parse/style/layout do NOT re-run. Chrome re-parses every frame.
- 4K warm frame, both backends: text ~3.0-3.5 s (Vulkan `font_composite`
  ~1.6 s, owned by the vulkan-font lane; FontRenderer staging ~1.36 s spread
  over measure 0.28 / stage_active 0.56 / pen_phases 0.37), box rects ~1.36 s
  (background 0.49, shadows 0.30, borders 0.24, style parse 0.18), readback
  0.07-1.7 s on Vulkan (`vulkan_font_promote_flushed_batch`, owned), 0.47 s cpu.
- Fixed: `emu_draw_linear_gradient_stops` blitted one row per call; on Vulkan
  that is one image composite per row (the 120deg header: 97 per frame,
  430 ms at 4K). Now blocks of <=262144 px, in-surface rows only.
  Vulkan warm p50 900x760 2682 -> 2372 ms, 4K 5081 -> 4843 ms; cpu flat.
- Trap: the shadow "hole" in `_engine2d_draw_ir_render_box` never fires for
  web boxes (producer writes `backdrop-filter-capability: not-requested`, the
  gate wants ""), but enabling it saves nothing: the software shadow cost is
  the blur profile + per-row band walk, and Vulkan ignores the hole.

## 2026-11-30: 4K speed + pixel check (`check-web-4k-perf-parity.shs`)

- **Gate:** `sh scripts/check/check-web-4k-perf-parity.shs` (bootstrap-tier
  automated row `web-4k-perf-parity`, never push tier: a full run is 12-18
  min). 3840x2160 CSS px, DPR 1. `--selftest` (29 assertions over 12 fixture
  trees, ~1 s, no Chrome/GPU/binary) runs first and is fatal; `--judge-only
  DIR` re-judges saved receipts (`DIR` = a run's `perf/`).
- **Pixels:** calls `check-chrome-catalog-pixel-diff.shs --width 3840 --height
  2160 --backend <b>` for `vulkan` and `cpu_simd` (`--pixel-backends`). Rows:
  `chrome_catalog_pixel_diff_baseline.Linux-aarch64.3840x2160.{vulkan,cpu_simd}.txt`,
  against headless `--disable-gpu` Chrome. The vulkan file was
  lavapipe-measured (html 1.67, css-paint 2.41 ...); on NVIDIA GB10 every page
  measured 0.00-0.02, rows lowered. A lane that reports "compared, not judged"
  (no 4K row for the host) is ERROR here.
- **Speed:** `examples/06_io/ui/web_render_page_bench.spl` (N renders in one
  process, frame 0 cold, default `--frames 8`) and
  `scripts/check/chrome_web_bench.mjs` (CDP; warm frame = re-parse + style +
  layout + double rAF, headed on Xvfb for the GPU leg). Legs vulkan /
  chrome_gpu / cpu_simd / chrome_nogpu, serial, order reversed every other
  round, each run under `systemd-run --user --scope -p MemoryMax=14G` after a
  `free -g` >= 15 GB gate. p50 (pooled, per round) is printed for every leg;
  the JUDGED value is the Simple FAST3 (mean of the three fastest warm frames
  over all valid rounds) vs `web_4k_perf_baseline.Linux-aarch64.3840x2160.txt`,
  FAIL past +15%. Chrome rows are reference only.
- **ERROR, never PASS, when:** a Simple leg has no row for its mode (rows are
  keyed `seed-interpreter`; a self-hosted Stage4 binary runs as
  `selfhosted-interpreter` and has NO row until someone measures it -- do not
  invent one), the baseline file is missing, the 1-minute load average is
  above 0.5 x nproc at the start or end of the perf leg ("host too loaded to
  judge"), or `SIMPLE_BIN` is set but not executable (no silent fallback to
  `bin/simple`).
- **Why fast3, not p50:** eight runs of one binary: pooled vulkan p50 swings
  30-60% with no code change (per-frame 4.7 -> 7.7 s inside one run; Vulkan
  readback is 0.07-1.7 s per warm frame, see the cost map above). With 8
  frames per run, fast3 of two runs at the tip agreed within 4.3% (cpu_simd
  0.7%). A single minimum was tried first and rejected in review: one lucky
  frame decides it. Limit: a change that only makes slow frames more frequent
  does not move the fast3. The full run table is in the baseline header.
- **Discarded, and named in the output:** Chrome GPU runs whose
  `gpu_compositing` is not `enabled` or whose GL renderer is SwiftShader /
  llvmpipe / Disabled; Simple runs whose `backend_reported` differs, or that
  log `rt_vulkan_init failed` / `unavailable (strict mode)` / llvmpipe. A leg
  with no valid run is ERROR. `VK_ICD_FILENAMES` is pinned to the NVIDIA ICD
  so lavapipe cannot be picked silently.
- **At release/1.0.0 e5b5ae3a128 (interim seed, interpreter, html):** vulkan
  fast3 3222 ms (pooled p50 4375), cpu_simd 4002 ms (4131), Chrome GPU 27.8 ms,
  no-GPU 28.9 ms. About 1.5x faster than at 26dc48e7108 (vulkan 4705, cpu_simd
  5121). Pixels vs headed Chrome GPU (tol 8): Simple vulkan 2526 px (max
  delta 232), cpu_simd byte-identical, Chrome no-GPU 157 px (max 23).
- **Open observation:** on vulkan the LAST warm frame of a run is
  consistently the fastest (3195 / 3137 / 3393 ms vs ~4.2-4.7 s for the
  others); cause not traced.
- **Trap:** the pixel lane's vulkan renders hit `vkCreateDevice
  VK_ERROR_INITIALIZATION_FAILED` under contention (animation needed 4
  attempts); the pixel script retries the strict failure, never falls back.

## 2026-12-01: Chrome event/animation goldens in the compare app (dpr4, per GPU lane)

- **Chrome side.** Capture with
  `tools/electron-shell/html_layout_compare_app.js --capture-chrome <out> --suites events,animation --device-scale 4`.
  - It runs on Electron 42.5.0 (Chromium 148) and needs `--no-sandbox` plus
    an X display (rootless Xvfb `:99`).
  - Install: `npm ci`, then `node node_modules/electron/install.js` in
    `tools/electron-shell`.
  - ev01 is clicked with `sendInputEvent`. anim01 is frozen per frame with
    `getAnimations()` pause plus `currentTime = t`.
  - The run passes `--hide-scrollbars`, the same switch the catalog gate uses.
    Simple paints no viewport scrollbars.
- **Simple side.** Run
  `html_layout_compare --suite events,animation --device-scale 4 --require-chrome --chrome-baseline <file>`.
  - Every lane, the CPU oracle included, renders through
    `simple_web_layout_render_html_readback_engine2d_result_at_device_scale`
    (time + scroll + device scale), so GPU frames keep device provenance.
- **Trap: the test runner interprets specs.** It sets
  `SIMPLE_EXECUTION_MODE=interpret` and `SIMPLE_MCDC_MODE=on`.
  - A dpr4 render in-process wrote no frame in 10 minutes. Under JIT a frame
    takes 9-75 ms.
  - Heavy renders therefore run as a JIT child:
    `env -u SIMPLE_EXECUTION_MODE -u SIMPLE_RUNTIME_MODE -u SIMPLE_MCDC_MODE <bin> run ...`.
  - Probe GPU lanes in that child too, not in the spec process.
- **Measured** (seed `cargo-target-gpu-w4`, 63259176 bytes):
  - anim01 near12 is 99.76% on every frame and lane, with 0 px GPU vs
    software.
  - ev01 near12 (scored offline) is 99.87 before, 99.85 after the click and
    99.92 scrolled.
  - ev01 from the committed JIT path matches those values.
- **Trap: JS engine module identity.** `JsRuntime` is the nogc engine.
  - Hand it `JsLogger`/`JsError` from `std.nogc_sync_mut.js.engine.js_error`,
    never `std.common...`: a mixed `LogLevel` aborts a JIT `match`.
  - The seed JIT misses nested `Ok(JsValue.X(..))` patterns. Bind the payload
    first (`doc/08_tracking/bug/seed_jit_nested_enum_pattern_miss_2026-12-01.md`).
- **GPU lane refusals** print `[engine2d] backend <b> unavailable, using cpu:
  <reason>`. Inside the spec, CUDA context creation is refused
  intermittently; that lane is reported `not exercised in this run`.

## 2026-12-01 — html @ 3840x2160: bdo override and collapsed caption (2526 -> 597 px)

- **Method.** Diff Simple vs Chrome GPU at tol 8, then flood-fill the mismatch
  mask with a 6 px radius and rank components by pixel count and max delta.
  Two clusters held 76% of the gap and all of its large deltas.
- **`<bdo dir=rtl>` painted logical order** (1177 px, max delta 232).
  - Chrome's computed value is `unicode-bidi: isolate-override` (read with
    `getComputedStyle`, not recalled).
  - `unicode-bidi` is NOT inherited (`inherit_from` skips it; only `copy_from`
    copies it). Paint reads the `#text` node's own style, so a tag default on
    `bdo` alone does nothing. The text node takes its parent's override.
  - Every painter and the advance-table measure (`core.spl` metric text) must
    use the same visual string: `bidi_visual_text_for_style`.
  - Limit: whole-run reversal. A wrapped override run keeps logical wrap ranges.
- **Collapsed-table caption sat 0.5 px left** (756 px, max delta 115). The
  caption was laid out over `table_inner_width`, which excludes the outer
  halves of the collapsed cell borders (`collapse_outer_x/_r`). Chrome centres
  it over the table border box.
  - Isolate such a shift with an ink bbox/centroid of the cluster rows. Then
    build a 10-width repro (300..309 px) to tell a layout cause from a
    glyph-raster cause. Without cells the repro matched Chrome; with 1 px
    collapsed cells it was off by one column on alternate widths.
- **Result** (interim seed f43f68c218e, interpreter, NVIDIA GB10):
  - 4K: 2526 px / max 232 -> 597 px / max 24, Vulkan and cpu_simd identical.
  - 900x760: 186 both before and after (both rows are below the fold).
  - Warm frame time is unchanged.
  - Catalog ratchet reference (headless `--disable-gpu`): html 1929 -> 2 px
    at 4K. The other seven pages are unchanged pixel for pixel. The 4K html
    rows are lowered 0.02 -> 0.00.
  - The pure-Simple differ (`pixel_diff.spl`) in interpreter mode ran more
    than 58 min on one 4K page. Diff 4K frames with a scratch differ at the
    same tol 8.
- **Leftover at 4K, ranked:**

  | Cluster | Pixels | Max delta |
  |---|---|---|
  | Isolated single pixels (AA rounding just over tolerance) | 261 | 10 |
  | List bullets (15 × 5x5) | 105 | 24 |
  | 1x6 glyph stems | 84 | 10 |
  | Header icons (11x11 / 10x10) | 54 | 17 |

  Chrome GPU vs no-GPU differ by 157 px, so this is about 3.8x the noise floor.
- Specs: `test/01_unit/browser_engine/bdo_bidi_override_chrome159_spec.spl`,
  `test/01_unit/browser_engine/table_caption_collapse_center_chrome159_spec.spl`.

## 2026-12-01 — bdo nested inline, combining marks, collapsed shrink-to-fit caption (follow-up to #13189)

- **The override reaches descendants through plain inlines.** `unicode-bidi`
  stays non-inherited; a `#text` run walks up its inline ancestors
  (`unicode-bidi: normal`, `display: inline`) to the nearest
  `bidi-override` / `isolate-override` and paints with it AND with that
  box's direction (`core.spl`, the `#text` fast path). A CSS `direction`
  change alone does not stop it: Chrome reverses `mi` in
  `<bdo dir=rtl>ab<span style="direction:ltr">mi</span>ef</bdo>` (AC-12).
  Any other `unicode-bidi` value, an HTML-UA isolate (`<bdi>`, any element
  with a `dir` attribute -- the engine does not compute `isolate` for them,
  so both walks test the tag and attribute directly), or a non-inline box
  ends the walk, so `<span dir=rtl>ab<b>cd</b>ef</span>` stays `abcdef`
  (negative case AC-9).
- **Pieces are reordered, not just runs.** `bidi_override_inline_reorder`
  (`layout_engine.spl`) runs right after an rtl override inline box's own
  layout, inside the inline loop. It is NOT a post-pass beside
  `button_content_centre_pass`: the subtree-relayout path re-runs those
  post-passes on retained boxes and a mirror is not idempotent. Pieces are
  `#text` runs or whole isolating subtrees (own `unicode-bidi`, `dir`
  attribute, `<bdi>`, non-inline / replaced box); plain inline boxes between
  them (`<b>`) are mirrored as boxes and walked into.
  - Mirror every piece with its OWN exact extent about the common one: a run
    from `bx * 1000 + pen_origin_milli` over `bw * 1000 +
    inline_item_width_err_milli` (whole-px `bw` is a ceil -- it put `dc`
    2 px off), an isolating subtree and each plain box over its margin box.
    Each run keeps its sub-pixel remainder in `pen_origin_milli`.
  - Trap (review of #13193): taking a piece's width as "the gap to the next
    piece" charges an inline box's padding/border/margin to the piece before
    it, so after mirroring `<b style="padding:0 10px">` had its `dc` 0 px
    from one edge and 20 px from the other, and box and text disagreed.
    AC-11 pins padding, a 2 px `<code>` border and margin against Chrome.
  - Line check: `by` of the runs differs by 1 px before baseline alignment
    (bold `<b>`), so "same line" is "within half a line height".
  - Chrome: `<bdo dir=rtl>ab<X>mi</X>ef</bdo>` paints `femiba` for X =
    `bdo dir=ltr`, `span dir=ltr`, `span dir=rtl`, `bdi` and
    `span style=unicode-bidi:isolate`. Use an asymmetric inner string: `cd`
    vs `dc` differ by ONE run start by 1 px, inside the spec tolerance.
  - Limits: one-line content only (wrapped runs keep logical order); an
    override on a BLOCK with several inline children is not reordered.
- **Reversal keeps combining marks after their base** (`reverse_text_for_paint`,
  base + following marks/ZWJ/VS as one unit; not full UAX #29). Also used by
  the plain RTL path.
  - Separate bug: a combining mark takes its own `hmtx` advance in measure and
    paint (Chrome zeroes it and attaches it over the base), so `olle&#x301;h`
    puts `h` 4 px right of Chrome:
    `doc/08_tracking/bug/web_render_combining_mark_takes_spacing_advance_2026-12-01.md`.
    AC-7 pins a case with nothing painted after the marked cluster
    (`e&#x301;ab` -> `bae&#x301;`) so it tests order only.
- **Shrink-to-fit collapsed table box was 1 px narrower than its caption**
  with cell borders >= 2 px: the box added only `collapse_outer_x`, the
  caption both outer halves. Chrome (`getBoundingClientRect`): table ==
  caption == cell border box + both outer halves (82.92 / 84.92 / 86.92 px
  for 1 / 2 / 3 px). The box side was wrong; it now adds `collapse_outer_r`
  too. The wider-than-container branch is unchanged.
- **Probe without Python:** a scratch Node PNG reader (zlib inflate +
  unfilter) prints ink-run starts per band from a headless Chrome screenshot;
  `getBoundingClientRect` via `--dump-dom` gives exact box widths. Simple's
  table background also paints under the caption (Chrome does not), so do not
  use a table background to read the box width.
- Catalog: no page has a nested inline in `<bdo>`, a combining mark, or a
  shrink-to-fit collapsed table, so the catalog ratchet rows are unchanged.
- Specs: `bdo_bidi_override_chrome159_spec.spl` AC-4..AC-12,
  `table_caption_collapse_center_chrome159_spec.spl` AC-3..AC-4.

## 2026-12-01 — a combining mark takes no advance and sits over its base

- **Bug:** `olle&#x301;h` put the `h` 4 px right of Chrome; a mark got its
  own `hmtx` advance like a spacing glyph. Chrome 159 (HarfBuzz) zeroes it.
- **One predicate:** `codepoint_is_cluster_extend` in
  `std.common.encoding.utf8` (Mn subset + ZWJ + variation selectors). The bdo
  reversal (`reverse_text_for_paint`), the pen model and both paint lanes read
  it, so measure, wrap, alignment and paint agree.
- **Where the advance lives (three pens):** `FontRenderer._text_pen_milli`
  (font_renderer.spl; feeds `measure_text_advances`, the exact width, LCD/gray
  pen phases and therefore layout + the cpu_simd Draw IR lane),
  `ttf_measure_text_px_milli` and `ttf_paint_text_aa_clip_range_adv`
  (gray `ttf_*` raster lane). A mark takes no step and no kern; the base stays
  the kerning neighbour. The style-advance clamp in `core.spl` must not floor
  a mark to 1 px.
- **cpu_simd does NOT paint through `ttf_paint_text_aa_clip_range_adv`** —
  a trace there never fired for a `cpu_simd` render. It stages quads in
  `_stage_text_with_advances_active`; marks are re-centred there by
  `font_batch_center_marks` (font_advance_layout.spl) after the pen phases.
- **Placement rule (measured, 64 px, Chrome 159 default sans = Liberation
  metrics):** Chrome's mark ink centre is the base's advance centre + ~2.5 px
  for `e`, `l`, `m` (GPOS anchors). Simple centres the mark's quad box on the
  advance centre: ~2.5 px left at 64 px (< 1 px at 16 px). Vertical: Simple
  keeps the font's design height (acute y 5..13 at 64 px); Chrome lowers it
  ~9 px over an x-height base (`e`: 14..23) and raises it over `l` (3..10).
  No mark-to-mark stacking. Chrome also COMPOSES `A`+U+0301 to `Á` (other
  kern pairs); Simple does not.
- **Kern across a mark:** the base's kern with the next glyph must land on
  the base; left on the mark it is a NEGATIVE step and
  `font_batch_apply_advances` drops the staged run (`_text_pen_milli`
  back-fills the pending marks' boundaries after the kern).
- **Gray `ttf_*` mark branch is unexercised** by any spec (cpu_simd never
  reaches it).
- Spec: `combining_mark_zero_advance_chrome159_spec.spl` AC-1..AC-6 (40 px
  band pitch: at 20 px stacked marks leak into the band above). AC-6 is red
  without the quad centring, AC-5 red without the kern back-fill.
- **Glyphless marks (review fix):** a cluster-extend codepoint without a
  glyph, and always ZWJ / U+FE00..FE0F, paints nothing (cpu_simd: its quads
  are emptied in `font_batch_center_marks`; gray lane: skipped). TRAP:
  `_resolved_font_cjk_fallback_family` counts any codepoint >= U+2E80 the face
  lacks as "missing CJK" — U+FE0F sent whole Latin runs to Noto Sans SC.
  Cluster-extend codepoints are excluded there now. Spec AC-7/AC-8.

## 2026-12-01 — LCD preblend uses Skia's quantized gamma/contrast (html 4K 597 -> 159 px vs Chrome GPU)

- **The remaining 4K html gap was two classes, not four.** Diff each Simple
  frame against BOTH Chrome references (GPU and `--disable-gpu`), not just GPU.
  - Bullets (15 x 5x5) and the four header icons are the Chrome GPU-vs-raster
    split itself. Simple's disc equals the raster disc to 1 level. Chrome GPU
    draws circles with analytic distance coverage
    (`clamp(r + 0.5 - |p - c|, 0, 1)` at pixel centres); raster does not. The
    GPU-vs-no-GPU diff is exactly these 19 components (157 px). No disc fits
    both references (bottom corner 192 raster vs 215 GPU). Do NOT "fix" them:
    the ratchet reference is `--disable-gpu`, and every page with a bullet
    would regress.
  - The 1x6 stems and the "isolated single pixels" were one bug: five
    coverage entries one LCD16 step off for #172033 text. Simple sat 7 from
    raster (hidden under tol 8) and 10 from GPU.
- **How it was found.** Decode each channel of text pixels (#172033 on white)
  back to its s32 step `k` on both sides and cross-tabulate Simple `k` against
  Chrome `k`, including the matches. Only R k = 11, 14, 20, 23 (one step up)
  and G/B k = 13 (one step down) split. A split that depends on the luminance
  table and nothing else is a preblend-table error, not a raster or pen error.
- **Cause.** `SkScalerContextRec` stores device gamma as a truncated 2.6 byte
  (`InternalGammaFromExternal`: `(uint8_t)(1.2f * 64)` = 76, so 1.1875). It
  stores contrast as `round(c * 255) / 255` (0.2 stays 0.2). The 2026-11-23
  lane used 1.2 and fitted contrast 0.2125 on black text, which hid the
  truncation. With 76/64 and 51/255 (`lcd_s32_tables.spl`):
  - The node replica differs from the old tables in exactly the observed
    entries: bits 0 c97/c122/c164/c189 and bits 1 c102.
  - f64 and float32 builds of the new tables are byte-identical for all eight
    luminance tables.
  - `glyph_raster_shape_chrome159_spec` (the calibration spec) and the other
    `lcd_*_chrome159` specs keep their base results. `engine_lcd_text_paint_small_spec`
    is red on base and head (stale frame-hash pins); this change moves the
    hash again and does not re-pin it.
  - All eight luminance tables move, not just the two #172033 uses: tables
    0..7 move 4, 1, 2, 5, 9, 11, 14 and 23 entries. White text moves the most.
    White 16 / 13 px on black (200x48) is byte-identical to Chrome 159
    `--disable-gpu` after the change; base was 394 px off, by up to 16.
- **Result** (interim seed f43f68c218e, interpreter, NVIDIA GB10; Vulkan and
  cpu_simd identical, 2 alternating rounds):

  | Frame | Before | After |
  |---|---|---|
  | html 3840x2160 vs Chrome GPU | 597 px / max 24 | 159 px / max 24 |
  | html 900x760 vs Chrome GPU | 186 px / max 24 | 61 px / max 24 |
  | html 3840x2160 vs Chrome `--disable-gpu` | 2 px / max 14 | 0 px / max 3 |

  - The 159 left at 4K is exactly the 19 bullet and icon components of the
    GPU-vs-raster floor.
  - Warm frame time is unchanged (only table values changed).
  - Catalog vs Chrome `--disable-gpu` (px over tol 8, base -> head): at
    3840x2160 on Vulkan and cpu_simd and at 900x760 (default backend, one
    run), html 2 -> 0 and
    tab-bar 5 -> 0. The other six pages are identical. 900x760 html row
    0.02 -> 0.00; the 4K rows were already 0.00.
- **Twin not changed:** `src/lib/skia/feature/text/text_render_parity.spl`
  carries the same 1.2 / 0.2125 pair. It is the Skia-parity lib, not the web
  paint path.
- Spec: `test/01_unit/lib/gc_async_mut/gpu/engine2d/lcd_preblend_quantized_gamma_chrome159_spec.spl`
  (Chrome raster values as expected, GPU value in the header comment; rows
  for #172033 tables, white-on-black, and #0f172a wrapped text).
- **Trap — "auto" backend falls back to qualcomm.** When CUDA context
  creation fails (two GPU-using runs at once), `_resolved_backend_name(..., "auto")`
  selects `qualcomm`, which has no LCD path. Text then paints gray and
  Chrome-pinned LCD pixels go red on base and head alike. Seen on
  `simple_web_renderer_spec` "uses explicit line-height for wrapped text
  layout" (0x4B3E5A: 1 px on cpu_simd / vulkan / cuda, 0 on qualcomm, both
  sides). Read the `[backend-resolve] selected` line before trusting an LCD
  failure; pin a backend in new specs.

## 2026-12-01 — flex / grid items and abspos spans are blockified for their own line (`work/web-catalog-gap-20261201`)

- **Method (reuse it).** Diff every page against BOTH Chrome 159 frames
  (GPU = ANGLE Vulkan via `scripts/check/chrome_web_bench.mjs gpu`, and
  `--disable-gpu`). Count a pixel as Simple-only when it is off both and the
  two Chrome frames agree; cluster those (16 / 32 px cells, 8-neighbour) and
  rank by px and max. The headless `--screenshot` "GPU" capture is NOT a GPU
  frame on this host: it is byte-identical to `--disable-gpu`. Use the CDP
  bench for the GPU reference (checked on html and overview at both sizes).
- **Ranked Simple-only clusters on base** (2b5a67b6bd2, interim seed
  f43f68c218e, NVIDIA GB10, vulkan = cpu_simd byte for byte):
  1. css-layout 4K, `column-gap` / `row-gap` examples: 945 px, max 209.
     Text and underline 3 px high.
  2. css-layout `.badge` (abspos span, `right:10px`): 518 px, max 125, both
     sizes. Text 0.5 px right.
  3. forms-media `<summary>Disclosure widget</summary>`: 254 px, max 64.
     Single glyphs one LCD phase off; cause not found.
  4. overview `<ol>` markers `1.` / `2.`: 117 px, max 56. Not analysed.
  5. Underline vs descenders: overview 20 px max 255 (`working anchor` g,
     and the underline end under `.`), css-layout and css-paint 7 px max
     209 / 185 (`Sample` p). Chrome skips the underline around descenders
     (`text-decoration-skip-ink: auto`, gap = ink + ~1 px each side) and
     AA-ends it at the run's fractional end. Simple has no skip-ink. This is
     the source of every page's 185-255 max delta outside the floor.
  6. css-layout `section` shadow edges, 18 + 18 px, max 19.
- **Cause 1, half-leading.** A flex / grid item is blockified (CSS Display 3
  §2.7), but the style keeps `display: inline`, so
  `align_inline_line_baselines` treated the `<span>` item's line as an inline
  box on a parent line and gave its text no half-leading. A bare run directly
  in a flex / grid container (anonymous item) is laid out by the `#text`
  branch and never meets a line, so it lacked it too. Chrome 159: text rect
  top = item top + 3 (16px/1.5), +7 at `line-height:2`.
  Fix: `inline_line_owner_is_flex_or_grid_item` joins abspos / float / fixed
  in the `text_half_leading` condition, and the `#text` branch adds the
  floored half-leading when its parent is a flex / grid container.
- **Cause 2, line-start pen.** `layout_with_style_flow` takes a box's line
  start error from the parent line (`enter_err_milli`) when its style says
  `inline`. An abspos / fixed / floated span and a flex / grid item span are
  blockified, so they now take their own `box_line_start_err_at(i)`. The
  badge's `box_x_snap` already recorded -500 (113.5 snapped to 114); it was
  dropped.
- **Cause 3, row flex item pen.** At k = 1 a row flex item snapped
  `round(exact_left)` and recorded the remainder only for an input button.
  Every item now records it, so `Second` after a 31.109 px `First` and a
  12 px gap starts its line at 43.109, not 43. Span AND div items were off.
- **Result** (px over tol 8 / max, base -> head, vulkan = cpu_simd, both
  one base and one head round per leg; the first fix alone was run twice):

  | Frame | vs Chrome GPU | vs `--disable-gpu` | Simple-only |
  |---|---|---|---|
  | css-layout 900x760 | 634/125 -> 115/24 | 622/126 -> 104/35 | 554 -> 36 |
  | css-layout 3840x2160 | 1707/209 -> 244/209 | 1577/209 -> 117/209 | 1508 -> 48 |

  The other seven pages are byte-identical base vs head at both sizes on
  both backends. Ratchet: 900x760 css-layout 0.09 -> 0.01; 4K vulkan /
  cpu_simd css-layout 0.01 -> 0.00.
- Specs: `test/01_unit/browser_engine/flex_item_text_half_leading_chrome159_spec.spl`
  (11 ACs: row / column / centred / grid / `line-height:2` / bare text /
  padded span, plus span and div item pens; base 1/11, head 11/11) and
  `abspos_inline_badge_pen_chrome159_spec.spl` (base 2/3, head 3/3; the
  `<div>` control was already green, which is what pinned the cause).
- **Not fixed / open:** bare text with `align-items:center` (the alignment
  pass skips `#text`; not measured); skip-ink (item 5); the summary glyph
  phase (3) and the `<ol>` markers (4).
- **Gates vs a fresh base worktree (2b5a67b6bd2, same seed):** 97 flex /
  grid / abspos / pen / button / tab / half-leading / line-box / renderer
  specs run one per process on both sides. Two go red -> green
  (`abspos_fractional_inset_chrome159_spec` AC-1 and
  `abspos_transform_translate_chrome159_spec` AC-2, both "k=1 abspos text
  keeps the exact pen"); the 12 that fail on base fail the same names on head.
- **Perf trap (fixed in the lane):** the first version read the parent's
  `Style` for every box (`styles[parent].display`) and cost css-layout 4K
  +0.7 % warm frame on Vulkan (layout phase +75 ms of 2.3 s), measured over
  4 alternating rounds. The check is now `node_is_flex_or_grid_item`, called
  only after the cheap `display == "inline"` / `vertical_align` tests. After
  that, 4 alternating rounds (warm frames, ms): base 10743 10751 10759 /
  10753 12917 10918 / 10676 10720 10659 / 10699 10661 10692, head 10726
  10711 10707 / 10676 10631 10663 / 10743 10748 10822 / 10721 10738 10733.
  Max RSS equal (3.24-3.26 GB). html 4K unchanged (2.51-2.55 s both).
- **More gates (rebased on e1d41e41771):** dpr4 (900x760 CSS px, k=4,
  cpu_simd) frames of all 8 pages are byte-identical base vs head. The 11
  `*float*` specs give equal results on both sides, so floats switching to
  their own line-start error changed nothing measured. The rebased head
  css-layout 1x frame equals the measured one. Seed sha256
  `f5e6d28ee6bb6585074b...` (interim f43f68c218e). Frame time was measured on
  Vulkan only. The change is layout-only, so cpu_simd shares the layout cost.
  The new pixel ACs render through
  `simple_web_render_html_to_pixels_with_resolved_engine2d_backend(..., "cpu_simd")`
  (the qualcomm `auto` fallback has no LCD path).
- **Not measured:** bare text in column and wrapping flex containers against
  Chrome (only the row and grid cases are pinned).

## 2026-12-01 — underline skip-ink and kana sound marks (`work/web-skipink-kana-20261201`)

- **Skip-ink (`text-decoration-skip-ink: auto`, the initial value).** Blink
  asks Skia for each glyph's x intercept with the underline band
  (`SkTextBlob::getIntercepts` -> `SkGlyph` path intercepts: the band's top
  and bottom lines cut every line / quad segment, and every on- or
  off-curve point inside the band widens the interval). It widens each
  interval by the dilation min(thickness, 13) device px on both sides and
  clips it out with a NON-antialiased rect, so a gap edge is round(x) of a
  device column. Here: `sfnt_glyph_band_intercepts_milli` (sfnt_glyf.spl,
  unhinted outline, kerned `hmtx` pens) -> `browser_face_skip_ink_intercepts_milli`
  (font_renderer.spl, primary face) -> `_html_draw_ir_skip_ink_cuts` /
  `_html_draw_ir_skip_ink_spans` (paint_layout.spl), which split the one
  underline rect into one rect per unclipped span (`device-rect` dx per span
  at k > 1).
- **Band, fitted (not derived):** device [gap + 0.5, gap + 0.5 + t] below the
  baseline, t the UNFLOORED thickness (font-size / 10 for `auto`). Shifts
  0.25..0.8 device px, NOT scaled by k, fit all seven measured rows (Liberation
  Sans 16/24/40 px at k = 1 and 4, 20 px letter-spaced at k = 4); 0 fails 40 px
  at k = 1 and k/4 fails the letter-spaced row, each by one column. Letter- and
  word-spacing move each later glyph's intercept as paint's spaced pens do.
- **Trap — `text-decoration-color` is not inherited.** It travels with the
  decoration from the element that declares `text-decoration`. A probe that
  puts the color on the parent and `text-decoration:underline` on the child
  paints a BLACK underline in Chrome; use `text-decoration: underline #0f0`.
- **Trap — skip-ink is read from the TEXT's style.** `skip-ink: none` on the
  decorating box and `auto` on a child: Chrome cuts the child's underline.
  `text_decoration_skip_ink_none` is an inherited Style field
  (`apply_authored_style_metadata`), not part of the `text-decoration`
  shorthand.
- **Residual (measured, not fixed):** the `y` and `j` LEFT edges (their tails) cut ~1
  device px wider than Chrome at 20 px (Liberation with letter-spacing,
  DejaVu Sans without); no band shift or height fits it together with the
  seven rows above, so the remaining difference is elsewhere (candidate: Skia
  builds the intercept path at its canonical 64 px size with slight hinting,
  which can move the tail's y). Shaped runs (`used_face_units` set) get no
  cuts. A `#text` node the primary face does not fully cover gets no cuts on
  ANY of its lines: `browser_face_covers_text` (font_renderer.spl, over
  `sfnt_blob_covers_codepoints`) is asked of `node.text_data` before the line
  loop, and `sfnt_glyph_band_intercepts_milli` also answers [] for an
  uncovered run. A RUN is uncovered when ANY codepoint maps to glyph 0 or is a
  bidi control (U+061C, 200E/200F, 202A..202E, 2066..2069); a NODE may also
  hold glyph-less tab / LF / FF / CR, which are trimmed before any run.
- **Trap — no "ignorable" codepoint is safe for the pen walk.** b8153b71a65
  exempted controls, ZW / bidi format chars, BOM and variation selectors;
  Fable's pixel probe (16 px, `pre`) found U+FE0F / FE00 cuts ~12 px right,
  `pre` tab / U+2060 / U+2028 / U+2062 ~4 px right, U+200E / 202A ~4 px left,
  and U+FEFF sends the run to another face. Spec AC-8 pins seven of them.
- **Trap — a source newline INSIDE a normal-flow text node is not collapsed.**
  `gypsy\npage` (or `\t`, `\r\n`) keeps the raw codepoint in the run's
  `text_value` and paints a box at 53-57 where Chrome paints a space (ink
  probe, 16 px Liberation Sans) — pre-existing, not skip-ink; such runs now
  get no cuts. Leading / trailing source whitespace is trimmed and keeps its
  cuts (AC-8b).
- **Coverage is decided per NODE (over-suppression, safe).** In a wrapped
  `gypsy page gypsy 日本語 gypsy jumping` only line 3 reports the fallback
  `font-identity`; lines 1, 2, 4, 5 are painted in Liberation Sans yet lose
  their cuts because the node check fails (spec AC-5b pins one rule per line).
  A per-line check would cut them (14 rects for 5 lines) and is likely right;
  not switched without a pixel proof.
- **Trap — this engine falls back per RUN, Chrome per cluster.** One `日`,
  `✓`, `★`, `⌘`, emoji, Hangul or Thai codepoint (or a kana mark U+3099 in a
  Latin family, sent to the CJK face by `_resolved_font_cjk_fallback_family`)
  repaints the WHOLE run in another face with other advances, so cuts walked
  in the primary face's `hmtx` landed under the wrong glyphs (Fable probe on
  54e2d9e269d: `日本語 gypsy page` cut under 語 and struck y/p/g; drift also
  before an emoji). Those runs now keep one unbroken rule (pre-PR behaviour);
  Chrome would cut their Latin descenders. Computing cuts in the painting face
  needs that face per segment (emoji have no `glyf` outlines at all) — open.
  Spec AC-5 / AC-6 also assert the CJK/kana run's Draw IR `font-identity`
  differs from the Latin control's, so they cannot pass vacuously on a host
  without the fallback face. Simple paints
  the underline AFTER the text; Chrome paints it before, so with
  `skip-ink: none` black descenders show through Chrome's rule and not ours.
  `text-underline-offset: 2px` puts Chrome's rule at baseline + 2 (the offset
  REPLACES the auto gap); ours is gap + offset, 2 rows low (pre-existing).
- **Kana sound marks U+3099 / U+309A.** HarfBuzz composes a kana base with
  its mark to the precomposed kana (`か` + U+3099 inks and advances exactly as
  `が`). `text_compose_kana_voicing` (utf8.spl, table in
  `kana_voicing_compose`) runs when the HTML tree builder creates or merges a
  `#text` node, so measure, wrap and paint all see `が`. A mark with no
  composition (`ん` + U+3099, `x` + U+3099) is now cluster-extend (zero
  advance) but is NOT centred: CJK faces draw it left of its own origin, over
  the upper right of the previous char, and Chrome keeps that
  (`font_batch_center_marks` and the gray `ttf_*` lane both skip it). The
  CJK-fallback check still counts the two marks as CJK, unlike U+FE0F.
- **Limits:** generated content (`content:`), input values and button labels
  are not composed. `font-family: 'Noto Sans CJK JP'` resolves here to Noto
  Sans SC variable at `wght=100` (Draw IR `font-identity ...;axes=wght=100`),
  a thin face; Chrome uses NotoSansCJK-Regular.ttc index 0. Kana glyphs
  therefore differ from Chrome in face and weight (pre-existing font
  resolution, not this lane), so the kana spec compares composed and
  precomposed bands on the same engine. Its AC-4 (`キ` + U+3099 keeps the
  mark's design placement) is red with the centring re-enabled.
- **Probe without Python:** a scratch Node PNG/PPM reader prints the green
  column runs of an underline row (Chrome `--disable-gpu`, `#0f0` rule);
  intercept fits ran as a scratch `.spl` over `sfnt_glyph_band_intercepts_milli`
  scanning the band shift against every measured row at once.
- Specs: `text_underline_skip_ink_chrome159_spec.spl` AC-1..AC-8b (AC-4: letter-spaced k = 4; AC-5/5b/6: fallback-face runs; AC-7: `initial`; AC-8/8b: glyph-less format chars, trimmed source whitespace),
  `kana_voicing_mark_compose_chrome159_spec.spl` AC-1..AC-4 (red on base
  151b7911bc9, green on the lane). `list_marker_italic_underline_paint_spec`
  AC-7 now accepts the split rule (`working anchor`: cut around the `g`).
- **Catalog vs Chrome `--disable-gpu`** (scratch Node differ, px over tol 8,
  seed f43f68c218e, base 151b7911bc9 -> lane, render order alternated):

  | Frame | overview | css-layout | css-paint | other 5 pages |
  |---|---|---|---|---|
  | 900x760 cpu_simd | 137 -> 128 | 104 = | 0 = | equal |
  | 900x760 k=4 cpu_simd | 1582 -> 1417 | 2204 = | 1153 = | equal |
  | 3840x2160 cpu_simd | 137 -> 128 | 117 -> 112 (max 209 -> 79) | 7 -> 2 (max 185 -> 70) | equal |
  | 3840x2160 vulkan | 137 -> 128 | 117 -> 112 (max 209 -> 79) | 7 -> 2 (max 185 -> 70) | equal |

  No ratchet row moves at its two-decimal resolution. Overview's remaining
  max-255 cluster is the `working anchor` rule's right END (Chrome ends on an
  antialiased column, ours one full column later), not skip-ink.
- **Perf:** the intercepts reuse the glyph parse memo (`_sfnt_font_memo`, a
  byte-equal blob hit) and a kern index kept with the blob; a first version
  that called `sfnt_glyf_measure_codepoint_advances_kerned` re-parsed the
  table directory twice and the kern table once per underlined run. Measured
  html / overview at k = 4 cpu_simd, 3 alternated rounds, median wall: base
  20.9 / 11.8 s, lane 20.5 / 10.5 s; max RSS 3.1 GB both.
- **Perf, link-heavy page** (300 underlined `<a>` runs, 800x3000 k = 1
  cpu_simd, one render per process, order alternated, seed f43f68c218e
  56124544 B, box load 50-60, so wall times are noisy): first-frame auto vs
  none was 1.3-1.7x before the memo and is unchanged by it (final: auto
  2.36 / 4.09 / 2.30 s, none 1.37 / 1.46 / 1.09 s) — the review's 2-3x
  reproduced here only as 1.3-2.8x. The real evidence is the call probe:
  intercepts are memoized per (family, style, size, band, content), so 300
  repeat calls go 301 -> 1-5 ms and a repainted frame pays nothing; face
  blobs + kern index are kept per candidate path, 8 slots, oldest ONE
  evicted. **Trap (Fable, b8153b71a65):** resolving the face before the memo
  lookup and clearing the whole blob cache when full re-read font files on
  every frame past 8 faces. The memo is now looked up first. 12-face page
  (Liberation Sans / Serif / Mono x 4 styles, 72 underlined lines, Draw IR,
  warm frames 1-3, two alternated runs, load ~55): before auto 355/152/173
  and 78/87/80 ms, after auto 86/94/92 and 64/69/67 ms; `none` 44-173 ms
  either side. The FIRST
  frame of a page with distinct link texts still pays ~1-3 ms per run (300
  distinct calls 271-1052 ms under load). A per-(face, glyph, size, band)
  memo inside the pen walk was NOT built — open.
- `text-decoration-skip-ink: initial` is `auto` (spec AC-7: a `none` parent
  with an `initial` child cuts).

## 2026-12-01 — 1x `<summary>` text pen and `<ol>` marker pen keep Chrome's fraction (`work/web-summary-ol-20261201`)

- **Symptom (3840x2160, DPR 1, vs `--disable-gpu` Chrome).** forms-media: 254 px
  in the `Disclosure widget` row; overview: 117 px on the `1.` / `2.` markers.
  Neither is an offset of the whole run. Only `o`, `w` and `g` of the label
  moved (+0.24 px), and only the digit of `1.` moved (-0.24 px) while the `.`
  matched to 0.01 px. A whole-glyph move of ~0.25 px with its neighbours
  untouched is a quarter-phase (LCD subpixel) flip: the run's fractional pen
  is a little off, and only glyphs whose exact pen sits near a phase boundary
  change cell.
- **Method.** Per-glyph LCD ink centroid (R/G/B at x + 1/6, 1/2, 5/6, weight
  255 - channel) per Chrome ink run in a row band. A flip shows as 200-250
  milli; glyphs placed alike agree within 35 milli. The pixel count alone
  ("254 px off") does not say which.
- **`<summary>` (layout_engine, k = 1).** Chrome starts the text at
  trunc64(0.66em) + trunc64(0.4em) = 16.9375 px (20: 21.1875, 24: 25.421875,
  13: 13.765625). k = 1 kept the whole-px round (17 / 21 / 25 / 14) and
  carried no rest, so the label pen was +0.0625 / -0.19 / -0.42 / +0.23 px
  off. Now `summary_err` = `summary_marker_inline_milli_k1` (rounded UP, so a
  LayoutUnit tie does not land under itself) - 17000 rides the first line's
  pen; the box stays at 17 (`details_summary_rendering_spec` pins it).
- **`<ol>` (paint_layout `_html_draw_ir_list_marker_commands`).** Chrome
  sizes the outside marker by the LayoutUnit-CEILED width of `"N. "` and ends
  it on the content edge: 16 px 17.7890625 -> 17.796875, so the pen is
  content - 17.797. Simple started at content - 18 (the command's whole-px
  width). The marker command now carries `pen-origin-milli` = whole width -
  ceiled exact width (grid 1/(64k) px). Limit: the content edge is taken as a
  whole px; an `<ol>` whose li content edge is fractional (a flex item after
  fractional content) still misses that fraction.
- **Trap:** an absolutely positioned `<details>` with no width wraps
  `Disclosure widget` onto two lines in Simple (Chrome: one line). The spec
  sets `width:380px`; TODO 546 (fixed 2026-12-08: `_lay_flex_item_max_content_width_inner` and `inline_line_exact_milli` now include `<summary>` disclosure marker width; pinned by `summary_disclosure_marker_chrome159_spec.spl` AC-5).
- **Pin:** `test/01_unit/browser_engine/marker_pen_phase_chrome159_spec.spl`
  (AC-1 summaries at 16/20/24/13 px, AC-2 ol markers at 16/20 px plus li
  text guards). Base 0/2 (AC-1: 11 of 16 windows off, AC-2: 6 of 12), head 2/2.
- **Result** (base 151b7911bc9, interim seed f43f68c218e, interpreter, tol 8
  vs `--disable-gpu` Chrome): 3840x2160 cpu_simd and vulkan alike, overview
  137 -> 20 px, forms-media 264 -> 10 px; 900x760 1x the same counts (rows
  lowered to 0.00); dpr4 overview 1582 -> 1122, dpr4 forms-media unchanged
  (6535). The other six pages are byte-identical to base in all four lanes.
  4K warm fast3 (6 frames x 3 rounds, order alternated, host load ~40):
  overview 1136 -> 1154 ms, forms-media 3943 -> 4012 ms, within noise.
- **Trap: a 4K catalog page here renders in 6-15 s under the interpreter**;
  the slow part of the official gate is the pure-Simple differ, not the
  render. A Node differ over `--screenshot` PNGs (zlib inflate + unfilter)
  is enough for side-by-side work.

## 2026-12-02 — k > 1 `<summary>` triangle ends on the DEVICE strut baseline (`work/render-parity-20261202`)

- **Ranked dpr4 gaps on base 32ff8f3d066** (catalog gate `--device-scale 4`,
  Chrome 159.0.8154.6 `--disable-gpu`, interim seed f43f68c218e, cpu_simd; a
  scratch Node differ, tol 8, 32 px cells, 8-neighbour clusters, first 3040
  rows). Page totals: overview 957, html 1313, css-layout 2204, css-paint
  1153, forms-media 6535, animation 2779, evidence 377, tab-bar 2066.
  Ranked by cause (px, pages):
  1. `section` rounded-border corner AA (12px radius, `#c7d2fe`): ~2100 px,
     7 pages, max 46. Arc coverage ramp differs; position is right.
  2. animation media-control time `0:00 / 0:00` text phase: 1674 px, 1 page, max 214.
  3. forms-media `<summary>` row (triangle + label + button): 1483 px, max 232.
     The triangle alone: 228 px, max 232 — the only max > 100 outside text.
  4. css-layout cluster at (3072,896): 1288 px, max 79 (text AA).
  5. forms-media `input value="Simple"` text phase: 1273 px, max 147.
  6. `ul` disc bullets: ~980 px, 5 pages, max 94. Same size as Chrome
     (19 device px); Chrome's oval is ~0.05 px smaller on the axes and much
     lighter on the diagonals (Skia conic AA), not a position error.
  7. tab-bar labels: 822 px, max 63 (text phase).
  Fixed here: #3's triangle (cheapest exact cause with the largest max).
  Open: 1, 2, 4, 5, 7. (#6 fixed 2026-12-03, see the disc AA section below; 1 and 2 and 4 and 5 fixed in round 2.)
- **Cause.** `_html_draw_ir_summary_marker_command` put the triangle's bottom
  on `line_top + inline_line_strut_baseline_offset(st)` in CSS px and let
  `draw_ir_composition_at_device_scale` multiply by k. Chrome (zoom-for-dsf)
  ends it on the DEVICE strut baseline: 16px/1.5 at k=4 is 12 + 58 = 70
  device px, not 4 x 17 = 68, so the triangle sat 2 device rows high
  (20px/normal 1 high, 13px/23px 1 low, 24px/1.5 equal).
- **Fix.** At k > 1 the producer computes `line_top * k +
  inline_line_strut_baseline_offset_device(st, k)` (now `pub`), sizes the
  square from the device font (`fs * k * 66 * 64 / 100`, 1/64 device px)
  and emits the points in 1/64 DEVICE px with `path-units` = 64k: the
  scaler's k x on the points and the larger unit cancel, so no new device
  prop is needed. k = 1 is untouched (probe frames `cmp`-identical).
- **Size variant checked.** k x the CSS square (`k * summary_marker_symbol_64`)
  vs the device square: summed probe mismatch 190 vs 185 px, same rows.
  Chrome's ink areas sit between them (24px: Chrome 1721.6, k x CSS 1723.1,
  device 1725.9 device px^2). Kept the device square to match
  `summary_marker_inline_milli`'s advance model. Residual per triangle is AA
  only: 0-59 px, max <= 33, centroid within 0.04 device px of Chrome.
- **Result** (forms-media, dpr4): triangle box 228 px / max 232 -> 32 / 31;
  `<summary>` cluster 1483 / 232 -> 1287 / 57; page 6535 -> 6339 px, page
  max 232 -> 147. The other seven pages give identical cluster lists base vs
  head. No ratchet row moves at two decimals (forms-media stays 0.05 on its
  0.04 row, inside the band).
- **Vulkan:** the probe page at k=4 on `--backend vulkan`
  (`VK_ICD_FILENAMES=.../nvidia_icd.json`, STRICT) is byte-identical to
  cpu_simd. **Skia GPU:** not compared — `chrome_web_bench.mjs gpu` drives
  dpr 1 only, and the k = 1 path is unchanged by this fix.
- Spec: `test/01_unit/browser_engine/summary_marker_device_baseline_chrome159_spec.spl`
  (AC-1 closed 16/20/24/13 px, AC-2 open, AC-3 k = 1 guard): base 1/3, head
  3/3. `summary_disclosure_marker`, `summary_marker_advance_dpr4`,
  `marker_pen_phase`, `list_disc_marker_device_scale` and the paint_layout
  coverage closure stay green; `details_summary_rendering_spec` fails 2/2
  with identical messages on base and head (pre-existing).
- **Trap:** the 20px/normal top row stays one row off (116 vs 117): its
  coverage is just over the < 128 threshold. Pin bottom rows for that case.

### 2026-12-02 Round 2: rounded border analytic AA + shrunk thick-border bg, audio time inherited line-height, and k > 1 form-control pen residual
- **Gap #1 (rounded border analytic AA + background bleed shrink, `draw_ir_box_effects.spl`, `draw_ir_adv.spl`):**
  - `_e2d_box_ring_strip` now evaluates Skia conic->quad polyline monotone analytic area coverage (`_e2d_build_corner_arc_pts` + `_e2d_mono_arc_cov_tl` with 2-px band fast-reject) on both outer circle and inner ellipse corners instead of boolean center-point membership.
  - `draw_ir_adv.spl` (`_engine2d_draw_ir_opaque_thick_border_insets`) extends Blink `kBackgroundBleedShrinkBackground` to rounded opaque borders >= 2 px (`ins_s = width_s / 2`) while keeping `_engine2d_draw_ir_opaque_hairline_border` and 1x paths untouched.
- **Gap #2 (`<audio controls>` inherited line-height, `layout_foundation.spl`, `paint_draw_ir.spl`):**
  - `_html_draw_ir_replaced_media_commands` no longer resets `label_st.line_height_px = 0`; instead it clears `used_face_units` and shares `centred_line_css_top(label_st, box_h)` with `centred_line_device_dy(label_st, box_h)`, preserving 1x rows (0:00 / 0:00 diff=0 at 1x) while moving 4x `animation` `0:00 / 0:00` up 1 device row to match Chrome (`dy = 87..126`).
- **Gap #4 (`<input>`/`<select>`/`<textarea>` sub-device-px pen residual at k > 1, `layout_engine.spl`):**
  - At `ctrl_k > 1`, `layout_engine.spl` now forwards `round((run_pen_origin * k - box_dx * 1000) / k)` via `text_pen_origin_record` for column-sized `<input>`, `<select>`, and `<textarea>` so `draw_ir_device_scale` places text on Chrome's exact quarter-device-px origin (leaving submit/button/reset to `_html_draw_ir_input_label_pen_milli`).
- **Vulkan visibility:** `src/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan.spl` now explicitly exports its `vulkan_sffi_*` symbols so `bin/local/simple` resolves `vulkan_sffi_is_available` through the `nogc_async_mut` / `gc_async_mut` facades.
- **Result (dpr4, 3600x3040, tol 8 vs Chrome 159, before -> after):**
  `overview` 957 -> 711 (0.00%), `html` 1313 -> 1029 (0.00%), `css-layout` 2204 -> 1930 (0.01%), `css-paint` 1153 -> 865 (0.00%), `forms-media` 6339 -> 4322 (0.03%, max 147 -> 94), `animation` 2779 -> 919 (0.00%, max 214 -> 94), `evidence` 377 -> 131 (0.00%), `tab-bar` 2066 -> 1259 (0.01%). Total mismatches: **17,188 -> 11,166 (-35.0%)**.
  1x (`900x760`): PASS (all 8 within baseline `worst=0.01`). Vulkan 4x: all 8 pages byte-identical to `cpu_simd` (`backend_reported=vulkan`, strict mode).
- **Specs:** `rounded_border_analytic_aa_4x_chrome159_spec`, `media_controls_inherited_line_height_4x_chrome159_spec`, `input_value_subpixel_pen_k4_chrome159_spec`, `border_per_corner_radius_chrome159_spec` (CPU + Vulkan), `border_double_radius_chrome159_spec` (CPU + Vulkan), `border_rounded_mixed_sides_chrome159_spec` (CPU + Vulkan), `media_controls_paint_chrome159_spec`, `rounded_hairline_border_corner_chrome159_spec`, `border_ring_taller_than_cap_spec`, `button_input_device_width_chrome159_spec`, `form_control_text_pen_chrome159_spec`, `inline_run_start_quarter_phase_k4_chrome159_spec` all PASS. `draw_ir_border_ring_tall_box_spec` `RING_HASH` updated `3908529834 -> 334078876`.

## 2026-12-03 — `ul` disc bullet edge AA at k > 1: Skia's analytic oval (`work/render-bullet-aa-20261203`)

- **Gap (was #6 above):** the 19 device px disc (16px face, k = 4) had Chrome's size and place but a different edge ramp: ~980 px over 5 pages, max 94. Oracle: Chrome 159 (Playwright chromium-1255) `--disable-gpu`, 400x300 page, dumped as a 19x19 green table (in the spec).
- **Cause.** The k > 1 disc was one overlay rect with `border-radius` = side, filled by `_gt_corner_cov256` (a 1 px linear-distance ramp), not area coverage. Base vs Chrome on the 19 px disc: 70 px over tol 8, sum |d| 3371, max 91.
- **What Skia does (fitted, not guessed).** An exact-area circle is NOT it either (59 px over tol). The model that fits: conic quarter -> `computeQuadPOW2` (tol 0.25; 2 quads for r = 9.5) -> each quad flattened by `SkAnalyticQuadraticEdge` into `1 << shift` segments, where `shift = diff_to_shift(second difference / 4 in 1/256 px)`, min 1, max 6. A 19 px circle's leaf is **2 segments**, so the disc is a coarse polygon (that is why axes are lighter than a circle and diagonals fatter). Exact polyline area with 2 segments/leaf: 22 px over tol, sum 579, max 56.
- **Trap: the ring heuristic over-segments small arcs.** `_e2d_append_arc_conic` picks 4/8/16 segments per leaf from `|mid - p1|` thresholds 0.25/1/4 px; Skia's rule gives 2 at e = 1.4 px (the heuristic says 8). I did NOT change the ring path (its 12 px / r = 48 cases are pinned); `skia_n = true` selects the Skia rule (`_e2d_skia_leaf_segments`) for the disc only. Checking the ring against this rule is an open follow-up.
- **Fix.** `e2d_disc_alpha_grid(side)` (`draw_ir_box_effects.spl`) builds the polyline at radius side/2 and reuses `_e2d_mono_arc_cov_tl` (the round-2 coverage function) on a 2x2 sub-cell grid of the doubled polyline, mirrored into one quadrant (an odd side's centre pixel straddles the quadrant edge, which the corner function cannot represent directly). `chrome_disc_spans_device` (`form_control_chrome.spl`) turns the alpha grid into spans through the same `_fcc_append_grid` as the 1x disc; `_html_draw_ir_list_marker_commands` lowers them with `_html_draw_ir_chrome_span_commands` at k > 1. k = 1 keeps the measured 4..7 px tables, untouched.
  - **Superseded 2026-12-04** (`work/css-layout-html-4x-20261204`): `e2d_disc_alpha_grid` is deleted. Blink paints the disc with drawOval, which Skia raster fills through SkScan::AntiFillPath's AAA walk, so `chrome_disc_spans_device` now takes `engine2d_oval_fill_aaa_grid` coverage (alpha = cell - 1): the 19 px disc goes from 22 px off (max 56) to 1 (max 10); `list_disc_marker_aa_4x_chrome159_spec` AC-2.
- **Result (dpr4, 3600x3040 first 3040 rows, tol 8 vs Chrome 159, scratch Node differ, interim seed f43f68c218e, cpu_simd):**

  | page | before | after |
  |---|---|---|
  | overview | 711 | 729 (see trap) |
  | html | 1029 | 981 |
  | css-layout | 1930 | 1786 |
  | css-paint | 865 | 673 |
  | forms-media | 4322 | 4178 |
  | animation | 919 | 775 |
  | evidence | 131 | 131 |
  | tab-bar | 1259 | 1259 |

  page max delta 94 -> 64..79 on the five pages (the remaining max is text, not the disc). 1x unchanged (the k = 1 path is not touched). Vulkan 4x strict (`nvidia_icd.json`): all 8 pages byte-identical to cpu_simd.
- **Trap: overview +18 is a position offset, not the shape.** Two overview discs (a `ul` that is a flex item after an `ol`; device x 877 vs Chrome 876, the open fractional-x item from 2026-11-24) are 1 device px off horizontally, so the new, correct, lighter edge is compared against a Chrome edge one pixel left; those two discs account for all 68 worse pixels on that page. Every unshifted disc improved. Fixed 2026-12-03 (see the last section).
- **Residual per disc:** ~22 px over tol, max 56. Chrome's AAA is not mirror symmetric (bottom row up to 33 lighter, one vertex pixel +56); a symmetric analytic model cannot match it.
- **Spec:** `list_disc_marker_aa_4x_chrome159_spec` (misses < 30, sum < 700, max < 60): base 70 / 3371 / 91 (red), now 22 / 579 / 56 (green).

## 2026-12-03 — a flex-wrap item after an auto-width list keeps Chrome's ZOOMED LayoutUnit fraction (`work/render-flex-fracx-20261203`)

- **Gap (the open fractional-x item of 2026-11-24 / 2026-12-03):** the overview `ul` after an `ol` had its discs at device x 877, Chrome 876 (k = 4, Playwright chromium-1255, `--disable-gpu`, 400x500 window).
- **Root cause: a grid, not the x model.** The flex item's x already carried a fraction (`_item_run_width_frac` -> `flex_item_text_frac_delta_milli_px` -> `box_x_snap`). But the width was ceiled on Chrome's 1/64 CSS px grid (`layout_unit_ceil_milli`: 93.375 + 40 = 133.375, so 1.5 device px at k = 4, which `box_device_top_px` rounds UP to 2). Chrome lays out at the zoomed unit, 1/(64 k) CSS px, so the `ol` is a hair under 133.375 and the `ul` snaps 1 device px. The disc then sat at `content - 45` + 2 instead of + 1.
- **Fix.** `_item_run_width_frac` (layout_foundation) ceils `resolved_font_width_q20` with `layout_unit_ceil_q20_milli` (the k-aware 1/(64 k) grid every inline item already uses) and falls back to the milli ceil. At k = 1 the two grids are equal.
- **Not an origin bug.** The old pin `flex_wrap_list_fractional_x_chrome159_spec` (container at x 0) was ALSO red on base (disc 697 vs Chrome 696); the 45 px section/main origin only moved both by the same device offset. Both are green now.
- **Spec:** `flex_wrap_list_fractional_x_offset_origin_chrome159_spec` (container at whole x 45; Chrome discs 876-894 at k = 4, 214-218 and text 232-338 at k = 1). Red on base (877-895), green now.
- **Result (tol 8, px over tolerance vs Chrome 159, interim seed f43f68c218e, cpu_simd):** 4x overview 729 -> 721, css-layout 1786 -> 1623, the other six identical; 1x all eight identical (overview 11, css-layout 104, forms-media 10, animation 16, rest 0). Vulkan 4x (`nvidia_icd.json`, strict) byte-identical to cpu_simd on all 8 pages.
- **Same loss elsewhere:** css-layout lost 163 px (its flex rows use the same item width path); no other catalog page moved. The remaining overview cluster at the `ul` text is glyph sub-pixel phase (same ink bbox as Chrome), left to the text lane.

| gap | status |
|---|---|
| flex item after `ol`: disc at 877 vs 876 (k = 4) | FIXED (zoomed LayoutUnit ceil) |
| `ul` text glyph sub-pixel phase in that row | open (text lane) |

## 2026-12-03 — Round 3: Skia GPU three-way at 4x (`work/render-parity-r3-20261203`)

- **Capture.** `chrome_web_bench.mjs` takes `DEVICE_SCALE=K` (round 1 noted it drove dpr 1 only): `--force-device-scale-factor`, the CDP device-metrics override and the screenshot clip all use K, and it throws unless the PNG is exactly `(W*K)x(H*K)`. K=4 gives 3600x3040. It also prints `skia_features=` from `SystemInfo.featureStatus`.
- **Which Skia.** `gpu_compositing=enabled rasterization=enabled_force`, `gl_impl=(gl=egl-angle,angle=vulkan)` on NVIDIA GB10, `skia_graphite:disabled_off` => **Skia Ganesh** (not Graphite) on Chromium 159.0.8154.6.
- **Gate.** `sh scripts/check/check-chrome-gpu-three-way.shs [--reuse] [--out DIR]` (needs `SIMPLE_BIN`, `CHROME_BIN`, `CHROME_NO_SANDBOX=1`, `DISPLAY` of a rootless Xvfb, e.g. `:99`). It reuses the catalog gate for Chrome CPU + Simple cpu_simd + Simple vulkan, captures Chrome GPU, diffs six pairs and ratchets `simple_cpu_vs_gpu` against `chrome_gpu_three_way_baseline.linux-aarch64.dpr4.txt` (row + max(50 px, 5 %)). It FAILs if vulkan differs from cpu_simd at all. `--reuse` skips the Simple/Chrome-CPU renders.
- **Traps.** (1) Exporting `VK_ICD_FILENAMES` for Simple's Vulkan lane makes Chrome fall back to software (`gpu_compositing=disabled_software`): the script drops it for Chrome. (2) The Chrome GPU process comes up in software mode on about half the first starts, and a CDP session can hang for 20+ minutes: the script retries (4x), wraps node in `timeout`, and refuses any frame whose log lacks `gpu_compositing=enabled`. (3) Never `pgrep -f <script>` in a wait loop: it matches its own shell.
- **Table (px > 8 levels, 4x, 900x760 CSS px, interim seed f43f68c218e, base d368380e638).** Identical on two runs.

  | page | Chrome GPU vs CPU | Simple cpu vs GPU | Simple vulkan vs GPU | Simple cpu vs CPU | Simple vulkan vs CPU | vulkan vs cpu |
  |---|---|---|---|---|---|---|
  | overview | 198 | 629 | 629 | 711 | 711 | 0 |
  | html | 124 | 989 | 989 | 1029 | 1029 | 0 |
  | css-layout | 753 | 1920 | 1920 | 1930 | 1930 | 0 |
  | css-paint | 289 | 775 | 775 | 865 | 865 | 0 |
  | forms-media | 940 | 3860 | 3860 | 4322 | 4322 | 0 |
  | animation | 610 | 620 | 620 | 919 | 919 | 0 |
  | evidence | 88 | 56 | 56 | 131 | 131 | 0 |
  | tab-bar | 280 | 1000 | 1000 | 1259 | 1259 | 0 |

  Chrome's own GPU and software frames differ by up to 940 px, so a Simple frame cannot match both; Simple is closer to the GPU frame on every page (evidence 56 vs 131, animation 620 vs 919). The CPU columns equal the round 2 totals (no drift).
- **RenderDoc: works here.** `renderdoccmd` from `~/toolchains/renderdoc/build` (v1.36, built without root, `etc/vulkan/implicit_layer.d/renderdoc_capture.json` present). Steps: `VK_ADD_IMPLICIT_LAYER_PATH=$R/etc/vulkan/implicit_layer.d LD_LIBRARY_PATH=$R/lib SIMPLE_EXECUTION_MODE=interpret RDOC_HTML_PATH=<page> $R/bin/renderdoccmd capture -d <repo> -c <out>/web -w $SIMPLE_BIN run src/app/test/renderdoc_web_page_capture.spl`. First try on `evidence.html` (900x760, 1x): `renderdoc_start=1 capturing_after_start=1 renderdoc_end=1 num_captures=1`, `web_capture.rdc` 208,485 bytes, magic `RDOC`, `renderdoccmd convert -c xml` names driver Vulkan and `NVIDIA GB10`. Limits: that capture program has no device-scale input, so the frame is 1x; the hardcoded seed path in `check-renderdoc-vulkan-capture.shs` (`src/compiler_rust/target/release/simple`) does not exist in a worktree. Chrome-side capture was not attempted.

### 2026-12-03 Round 3: gap table re-measured at 4x vs Chrome CPU, and why no renderer fix landed

- **Round 1's candidates are closed.** Media time `0:00 / 0:00` and the forms-media input value were fixed in round 2 (animation 919 px, no cluster at the media text; forms-media has no input cluster in the top 8). `ul` bullet edge shading is owned by another lane; not touched here.
- **Re-measured clusters** (8-neighbour, 32 px cells, tol 8; `/tmp` scratch Node differ, not committed). Totals: overview 711, html 1029, css-layout 1930, css-paint 865, forms-media 4322, animation 919, evidence 131, tab-bar 1259 (same as round 2: no drift).
  1. forms-media (183..657, 1376..1605): 1065 px, max 57. "Exercise controls" button label + `<summary>` "Disclosure widget".
  2. css-layout (3074..3379, 907..1034): 1288 px, max 79. White "absolute" label on a green pill.
  3. forms-media `values=eleme…` text rows, 2 x 347 + 2 x 190 + 2 x 182 px, max 66.
  4. tab-bar (201..533, 140..267): 625 px, max 17 (just above tol).
  5. 70 px max 94 clusters at (379, y): `ul` bullets (other lane).
- **Diagnosis: none of 1-4 has a placement cause.** For each region I computed the best sub-pixel shift of Simple's ink column / row profile against Chrome's: 0.00 px in x and y for the button label, the summary text and the forms-media text, -0.10 px x for the white pill label. Per-row ink sums agree to < 0.5 % (e.g. `values=` rows 2518..2553: Chrome 5272 vs Simple 5285 at one row), yet each row still has 7..15 pixels over tol 8. Coverage cross-tab of the summary text: Chrome cov = Simple cov within 0.3 of 32 steps (no LUT, so not a preblend error); Simple has slightly MORE ink for dark text (mass +0.7 %) and LESS for light-on-dark text (-1.5 %, -1.8 %), i.e. the sign flips with polarity.
- **Conclusion.** What is left is per-edge anti-aliasing coverage of the gray glyph outline fill (Skia AAA vs our `_aaa_walk_*`), with a polarity-dependent mass bias. That is font-rasterizer internals, not a small change, so no guess was committed (assignment rule). Next step for whoever takes it: dump the same glyph (`v`, `e`, `=`) at 64 device px from Skia's `SkScan_AAAPath` and from `sfnt_gray_outline_raster` and diff per-edge coverage; check light-on-dark first, since the bias is largest there (white pill label: Simple mass 1,973,560 vs Chrome 2,004,315).

## 2026-12-03 — Round 4: rounded border ring arcs match Skia's quad count (`work/render-gap-r4-20261203`)

- **Cluster table (4x vs Chrome CPU, 8-neighbour, 24 px cells, tol 8; before).** tab-bar 1259: one 581 px band (css 58,45 55x10, max 15, sub-threshold glyph AA = text) plus ~70 small text clusters, so nothing non-text there. animation 775: the two largest are 105 + 101 px, max 72, at the two top corners of the `section` (css 24,24 and 864,24, 12x12), i.e. the 1 css px amber border ring's rounded corner; css-paint 673: 244 + 80 px, max 64, at css (470,218), 8x12 (an arc/ring); css-layout 1623: 872 px max 16 (text) and 130 + 123 px max 48 at the pill label (text). Remaining clusters are `ul` bullet and glyph rows.
- **Gap picked:** the ring corner arcs (candidate b). Fixture `test/01_unit/browser_engine/border_ring_aa_4x_chrome159_spec.spl`: a 120x80 box, `1px solid #f59e0b`, `border-radius:12px`, Chrome 159 `--headless=new --disable-gpu --force-device-scale-factor=4`, 52x52 corner, blue channel. Red: 107 px off by more than 8, sum |delta| 3154, max 78. Green after the fix: 64 / 1410 / 34 (spec limits 80 / 1800 / 50).
- **Cause.** `_e2d_build_corner_arc_pts` flattened with the ring heuristic (8 or 16 points per leaf) and chopped the 48 px corner into 4 quads (device-space `computeQuadPOW2`). Fitting a supersampled outer-minus-inner model to the Chrome pixels (JS scratch, not committed) picked 2 quads per quarter for both the 48 px outer and 44 px inner arc, and the leaf point count of `_e2d_skia_leaf_segments` (8 outer, 4 inner). Per-radius fits at 4x: r 32 -> 2 quads, 48 -> 2, 80 -> 4, 120 -> 4, i.e. the conic is chopped as if in CSS space, so the pow2 steps are at r = 16.5 / 66 / 264 device px, not 4 / 16.5 / 66.
- **Fix** (`draw_ir_box_effects.spl`): `_e2d_build_corner_arc_pts` uses `skia_n = true` and `pow2 = r > 264 ? 3 : r > 66 ? 2 : 1`. The old `r > 32 -> 2` band is the only thing that changed for the 4x catalog.
- **Results (px > 8 vs Chrome CPU, 4x, interim seed f43f68c218e).** overview 721 -> 651, html 981 -> 933, css-layout 1623 -> 1591, css-paint 673 -> 614, forms-media 4178 -> 4112, animation 775 -> 639, evidence 131 -> 61, tab-bar 1259 -> 1116. 1x (catalog gate, vs Chrome CPU): identical before and after on all 8 pages (overview 11, css-layout 104, forms-media 10, animation 16, others 0). Simple Vulkan is byte-identical to cpu_simd (`cmp` of the 8 PPMs).
- **Trap: the GPU ratchet column rises.** Simple cpu vs Chrome GPU frame: overview 709 -> 765, html 981 -> 1039, css-layout 1748 -> 1806, forms-media 3836 -> 3974, animation 596 -> 824, evidence 56 -> 112, tab-bar 1000 -> 1048. Chrome's GPU raster (Ganesh) draws the same ring differently from its CPU raster, and the fix follows the CPU frame the 4x gate and the specs use. `check-chrome-gpu-three-way.shs` therefore also FAILs animation (824 > 620) and evidence (112 > 56) on top of the existing overview row; its baseline was not edited. css-paint's Chrome GPU frame failed to capture in the run (`no-gpu-frame`, the software-start trap above).
- **Not understood / not fixed.** The model still leaves 64 px off in the 52x52 corner (the inner arc diagonal; Skia's AAA quarter-pixel y snapping lowered the model's sum from 1442 to 1223, not applied). The rule above is fitted at 4x only; at 1x/2x the fits disagreed (e.g. 1x r 12 preferred 4 quads), because the engine has no device scale in the ring painter. Pre-existing failure: `draw_ir_border_ring_tall_box_spec` fails before and after.

## 2026-12-03 RenderDoc capture at device scale 4

`src/app/test/renderdoc_web_page_capture.spl` now takes `PAGE_DEVICE_SCALE=k`
(default 1), the same contract as `examples/06_io/ui/web_render_page_ppm.spl`:
`PAGE_W`/`PAGE_H` stay CSS px, the Vulkan Engine2D frame is (W*k)x(H*k), and k>1
renders through `simple_web_layout_render_html_pixels_engine2d_at_device_scale`
(no second scaling path). Sizing lives in `src/app/test/renderdoc_web_frame_size.spl`,
pinned host-independently by `test/01_unit/app/renderdoc_web_frame_size_spec.spl`
(red: module missing; green: 900x760 at 4 -> 3600x3040).

Recipe (same as the 1x steps above, plus the ICD, strict backend and scale):
`VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nvidia_icd.json VK_ADD_IMPLICIT_LAYER_PATH=$R/etc/vulkan/implicit_layer.d LD_LIBRARY_PATH=$R/lib SIMPLE_EXECUTION_MODE=interpret SIMPLE_2D_BACKEND_STRICT=1 PAGE_DEVICE_SCALE=4 RDOC_HTML_PATH=<page> $R/bin/renderdoccmd capture -d <repo> -c <out>/web -w $SIMPLE_BIN run src/app/test/renderdoc_web_page_capture.spl`
(wrap in `systemd-run --user --scope -p MemoryMax=16G`).

Measured on evidence.html (900x760 CSS, k=4): `size=3600x3040`, `backend=vulkan`,
`pixels=10944000`, `num_captures=1`, `web_capture.rdc` 564,523 bytes (1x: 208,485),
magic `RDOC`; `renderdoccmd convert -c xml` names Vulkan and `NVIDIA GB10`. The XML
has no explicit 3600x3040 image extent (compute path); the frame size shows as a
43,776,000-byte (3600*3040*4) buffer `size`/`allocationSize` (23 hits).

## 2026-12-03 canvas 2D (Chrome 159 CPU raster, canvas 200x40 at DPR 1, coordinates x4 of a 10 css px cell)

`CanvasContext2D` (`src/lib/gc_async_mut/gpu/browser_engine/script/canvas_api.spl`) used to rasterize only fillRect/strokeRect/clearRect and 5x7 bitmap text; `arc`/`bezierCurveTo`/`quadraticCurveTo`/`fill` were recorded as commands and drew nothing, and fillRect rounded to whole px. This lane wires single-contour path fill and fractional fillRect to engine2d's exact-area coverage (`engine2d/helpers/path_coverage.spl`, moved out of `draw_ir_adv.spl` unchanged and made pub, plus a per-row band variant). Curves are flattened in the canvas (arc step from 0.02 px chord error, Bezier ~3 px segments, quadratic by exact degree elevation).

| cell (alpha, 40x40, tol 8) | px off before | px off after | max level diff after |
|---|---|---|---|
| fractional fillRect 5.3,6.7 28.4x22.6 | 102 | 0 | <= 57 (worst cell) |
| arc r13.3 fill | 599 | <= 62 | 57 |
| bezier blob | 492 | <= 26 | - |
| triangle | 519 | <= 64 | - |
| quadratic blob | 350 | <= 5 | - |

Spec: `test/01_unit/browser/script/canvas_chrome/canvas_path_fill_chrome_spec.spl` (fixtures = Chrome getImageData alpha; probe page next to it). Spec file wall 4.7 s (blank rasters) -> ~16 s on the seed interpreter (about 1.1 s per shape; coverage is bounded to each shape's bbox).

- **Residual is Skia, not geometry.** Exact area coverage is not Skia's: Chrome's edge alphas differ from exact area by up to +-26 levels on slanted edges (both signs, not a function of exact coverage) and up to 57 at the bottom of the circle (near-horizontal edge quantised by Skia's 4 sub-scanlines). Modelling 4 sub-scanlines with 1/4 or 1/16 px x quantisation in a node model did not reproduce it (38..108 px off vs 64 for exact), so the next step needs Skia's SkScan_AntiPath edge setup, not a tweak.
- **Traps:** headless `--dump-dom` of a page that prints `getImageData` alpha as hex is enough to capture Chrome pixels (no screenshot, no Xvfb); `--disable-gpu` keeps canvas on the CPU raster. `canvas_api_spec` has 6 pre-existing failures on the seed (f64 text formatting `10.0` vs `10` in command strings), identical on release/1.0.0 before this change.
- **Follow-ups:** Draw IR route (needed for Vulkan parity; no canvas Vulkan lane exists), winding rules and multiple subpaths, stroke/joins/caps, gradients, clip, transforms, globalAlpha.

## 2026-12-03 canvas 2D PR 2: stroke, joins, caps, globalAlpha, transforms (Chrome 159 CPU raster)

`CanvasContext2D` now rasterizes `stroke()`/`strokeRect` (fractional lineWidth, lineJoin miter/round/bevel with miterLimit, lineCap butt/round/square), applies `globalAlpha` to fill and stroke, and applies `translate/rotate/scale/setTransform` to path points at build time (fillRect under rotation becomes a polygon fill). No new rasterizer: every stroke piece goes through engine2d's `path_coverage.spl`.

- **Union choice:** the outline is built from convex pieces that only abut (segment quads, the OUTER join wedge, miter quad, half-disc/square cap pieces); per-pixel coverages are summed and clamped to 1. Exact for abutting pieces; slight over-count only at partially covered inner-corner pixels where two segment quads overlap. Chosen over max-per-pixel (max under-counts at every shared cut edge, visible as seams on flattened curves) and over non-zero winding (needs a new scanline rasterizer).
- **Stroke width under transform:** scaled by sqrt(|det|); exact for rotation/uniform scale, wrong for non-uniform scale (follow-up).
- **save/restore** now also keeps globalAlpha, lineJoin, lineCap, miterLimit, the matrix and lineWidth (10 stack entries per save; lineWidth was not restored before).

Probe: `test/01_unit/browser/script/canvas_chrome/canvas_stroke_probe.html` (400x40 canvas, 40x40 cells, lineWidth 6.5 = 1.625 css px at x4); spec `canvas_stroke_chrome_spec.spl`. px off = pixels with |alpha diff| > 8 of 1600 (ceilings in the spec = measured):

| cell | before px off (max) | after px off (max) |
|---|---|---|
| miter join | 430 (255) | 80 (29) |
| round join | 423 (255) | 91 (62) |
| bevel join | 414 (255) | 90 (30) |
| miter limit 1.2 -> bevel | 414 (255) | 90 (30) |
| butt cap | 222 (255) | 21 (20) |
| round cap | 258 (255) | 29 (46) |
| square cap | 272 (255) | 19 (18) |
| rotated rect fill | 336 (255) | 44 (26) |
| globalAlpha 0.5 over fill | 340 (127) | 0 (0) |
| fractional strokeRect | 613 (255) | 2 (11) |

Wall time of the 10-cell probe render on the seed interpreter: 7.6 s -> 20.7 s (about 1.3 s per stroked cell; strokes cost one coverage pass per piece over its bbox).

- **Residual is Skia, again.** Total stroke area is within 1.3% of Chrome (miter cell 92142 vs 93389 alpha-sum; strokeRect 143335 vs 143410), so geometry is right; the 80-90 px off in the 1.6 px-wide joins are +-8..30 level edge differences from Skia's stroker/AA, worst at round joins and round caps (Chrome's round outline is fatter than the true circle by about 0.15 px at the apex: 102/69 vs 40/40). Fixing it needs Skia's SkStroke offset curves and AA scan converter, not tuning here.
- **Follow-ups:** Draw IR route (Vulkan parity), winding rules and multiple subpaths, dashes, gradients, clip, non-uniform-scale strokes, Skia AA model.

## 2026-12-03 1x gaps: a 1px vertical dashed side is exact at ONE device px (`work/render-1x-gaps-20261203`)

- **Start (1x, 900x760, tol 8, cpu_simd vs Chrome 159 CPU, seed f43f68c218e, scratch Node differ with 8-neighbour clusters):** css-layout 104, animation 16, overview 11, forms-media 10, others 0. Vulkan byte-identical to cpu_simd.
- **css-layout 104 = 36 (dashes) + 68 (pill).** Clusters: the `.badge` pill caps (x 769..783 and 830..844, y 227..258, 32 + 36 px, filled rrect corner AA: the open "Chrome corner AA is not our formula" item, shape AA, not touched); the `.scroll` 1px dashed border's vertical sides (x 45 and 854, ~2-4 px per dash, 36 px).
- **Cause of the 36.** `_border_dash_pixel_alpha` modelled the partly covered dash end on a VERTICAL side as the share of four sub-scanline centres (quarter steps). That was fitted on a 53 px box whose dash starts all sit on quarter pixels, so it could not tell the models apart. On the `.scroll` side (L 90, dash i at i*87/17) Chrome paints 89/77/65/53/42/29/19/6 %: the exact fraction. Chrome probe (400x300, `border:1px dashed`, boxes of L 90 and 140): exact for t = 1 (`1C 3C 58 78 94 B4 ...`), still quarter steps for t = 2 and 3 (L 90: 9:192 15:64 for a 9.33 start). So: vertical side of ONE device px is exact, 2+ device px keeps the four-row model. At k = 4 a 1px side is 4 device px, so 4x frames are byte-identical (checked on all 8 pages) and the 4x pin `border_dash_device_aa_chrome159_spec` stays green.
- **Fix.** `border_dash_aa_runs` passes `quarter_rows = vertical and t >= 2` (device thickness) to `_border_dash_pixel_alpha`. Raster and cpu_simd share it (Draw IR `dash-runs`).
- **Spec:** `border_dash_vertical_exact_1x_chrome159_spec` (97 x 90 box, left column profile from Chrome 159): red 23 / 24 mismatching rows (raster / cpu_simd, e.g. `row 15 got 0 want 28`), green 0 / 0. `border_dash_device_aa_chrome159_spec` 3/3 and the opacity cases 3/3 before and after.
- **Result 1x (px over tol 8):** css-layout 104 -> 68; overview 11, forms-media 10, animation 16, html/css-paint/evidence/tab-bar 0, all unchanged and byte-identical frames. 4x: all 8 Simple frames byte-identical to base (overview 721, html 981, css-layout 1623, css-paint 673, forms-media 4178, animation 775, evidence 131, tab-bar 1259). Vulkan == cpu_simd byte for byte on all 8 pages at 1x and 4x. 1x baseline row css-layout 0.01 -> 0.00.
- **Trap: animation Chrome frame drifts between runs** (4x vs the same Simple frame: 1473 px in one capture, 775 in the next; 1x stable at 16). Compare against one Chrome capture per before/after pair, never across runs.
- **Left, all classified (none guessed):**
  - overview 11 = placement, root cause found, not fixed: Chrome kerns across the inline boundary (`working anchor</a>.`: the `r` + `.` pair) because the whole inline run is one shaping unit; Simple shapes and measures each `#text` node alone, so the link box (and its underline) ends 1.5 px late and the `.` lands 1 px right. Reproduced without the underline (`<span>` too) and absent for `working</a>.` (no kern pair). A fix is a cross-node kern in the inline width tables (milli widths, q20 at k > 1, lead/trail edge-space kerning already there), needs its own spec and a 4x check.
  - animation 16 = tiny round dots (4x4 px AA ring: Chrome `df 6a 6a df`, Simple `e6 6f 6f e6`), shape AA.
  - forms-media 10 = check-mark and `x` glyph edge AA (shape/glyph AA).
  - css-layout 68 = pill corner caps, shape AA (the `draw_ir_box_effects.spl` ring lane is another owner's).

## 2026-12-03 canvas 2D PR 3: subpaths, fill rules, clip, gradients (Chrome 159 CPU raster)

`CanvasContext2D` now keeps multiple subpaths (`moveTo` starts a contour; `closePath` flags it; a segment after `closePath` restarts at the closed contour's first point), fills them with non-zero or even-odd (`fill()` / `fill_with_rule("evenodd")`), strokes all contours in one accumulation, supports `clip()` / `clip_with_rule()` with a coverage mask that intersects across `save/restore`, and `createLinearGradient` / `createRadialGradient` (two-circle) + `add_color_stop` + `set_fill_gradient` / `set_stroke_gradient`. The gradient colour is evaluated per pixel centre through the inverse transform; stops interpolate unpremultiplied.

- **Winding choice.** Per pixel, sum each contour's SIGNED clipped area (new `engine2d_path_band_pixel_signed_area`, same Sutherland-Hodgman band clip as PR 1) = the integral of the winding number over the pixel. Non-zero = min(|S|,1); even-odd = triangle wave of |S| with period 2. Exact whenever a pixel mixes two adjacent winding levels (every boundary pixel, same-direction donut hole edge, opposite-direction hole edge, self-overlap edges); only a pixel where three levels meet (a pentagram vertex) is approximate. Chosen over per-pixel centre sampling because it keeps AA on every edge with one helper and no new rasterizer.
- **Arc directions** now follow Chromium's `Path::AddArc` end-angle adjustment (an anticlockwise 0..2pi arc is a full circle; the old code produced a zero sweep).
- **Fast paths off under clip/gradient:** `fillRect` skips the solid-span interior when a clip or gradient is active (every pixel goes through the masked blend). `clearRect` and `fillText` ignore the clip.
- **Trap:** PR 2 (#13871) merged with `@allow(primitive_api)` lines on class FIELDS, which the seed parser rejects (`expected Fn, found Identifier`), so `canvas_api.spl` did not compile on release/1.0.0 until this PR; the required CI job does not run Simple. The annotation now sits on the class. Always re-run the specs after the last commit, including "lint-only" ones.

Probe `canvas_chrome/canvas_clip_grad_probe.html` (320x40, 40x40 cells at x4 coordinates); spec `canvas_clip_grad_chrome_spec.spl`. px off = pixels with any channel |diff| > 8 of 1600 (gradients compare R,G,B, others alpha):

| cell | before px off (max) | after px off (max) |
|---|---|---|
| donut even-odd | 736 (255) | 85 (54) |
| donut non-zero, same direction (hole filled) | 614 (255) | 56 (54) |
| donut non-zero, opposite direction | 614 (255) | 87 (54) |
| star non-zero | 36 (14) | 36 (14) |
| star even-odd | 136 (255) | 44 (14) |
| clip circle over fillRect | 996 (255) | 52 (46) |
| linear gradient | 1600 (255) | 0 (1) |
| radial gradient | 1600 (255) | 0 (1) |

Star non-zero was already close before because the single self-overlapping contour was filled by abs area. Wall time of the 8-cell probe on the seed interpreter: 11.7 s (API stubs, nothing rasterized) -> 21.6 s. The 85-87 px-off donut cells and 52 clip cell are the circle-edge quantisation seen since PR 1 (max 46-54 levels at near-horizontal arc edges), not geometry. PR 1, PR 2 specs unchanged and green; `canvas_api_spec` 65/71 (same 6 pre-existing f64 text-format failures).

Follow-ups: Draw IR route (Vulkan parity), dashes, pattern fills, clip for clearRect/fillText, three-level winding exactness, non-uniform-scale strokes, Skia AA model.

## 2026-12-03 cross-node kerning + exact underline ends (`work/render-xnode-kern-20261203`)

- **Gap:** catalog overview 1x, 11 px over tol 8: `working anchor</a>.` (the `r` + `.` pair). Chrome 159 shapes the whole inline run, so the pair kerns across the element boundary: the link box (and underline) ends 0.88 px earlier (width 108.500 -> 107.618 at 16 px) and the `.` sits that much left. Simple measured each `#text` node alone.
- **Fix 1, kerning.** `_apply_cross_node_kerning` (`..._core.spl`, end of `compute_styles_with_material`) walks each parent's visible children; for adjacent siblings it takes the LEFT sibling's last text leaf and the RIGHT sibling's first text leaf (`_xnode_edge_leaf`: a text node, or a chain of `display: inline` elements; a block, inline-block, `<br>`, display none or a whitespace edge gives -1). If both use the same face, size, no letter/word spacing, no transform/nowrap/rtl, `cross_node_kern` (`pair - a - b` milli widths, q20 too, memoised) is added to the LEFT leaf's `resolved_font_width_milli` / `_q20` (Blink charges the kern to the left glyph's advance). Edge spaces keep their existing `edge_space_kerned` path.
- **Fix 2, underline ends at 1x.** The underline was an integer rect, so even a correct width missed Chrome's partly covered end pixels (Chrome `[112.06, 219.69]`). For a one-line, edge-space-free `#text` run at k = 1, `_html_draw_ir_underline_commands` now uses the exact box (`run.x * 1000 + pen-origin-milli` .. + `resolved_font_width_milli`) and paints the end pixels at their coverage alpha (`border_color_at_coverage`); a start/end more than 1/2 px from the integer box is ignored (the integer width runs ~1 px long). k > 1 untouched.
- **Spec:** `inline_cross_node_kerning_chrome159_spec` (crop of the Chrome 159 frame, x 206..229, y 10..25, red channel): red (period glyph and underline off, e.g. `x=221 y=15 got 255 want 175`) -> kerning only: 2 px left (underline end) -> green. cpu_simd only: the software raster lane draws 5x7 bitmap glyphs and is not a Chrome-parity lane.
- **Results (px over tol 8 vs Chrome 159 CPU, interim seed f43f68c218e):** 1x overview 11 -> 0; every other 1x frame byte-identical. 4x (all frames change, all improve): overview 721 -> 581, html 981 -> 933, css-layout 1623 -> 1591, css-paint 673 -> 614, forms-media 4178 -> 4112, animation 775 -> 639, evidence 131 -> 61, tab-bar 1259 -> 1116. Vulkan == cpu_simd at 1x and 4x (see PR).
- **Traps:** a `Style` array element is a value: `_xnode_kern_pair` copies, edits and stores back (`styles[left] = st`). `font_size_milli` is 0 for an integer size: use `font_milli_of(font_size, font_size_milli)`, never test it `> 0`. `resolved_font_width` (int) is NOT `(milli + 500) / 1000` (108.500 -> 108); underline/run extents are integer layout boxes ~1 px longer than the exact width, so exact-end code guards the difference.

## 2026-12-03 canvas 2D PR 4: setLineDash / getLineDash / lineDashOffset (Chrome 159 CPU raster)

`stroke()` now honours `set_line_dash` / `get_line_dash` / `set_line_dash_offset`. The flattened contour (device space; dash lengths and offset scale by sqrt(|det|) like the line width) is split into dash runs before the outline is built; each run goes through `_stroke_collect` as an open polyline, so caps apply to every dash and joins survive inside a run. An odd-length array is stored repeated (getLineDash returns the repeated form, as Chrome does), negative or non-finite values are ignored, and dash + offset are saved/restored (12 stack entries per save now). A closed contour is walked as its perimeter from its first vertex. Zero-length dashes (dots with round caps) are not drawn yet.

Probe `canvas_chrome/canvas_dash_probe.html` (200x40, 40x40 cells at x4); spec `canvas_dash_chrome_spec.spl`. px off (alpha |diff| > 8 of 1600) and max diff:

| cell | before (solid stroke) | after |
|---|---|---|
| dashed line [6,4], lw 4 | 114 (255) | 31 (27) |
| dashed arc [5,3.5], lw 3.5 | 239 (255) | 136 (120) |
| dash offset 3 | 118 (255) | 38 (27) |
| round caps [4,9], lw 5 | 107 (255) | 36 (40) |
| odd array [5,3,2] | 68 (255) | 0 (0) |

The arc cell keeps 136 px off: dashes line up to within about a pixel but the last dash at the start seam and the phase (Chrome measures the conic, we measure a 0.02 px chord polyline) differ. Wall time of the 5-cell probe 10.2 s (solid) -> about the same order; dashing adds only a polyline walk. Canvas specs run on the final tree: dash 7/7, clip_grad 8/8, stroke 10/10, path_fill 6/6, `canvas_api_spec` 65/71 (same 6 pre-existing failures).

Page `<canvas>` Vulkan parity is NOT done here: a page canvas paints transparent and there is no script-to-frame bridge or Draw IR image resource channel (another lane owns it).

## 2026-12-03 1x shape AA: filled rrect corners are Skia's flattened arc, not a distance ramp (`work/render-1x-shape-aa-20261203`)

- **Start (1x, tol 8, cpu_simd vs Chrome 159 CPU, seed f43f68c218e):** css-layout 68 (`.badge` pill caps, r 16), animation 16, forms-media 10, overview 11, others 0.
- **Cause (css-layout).** A FILLED rounded box is not the ring painter: `draw_ir_adv.spl` sends it to `eng.draw_rounded_rect`, whose corner is a one-pixel linear distance ramp (`r + 0.5 - dist`, the "shared rounded-rect corner coverage formula v1"). Chrome fills the rrect from conic quarters chopped to quads, so its corner is the exact area under a polyline. The ring arc chop of #13858 (thresholds 16.5/66/264) is a different code path (`_e2d_build_corner_arc_pts`) and is untouched: all 4x ring results stay byte-identical.
- **Probe (Chrome 159 CPU, 10 black boxes r 2..40 at 1x and at 4x, scratch Node).** Area-model fit of the corner block against Chrome, px over tol 8 per corner: the ramp gives 19 (r 16), 31 (r 24), 55 (r 40); the polyline of Skia's quads with their natural leaf segment count gives 12 / 16..24 / 21 (2 quads), i.e. about half. r 2..3 fit 1 quad (Skia's rule: no chop up to r 4.1); r >= 5 fit 4 quads at both scales (4x r 12..160 fit 4 quads too), so `pow2 = max(Skia rule, 2)` for r > 4. Fits are flat across 2/3 chops for r 12..40; no rule explains the last 10..20 px per corner (see "Left").
- **Fix.** `engine2d_rrect_fill_corner_table(r)` (`draw_ir_box_effects.spl`): r x r coverage from `_e2d_append_arc_conic` + `_e2d_mono_arc_cov_tl` (the disc marker's integrator). `engine2d_draw_ir_render_aa_rrect_fill` paints the straight spans as rects and the four corners with `_e2d_corner_table_blend`; `draw_ir_adv.spl` calls it for the uniform, unclipped, non-thick-border background in place of `draw_rounded_rect`. The framebuffer painter (`_fb_rounded_rect_corners_opacity_clip_in_place`, used for a BOX WITHOUT CHILDREN in the 1x lane) takes the same tables. The two lanes differ by content: an empty rounded `div` goes through the framebuffer painter, a box with a text child (the badge) through Draw IR. The spec pins both.
- **Spec** `test/01_unit/browser_engine/rrect_fill_aa_1x_chrome159_spec.spl` (numbers captured from Chrome 159: r 16 corner of an 80x80 box, a 4x4 r 2 dot, the 12x12 cap of a 60x24 pill, the same pill with a text child). Misses over tol 8 base -> fixed: 19 -> 9, 12 -> 0, 14 -> 9, 14 -> 9 (limits 11 / 1 / 11 / 11); red on base 0/4, green 4/4. The pill max delta is not pinned (it rose 29 -> 39 at the tangent end pixels while the count fell).
- **Results (px over tol 8 vs Chrome CPU).**

  | page | 1x before | 1x after | 4x before | 4x after |
  |---|---|---|---|---|
  | overview | 11 | 11 | 651 | 651 (identical) |
  | html | 0 | 0 | 933 | 933 (identical) |
  | css-layout | 68 | 24 | 1591 | 1480 |
  | css-paint | 0 | 0 | 614 | 614 (identical) |
  | forms-media | 10 | 10 | 4112 | 4112 (identical) |
  | animation | 16 | 16 (160 px changed, sum of deltas 70211 -> 70083) | 1337 | 1337 (674 px changed, sum 1505006 -> 1504556) |
  | evidence | 0 | 0 | 61 | 61 (identical) |
  | tab-bar | 0 | 0 | 1116 | 1116 (identical) |

  Same Chrome frame per before/after pair (animation's Chrome frame drifts between captures: 639 / 775 / 1337 on the same Simple frame). Vulkan is byte-identical to cpu_simd on all 8 pages at 1x and at 4x. 4x improves only where a filled rrect is a corner (css-layout pills, animation).
- **Left, classified (none guessed).**
  - css-layout 24 = the four pill caps, 5..7 px each at the two tangent ends of the arc (Chrome has less coverage on the first pixel of the flat end, 15 vs 36 on the top row of an r 12 cap). Area under any quad/segment count fits to about 10 px per corner and no better; the rest is Skia AAA's per-edge fixed-point and quarter-row y snapping, i.e. its full AA model. Not guessed.
  - animation 16 = three stacked 4x4 `ul` disc bullets (x 566..569, y 302/307/312), not a rounded box: Chrome's bullet is `dd 69 69 dd / 78 00 00 80` (left and right edge differ), Simple's measured 1x table `e4 6e 6e e4 / 6f 00 00 6f`; the 9-level gap over tol 8 is the disc's sub-pixel phase in `chrome_disc_spans`, the disc lane's table.
  - forms-media 10 = check mark / `x` edge (a path stroke, `_FCC` shapes), overview 11 = cross-node kerning (PR #13903).
- **Traps.** (1) `scripts/check/check-chrome-catalog-pixel-diff.shs` at 1x calls `simple_web_render_html_to_pixels_with_engine2d_backend`, at k > 1 `simple_web_layout_render_html_pixels_engine2d_at_device_scale`; both reach Draw IR for a box with children, so a one-lane edit looks inert on one of them. (2) A childless rounded `div` is painted by the framebuffer painter, so a fixture made of empty divs does not exercise the Draw IR hook. Always diff a catalog page (frames `cmp` base vs new) before claiming an effect. (3) `simple test` stdout hides `step(...)`: reproduce the numbers with `examples/06_io/ui/web_render_page_ppm.spl` and a Node differ.

## 2026-12-03 page canvas (`work/web-canvas-image-channel-20261203`)

A `<canvas>` drawn by page script now paints through `simple_web_page_canvas_render_at_device_scale` (other render paths: see the split below). Design note: `doc/05_design/ui/web/page_canvas_image_channel.md`.

- **No new channel was needed.** `<img>` already reaches the frame as a `DRAW_IR_COMMAND_IMAGE` keyed by uri, emitted by `_html_draw_ir_image_command` only when the caller's `[SimpleOsHostGpuImageResource]` holds that uri, and resolved by `engine2d_draw_ir_adv_composition_with_images`. `<canvas>` reuses it with `image_uri = "simple-canvas:<n>"` (`page_canvas_image_uri`, n = ordinal among `<canvas>` nodes). No resource => no command, so a script-less canvas (catalog `animation.html`) stays transparent.
- **Bridge.** The session DOM shim (`browser_session.spl`, `__simple_canvas_get_context`) gives `CANVAS` elements `getContext('2d')` = a JS recorder: one op line per draw call, with the style state (fillStyle / gradient + stops, strokeStyle, lineWidth, join, cap, miter, globalAlpha, font) recorded before each draw op, since property assignment cannot be intercepted. `__simple_canvas_snapshot()` returns all canvases in document order. `script/page_canvas_bridge.spl` replays them on `CanvasContext2D` (one new method there: `to_argb_pixels`, a dense O(stored) export; `get_image_data` is O(stored) per px), upscales, and `simple_web_page_canvas_render_at_device_scale` calls the existing readback-at-device-scale entry with the resources.
- **Chrome's canvas upscale is bilinear.** Chrome 159 at DPR 4 ramps an integer `fillRect` edge over device px 62..65 as 1/8, 3/8, 5/8, 7/8 (pixel-centre bilinear, edge clamped). The bridge does that once on the CPU in premultiplied space, to a `(w*k)x(h*k)` resource, so both backends do a 1:1 SRC_OVER blit of the same bytes.
- **Spec** `test/01_unit/browser/script/canvas_chrome/page_canvas_render_chrome_spec.spl` (page `page_canvas_probe.html`: canvas 100x60 at css (12,10), fillRect + arc + linear gradient; fixture `page_canvas_probe.chrome159_dpr4.png`, Chrome `--headless=new --disable-gpu --force-device-scale-factor=4 --window-size=400,500` cropped to 640x400). Red (canvas Draw IR disabled): canvas area inked px 0, px off vs Chrome (any channel > 8) 61501. Green: inked > 50000, Vulkan == cpu_simd byte for byte (backend `vulkan`, readback not `cpu_fallback`), px off 1906 (ceiling = measured). All 1906 are on the arc edge (fillRect 0, gradient 0, max 49): the known `CanvasContext2D`-vs-Skia AA residual, multiplied by the 16x upscale.
- **Run recipe.** `simple test <spec>` passes with no env on this host (Vulkan readback source `device_readback`). Under `simple run`, `SIMPLE_EXECUTION_MODE=interpret` is REQUIRED: without it the session JS runtime fails init (`browser runtime initialization returned invalid result`) on seed f43f68c218e. Spec wall ~75 s. Trap: `text.to_f64()` is not available on the interpreter path ("method 'to_f64' not found on value of type str"); the bridge parses JS numbers itself (`page_canvas_parse_number`).
- **Catalog unchanged.** 8 pages at 1x and 4x, cpu_simd and vulkan: before (base c5283db1017) and after PPMs are `cmp`-identical, and vulkan == cpu_simd on all 16. px off vs Chrome CPU (> 8): 1x overview 11, css-layout 104, forms-media 10, animation 16, others 0; 4x overview 651, html 933, css-layout 1591, css-paint 614, forms-media 4112, animation 639, evidence 61, tab-bar 1116 (same as round 4). The catalog lane runs no page script, so `animation.html`'s canvas is untouched by design.
- **Limits.** Snapshot after load only (no rAF/timers). Canvas matched by document order. `_web_draw_ir_choose_route` (`SIMPLE_WEB_GPU_PAINT=1`) and the plain 1x / at_device_scale pixel entries take no images, so a scripted canvas paints only through `simple_web_page_canvas_render_at_device_scale` (and any `_with_images` entry given the resources). CSS that resizes a canvas off its bitmap falls to the executor's nearest crop.
- **Split (PR 2, done: see "page canvas PR 2" below).** Only `simple_web_page_canvas_render_at_device_scale` (and the spec) builds the canvas resources. The browser session render path (`simple_web_render_html_with_scripts_to_rgba_pixels`, which lays out `render_html_document()`), the catalog renderer `web_render_page_ppm.spl`, and the 1x / gpu-paint routes do not call the bridge yet, so a scripted canvas in an ordinary Simple page view is still transparent. Ordinal keying is exercised with one canvas only (two canvases, the first script-less, is untested).

## 2026-12-03 canvas 2D PR 5: fillText with real fonts, textAlign/textBaseline, measureText (Chrome 159 CPU raster)

`CanvasContext2D.fill_text` no longer draws the 5x7 bitmap glyphs. It calls the page renderer's SFNT rasterizer (`engine2d_sfnt_rasterize_run`, the same 4x4-supersampled run raster `draw_text_sfnt_baseline_aa` uses) and composites the glyph coverage through the masked blend, so `globalAlpha`, `clip()` and gradients apply. `font` is parsed from the CSS shorthand (px size incl. decimals, bold/600+, family class: sans-serif/Arial -> LiberationSans, serif/Times -> LiberationSerif, monospace/Courier -> DejaVuSansMono; same files the page path resolves). `set_text_align` (start/end/left/right/center) shifts by the run advance; `set_text_baseline` (alphabetic/top/middle/bottom, hanging = top, ideographic = bottom) uses Chrome's rule, measured on a 64px probe: ascent and descent are the hhea values rounded to whole px (58 / 14 at 64px, 14 / 3 at 16px), top = baseline - (size - descent), middle = (em ascent - descent) / 2, bottom = baseline + descent. `measure_width` / `canvas_measure_text` sum hmtx advances (two new engine2d helpers: `engine2d_sfnt_text_advance_px`, `engine2d_sfnt_descender_px`); Chrome applies no kerning to Liberation Sans "Hello", so `64px` = 145.84375, `16px` = 36.4609375, `bold 64px` = 156.46875 match to the last digit.

Probe `canvas_chrome/canvas_text_probe.html` (1200x80, 200x80 cells, 64px = 16 css px at x4), spec `canvas_text_chrome_spec.spl`. Placement is judged by the ink bounding box (alpha >= 64) and total ink, not glyph AA (owned elsewhere):

| cell | Chrome ink box (x0 y0 x1 y1) / ink sum | Simple |
|---|---|---|
| "Hello" alphabetic | 13 13 150 60 / 546690 | 13 13 150 60 / 545810 |
| textAlign center | 32 13 169 60 / 546690 | 32 13 169 60 / 539996 |
| textBaseline top | 13 11 150 58 / 546690 | 13 11 150 58 / 545810 |
| textBaseline middle | 13 11 150 58 | 13 11 150 58 |
| textBaseline bottom | 13 11 150 58 | 13 11 150 58 |
| bold | 12 13 161 60 / 794632 | 12 13 161 60 / 788845 |
| measureText Hello 64px | 145.84375 | 145.84375 (before: 40.0, a char-count estimate) |

Every edge is pixel-exact; total ink is within 1.2%. Spec time 8.4 s. Before: `set_text_align`/`set_text_baseline` did not exist and `canvas_measure_text` returned 8 px per character.

- **Not done:** `strokeText` still only records a command (needs glyph outlines through the stroker); glyph scale/rotation under a transform (the origin follows the transform, the size scales by sqrt|det|); kerning/shaping for other fonts; font fallback when a face file is missing (the engine's default face is used). Do not call `get_image_data` on large regions in a spec: it is a linear scan per pixel (read `_pixel_xs/_pixel_data` instead).
- **Traps:** `str.slice(..).to_f64()` / `.replace(..).to_f64()` fail on the seed ("method to_f64 not found on value of type str"); parse with `to_i64`. A `s.indexOf('\n\n')` cut of a function followed directly by `use` lines deleted every `use` below it while editing; re-run the specs after any scripted edit. The save stack is now 13 entries per save (added textBaseline); an earlier revision stored dash and offset in swapped order, which this PR also fixes (the spec pins it).

## 2026-12-03 page canvas PR 2: default render paths, dash, text state, measureText (`work/web-canvas-default-paths-20261203`)

A scripted page `<canvas>` now paints on every default web render path, not only `simple_web_page_canvas_render_at_device_scale`. Design note updated: `doc/05_design/ui/web/page_canvas_image_channel.md`.

- **Split.** `script/page_canvas_replay.spl` is the session-free half (parse, replay, bilinear upscale, resources, measureText table); `page_canvas_bridge.spl` keeps only what opens a `BrowserSession`. That split is what lets `BrowserSession` import it: the bridge imports `BrowserSession`, so the session could not import the bridge.
- **Session paths.** `BrowserSession.render_image_resources(html, k)` = loaded images + canvas resources from the session's OWN JS (`page_canvas_snapshot_text`), used by `render`, `render_to_pixels` and `simple_web_render_html_with_scripts_to_rgba_pixels` (no second script run). That last entry paints through the CPU raster (`_raster_paint_node_box_and_img`), which painted only `<img>` by `src`: it now paints `<canvas>` by `page_canvas_image_uri(html_canvas_ordinal(nodes, i))` (both helpers moved down into `paint_raster.spl`; `paint_layout.spl` imports them).
- **GPU paint route.** `_web_draw_ir_choose_route` and its upload / oracle / gpu legs take the frame's images (they passed `[]`, so a canvas command had no resource). The route-state key appends `|img=<uri>:<pixel_checksum>` per image, so a redrawn canvas under the same uri cannot reuse a validated frame; with no images the key is unchanged. New `simple_web_layout_render_html_pixels_engine2d_at_device_scale_with_images`; the old entry delegates with `[]`.
- **Example.** `web_render_page_ppm.spl` sends a page containing both `<canvas` and `<script` through `simple_web_page_canvas_render_pixels_at_device_scale` at any k (1x included); other pages take the unchanged entries. The bridge has the same gate (catalog `animation.html` has a script-less `<canvas>`, so it opens no session); the session paths gate on `<canvas` only (their session already exists).
- **Recorder.** `setLineDash` (DOM validation: negative/NaN/Inf ignored, odd length doubled), `getLineDash` (copy), `lineDashOffset`, `textAlign`, `textBaseline`, all on the JS save/restore stack; emitted as `ld|a,b` `ldo|n` (with every stroke) and `ta|` `tb|` (with every text op). `strokeText` replays through `stroke_text` (rastered since #13915, canvas 2D PR 6, merged into this branch).
- **measureText.** JS cannot call Simple synchronously (no host-call hook in the session runtime; DOM geometry is pushed as `__simple_rect`). So `install_document_state`, for a DOM with a `<canvas>`, evals `page_canvas_metrics_js()`: hmtx advances (font units, ASCII 32..126) and upem for the six faces `canvas_font_face_path` resolves (new 4-line `canvas_api.spl` helper; new `engine2d_sfnt_units_per_em`). The shim sums units * size / upem, the same arithmetic as `measure_width`: "Simple" bold 20px = 65.576171875 on both, compared with `==`. That needed `page_canvas_parse_number` to build one integer mantissa and apply ONE power of ten (the old digit * 0.1^k accumulation returned 65.57617187499999). Other code points measure upem / 2.
- **Spec** `canvas_chrome/two_canvas_render_chrome_spec.spl`, page `two_canvas_probe.html` (#a 120x70 at css (8,8), #b 60x90 at (140,4), #b drawn first; viewport 210x100), fixtures `two_canvas_probe.chrome159_dpr{4,1}.png` (Chrome 159 `--headless=new --disable-gpu --force-device-scale-factor={4,1} --window-size=400,500`, cropped). Split in two (each file stays small; both timed out once under host load 154): `two_canvas_render_chrome_spec.spl` (record, measureText, strokeText, 4x/1x ink, Vulkan == cpu, Chrome) and `two_canvas_session_gpu_route_spec.spl` (script renderer + `BrowserSession.render` ink; `SIMPLE_WEB_GPU_PAINT=1` over 4 frames of the `_with_images` entry (frame 2 opens a fresh route state, samples 1,1,2,3, with or without images on this branch; not checked on base): consults 4, samples 3, `pixels_match`, `gpu_device_proven`, `commands_complete`, 0 px off; prior env restored). Red on base 3c663ae19f3: the 3 checks the base API could reach fail (dash/align ops missing, session render ink 0 of 8400). px off (> 8) vs Chrome: 4x 4924 (max 51), 1x 375, ALL inside the canvas fillText glyphs ("Simple" 4388 + "ok" 536 at 4x); rects, both dashes, the restored dash and the measureText bar are exact. Vulkan == cpu_simd at 4x and 1x (`device_readback`). Catalog (8 pages x cpu_simd/vulkan x 1x/4x, measured at 78635e10ebb, before the `<script` gate narrowed it further): 32 PPMs sha256-identical to base, vulkan == cpu 16/16.
- **Limits.** A canvas page's session render replays every op and bypasses the document cache on each frame (images non-empty). `simple_web_layout_render_html_readback` (the presenter's `gpu-first` mode) still takes no images. One Vulkan run of `page_canvas_render_chrome_spec` read back `cpu_mirror` under host contention (rerun: `device_readback`, 4/4).
- **Trap.** `simple run examples/...` has a 10 s wall watchdog; the catalog sets `SIMPLE_TIMEOUT_SECONDS=0` and `SIMPLE_EXECUTION_MODE=interpreter` (that spelling also brings the session JS runtime up).

## 2026-12-03 canvas 2D PR 6: strokeText, transformed text, zero-length dashes (Chrome 159 CPU raster)

- **strokeText:** new `engine2d_sfnt_text_outline` returns the run's glyph outlines flattened (quads subdivided like the glyph rasterizer) in device space with the CTM applied, as contours + closed flags; `stroke_text` feeds them to `_raster_stroke_contours`, so join, cap, miterLimit, dash and lineWidth all apply. textAlign/textBaseline offsets are shared with fillText.
- **Transformed fillText:** when the matrix has any linear part (rotate, skew, scale) `fill_text` calls `engine2d_sfnt_rasterize_run` with `use_ctm=true` and the canvas matrix (m00=a, m01=c, m02=e, m10=b, m11=d, m12=f), so glyphs are rasterized from the outline under the full CTM instead of origin + sqrt(det). Pure translation keeps the exact axis-aligned path.
- **Zero-length dashes:** a dash of length 0 is a dot: round cap = disc, square cap = square aligned with the line direction (`_stroke_dot`). Only dots on a segment interior are drawn; a zero-length dash exactly at the path end is not.

Probe `canvas_chrome/canvas_text2_probe.html`; spec `canvas_text2_chrome_spec.spl`. Text cells: ink box (alpha >= 64) and ink sum; dot cells: alpha per pixel (tolerance 8).

| cell | Chrome | before | after |
|---|---|---|---|
| strokeText "Hi" 64px lw 3 | 11 11 65 61 / 260894 | nothing drawn | 11 12 65 61 / 259597 |
| fillText rotate(0.3) 48px | 38 19 141 78 / 304932 | 38 14 141 49 (origin only) | 38 19 141 78 / 305128 |
| fillText scale(1.6, 0.7) 48px | 14 36 179 59 / 337391 | 12 23 121 60 | 14 35 179 60 / 341025 |
| strokeText bold lw 2 | 11 12 68 60 / 180198 | nothing drawn | 11 12 68 60 / 179783 |
| round-cap dots, dash [0,16] lw 8 | (alpha) | 120 px off (255) | 45 px off (46) |
| square-cap dots, dash [0,12] lw 6 | (alpha) | 108 px off (255) | 0 px off (0) |

Edges are within 1 px (rotated text exact), ink within 2%. All canvas_chrome specs run on the final tree: clip_grad 8, dash 7, path_fill 6, stroke 10, text 8, text2 6, `canvas_api_spec` 65/71 (same 6 pre-existing f64 text-format failures). Trap: `git checkout -- .` to "clean" a tracked-files diff reverts uncommitted work; re-applying the edit script recovered it.

## 2026-12-03: GPU-paint route frame 2 reset — the first frame is keyed before the device is parked

Trap: `_web_draw_ir_choose_route` keys the route state on `web_draw_ir_route_key`,
which includes the PARKED engine's device token
(`_web_fast_engine_cached_device_token`). On frame 1 of a page no engine is
parked yet, so the token is `""`; that frame parks the vulkan engine, and frame 2's
key names `vulkan;owner=..;surface=..;device=..`. Frame 2 therefore opened a
fresh state: `sample_count` 1,1,2,3 over four frames instead of 1,2,3,3.
Measured on the vulkan,cuda seed `f43f68c218e` with a no-canvas page, on the
release tip AND on pre-#13953 `eb046187787^1` — not a #13953 regression. On a
no-device host the token stays `""` and the bug does not show, so specs written
there were green.

Fix (`work/gpu-route-frame2-reset-20261203`): at the end of a sampling frame
whose entry token was `""`, move the state to the device key, but only if the
gpu readback is bound to the parked owner
(`_web_fast_engine_validated_device_token`), its device matches the state's
proved `device_identity`, and nothing latched a failure (pixels, both device
proofs, commands, readback absence). A failed first frame stays behind and the
device key re-arms fresh; a token change from device A to device B still re-arms.
Pinned by `web_draw_ir_route_key_generation_independence_spec.spl`
(`1,2,3,3,3,` over five frames on the vulkan seed).

Open, for evidence only: the cold frame-1 sample now counts. Its upload leg runs
first and absorbs device init (single run: upload p95 2.42 s vs p50 62 ms on a
120x60 page), and p95 is the max, so `should_offload` can flip to true on a cold
outlier. Routing is NOT affected — `_web_draw_ir_device_authorized` (pixels +
gpu proof + commands) authorizes the steady gpu route, not the timing margin.

## 2026-12-03 1x gaps round 2: Skia's quarter-row y snap (`work/render-1x-gaps-b-20261203`)

- **Correction.** The forms-media 1x residual was never the checkbox mark (the checked 13 px checkbox is a measured table and exact). The 10 px were: 6 on the closed `<details>` disclosure triangle (x 45..52, y 371..377), 3 on the `<select>` chevron (x 158..166, y 240..245), 1 LCD text fringe (blue channel left of the `A` foot in the select label, x 111 y 247: Simple's FIR leaks into the left pixel, Chrome's does not; text lane, not touched).
- **Mechanism: SkAnalyticEdge snaps y.** Skia AAA (`SkAnalyticEdge::setLine`, `SnapY`) rounds every edge end's y to a quarter device px (half up) and takes the slope from the snapped ends; only then is the area exact. Fitted on 4 triangles (16 / 13 / 20 px, closed and open, y phases 27, 29, 52 /64) at Simple's real geometry: exact area 7..14 px over tol 8 per triangle at 1x, snapped vertices 0..1 (max 4..12); "original line, snapped y range" fits no better than exact. At 4x the snap also fits the closed triangles (16 / 13 / 20 px: 0 / 22 / 0 misses snapped vs 49 / 41 / 45 exact); the open one was not fitted at 4x.
- **Fix 1 (triangle).** `_engine2d_draw_ir_path_fill` (`draw_ir_adv.spl`) snaps each vertex y (`_engine2d_draw_ir_path_snap_y`); the only `path-fill` producer is the summary marker.
- **Fix 2 (chevron).** `chrome_select_arrow_spans` at k == 1 uses Chrome's measured 10x9 grid (`_FCC_SELECT_ARROW_1X`, from `form_control_paint_chrome159_spec` ARROW_REF, origin (-1, -3)); Skia's stroke is left-right asymmetric (114 / 112, 105 / 101). The grid is the same on #fff and #efefef (catalog) and for two select heights (padding 8 and 7 px). k > 1 keeps the supersampled shape.
- **Fix 3 (filled rrect corners).** `engine2d_rrect_fill_corner_table` snaps each flattened-arc point's y the same way and drops the `pow2 >= 2` floor (it had been fitted without the snap; with it Skia's own computeQuadPOW2 fits better). A cell whose area is under one 1/256 level is dropped (`_e2d_mono_arc_cov_tl_q(.., drop_sliver)`): the snapped r 6 corner otherwise inks one level where Chrome is white (`border_per_corner_radius_chrome159_spec` raster `(30,16)`). Full truncation of every cell fits 1x as well but cost css-layout 4x 1480 -> 1482, so the other cells still round. `rrect_fill_aa_1x_chrome159_spec` misses: corner 9 -> 3, dot 0 -> 0, pill 9 -> 5, badge 9 -> 5 (limits tightened to 4 / 1 / 6 / 6). Ring and disc paths (`_e2d_build_corner_arc_pts`) are untouched.
- **Probe page** (scratch, not committed: four triangles 16 / 13 / 20 px closed, 20 px open, two selects): px over tol 8 vs Chrome 159, 1x 41 -> 3, 4x 406 -> 216.
- **Trap: 4x-derived pins in a 1x spec.** `border_dashed_rounded_chrome159_spec` renders at 1x but pins pixels whose Chrome 4x block is uniform; Chrome's own 1x frame disagrees with 134 of its 7505 pins. The snap moved (47,6) to Chrome 1x's (11,11,255), off the 4x pin #00f, so that one pin is re-pinned to Chrome 1x 0xFF0B0BFF with a per-channel tolerance of 8 (raster 11, cpu_simd 12; every other pin stays exact; main review of #14031). Check a failing pin against a real Chrome 1x capture before "fixing" the raster back.
- **Spec** `test/01_unit/browser_engine/disclosure_chevron_aa_1x_chrome159_spec.spl` (Chrome 159 red channel of a closed 16px summary triangle and the select chevron): red 5 / 3 misses -> green 0 / 0.
- **Results (px over tol 8 vs Chrome 159 CPU, same Chrome frames before and after, seed f43f68c218e, base 999cd18c84c):**

  | page | 1x before | 1x after | 4x before | 4x after |
  |---|---|---|---|---|
  | overview | 0 | 0 | 581 | 581 (identical) |
  | html | 0 | 0 | 933 | 933 (identical) |
  | css-layout | 24 | 21 | 1480 | 1479 |
  | css-paint | 0 | 0 | 614 | 614 (identical) |
  | forms-media | 10 | 1 | 4112 | 4085 |
  | animation | 16 | 16 (sum of deltas 70083 -> 70070) | 639 | 639 (sum 1470849 -> 1470823) |
  | evidence | 0 | 0 | 61 | 61 (identical) |
  | tab-bar | 0 | 0 | 1116 | 1116 (identical) |

  Vulkan PPM is `cmp`-identical to cpu_simd on all 16 frames before and after.
- **Left, classified.** css-layout 21 = the `.badge` r 16 caps, now in the arc middle (y 233..236 and 249..254), and Chrome's cap is top/bottom ASYMMETRIC (row 234 = 121, mirror row 251 = 144; Simple's mirrored table is symmetric). Cause open (not established): a mirrored corner table cannot produce it; candidates are Skia walking each edge top-down (the two left arcs start from different tangents) and AAA's per-row trapezoid accumulation. Read `SkAnalyticEdge::updateQuadratic` / `SkScan_AAAPath` before modelling it. forms-media 1 = LCD fringe (text lane). animation 16 = the 4x4 disc bullets' sub-pixel phase (unchanged).
- **Trap.** A quick Node model of the corner must index the Chrome array with ITS width: a 4x4 dot block is not a 2x2 corner (a false "max 169" came from that).

## 2026-12-03 1x gaps round 3: Skia AAA convex walker for rounded fills (`work/render-1x-gaps-c-20261203`)

- **Mechanism.** Chrome fills `drawRRect` with `SkScan_AAAPath`'s convex walker: each conic quarter is chopped to quads (`computeQuadPOW2`, tol 0.25 device px), quads are forward-differenced top-down by `SkAnalyticQuadraticEdge` (points `trunc(p*256)`, `diff_to_shift` segments), y is snapped to 1/4 px (whole px when a step's |dy| >= 2, x moved along the slope), x is snapped to 1/16, and each row is blitted as trapezoids/triangles with Skia's 5-bit partial-alpha arithmetic. The left and right arcs start from different tangents, so the top and bottom caps of a pill are NOT mirror images: no single mirrored corner table can reproduce them.
- **Port.** `engine2d_rrect_fill_aaa_corner_cells(w, h, tl, tr, br, bl)` (`engine2d/draw_ir_box_effects.spl`) runs that walk over the four corner blocks only (the middle band is skipped) and returns the four blocks, each in its own orientation. Both the Draw IR AA rrect fill and the framebuffer `_fb_rounded_rect_corners_opacity_clip_in_place` use it. Bit-exact against a Node model of the walker on 10 box/radius cases; per-call cost equal to the old table (interpreter: r16 12 ms vs 10.6, r64 64 ms vs 67).
- **Traps.** (1) The literal `0.7071067811865475` is one ulp below `Math.SQRT1_2` and flips a 1/256 truncation in 6 cells; use `0.7071067811865476`. (2) Chrome antialiases per 256-px raster tile: a box straddling x = 256k differs from any per-box model, so pin specs off the seam. (3) Private `_aaa_*` helper names collided with `common/encoding/sfnt_glyf.spl` (cross-module private collision warning); the port uses `_rrf_*`. (4) `go` is a keyword.
- **Result (seed runs, vs the same Chrome 159 frames).** 1x pixels > 8: css-layout 21 -> 0, animation 16 -> 4, all other pages unchanged (forms-media 1, rest 0). 4x: css-layout 1479 -> 1372, animation 639 -> 539, every other page unchanged. Vulkan byte-identical to cpu_simd on all 16 frames. Specs: `rrect_fill_aaa_corners_1x_chrome159_spec` (new, red 0/3 -> green 3/3), `rrect_fill_aa_1x_chrome159_spec` tightened to 0 misses / max 1.
- **Not fixed: stroked rounded rings.** Blink paints a uniform rounded border as a STROKED rrect (`FillDRRect` -> `IsSimpleDRRect` -> `drawRRect` with stroke style): a 1px border at 1x is an antialiased hairline, thicker ones go through `SkPathStroker` + the general (non-convex) AAA walker. "Outer fill minus inner fill" with the convex walker does not fit (good for 2-3 px rings at 1x, worse at 4x). Needs a stroker + general walker port. Side finding: the childless-div framebuffer ring painter misses 141 px on a 1px r8 ring at 1x where the Draw IR hairline lane gets 0.
- **Animation 16 -> 4: the `<audio controls>` kebab dots.** They are NOT list discs: they are `more_vert` (`media_control_chrome.spl` `_mcc_append_kebab`, three circles of diameter 10/3 device px at 1x). Chrome reads `dd 69 69 dd / 78 00 00 80 / 78 00 00 78 / dd 69 69 dd` (left/right asymmetric), which is exactly `SkPath::addOval` through the same AAA walk: `engine2d_oval_fill_aaa_grid(l, t, d, n)` fills a fractional circle into an n x n grid (bit-exact vs the Node model on 4 cases) and the dots now sit within 1 level of Chrome at 1x. 4x animation 639 -> 539. The 4 px left at 1x are the `volume_up` arcs (x 538..542), a different shape. **Trap:** fit small shapes with one window per shape: an 8-row window over 5-row-pitched dots swallowed the neighbours and made a perfect fit look like 16 misses, max 136.

## 2026-12-04 canvas 4x vs Chrome CPU: premultiplied store, AAA arc, subpixel canvas text (`work/canvas-4x-chrome-20261204`)

px over tol 8 vs Chrome 159 CPU raster (seed f43f68c218e, same Chrome fixtures): **page_canvas 4x 1906 -> 0, two_canvas 4x 4924 -> 96**, two_canvas 1x 375 -> 375.

- **Backing store (checked first, not the cause).** Chrome keeps the canvas bitmap at its `width`/`height` attributes and the compositor upscales it bilinearly to the device box; `page_canvas_upscale_bilinear` already did that.
- **Cause 1: premultiplied store read as straight (page_canvas 1906 -> 268).** `CanvasContext2D` stores PREMULTIPLIED RGBA (`_raster_push_pixel` keeps `rgb * a`, `_raster_blend_at_index` is premultiplied source-over), but the upscale treated `to_argb_pixels()` as straight and multiplied by alpha again, and k == 1 passed it through unchanged. Every antialiased edge drawn over transparency got a dark fringe (red 0xcb under a 0xe5 circle). The upscale now interpolates the premultiplied channels and divides by the interpolated alpha once; k == 1 only unpremultiplies (`page_canvas_unpremultiply`). Limit: `set_pixel` / `put_image_data` still write STRAIGHT values into the same store (no page-replay op reaches them; `get_image_data` reads the mixed store raw).
- **Cause 2: arc fill = Skia AAA (268 -> 0).** Chrome fills a canvas `arc()` circle with SkScan_AAAPath's convex walker over its conic quarters; exact-area coverage of the flattened polygon is up to ~30/255 off it on the diagonals. `_raster_fill_circle_aaa` routes a path that is exactly ONE full-circle arc (translate + uniform positive scale; recorded as `_path_circle`, pinned by the point count so any later segment drops it) to `engine2d_oval_fill_aaa_grid` (#14094's walker). Other paths keep exact-area coverage. A radius larger than the canvas falls back to the polygon (the grid is n x n). Approximations: grid side = bounds rounded out to even (can flip Skia's mask-vs-RLE blitter choice near 32 px); a full circle starting at a non-axis angle uses axis-aligned conic quarters.
- **Cause 3: canvas text at device scale > 1 (4924 -> 96).** Chrome 159's own dpr1 canvas, bilinear-upscaled, is 4718 px (max 115) off its dpr4 frame: the canvas bitmap's TEXT differs with the device scale. Inferred from the two fixtures and the fit (measured at k = 1 and 4 only): Chrome on Linux uses subpixel glyph positioning (unhinted, quarter-px origins) when DSF > 1. `page_canvas_replay` sets `CanvasContext2D.text_quarter_phase` for k > 1; `fill_text` (axis-aligned matrix) then places each glyph at `floor(pen * 4 + 0.5) / 4` (pen unrounded) and draws the analytic gray glyph (`sfnt_gray_glyph_outline_baseline` + `sfnt_gray_outline_raster`, Skia AAA). Quarter origins alone with the 4x4 run raster: 4531 (a 4x4 supersampler cannot move an edge less than 1/4 px). Non-integer sizes or an unreadable face fall back to the run raster at the same quarter origin. k == 1 keeps the run raster (Chrome hints there; not modelled).
- **Opt-in baseline anchor (`sfnt_glyf.spl`).** Below 49 px `_gray_frame` hangs the cell from its own ink top, so the ink floats up to ~0.5 px off the baseline (row sums: canvas text sat about half a row high; the ink-top frame was only binned, not run through the spec). `sfnt_gray_glyph_outline_baseline` anchors on the baseline at every size and caches under its own key (`|a`); `sfnt_gray_glyph_outline` and its page-text callers are byte-unchanged.
- **Specs.** `canvas_chrome/canvas_arc_fill_aaa_chrome159_spec.spl` (red on base: the AAA-cells, premultiply and Chrome examples fail, arc box 1906; green: 0, plus fractional-phase, page-sized-radius and far-off-centre guards) and `canvas_chrome/canvas_text_dpr4_subpixel_chrome159_spec.spl` (two_canvas text boxes, ink box / ink of quarter-phase vs run raster, a non-ASCII glyph selected by codepoint; red on base: all 3 fail, text boxes 4911). page_canvas / two_canvas ceilings ratcheted to 0 / 96.
- **Method trap.** Bitmap-space estimates from a 4x frame: average the 2x2 device block at each bitmap pixel's centre (samples at +-1/8) on BOTH sides; the leakage is the same, so differences are real. A Chrome dpr1 frame is NOT the bitmap target for a dpr4 compare when text is involved (see cause 3).
- **Catalog unchanged.** All 8 showcase pages (overview, html, css-layout, css-paint, forms-media, animation, evidence, tab-bar) at 1x and 4x, cpu_simd, via `check-chrome-catalog-pixel-diff.shs --simple-only`: base `ec01b85fe68` and after PPMs are `cmp`-identical on all 16 frames (no catalog page has a scripted canvas), so their Chrome px off is unchanged. All 11 `canvas_chrome` spec files + `canvas_api_spec` (71/71) green; Vulkan == cpu_simd still holds in page_canvas / two_canvas.
- **Perf.** two_canvas spec wall 182.3 s base -> 190.7 s after (+4.6%, per-glyph outline parse, no outline cache), max RSS 1864 -> 1823 MB.
- **Left.** two_canvas 4x 96 px: "Simple" 43 (delta sum 640) + 12px right-aligned "ok" 53 (sum 905, max 37); not classified further and two_canvas 1x 375 px (Chrome hints canvas text at DSF 1; the run raster is unhinted).

## 2026-12-04 canvas 1x text: quarter-px origins + light autohint; checkbox mark / radio ring as one SkStroke path (`work/canvas-1x-hint-20261204`)

- **Chrome's canvas text settings, from source (Chromium tag 159.0.8154.6 via `gh api`, Skia tree `~/skia-n2/skia` at 35d5edf, June 2025, not Chrome 159's pin).**
  - `ui/gfx/font_render_params_linux.cc:267-272`: `subpixel_positioning = device_scale_factor > 1`; "To enable subpixel positioning, we need to disable hinting" -> `HINTING_NONE` only then. At DSF 1 fontconfig's hint style (hintslight) stays.
  - `third_party/blink/renderer/platform/fonts/web_font_render_style.cc:106-110` (`ApplyToSkFont`): force-enables `SkFont::setSubpixel` unless hinting is `kFull` (or web tests). So canvas glyphs sit at quarter-px origins at EVERY scale, not only at k > 1 (the 2026-12-04 PR 3 note above inferred "k > 1 only" from two fixtures).
  - Skia `src/ports/SkFontHost_FreeType.cpp:960-962`: `SkFontHinting::kSlight` -> `FT_LOAD_TARGET_LIGHT` ("This implies FORCE_AUTOHINT"), `linearMetrics = true` (advances unrounded). Light autohint moves y only.
  - Hint level kSlight: gfx `QueryFontconfig` (`font_render_params_linux.cc:128,245`) takes the fontconfig hint style; this host reports `hintstyle: 1` (hintslight, `fc-match -v sans-serif`). Glyph origin rounding: Skia `src/core/SkGlyph.cpp:692-705` (`HalfAxisSampleFreq`): subpixel + kX axis -> x to 1/4 px, y snapped to a whole px.
  - Raster: in this Skia tree an A8 outline glyph goes through `FT_Outline_Get_Bitmap` (`SkFontHost_FreeType_common.cpp:1762`); Simple uses its Skia AAA gray port and measures 0 px over tol 8, so the two agree on this probe.
- **Measured (seed f43f68c218e, two_canvas 1x, px over tol 8):** whole-run 4x4 raster 375; hinted + whole-px origins 192 (the `o` of "ok" sits ~0.3 px left); unhinted + quarter origins 231 in canvas #a; hinted + quarter origins **0**. Hinting at 4x instead: 4717, so k > 1 stays unhinted.
- **Fix:** `CanvasContext2D.text_light_hint` (new field; one construction site); `page_canvas_replay` sets `text_quarter_phase(true)` and `text_light_hint(k == 1)`; `_raster_fill_text` takes `sfnt_lcd_glyph_outline` (the light-autohinted outline page 1x text uses) into `sfnt_gray_outline_raster` at the quarter phase. A non-integer size or unreadable face at k = 1 keeps the old whole-run raster (unmeasured). Memos do not cross: gray AAA records (`_gray_aaa_recs`) and LCD masks (`_lcd_aaa_memo`) are separate; pinned by AC-3 (page text pixels identical with and without canvas text).
- **Specs:** `canvas_chrome/canvas_text_dpr1_light_hint_chrome159_spec.spl` (new: two_canvas text box 0 px, canvas #a hinted 0 vs unhinted 231, page text unchanged; red on base: the old path is 375 px off in canvas #a and `set_text_light_hint` does not exist). two_canvas ceilings 96 / 375 -> 0 / 0 (4x already measured 0 on the tip); `canvas_text_dpr4_subpixel` ceiling 96 -> 0.
- **Checkbox mark / radio ring at k > 1** (`form_control_chrome.spl`). The forms-media 4x clusters (213,678)-(230,703) and (206,799)-(245,838) were the checked `#enabled` checkbox and the checked radio: `checkable_analytic_aa_4x_chrome159_spec` (the same parts on their own page) had 17 + 17 misses, matching the two 17 px clusters, and the gate's forms-media frame lost exactly those 34 px. Chrome (`ui/native_theme/native_theme_base.cc:642-648`, `PaintCheckboxRadioCommon:1128-1133`) strokes both as ONE path:
  - mark: `SkStroke` of the open polyline, butt caps, miter (sharp angle, normal dot ~ -0.11, never past limit 4): one contour = outer offsets with the miter point replacing the first segment's end on the convex side, butt cap, inner offsets reversed with `HandleInnerJoin`'s detour THROUGH THE PIVOT on the concave side (`SkStrokerPriv.cpp:72-84,139-215`, `SkStroke.cpp finishContour:357-366`). The old two convex halves summed coverage at the seam; `_fcc_mark_path` builds the exact contour in CSS px f32 (exact x4) for `sfnt_aaa_fill_path_coverage`.
  - radio ring: `engine2d_stroked_rrect_path` (new, `draw_ir_box_effects.spl`): the circle as 4 conics, `_e2d_conic_stroke` quads, outer contour + reversed inner contour, one nonzero AAA fill; replaces outer-oval minus inner-oval.
  - Result: checkbox 17 -> 0 misses (sum 966 -> 100, max 1), radio 17 -> 0 (sum 1809 -> 263, max 1); spec tightened to 0 misses, max 1. Dead after this: `engine2d_oval_fill_aaa_grid_quads`, `engine2d_convex_poly_fill_aaa_grid`, `_fcc_stroke_quad_level` (deleted). The unchecked checkbox ring keeps its outer-minus-inner model (not in any cluster).
- **Catalog (seed runs, px over tol 8, before -> after):** 1x overview 0, html 0, css-layout 0, css-paint 0, forms-media 1, animation 0, evidence 0, tab-bar 0 (all 8 frames byte-identical); 4x overview 190, html 2, css-layout 70, css-paint 7, forms-media **51 -> 17**, animation 13, evidence 0, tab-bar 7 (7 frames byte-identical).
- **Left:** forms-media 4x 17 px are other elements (3 px max 40 at (461,540), the rest 1-2 px stragglers at y 964..2855); forms-media 1x 1 px = the LCD fringe left of the select label's `A` (text lane, not touched).
- **Trap:** the session scratchpad is shared by sibling lanes; a plain `$S/base4` held another lane's frames. Use a lane-unique subdirectory.

## 2026-12-04 Chrome reference capture adds `--disable-prefer-compositing-to-lcd-text` (`work/chrome-lcd-text-flag-20261204`)

- **Owner decision:** every Chrome CPU reference capture for the render catalog gate passes `--disable-prefer-compositing-to-lcd-text`. Chrome CPU raster stays THE reference. Without the flag Chrome composites css-layout's `overflow:auto` `.scroll` box as a cc layer at k=4, and that layer's 254-pitch tile grid (anchored at the inventory shadow's ink left) seams through the badge pill cap and the nested section's top corners (`doc/08_tracking/bug/css_layout_4x_composited_scroller_tile_origin_2026-12-04.md`, now RESOLVED by the flag).
- **Where:** `scripts/check/check-chrome-catalog-pixel-diff.shs` (viewport probe + capture). `check-chrome-gpu-three-way.shs` gets its CPU frames from that script; its GPU leg (`chrome_web_bench.mjs gpu`) keeps its own flags (compared, never the reference). The canvas fixture headers (`canvas_chrome/page_canvas_render_chrome_spec.spl`, `two_canvas_render_chrome_spec.spl`) name the flag. Not changed: `chrome_web_bench.mjs nogpu` (perf timing only), `vulkan_cpu_chrome_bench.spl` / `run-simple-browser-vulkan-cpu-chrome-compare.shs` (macOS perf bench, not `--disable-gpu`), Electron/Tauri and geometry/DOM lanes (not Chrome CPU pixel references).
- **Measured (seed f43f68c218e runs on release 286f3f83cd8; no pure-Simple full-CLI binary is deployed here, `bin/simple` is the seed; px over tol 8, old flags -> flag; Simple frames byte-identical):**

  | page | 1x | 4x |
  |---|---|---|
  | overview | 0 -> 0 | 4 -> 4 |
  | html | 0 -> 0 | 2 -> 2 |
  | css-layout | 0 -> 0 | **70 -> 6** |
  | css-paint | 0 -> 0 | 7 -> 7 |
  | forms-media | 1 -> 1 | 17 -> 17 |
  | animation | 0 -> 0 | 13 -> 13 |
  | evidence | 0 -> 0 | 0 -> 0 |
  | tab-bar | 0 -> 0 | 7 -> 7 |

  Only the css-layout 4x Chrome frame changes; the other 15 catalog frames and the 3840x2160 captures are byte-identical. page_canvas 4x and two_canvas 4x/1x Chrome captures are byte-identical with the flag, so the committed fixtures stand (specs: page_canvas px off 0, two_canvas k4 0 / k1 0, seed runs with the nvidia ICD). Baselines: all rows already 0.00 pct; measured px recorded as comment lines; three-way rows unchanged (`simple_cpu_vs_gpu` reads no Chrome CPU frame).
- **Left:** css-layout 4x 6 px = the list discs (separate gap).
- **Trap:** the gate prints `mismatch_pct` to 2 decimals, so a 64 px change at 4x is invisible in it; compare px with `pixel_diff.spl --pair --ref-viewport-rows <H*K>`, and `cmp` the Chrome frames to see which pages the flag touches.

## 2026-12-04 — Skia AAA walk now cell-exact vs Chrome: legacy f32 conic chop, mask single alpha, bounds clamp (`work/render-disc-overview-20261204`)

- **Gap:** the 4x catalog's last disc pixels (19 px `ul` disc, 2 px per disc: left column rows 7..8 and right column row 9..10): overview 4, html 2, css-layout 6, css-paint 7, animation part of 13. Chrome's disc is left/right ASYMMETRIC (left column 136 / 176, right 128 / 168 at rows 7 / 8); Simple's was symmetric (127 / 167 both).
- **Oracle (method worth reusing):** a clang++ scratch program linking `~/skia-n2/skia/out/simple-upstream-ganesh-vulkan/libskia.a` (Skia 35d5edf) and drawing `drawOval` into an N32 surface (RAW alpha: draw black on transparent, read A). Plain libskia was off Chrome on the right column (216 / 248 vs 208 / 240). Two Chrome-specific pieces close it: Chromium's `skia/config/SkUserConfig.h` defines **`SK_SUPPORT_LEGACY_CONIC_CHOP`** (rebuild `src/core/SkGeometry.cpp` with `-DSK_SUPPORT_LEGACY_CONIC_CHOP`, link the .o before the archive), and Chrome 159's Skia (DEPS `skia_revision` 8a40104d31d) `aaa_walk_convex_edges` (patch the walker hunks into a copy of SkScan_AAAPath.cpp; needs `-fno-rtti`). With both the oracle equals the catalog's Chrome disc in every cell.
- **Three causes in `_rrf_*` (`engine2d/draw_ir_box_effects.spl`):**
  1. **f32 conic chop.** Skia chops in float: `(p0 + w p1) * (1 / (1 + w))` with w = 0.70710677f puts a control at 0.99999994, which `int(x * 256)` truncates to 255; f64 gave 256. That shifted a quad's forward-difference by 1/512 px and one 1/16 px snap bucket. `_rrf_add_conic` now runs the legacy chop formula with every step rounded through `_e2d_sf`, the weight is `_E2D_STROKE_CONIC_W` (the f32 value), subdivide()'s y-monotonic fixups are ported, and `_rrf_oval_edges` builds its rect / centre in f32.
  2. **Mask single alpha.** `blit_single_alpha` with the mask blitter and fullAlpha 255 does `maskRow[x] = alpha` (unscaled overwrite); Simple added `alpha * 255 >> 8`, one level low on every vertical-ish edge pixel.
  3. **Bounds clamp.** With the mask blitter Skia clamps each strip's edge x into the path's whole-px bounds (Chrome 159: `clamp(fX, leftBound, riteBound)` and every next x into `[bound + 1/32]`), and bumps y to the edges' upper y after an update. Without it the smooth jump leaked 2..3 levels one column outside the disc. `_rrf_fill` takes the path bounds and makes the mask-vs-RLE choice from them (not the grid).
- **Verified bit-exact vs the Chrome-config oracle:** ovals (1,1,19)/22, (0,0,19)/20, (0.3,0.6,10)/12, (2.25,1.5,7.5)/12, (0,0,28)/28, (1,1,3.3333)/6; rrect BR corners 80x32 r16, 30x20 r10, 24x24 r7, 100x40 r12 (base was off on all four, max 8).
- **Catalog (seed bec67a7cec4, px over tol 8, base 259e2b2e2df -> head, same Chrome frames):** 4x overview 4 -> 0, html 2 -> 0, css-layout 6 -> 0, css-paint 7 -> 0, forms-media 17 -> 12, animation 13 -> 7, evidence 0, tab-bar 7; 1x px identical (forms-media 1, rest 0). 1x css-layout / animation frames change by 1..3 levels on 6 / a few pill-corner pixels (all within tol; css-layout sum of |d| +5, animation -9).
- **Spec:** `list_disc_marker_aa_4x_chrome159_spec` AC-3 (walk == oracle grid, 0 cells off) and AC-4 (0 disc pixels over tol 8): red on base (2 failed), green now.
- **Trap:** Chrome-config means Chromium's SkUserConfig, not Skia's default build. Check `skia/config/SkUserConfig.h` for `SK_SUPPORT_LEGACY_*` before trusting a libskia oracle.

## 2026-12-04: style-block path cascade moved closer to Chrome (not full parity)

`style_block.process_style_blocks` (the DOM `<style>` applicator, not the
renderer) used to apply rules in source order, accept any ancestor for
` `/`+`/`~`, and bucket `*:not(.x)` / `div:not(.x)` under the class key
`x)`, silently dropping the rule. What it does now:
- one cascade per element, `style_block.sb_cascade_element`, shared by the
  full restyle and by `style_invalidation`'s incremental restyle. Write
  order: sheet normal (packed (a,b,c) specificity from
  `style_block_resolve.sb_selector_specificity`, then source order), inline
  `style` normal, sheet `!important`, inline `!important`. `color` and
  `font-size` go through all four tiers first so `em` resolves against the
  winning size. `parse_declarations` strips `!important` into
  `CssDecl.important`. The cascade also runs when there are no `<style>`
  rules, so inline styles always apply (a page with neither rules nor
  `style=` skips the walk). `build_selector_rule_index` keeps the last
  index in a one-entry cache keyed by the selector list, so a restyle
  with an unchanged sheet does not re-parse selectors;
- combinators match right to left over the real ancestor chain
  (`selector_matches_in_chain`). The walk keeps one push/pop stack of
  ancestors plus each parent's element-children list, so there is no
  per-node copy and no per-match sibling rebuild. Single-compound selectors
  take a fast path. A dangling or doubled combinator (`div >`, `div > > p`)
  makes the selector invalid;
- compounds split on top-level simple selectors only
  (`style_block.sb_compound_tokens`), so `.`/`#` inside `(...)`/`[...]`
  never pick a bucket key or a match branch. `:before`, `:after`,
  `:first-line` and `:first-letter` count as pseudo-elements (0,0,1).

Still open (known gaps against Chrome):
- escaped class/id names (`.a\:b`) are not unescaped;
- a selector list with one invalid member keeps its valid members (Chrome
  drops the whole rule);
- `:not()`, `:is()` and `:has()` arguments with combinators are scored but
  matched as single compounds;
- `collect_css_vars` ignores `!important` on custom properties;
- `style_invalidation` skips a rematch when the element's own bucket keys
  are unchanged and none is dirty (`apply_rules_to_node_invalidated`), so
  the incremental restyle can diverge from a full one when:
  - an ancestor or sibling changes (combinator rules are not re-run);
  - the element's own inline style, attributes or position change while
    its tag/id/classes do not (universal-bucket rules: `[attr]`,
    `:nth-child`, `:empty`, `:has()`);
  - the stylesheet changes but the same state is reused;
  - a rule stops matching: the skip never clears the declarations it wrote,
    and a rematch writes over the node's old style instead of starting
    from defaults;
- a relative `font-size` (`2em`) from several matching rules compounds;
- a quoted `(` or `]` inside an attribute value (`[title="a(b"] > p`)
  unbalances the selector splitters, which do not track quotes.
Spec: `test/01_unit/browser_engine/css_style_block_cascade_spec.spl`.

## Images without pixels, and no canned output (2026-12-23)

The renderer never paints from a guess about the site or a marker class. An
`<img>` with no decoded resource shows its `alt` (`img_alt_text`,
`img_alt_lines` in `simple_web_html_layout_renderer_layout_text.spl`): with a
dimension it keeps that box and the text wraps and clips inside it; with none
it is as wide as the text and sits on the text baseline. Empty or absent `alt`
paints nothing.

Known differences from Chromium (measured in Edge, 16 px Arial, `alt=Acme`):
- after a load FAILS in a standards-mode page, Chromium drops the box and shows
  inline text even when `width`/`height` are given; this renderer cannot tell
  failed from not yet loaded and always keeps the box, as quirks mode does;
- Chromium adds a 16 px broken-image icon (56.9 px against 40.9 px of text);
- the alt text is one atomic box, so it does not break across paragraph lines;
- only the Draw IR lane paints it. The private rasteriser
  (`simple_web_layout_render_html_software_*`) reserves the box and leaves it
  empty; `simple_web_engine2d_render_html_pixels` sends a page with an `alt` to
  the Draw IR lane, unless its CSS is one only the rasteriser paints.
Spec: `test/01_unit/browser_engine/web_renderer_no_canned_output_spec.spl`.
- **A font's bytes never go to a function that keeps them (2026-12-30).** Compiled code copies a `[u8]` field for such a call, 16 to 25 MB for a CJK face. Pass the parsed `OtFont` or the object that holds the bytes.
- **Page rules are kept per page (2026-12-30).** Rules that the page reader made may depend on the markup. `style/kept_sheet.spl` keeps them only for the same set (`Rules.number`) and a page with equal elements and attributes (`_tree_of`). A new thing that a selector can ask of an element has to go into `_tree_of`.
