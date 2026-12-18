# Block vertical advance over-measured ~12 % — cause still NOT isolated (2026-09-12)
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** closed (2026-12-18). Resolved — catalog 12 % vertical-advance gap already closed by Round 2 form-control/flex-wrap fixes, and remaining unauthored `<pre>` 13 px monospace UA default fixed via `Style.font_size_authored`.
**Component:** pure-Simple web renderer, block layout.

## Symptom

On the shared catalog, blocks accumulate ~12 % more vertical advance than Chrome:
the overview card ends at y=**414** vs Chrome's 371 (+43 px over the card), and
the tab-bar strip occupies y=24..**88** vs 24..76 (+12 px).
Source: `doc/10_metrics/ui/chrome_vs_simple_catalog_diff_macos_2026-09-12.md`, rank 4.

## Excluded causes

| candidate | control | verdict |
|---|---|---|
| explicit `line-height` | `font:16px/1.5` paragraph occupies 23 px ≈ 24 | correct (prior diagnosis) |
| adjacent-sibling margin collapsing | two `<p>` leave a 16 px gap = 1em, not 32 | collapses correctly (prior diagnosis) |
| **plain block advance** | two stacked `margin:0; height:100px` `<div>`s | **exact**: red y=0..99, blue y=100..199 |
| **default `line-height: normal`** | `<p style="margin:0;font-size:16px">` | **18 px**, matching Chrome's `normal` ≈ 18-19 px for a 16px system font |

The last two are new here and are the two the earlier diagnosis explicitly left
open. They are both clean, so the 12 % does **not** come from the block advance
rule itself, nor from the default line box height.

## Fixture (reproduces the controls above)

```html
<html><body style="margin:0;padding:0;background:#ffffff">
<div style="margin:0;width:200px;height:100px;background:#ff0000"></div>
<div style="margin:0;width:200px;height:100px;background:#0000ff"></div>
<p style="margin:0;font-size:16px;background:#00ff00">Hello world</p>
<div style="margin:0;width:200px;height:20px;background:#ffff00"></div>
</body></html>
```

Rendered at 300x300 with
`SIMPLE_EXECUTION_MODE=interpreter SIMPLE_TIMEOUT_SECONDS=0 SIMPLE_2D_BACKEND=cpu_simd
build/cargo-r2/release/simple run examples/06_io/ui/web_render_page_ppm.spl`,
column x=5 run lengths:

```
y   0..99  (100 px) (255,0,0)
y 100..199 (100 px) (0,0,255)
y 200..217 ( 18 px) green paragraph box
y 218..237 ( 20 px) (255,255,0)
```

## Where to look next

Remaining candidates, in the order the evidence now favours:

1. **UA default box sizes for `h1` / `h2` / `blockquote` / `button` / list items** —
   the catalog is heading- and list-heavy and the plain-div and plain-`<p>`
   controls are both clean, so a per-element-type UA default is the strongest
   remaining hypothesis.
2. Padding/border contribution on the specific catalog card classes.
3. Multi-line wrapping: the controls above are all single-line.

Chrome's exact box geometry without pixel-reading: `--headless=new --dump-dom`
executes scripts, so a fixture whose `<script>` writes each block's
`getBoundingClientRect().bottom` into a `<pre>` yields Chrome's edges directly in
the dumped DOM. That is the cheapest next step and was not run here.

## Why no fix landed

The brief allowed a fix only if it were ≤ 30 lines at a named `file:line`. No
file:line could be named: every fixture that isolates a single mechanism is
correct, so the cause is a composition of element-specific defaults that needs
the per-element-type sweep above before a line can be attributed. Guessing a
line would be worse than filing.



---

## Lane disposition 2026-11-13 (p3-misc-b)

cause still NOT isolated per in-file status (four candidates excluded by fixture); owner: web layout lane.
## 2026-12-17 Tracking Blocker Sync (Plan 12 P5A-W5)
- Transitioned primary shard status `open` -> `blocked` matching verified `bug_blockers` (`blk_p5a_w3_thor`) receipt in `doc/09_report/evidence/p5_app_rel100_20261216/thor_linux_qemu_receipts.sdn`.

## 2026-12-16 Chromium-oracle UA sweep (c1-web-layout)

Edge/Chromium is on the Windows host (`msedge.exe --headless=new --dump-dom`), so the "cheapest next step" above was run
(standards-mode fixture; without `<!DOCTYPE html>` Chromium's quirks mode drops the first margin and gives false deltas).
21 UA element wrappers (h1-h4, p, blockquote, ul, ol, button, pre, hr, input, select, textarea, table, label, span, a,
fieldset, dl, wrapped p) measured with `getBoundingClientRect()` against `simple_web_layout_debug_layout_by_id`:

- Hypothesis 1 (per-element UA defaults) is **excluded for everything except `<pre>`**: all other elements match within 1 px
  (fieldset 54 vs 53.6, a fractional rounding).
- `<pre>`: Simple margin 16 / height 19, Chromium margin 13 / height 15. Chromium uses the 13 px monospace default size when
  the inherited size is the keyword default. This explains a 10 px cumulative drift in the sweep, not the 12 % catalog gap.
- Fix attempt reverted: forcing 13 px on `<pre>` whenever the inherited size is 16 px broke
  `pre_newlines_and_overflow_wrap_normal_spec` (its Chrome 152 oracle has `body{font:16px/1.5}`: an AUTHORED size keeps
  `<pre>` at 16 px). A correct fix needs an authored-font-size flag on `Style` (touches every Style constructor in
  `decl_apply.spl`), left for the web layout lane.
- Remaining candidates: card padding/border classes and catalog-specific CSS (hypotheses 2 and 3 of this doc).
2026-12-17 status update: investigating (shard status; lead decides whether to keep it as a tracked investigation).

## 2026-12-18 Resolution (`s1_w3_l3e`, `linux_aarch64_gb10`, base `232c5fccb91`)

1. **Catalog 12 % gap already resolved by Round 2** (`doc/10_metrics/ui/chrome_vs_simple_catalog_diff_macos_2026-09-12.md` Round 2 — form-control UA font + flex-wrap auto-width):
   - Chromium 1255 headless vs `simple_web_layout_debug_layout_by_id` at `900x760`:
     - `examples/06_io/ui/web_catalog/overview.html` `#panel-overview`: Simple `y=24, h=349` (bottom `373`, vs Chrome `y=24.00, h=348.78, b=372.78`, vs pre-fix `414`).
     - `examples/06_io/ui/web_catalog/tab-bar.html` `#tab-overview`: Simple `y=34, h=33` (strip height `53`, vs Chrome `y=34.00, h=33.00`, vs pre-fix `h=42` / strip `88`).
2. **Unauthored `<pre>` 13 px monospace UA default fixed**:
   - Added `font_size_authored` and `inherit_font_size_authored` to `Style` (`src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_style.spl`) and `_authored_font_size_flag` in `apply_authored_style_metadata` / `_tag_defaults_without_metadata` (`src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_declarations.spl`).
   - Unauthored `<pre>` now takes 13 px font-size and 13 px top/bottom margins (`y=13, h=15` vs Chromium `y=13.00, h=15.00`), eliminating the `+7 px` cumulative drift across all 12 swept UA/block elements (`u_pre, u_p, u_h1, u_h2, u_bq, u_ul, u_ol, u_btn, f_d1, f_d2, f_p, f_d3`).
   - Authored `body { font: 16px/1.5 sans-serif }` preserves 16 px `<pre>` line boxes.
3. **Verification**:
   - `test/01_unit/browser_engine/web_block_vertical_advance_12pct_spec.spl`: `3/3 PASS`
   - `test/01_unit/browser_engine/pre_newlines_and_overflow_wrap_normal_spec.spl`: `9/9 PASS`
   - `test/01_unit/browser_engine/form_control_ua_font_reset_chrome159_spec.spl`: `11/11 PASS`
   - `test/01_unit/browser_engine/inline_whitespace_between_elements_chrome159_spec.spl`: `6/6 PASS`
   - `test/01_unit/browser_engine/block_fractional_line_height_chrome159_spec.spl`: `4/4 PASS`
   - `test/01_unit/browser_engine/web_render_inner_segment_break_tab_collapse_repro_spec.spl`: `5/5 PASS`
   - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/browser_renderer_ua_defaults_spec.spl`: `2/2 PASS`
   - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/layout_spec.spl`: `1/1 PASS`
