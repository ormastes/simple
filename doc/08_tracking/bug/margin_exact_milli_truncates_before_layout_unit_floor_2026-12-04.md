# `_decl_signed_margin_exact_milli` loses a 1/64-grid margin (8.484375px -> 8.46875px)

- **Date:** 2026-12-04
- **Status:** FIXED 2026-12-04 (branch `work/margin-milli-precision-20261204`) -- the
  cause was the milli quantisation BEFORE the grid floor, plus the CSS-only grid at k > 1.
- **Severity:** Low (sub-pixel layout precision)
- **Area:** `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_decl_apply.spl`
  - `_decl_signed_margin_exact_milli` :3677
  - `_css_layout_unit_floor_milli` :3480 (`((milli * 64) / 1000) * 1000 / 64`)
  - `css_length_milli` :3433 -> `_css_number_milli_at` -> `_css_number_scaled_at(s, start, 3)` :3145 (3 fractional digits)

## Callers

`_decl_horizontal_margin_px` (:3654) and `_decl_horizontal_margin_milli` (:3695), used
by margin-left/right and margin-inline-start/end (lines ~2795-2837), and the
`outline-offset` path (:2695). The vertical margin path uses the sibling
`_decl_vertical_margin_exact_milli` (:3519), which was not examined.

## Finding

Chrome's LayoutUnit is 1/64 CSS px at 1x. 8.484375 = 543/64 sits exactly on the grid,
so Chrome keeps it (the grid does not round it). The renderer instead:

1. parses the number to integer milli-px, truncating the fraction to 3 digits:
   8.484375 -> 8484 (below 543/64 = 8484.375 milli);
2. floors that to the grid: 8484 * 64 / 1000 = 542 (integer) -> 542 * 1000 / 64 = 8468.

So the margin lands one grid step (1/64) low, and the stored value is milli, which cannot
hold 1/64 exactly anyway (a 1/1000 slot). Every exact 1/64 value whose milli truncation
falls below it loses a step. The report is therefore correct, with the cause in the
parse step, not a misreport. Not verified against a Chrome pixel run here; the
statement about Chrome rests on LayoutUnit being a 1/64 fixed-point type, and the
device-scale (1/(64k)) behaviour was not examined.

## Repro (reproduced; seed run)

Needs a path containing `/test/` for private access to the functions.

```simple
use std.gc_async_mut.gpu.browser_engine.simple_web_html_layout_renderer_decl_apply.{_decl_signed_margin_exact_milli, css_length_milli, _css_layout_unit_floor_milli}

fn main():
    for t in ["8.484375px", "8.46875px", "8.5px", "8.484px", "0.484375px", "1.015625px", "-8.484375px", "10.015625px"]:
        print("{t} raw_milli={css_length_milli(t, 16, true)} exact_milli={_decl_signed_margin_exact_milli(t, 16)}")
    print("floor(8484)={_css_layout_unit_floor_milli(8484)} floor(8485)={_css_layout_unit_floor_milli(8485)}")
```

Binary: Rust interim seeds `f43f68c218e` and `920f2c1f1c3` (SEED runs, identical), tree
origin/release/1.0.0 `26e6b08d069`:

```
8.484375px raw_milli=8484 exact_milli=8468
8.46875px raw_milli=8468 exact_milli=8453
8.5px raw_milli=8500 exact_milli=8500
8.484px raw_milli=8484 exact_milli=8468
0.484375px raw_milli=484 exact_milli=468
1.015625px raw_milli=1015 exact_milli=1000
-8.484375px raw_milli=-8484 exact_milli=-8468
10.015625px raw_milli=10015 exact_milli=10000
floor(8484)=8468 floor(8485)=8484
```

Expected (Chrome LayoutUnit, in milli, truncated for display): 8.484375 -> 8484,
8.46875 -> 8468, 0.484375 -> 484, 1.015625 -> 1015, 10.015625 -> 10015.
Note 8.46875px (542/64, on the grid) also loses a step (8453).

## Fix direction (superseded by the fix below)

Keep the number in 1/64 units (or micro-px) through the floor and only convert to the
milli slot at the end, instead of flooring an already-truncated milli. That touches the
`_css_number_scaled_at` precision and the slot's resolution, so it is not a one-liner.

## Fix (2026-12-04)

Chrome 159 oracle (Chrome for Testing 159.0.8154.6, `--headless=new --no-sandbox
--disable-gpu --dump-dom`, `getBoundingClientRect().left`): margins are truncated
toward zero onto a 1/(64 k) CSS px grid. 8.484375px -> 8.484375, 8.46875px ->
8.46875, 8.495px -> 8.484375 (k=1) / 8.4921875 (k=4), -8.495px -> -8.484375 /
-8.4921875, 8.4883px -> 8.484375 / 8.48828125, 0.53em at 16px -> 8.46875 /
8.4765625. Computed `outline-offset: 8.484375px` is 8px at k=1, 8.25px at k=4.
This matches Blink's `LayoutUnit(float)` (truncating) on a zoomed layout; the Blink
source itself could not be fetched in this session (WebFetch blocked, simple-mcp
down), so the rule is measured, not source-cited.

- `_css_number_parts_at` returns the exact [mantissa, exponent, end] of a number;
  `_css_number_scaled_at` is now a wrapper over it (behaviour unchanged).
- `_css_length_layout_unit_milli` turns a plain px/em/rem/bare token into a double
  (one correctly rounded division, so an on-grid value is exact), truncates it onto
  the grid `64 * k`, and returns that LayoutUnit as truncated milli (543/64 -> 8484).
- `_decl_signed_margin_exact_milli` uses it for plain lengths; calc() keeps the old
  milli floor on the CSS grid. Callers: margin-left/right, margin-inline-start/end
  (`_decl_horizontal_margin_px` / `_milli`, both apply paths) and outline-offset.
- k reaches decl_apply through `css_layout_unit_device_scale_set`, called from
  `layout_device_scale_set` (layout_foundation imports decl_apply; no cycle).

Spec: `test/01_unit/browser_engine/margin_layout_unit_exact_parse_chrome159_spec.spl`,
seed f43f68c218e: base 2/8 -> head 8/8.

Pixels (seed f43f68c218e, catalog gate, base cb625e2d45c -> head): all 8 pages at 1x
and at dpr4 are byte-identical (no catalog page carries such a margin); gate PASS
both sides.

Residual (not changed here): calc() margins, text-indent (`_css_layout_unit_floor_milli`
at :1705), the vertical-margin floor (`_decl_vertical_margin_exact_milli`), and
other `_css_layout_unit_floor_milli` users still floor milli-px to the 1/64 CSS grid.
The Style slot stays milli, so a 1/256 value is kept to within 1 milli.
