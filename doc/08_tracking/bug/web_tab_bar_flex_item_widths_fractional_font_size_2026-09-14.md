# tab-bar flex items are 1-2 px narrow — fractional UA font-size, not flex (2026-09-14)

Status: **FIXED — fix landed (PR #16193), spec-verified 7/7 on the Rust seed 2026-12-13; canonical catalog differ vs Chrome 159.0.8154.58 verified 2026-12-13 (tab-bar 0 mismatched, see last section).** Round 15 confirmed it is NOT the
flex distribution formula the round-14 metrics doc suspected.

## What the differ says

`tab-bar` is the one catalog page whose signature is horizontal: 7 of 7 root
mismatches are `flex-item`, every `dy` and `dh` is 0, every `dw` is wrong.

| key | Chrome w | dw | dx |
|---|---|---|---|
| path:0/0/0 | 74 | 2 | 0 |
| path:0/0/1 | 54 | 1 | 2 |
| path:0/0/2 | 89 | 2 | 3 |
| path:0/0/3 | 80 | 2 | 5 |
| path:0/0/4 | 108 | 2 | 7 |
| path:0/0/5 | 77 | 1 | 9 |
| path:0/0/6 | 73 | 2 | 10 |

`dx` is the running sum of the `dw`s before it — i.e. there is ONE error,
repeated per item, and the x drift is entirely inherited from it.

## Why it is not a flex formula

The buttons are content-sized: Chrome reports no `flex-basis`/`flex-grow`
override on them, `parent-display=flex`, `flex-direction=row`,
`flex-wrap=nowrap`. A wrong `flex-basis: auto` vs `0%` reading, or a wrong
free-space distribution, would produce errors proportional to the item count or
to the free space — not a flat 1-2 px per item that is independent of the
item's own width (74 and 108 are both off by 2; 54 and 77 are both off by 1).

The discriminating measurement is the computed font size Chrome reports on
those buttons:

```
font-size=13.3333px
```

That is the UA form-control size (`13.3333px`, not 13). A layout engine that
truncates or rounds it to an integer before measuring text advances loses
~0.33/16 of every glyph's width, which over a 5-10 character label is exactly
the observed 1-2 px, and does not scale with the box.

## Where to look

`FORM_CONTROL_UA_FONT_SIZE_PX` in
`src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_declarations.spl`,
and `Style.font_size` (an `i32`) — the whole style record carries font size as
integer px, so this is not a one-line constant change but a question about
sub-pixel font sizes in the style model. Do not "fix" it by nudging the
constant: that would trade this page's error for every other page's.

## Not to be confused with

`doc/08_tracking/bug/web_layout_vertical_drift_accumulates_16px_per_construct_2026-09-14.md`
(fixed round 15) — that was vertical and touched `html` only. `tab-bar`'s 7/7
did not move under it, as expected.

## 2026-11-13 triage (UI batch B, Linux aarch64, release/1.0.0 @ 35144b7f5e93): LIVE, blocked on this host

Still live at source: `FORM_CONTROL_UA_FONT_SIZE_PX: i32 = 13`
(`simple_web_html_layout_renderer_declarations.spl:1331`, applied at
`:1512` and `:1536`), and the style record still carries font size as
integer px. Nothing in `browser_engine/` stores a fractional font size.

Not fixed in this lane, for two reasons:

- The fix is the sub-pixel font-size change to the style model this doc
  describes, not a constant change. This doc forbids nudging the constant.
- The acceptance oracle is the Chrome geometry differ. This host has no
  Chrome, Chromium or Electron (`which` finds none), so a style-model change
  could not be shown to move `tab-bar` from 7/7 mismatches without moving the
  other catalog pages. Landing it unmeasured would be unverified evidence.

Grant: a host with Chrome for the catalog differ. Row stays open.


---

## 2026-11-13 addendum — P3 gpu lane p3-gpu-20261113 (work/p3-gpu-20261113, base 6f4cb189867)

**Verdict: OPEN, characterised-not-fixed stands — the fix is a sub-pixel font
size in the style model (design-level), not a constant nudge, and this doc
explicitly forbids the nudge.** Fresh read at this tip:
`FORM_CONTROL_UA_FONT_SIZE_PX` is still an integer constant in
`src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_declarations.spl`
and `Style.font_size` is still `i32`, so the 13.3333px UA form-control size is
still truncated before text advance measurement and the tab-bar 1-2px
horizontal drift signature persists by construction. Carrying fractional px
through the style record + text measurement is a reviewed design change (it
touches every page's layout), outside a 20-minute P3 box; not attempted. Owner
decision this doc requests (twin-budget style: pick the semantic, land it with
Chrome-oracle fixtures) remains the unblock.


---
## 2026-11-13 triage — lane live-p3-l6 (Windows host, seed bin/simple.exe, base f790f7f266e)

Concur: `FORM_CONTROL_UA_FONT_SIZE_PX` is still the integer constant 13 and
`Style.font_size` is still `i32`; the fix is the sub-pixel style-model change
this doc describes (and it forbids the constant nudge). The Chrome geometry
differ oracle does not exist on this host, so a style-model change could not be
verified here. No in-lane change.

## 2026-12-03 re-triage (lane css1, release/1.0.0) — narrowed, NOT fixed

- The fractional style model exists now: `Style.font_size_milli` is carried by
  the form-control UA branches (`FORM_CONTROL_UA_FONT_SIZE_MILLI = 13333`), and
  text metrics use `resolve_font_metrics_with_language_milli`, which keeps
  `width_milli`. The "integer px only" claim above is stale.
- Chrome oracle (Edge headless `--dump-dom`, `button{font-family:Arial}`,
  `font-size:13.3333px`, flex row): Docs w=46.375. At 13px Chrome gives 45.625.
- Simple, same markup + `button{font-family:Arial}`: Docs w=45. The other six
  buttons match Chrome after rounding. Repro:
  `test/01_unit/browser_engine/button_flex_row_ua_font_width_chrome159_spec.spl`
  (red: `expected 52,45,64,51,43,62,49 to equal 52,46,64,51,43,62,49`).
- Remaining gap is ~1.4 px between the text run width and the button's box
  width. Not yet traced to a line; candidates are the shrink-to-fit inline-block
  content width (integer `resolved_font_width` vs `resolved_font_width_milli`)
  and per-glyph advance rounding in `resolve_font_metrics_with_language_milli`.

## 2026-12-11 implementation candidate (work/subsystem5-tab-fractional-font-20261211) — verification pending

Static tracing isolated the remaining loss to the control-label measurement
helpers, not the fractional style record or `resolve_font_metrics_with_language_milli`.
At device scale 1, `form_control_label_width_px` and
`_measure_control_label_width_milli` still measured an oversampled integer-size
run and scaled its rounded advances back. The inline-button path already used
exact fractional advances plus a LayoutUnit ceiling; the flex path did not.

The candidate changes both helpers to consume the existing exact milli-px
resolver at device scale 1, including letter/word spacing, while retaining the
old measurement as a fallback and leaving device-scale sizing unchanged. No
public interface or UA font-size constant changes. The existing
`button_label_width_chrome159_spec.spl` gains seven 13.3333px Arial `Docs`
buttons: Chrome gives each width 46.375px and left edges 0, 46.375, 92.75,
139.125, 185.5, 231.875, 278.25; the assertion checks their snapped widths and
positions. The previous source produced a 45px `Docs` button.

Review follow-up: LayoutUnit ceiling now prefers `metrics.width_q20`, summing q20
for word-by-word labels and converting CSS spacing to q20 before the single
ceil; milli-px remains only the fallback when q20 is unavailable. The regression
also covers 16px DejaVu Sans Mono `button` (3699/64px), whose 57.798 (corrected 2026-12-13: exact 57.797, see below) milli-px
approximation must not ceil to 3700/64. Test expectations explicitly use the
geometry API's `boxes.bw` snapped-edge/paint semantics, not the canonical
differ's separate `Math.round(rect.width)` semantics.

No Simple process or build was run in this lane because local Simple execution
belongs to another agent. `git diff --check` passes; runtime verification is
still required, so the bug remains **OPEN** and no fixed/verified result is
claimed here.

## 2026-12-13 runtime verification of the merged candidate (PR #16193, merge 426e555b023)

`test/01_unit/browser_engine/button_label_width_chrome159_spec.spl` executed on
`release/1.0.0` @ `68b0ff10d0e`, Windows x86_64, `--mode=interpreter`, under a
16384 MiB Job Object cap (peak 1804 MiB). Binary (Rust seed):
`src/compiler_rust/target/bootstrap/simple.exe` sha256 `f9e2a738355c…6273`.

- First run: 6/6 PASS, 1 skipped (no DejaVu Sans Mono on Windows). The
  fractional Arial `Docs` row matches Chrome's paint edges
  `0,46 46,47 93,46 139,47 186,46 232,46 278,47`.
- With `DejaVuSansMono.ttf` from `fonts-dejavu-core` 2.37-8 (sha256
  `c805f943…4d88`) at the spec's path: the mono test failed only on its first
  assertion, `width_milli` 57797 vs the expected 57798. The run is exactly
  3699/64 = 57.796875 px, so 57797 is the correctly rounded total (six
  per-glyph roundings would give 6 x 9633 = 57798); the resolver rounds the
  total. Expectation corrected.
- After the correction: **7/7 PASS** — including `width_q20` 60604416 and the
  q20 paint-edge oracle `12,73 85,74` (the milli ceiling would give 86).

## 2026-12-13 canonical catalog differ vs Chrome 159 — tab-bar 0 mismatched

Tree: `release/1.0.0` @ `ad32f37bb7e` (contains fix merge `426e555b023`),
Windows x86_64. Chrome: `C:/Program Files/Google/Chrome/Application/chrome.exe`
(the binary `check-chrome-layout-geometry-diff.shs --print-chrome` selects),
file ProductVersion `159.0.8154.58`. Simple side: Rust seed
`src/compiler_rust/target/bootstrap/simple.exe` (sha256 `f9e2a738355ca9ee…`),
the script's pinned env (`SIMPLE_EXECUTION_MODE=interpreter`,
`SIMPLE_TIMEOUT_SECONDS=0`, `SIMPLE_WEB_RENDER_BUDGET_MS=1800000`), under a
10240 MiB Job Object cap (peak ~1009 MiB).

Lane: Chrome rows harvested through the script
(`SIMPLE_BIN=/bin/true sh scripts/check/check-chrome-layout-geometry-diff.shs --harvest examples/06_io/ui/web_catalog/tab-bar.html build/chrome_layout_geometry_diff/tab-bar.geom.txt`);
the Simple side then run directly with the script's own arguments
(`simple run src/app/ui/chrome_showcase/layout_geometry_diff.spl diff <tab-bar.html> <tab-bar.geom.txt> <out> W 760`)
so the seed could stay under the Job cap. Differ selftest 12/12 PASS.

- `W=900` (script default): `PASS — 10 element(s) compared, 3 mismatched`
  — the only root is `path: body block-flow dw=16` (main, nav inherited);
  **0 `flex-item` rows** (was 7/7). Chrome reports `body` 884 wide at
  `--window-size=900`: Windows `--headless=new` here reserves 16 px of the
  window, so this is a harness viewport artifact, not this bug.
- `W=884` (Chrome's actual layout viewport): `PASS — 10 element(s)
  compared, 0 mismatched` (root 0, inherited 0, missing 0/0).
- Exact Simple boxes at 884 (`simple-geom`) vs Chrome (x, w):
  `0/0/0` 48,74 = 48,74; `0/0/1` 130,54 = 130,54; `0/0/2` 192,89 = 192,89;
  `0/0/3` 289,79 vs 289,80; `0/0/4` 376,109 vs 377,108; `0/0/5` 493,77 =
  493,77; `0/0/6` 578,73 = 578,73. The two ±1 values are integer rounding of
  fractional edges and do not accumulate (`0/0/5`/`0/0/6` x exact); before
  the fix `dx` reached 10 at `0/0/6`.

Not covered by this run: the 16px DejaVu Sans Mono `button` case
(`width_milli` 57797 = 3699/64 px) lives in
`test/01_unit/browser_engine/button_label_width_chrome159_spec.spl`, not in
`tab-bar.html`, and Windows has no DejaVu Sans Mono for Chrome to resolve. It
remains spec-verified only (7/7 above). Only `tab-bar` was run, not all
eight catalog pages.
