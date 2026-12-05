# Plan + Status: Simple Web Render — Chrome 159 CSS Parity Wave (`release/1.0.0`)

- **Updated:** 2026-11-29
- **Target branch:** `release/1.0.0` (every lane lands by PR, Opus review before merge)
- **Truth source:** Chrome 159 (`chromium_headless_shell-1255`, local), compared at k=1 and k=4
  (>=300 dpi, same font on both sides)
- **Wiki:** `doc/00_llm_process/feature_expert/web_render_css_parity/skill.md`
- **Bug shards:** `doc/08_tracking/bug/db/web_render_*.sdn` (status after a fix:
  `fix-implemented-verification-pending`)

## Lane Protocol

1. Fresh worktree from `origin/release/1.0.0`, branch `work/webrender-<topic>-<date>`.
2. TDD: a Chrome-measured spec at k=1 and k=4, committed red on base, then the fix.
3. Gates, lane against a fresh base: the 4 mandatory specs, the topic glob specs,
   the parity matrix (must not rise), 1x/4x catalog rows (only go down), and
   interpreter dispatch counts (within 2%).
4. An independent Opus reviewer probes base vs lane. LAND, or FIX items go back to the author.
5. Serial landing queue: squash onto origin, PR, required checks, merge, delete the branch.

## Current Gate Numbers

| Gate | Value |
|---|---|
| Parity matrix mismatching cells | 66 (was 73 at the start of 2026-11-29) |
| 1x catalog worst row | 0.09 |
| 4x catalog worst row | 0.04 |
| 1x forms-media catalog row | 0.03 (lowered from 0.04) |

## Landed (2026-11-28 .. 2026-11-29)

| PR | Lane |
|---|---|
| #12441 | negative lengths keep their sign (text-indent, outline-offset, start insets) |
| #12443 | text above 512 device px (2048 cap, atlas tile fallback) |
| #12445 | percent width on button and input buttons |
| #12446 | units and calc for text-indent, outline-offset, logical insets |
| #12450 | one 2048px font cap; linear tile staging; text background = ascent+descent |
| #12453 | percent insets against the containing block; right:auto |
| #12457 | abs-pos containing block = nearest positioned ancestor's padding box |
| #12468 | relative percent insets; definite-height rule |
| #12472 | end-anchored RTL lines start at Chrome's LayoutUnit pen |
| #12478 | abs/fixed boxes clipped by their containing-block chain |
| #12480 | aligned LTR/RTL pen phase; indent fraction counted once |
| #12485 | a transformed ancestor is the containing block for fixed boxes |
| #12494 | LCD run end ink column; letter/word-spacing on aligned lines |
| #12497 | form control px width/max-width; flex input+button follower; huge-font button label |
| #12499 | class transform/contain style-cache copy; inline-inset translate fold; static fold; leading-dot `.1em` / `line-height:.5`; fixed `%` in transform |

Earlier on 2026-11-28: CSS comments + fractional svg gate, float paint order,
negative z-index, bug-db dedupe, button/input label cluster, Vulkan damage-plan port.

## In Flight

| Lane | State |
|---|---|
| `work/webrender-rtl-align-start-20261129` | HTML `dir` attribute sets `direction`; review FIX items done; landing |
| `work/webrender-p3-form-followups-20261129` | submit label row at k=4, padding-floored label x, `<input value=x>` label, sized `<button>` centring, overflow label start-align; in Opus review |
| `work/webrender-p3-layout-followups-20261129` | fixed `height:%` in an auto/% transformed box; `scale`/`rotate` no longer compound; in Opus review |

## Open (next lanes)

| Area | Item |
|---|---|
| text | cedilla (`ç`) hint differs from Chrome: dump the hinter segments of the flattened composite |
| text | `dir=auto` (direction from content) |
| text | lone `&nbsp;` line has zero height: `trim()` strips U+00A0; an ASCII trim then paints `.notdef` (in-development spec held) |
| text | caret / selection / hit-test still use the whole-px anchor |
| forms | flex `flex:1` grow share rounds to whole px at k=4 (1164 vs 1163) |
| forms | input-button `x`/`Go` labels at k=4 ink 1 device px left (glyph placement) |
| forms | stretched `<button>` labels in flex rows sit 2 rows high at k=4 |
| layout | `scale:1.5` parsed as unscaled (`parse_scale_pct` reads integers only) |
| layout | fixed `height:%` with children inside a transformed box |
| layout | multi-column auto grid % basis; abs scroll chain |
| GPU | Vulkan `present_damage_plan` orphaned specs (P2, owner decision) |
| tools | RenderDoc and Electron absent on this host; stage2 Vulkan init untestable here |
| perf | af_latin wall-clock A/B owed |

Pre-existing failures carried by every lane, not caused by this wave:
`simple_web_renderer_spec` 121/123, overlay inline parity v07/v11,
`web_draw_ir_engine_reuse_spec` (flaky), `float_paint_stacking` 1/3.
