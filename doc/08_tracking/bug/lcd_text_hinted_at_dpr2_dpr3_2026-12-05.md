# Web text at device scale 2 and 3 is light-hinted LCD; Chrome draws it unhinted

- **Id:** lcd_text_hinted_at_dpr2_dpr3_2026-12-05
- **Severity:** P3. Every text run at DPR 2 or 3 whose device size is 48 px
  or less is off Chrome by up to 239 levels on its top rows. The catalog gate
  runs 1x and 4x only, so nothing measures it.
- **Status:** FIXED (2026-12-08) — web text above DSF 1 uses unhinted LCD outlines (`sfnt_lcd_glyph_outline_unhinted` in `src/lib/common/encoding/sfnt_glyf.spl`, `text-hinting: none` in `src/lib/common/ui/draw_ir_device_scale.spl`, `FontRenderer.set_lcd_hinting` in `src/lib/nogc_sync_mut/text_layout/font_renderer.spl`).
- **Observed:** 2026-12-05, Rust seed `4782e31b6ea` (vulkan,cuda), base
  `2a8dd4e8307` (release/1.0.0), branch `work/render-button-dpr-probe-20261205`.

## Repro

Page (300 x 160 CSS px): absolute `<button>Alpha</button>` at (99, 20),
`<button>B</button>` at (20, 60), `<input type=submit value=Go>` at (150, 60),
and `<div>x</div>` at (5, 120). Chrome for Testing 159.0.8154.6 aarch64,
`--headless=new --disable-gpu --hide-scrollbars
--disable-prefer-compositing-to-lcd-text --force-device-scale-factor=k`
against `examples/06_io/ui/web_render_page_ppm.spl` with
`PAGE_DEVICE_SCALE=k`, cpu_simd. Px over tolerance 8:

| k | Alpha label | B label | Go label | `x` | frames |
|---|-------------|---------|----------|-----|--------|
| 1 | 0 | 0 | 0 | 0 | 0 |
| 2 | 255 | 81 | 206 | 80 | 0 |
| 3 | 515 | 93 | 263 | 27 | 0 |
| 4 | 0 | 0 | 0 | 0 | 0 |

The `x` (Times, 32 device px at 2x) shows it most plainly. Its bottom rows
match Chrome cell for cell, while its x-height row does not. Chrome draws
row 254 at partial coverage (R 55) and Simple draws it full (R 0), so
Simple's x-height is snapped to the pixel grid. Chrome's text is LCD
(R != B) at both 2x and 3x, and Simple's is too.

## Cause

Chrome on Linux turns subpixel positioning on above DSF 1 and then drops
hinting (gfx `font_render_params_linux.cc`). It is already recorded for
canvas text in `rendering_parity/skill.md`, where `text_light_hint` is set
only at k = 1. Page text has no such switch. `_gray_applies` sends a glyph
above `FONT_LCD_MAX_SIZE_PX` (48, Skia's `SK_MAX_SIZE_FOR_LCDTEXT`) to the
unhinted gray outline, which is why 4x (64 px) matches. A glyph of 48 px or
less takes `sfnt_lcd_glyph_outline`, and that function always runs the
light autohinter. So 2x (32 px) and 3x (48 px) are hinted, and Chrome's
glyphs at those sizes are not.

## Probes (throwaway edits to `_glyph_outline`, reverted)

Px over tolerance 8 on the repro page (frames stay 0 in every probe):

| probe | 2x Alpha | 2x B | 2x Go | 2x `x` | 3x Alpha | 3x B | 3x Go | 3x `x` |
|-------|----------|------|-------|--------|----------|------|-------|--------|
| base (hinted LCD) | 255 | 81 | 206 | 80 | 515 | 93 | 263 | 27 |
| hinting off only | 452 | 126 | 338 | 117 | 567 | 183 | 457 | 260 |
| hinting off + baseline-anchored frame | 208 | 66 | 125 | 0 | 28 | 5 | 7 | 1 |

Turning hinting off alone makes things worse. The LCD frame then hangs from
the unhinted ink top, so the glyph lands about 0.2 px above the baseline.
This is the drift `_SFNT_GRAY_BASELINE_ANCHOR_MIN_PX` corrects for gray
glyphs. Turning hinting off and also anchoring the frame on the baseline
(`_gray_frame` at the anchor size) brings the 16 px Times `x` to 0 px at 2x,
and the 3x labels to between 5 and 28 px. That confirms the cause.

The residual 2x label error (13.33 px Arial is 26.67 device px) fits the
LCD outline's y scale, which still uses the whole-px size. Chrome's
unhinted glyph uses the 26.6 size on both axes. This part is not verified.

## Fix direction (not done)

Give the LCD outline an unhinted mode with three parts:

- the light autohint skipped;
- the frame anchored on the baseline;
- the 26.6 size on both axes, like the `gray_frac` branch.

Select it only when the device scale is above 1. The probes above applied
it at every scale, which would break 1x. `page_canvas_replay.spl` makes the
same choice for canvas with `set_text_light_hint(k == 1)`.

The text renderer needs the device scale for this, and it does not take one
today. Add a DPR 2 / 3 Chrome pin for label glyphs with the fix. Add a 2x/3x
catalog lane too if it is wanted, since nothing ratchets these scales now.

## Resolution 2026-12-08 (ARM64 Linux, lane a3-2)

- **Fix landed in commits:**
  - `7afb393b882` (`fix(web-render): LCD text above device scale 1 is unhinted, as in Chrome`): added `sfnt_lcd_glyph_outline_unhinted` (unhinted outline at 26.6 size on both axes, baseline-framed, `slo_ft26`), tagged `k > 1` text commands `text-hinting: none` in `draw_ir_device_scale.spl`, wired `Engine2D.set_lcd_hinting` -> `FontRenderer.set_lcd_hinting` with mode-keyed caches (`_lcd_hint_tag`).
  - `343b11e4571` (`fix(web-render): authored f32 font size at device scale; LCD last-advance phases`).
- **Verified on ARM64 Linux (`thor`, HEAD `4892c7549c3`, seed `f900ca27a8`):**
  - Reproducer: `test/01_unit/browser_engine/lcd_text_unhinted_above_dsf1_chrome159_spec.spl` -> `8 total, 8 passed, 0 failed` (default mode, 53s; timed out at 55s in `--mode=interpreter`).
  - Prevention: `test/01_unit/lib/nogc_sync_mut/text_layout/font_renderer_lcd_hinting_mode_spec.spl --mode=interpreter` -> `1 total, 1 passed, 0 failed` (`/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf` present on host).
- **Close evidence:** `close_evidence reproducer=test/01_unit/browser_engine/lcd_text_unhinted_above_dsf1_chrome159_spec.spl prevention=test/01_unit/lib/nogc_sync_mut/text_layout/font_renderer_lcd_hinting_mode_spec.spl`
