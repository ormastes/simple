# Web text at device scale 2 and 3 is light-hinted LCD; Chrome draws it unhinted

- **Id:** lcd_text_hinted_at_dpr2_dpr3_2026-12-05
- **Severity:** P3. Every text run at DPR 2 or 3 whose device size is 48 px
  or less is off Chrome by up to 239 levels on its top rows. The catalog gate
  runs 1x and 4x only, so nothing measures it.
- **Status:** open (web text raster, `src/lib/common/encoding/sfnt_glyf.spl`
  `_glyph_outline` and `src/lib/nogc_sync_mut/text_layout/font_renderer.spl`).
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

## Fix direction (not done)

Give the LCD outline an unhinted mode: the 26.6 size on both axes, like the
`gray_frac` branch. Select it when the device scale is above 1, as
`page_canvas_replay.spl` does for canvas (`set_text_light_hint(k == 1)`).
The text renderer then needs the device scale, which it does not take
today. Add a DPR 2 / 3 Chrome pin for label glyphs with the fix, and a
2x/3x catalog lane if it is wanted, since nothing ratchets these scales now.
