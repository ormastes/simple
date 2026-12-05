# Form-control labels at device scale 3 use a 26.6 size one step short of Chrome's

- **Id:** ua_control_font_size_milli_3x_2026-12-05
- **Severity:** P3. Every form-control label in the UA control font at DPR 3
  is rasterised at 2559/64 px (39.984) where Chrome uses 2560/64 (40.0).
  This leaves about 100 px over tolerance 8 on the repro page below. The
  catalog gate runs 1x and 4x only, so nothing measures it.
- **Status:** fixed 2026-12-05 for the UA control font (see Fix below). An
  authored `font-size:13.333333px` is still open, tracked in
  `authored_font_size_sub_milli_3x_2026-12-05.md`: Chrome draws it at 40.0 px
  at 3x, while Simple still uses 39.999 (51 px on its label). Text sizes are
  `font-size-milli` in
  `simple_web_html_layout_renderer_paint_draw_ir.spl`. The device scaling is
  `_dir_scale_style_prop` in `src/lib/common/ui/draw_ir_device_scale.spl`,
  and the 26.6 key is `sfnt_font_cache_key_size_26_6`.
- **Observed:** 2026-12-05, Rust seed `4782e31b6ea` (vulkan,cuda), branch
  `work/render-lcd-dpr23-hint-20261205`, with the DPR 2/3 unhinted-LCD fix
  applied.

## Repro

The page is the `button_frame_dpr2_dpr3` page: absolute `<button>Alpha</button>`,
`<button>B</button>`, `<input type=submit value=Go>` and `<div>x</div>`. The
Chrome reference is Chrome for Testing 159.0.8154.6, run with
`--headless=new --disable-gpu --hide-scrollbars
--disable-prefer-compositing-to-lcd-text --force-device-scale-factor=3`.
Simple runs `web_render_page_ppm.spl` with `PAGE_DEVICE_SCALE=3`, cpu_simd.
Px over tolerance 8:

| label | Alpha | B | Go | `x` (16 px Times) |
|-------|-------|---|----|-------------------|
| 3x | 51 | 8 | 50 | 0 |
| 3x, probe: device size 40.000 | 0 | 0 | 0 | 0 |

## Cause

The UA control font is 13.333333 px (40/3). Simple stores it as
`font_size_milli` 13333 (`FORM_CONTROL_UA_FONT_SIZE_MILLI`). The device
step multiplies the milli value by k, so 3x gives 39999. Its font-cache
key is `trunc(f32(39.999) * 100)` = 3999, so the 26.6 size is 2559.

With zoom-for-DSF, Chrome multiplies the float size instead:
13.333333f x 3 = 40.0f. Its key is 4000 and its 26.6 size is 2560. At 2x
and 4x the two routes agree (2666 -> 1706 and 5333 -> 3413), so only 3x
shows the error.

A remainder rule (milli % 1000 == 999 -> +1) is wrong. Chrome draws an
authored `font-size:13.333px` button 303 px differently from the UA one at
3x (both captured on one page), and the authored value also stores as 13333.
The fix has to carry the exact UA size (40/3) to the device-scale step,
for example a higher-precision size prop for the UA control font. It must
not snap milli values.

## Fix (2026-12-05)

The UA size now travels as an exact rational. `Style.font_size_thirds` is
40, meaning 40/3 px. It sits beside `font_size_milli` 13333 and is set by
the input/select/textarea and button UA defaults. Inheritance carries it
the same way it carries the milli value.

Two things clear it:

- An authored non-inherit `font-size`, or a `font` shorthand with a size
  (`_authored_font_size_thirds`). `inherit` takes the parent's value.
- A whole-px or milli size that no longer equals 40/3
  (`font_size_thirds_of`).

Label commands emit Draw IR `font-size-thirds` next to `font-size-milli`.
`_dir_scale_style` then takes the device milli as floor(40000k/3), giving
13333, 26666, 40000 and 53333. 1x and 2x keep their milli values (13333,
26666). 4x moves from 53332 to 53333, which has the same 26.6 size (3413),
so its pixels are unchanged, but only with the phase-cell key fix below.
At 3x the size is 40.0 px (26.6 size 2560), as in Chrome. The prop is
stripped after scaling. An authored `13.333px` carries no thirds, so it
stays 39.999 at 3x.

Measured with seed `4782e31b6ea`, px over tolerance 8, against Chrome at 3x:

| page / label | before | after |
|--------------|--------|-------|
| button_frame_dpr2_dpr3 (Alpha + B + Go) | 109 | 0 |
| UA `Alpha` on the size page | 51 | 0 |
| authored `13.333px` `Alpha` | 0 | 0 (51 with a milli snap) |
| authored `13.333333px` `Alpha` (open) | 51 | 51 |
| text `<input>` / `<select>` / `<textarea>` labels | 51 each | 0 each |
| button with `13.333px` from a `<style>` rule | 0 | 0 |

The control page also has 7 px per control on frame corners. They are the
same before and after the change and are not text.
A second, latent bug surfaced. At 4x the UA label is 53333 milli and an
authored 13.333px one is 53332, so they share one 26.6 size (3413). The
`_lcd_phase_glyphs` key in `font_renderer.spl` `_lcd_apply_pen_phases` held
the 26.6 size but not the atlas cell index. The second size therefore got
the first size's cell, never placed it, and fell back to whole-px glyphs:
760 px per authored label, and the 4x page was no longer byte-identical.
The fix adds the cell index to the key. Before this change, any two
authored sizes 1 to 3 milli apart on one page (13.333px and 13.334px) hit
the same bug.

Pinned by `test/01_unit/browser_engine/ua_control_font_exact_third_dsf3_chrome159_spec.spl`.
On base 554ddc875a7, AC-1 and AC-2 fail. With only the thirds change, AC-3
(the 4x cell) fails. With both, 3 of 3 pass.
