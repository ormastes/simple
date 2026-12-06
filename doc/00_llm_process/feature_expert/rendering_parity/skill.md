# Feature Expert — Rendering parity (comparator, adapters, retained diagnostics)

## Role

Own process knowledge for proving that two rendering lanes (Chrome reference,
Simple CPU/SIMD/GPU, Simple Web) produce the same pixels. Every verdict comes
from one exact comparator; adapters only canonicalize a backend's output.

## Pipeline Links

- Comparator and contracts: `src/lib/common/ui/rendering_parity.spl`
- Specs: `test/01_unit/lib/common/ui/rendering_parity/`
- Engine2D adapter: `src/lib/gc_async_mut/gpu/engine2d/rendering_parity_adapter.spl`
- Simple Web adapter: `src/lib/gc_async_mut/gpu/browser_engine/rendering_parity_adapter.spl`
- Retained mismatch diagnostics: `src/app/test/chrome_component_renderer_parity/diagnostics.spl`
  (spec `test/01_unit/app/test/chrome_component_renderer_parity/diagnostics_spec.spl`)

## Comparator (`common.ui.rendering_parity`)

1. Pixels are straight RGBA8, top-left origin, sRGB. `pixel_format_descriptor`,
   `argb_u32_to_straight_rgba8` and `byte_pixels_to_straight_rgba8` convert
   ARGB words / BGRA / premultiplied / bottom-left input; stride is validated.
2. `compare_rgba8_with_policy` accepts the `exact` policy only. Channel
   tolerance is legal solely via `compare_rgba8_for_fixture`, where the policy id
   (`fixture:<id>`) and bounds must equal what the `RenderingFixture` declares
   (`rendering_fixture_with_tolerance`). Never invent a tolerance in a caller.
3. `compare_rgba8_with_policy_and_diagnostics` /
   `compare_rgba8_for_fixture_with_diagnostics` attach evidence paths and a
   reproduction command to `RenderComparison.diagnostic` (mismatch count,
   bounding box, max channel delta); empty paths are an error.
4. A blank actual against a non-blank expected is its own failure
   (`rgba8_is_blank`, `rgba8_has_visible_diversity`).
5. Stage records (`rendering_stage_record_v1`) must be in stage order
   (`rendering_stage_records_valid_order`); `compare_rendering_stages` reports the
   first divergent stage.
6. `backend_evidence_v1` carries truthful physical-GPU / software / CPU-fallback /
   simulated flags; `backend_evidence_distinct_execution` rejects two rows that
   share one execution.
7. `CanonicalRenderOutput` (field `rgba8`) is built by `canonical_render_output`
   (no stages, `not_run` evidence) or `canonical_render_output_v1`, which also
   requires ordered stage records, evidence matching case/backend/size and a
   non-empty source artifact. Checksum is `stable_bytes_checksum` over the bytes.

## Adapters

- Engine2D: `engine2d_rendering_parity_backend_name` maps manifest rows
  (`simple_cpu`->cpu, `simple_simd`->cpu_simd, `simple_gpu`->a physical API; a GPU
  row never silently maps to CPU). `..._canonicalize` converts the readback,
  `..._evidence` builds truthful evidence, `..._not_run` records an unsupported
  lane, and `..._execute_composition` renders a DrawIr composition and appends
  the raster stage. The CPU raster is straight alpha (`ENGINE2D_CPU_ALPHA_MODE`).
- Simple Web: `simple_web_rendering_parity_stage_records`, `..._render_rgba8`
  and `..._check` render an HTML fixture on the software browser renderer and
  compare with the exact comparator.

## Packed composition owner (DrawIr v3)

Compositions flow as `DrawIrComposition` through the packed DrawIr v3 owner
(`src/lib/common/ui/draw_ir_v3.spl`, backend access in
`draw_ir_v3_backend_access.spl`, v2 bridge in `draw_ir_v2_to_v3.spl`). v3 is
frozen/read-only for parity lanes: adapters consume it, they do not extend it.

## Retained diagnostics (Chrome component lane)

On a mismatch `write_parity_mismatch_artifacts` writes
`<root>/<fixture>/{expected,actual,diff}.rgba8` (diff = absolute per-byte
difference) and `summary.sdn` (box, delta, converter `id@version`, checksums,
repro command). `validate_parity_mismatch_artifacts` re-derives everything and
fails closed on any changed byte or receipt. Fixture/row ids with path
separators or `..` and equal comparisons are rejected without publishing.

## Gotchas

- Run specs with `bin/simple test --no-session-daemon <spec>`; non-`pub` fns of
  `rendering_parity.spl` make the JIT demote to the interpreter (results still
  real).
- The rest of `app.test.chrome_component_renderer_parity` (runner, manifest,
  cache, report, ...) is still missing; sibling specs there do not run yet.
- html catalog at 1x vs Chrome GPU (2026-11-30): Simple cpu_simd now equals
  Chrome no-GPU within tol 8 (2 px). Of the 186 px left vs Chrome GPU, 59
  (rounded corners, shadow, list bullet) also differ between Chrome GPU and
  no-GPU. The other 127 are Simple's: LCD stem pixels one LCD16 step (7
  levels) from Chrome CPU, where Chrome CPU is only 3-5 off GPU. Cause not
  located yet (preblend for non-black text vs raster at that glyph/phase).
- Native symbols that Chrome draws as Skia paths (the select chevron, the
  check mark, the media icons) must go through SkStroke + the AAA fill port
  (`sfnt_aaa_fill_path_coverage`), not an exact-area strip: Skia's ramp is
  left/right asymmetric. The k>1 select chevron is NativeThemeBase's 2 device
  px stroke of (0,-2k)->(4k,2k)->(8k,-2k), miter join, butt caps
  (`_fcc_stroke2_path`); a linked Skia probe reproduces Chrome's block with
  zero difference (select_chevron_stroke_aaa_4x_chrome159_spec).
- To tell a raster difference from a geometry one, link a probe against
  `/home/yoon/skia-n2/skia/out/simple-upstream-ganesh-vulkan/libskia.a`
  (clang++ -I that tree, -lpthread -ldl) and draw the same path. Chrome 159's
  AAA source differs from that tree only in clamps and `isKnownToBeConvex`.
- Chrome CPU raster is TILED: a path crossing a tile seam is drawn twice,
  each copy clipped to its tile, and SkEdgeClipper's re-derived edge moves the
  AA ramp by up to 0.07 px. Fitted with the Skia probe on forms-media 4x:
  upper copy clipped at device y 1526, lower copy at 1524, shown from 1526
  (0 px over tol 8; consistent with 256 px cc tiles and a 1-texel border,
  not confirmed in cc source). forms-media 4x: the disclosure triangle's lower
  edge crosses the seam at device y 1526 and keeps 5 px over tol 8; the same
  triangle away from a seam matches Skia exactly. Do not tune the triangle to
  it; the triangle now goes through the ported per-tile clipped fill (see
  `engine2d_path_fill_tiled_coverage` below).
- A glyph quad crossing the surface edge must be clipped before the LCD
  composite: an off-surface readback is 0x00000000 and reads as translucent
  (engine_lcd_text_surface_edge_spec). The Vulkan font kernel
  (`shaders/font_atlas_batch.comp`, quad-level gate) still drops such quads to
  gray.
- Gray glyphs (k=4 body text, 64 device px, above the LCD cutoff) must take
  their quarter phase from whole font-unit pens, not milli pens: a unit is
  31.25 milli there, so a pen on an exact quarter tie (`e` of
  `<code>button</code> values`, 526.375 device px) read 526.374... and rounded
  DOWN where Chrome (SkFixed + 1/8, floor) rounds up
  (`font_renderer.spl` `_lcd_apply_pen_phases`, `gray_units`;
  gray_glyph_unit_pen_tie_k4_chrome159_spec). 2026-12-04, seed f43f68c218e,
  catalog 4x px: forms-media 4085 -> 2025, overview 581 -> 270, others and
  all of 1x identical; Chrome-GPU column overview 695 -> 383, forms-media
  4021 -> 1963 (vs 2026-12-03 GPU frames: no X display here for a fresh GPU
  leg). Remaining forms-media 4x clusters (2025 px): checkbox/radio
  edge AA and checkmark geometry (387 px; fixed 2026-12-04, see the
  checkbox / radio bullet below), the `Exercise controls`
  white-on-#4f46e5 label (986 px, same pen; fixed by the A8 preblend below:
  Simple was LIGHTER than Chrome there, not heavier), other text.
- Gray (A8) glyphs take Skia's SkMaskGamma preblend, chosen by the text
  colour's luminance (`engine2d_gray_preblend`, `lcd_s32_tables.spl`; spec
  gray_glyph_light_text_preblend_k4_chrome159_spec). Skia source
  (`~/skia-n2/skia/src/core/SkScalerContext.cpp`): MakeRecAndEffects stores
  CanonicalColor(paint) (3 bits/channel); PreprocessRec makes it gray
  `(54r + 183g + 19b) >> 8` for kA8; the mask goes through
  `applyLUTToA8Mask(mask, fPreBlend.fG)`, the same tables (gamma 76/64,
  contrast 51/255) as LCD. White text is lifted (coverage^(64/76)); table 0
  (dark) is near identity, but still moved high-coverage dark pixels 4-5
  levels toward Chrome. A mask filter (blurred text-shadow) ignores the
  preblend (`Engine2D.set_gray_preblend(false)` in draw_ir_adv). 2026-12-04,
  seed f43f68c218e, catalog 4x px over tol 8 (base -> head): overview 270 ->
  263, html 933 -> 230, css-layout 1372 -> 471, css-paint 614 -> 588,
  forms-media 2025 -> 1025, animation 539 -> 488, evidence 61 -> 57, tab-bar
  1116 -> 518; 1x identical; Chrome-GPU column (2026-12-03 frames) also
  dropped on all 8 (e.g. forms-media 1963 -> 913, tab-bar 1048 -> 375). Vulkan / CUDA / Metal gray font kernels and the
  common `font_atlas_subrect_pixels` used by GPU fallbacks do not apply it yet.
- Probe trap: a headless window shorter than the browser-UI deficit leaves a
  ~1 CSS px viewport (`--window-size=400,144` captured one blue row); use a
  tall window (400x400) and crop.
- Checkbox / radio at k>1 (`chrome_checkable_spans`, enabled states): Blink
  scales the canvas by the zoom (`ThemePainterDefault::ApplyZoomToRect`) and
  `NativeThemeBase::PaintCheckboxRadioCommon` draws in CSS px: white bg rrect
  inset 0.2, 1 px ring stroke inset 0.5, radius 2 (checkbox) / side/2 (radio);
  checked checkbox = accent rrect + 0.16 x side butt/miter check stroke;
  checked radio = accent dot inset 0.2 x side. Skia fills all of them with AAA
  (current Skia has no supersampling fallback). Two traps: (1) a STROKED
  circle's contours come from SkStroke as quads, each quarter split while the
  quad midpoint is > 1/(4 resScale) local px = 1/4 device px off
  (`strokeCloseEnough`): at r=26 that is 2 quads/quarter, not the fill's
  computeQuadPOW2 count (4) -- using the fill count left Chrome's ring 0.3 px
  heavier on some arcs (radio 136 -> 17 misses with the stroke count,
  `engine2d_oval_fill_aaa_grid_quads`). (2) The check mark through the convex
  AAA walk (`engine2d_convex_poly_fill_aaa_grid`, two convex halves split at
  the join) matches Chrome; exact polygon area was ~10 levels light on every
  edge (62 -> 17 misses). k=1 keeps the measured tables. 2026-12-04, seed
  f43f68c218e, Chrome 159 CPU: checked checkbox 105 -> 17 px off, checked
  radio 282 -> 17, unchecked 79 -> 3 / 144 -> 6
  (checkable_analytic_aa_4x_chrome159_spec). Catalog 4x (rebased on 83de86fea33, after the
  A8 preblend): forms-media 1025 -> 672 px, 1x frame byte-identical (first
  measurement on 080ff912181: 2025 -> 1672, other 7 frames byte-identical);
  Chrome-GPU column forms-media 913 -> 1188 (three-way row raised with a
  note, owner CPU-reference rule). Disabled parts still use the 8x8 supersampled shapes.
  Chrome on this host needs `--no-sandbox` (`CHROME_NO_SANDBOX=1` for the
  gate) or it aborts with "No usable sandbox".
- Diagnosis recipe for a 4x page cluster: tile the diff (64 device px),
  crop chrome|simple|diff panels to PNG (`common.image.png_encode`), then
  bisect with a one-line HTML probe per variant (one row per 24 px line) at
  `--force-device-scale-factor=4`. A whole-glyph outline pair one quarter px
  apart is a pen-phase tie; compute the exact pen in font units to confirm.
- Gray glyph outline points (k>1, per_px 1) must be FreeType's 26.6 points,
  not the exact f32 product: FT_MulFix rounds each stored point to 1/64 px
  (ties away from 0), and FT_Outline_Decompose makes an implied on-curve
  point as (control + control) / 2 in 26.6 (C division, toward 0). Off-grid
  points move chord ends across quarter rows (18/19/20 px bold headings were
  100-190 px a line off; 24 px only through implied midpoints, which round
  the wrong way if you just round them). `SfntGlyfCommand.mid` marks implied
  points; `_aaa_device_points` (`sfnt_glyf.spl`) builds them
  (gray_glyph_ft_26_6_points_k4_chrome159_spec). The LCD lane (per_px 4) is
  untouched; 1x frames stay byte-identical. Probe trick: one bold line per
  size (16 / 18 / 18.72 / 19 / 20 / 24 px) — a size-dependent miss count
  that vanishes where a font unit is a whole 64th points at point quantization.
- The k>1 `disc` list marker is Blink drawOval -> SkScan::AntiFillPath's AAA
  walk (`engine2d_oval_fill_aaa_grid`, alpha = cell - 1), not exact area under
  the flattened polyline (list_disc_marker_aa_4x_chrome159_spec AC-2: 22 px
  -> 1 per 19 px disc). Chrome's disc is left/right asymmetric by up to 10
  levels and the port is symmetric: 1 px left per disc. Discs at 12/13/15/18/
  24/32 px faces are misplaced (whole outline red), a separate gap.
- 2026-12-04 (seed f43f68c218e, base 4165f2dbdf6 with the A8 preblend and
  checkbox AA -> head, catalog 4x px): overview 263 -> 194, html 230 -> 12,
  css-layout 471 -> 70, css-paint 588 -> 333, forms-media 672 -> 222, animation
  488 -> 151, evidence 57 -> 4, tab-bar 518 -> 189; 1x identical. Left on
  html / css-layout: rounded-box edges (the `absolute` badge pill's left end
  34 px, section corners at css-layout y 1472-1536 30 px and html y 1984
  10 px) and 1 px per disc.
- Trap: never revert a source file to measure base while a gate runs in the
  background from the same worktree; `src/lib` is read as source at every
  process start, so pages rendered in that window mix base and head.
- Mid-line pen origins are LayoutUnit sums; milli-px carries drift about half a
  milli per item unless snapped (inline_pen_origin_layout_unit_drift_chrome159_spec).
- Device-scale LayoutUnit (2026-12-04): with `--force-device-scale-factor=k`
  Blink lays out zoomed, so a LayoutUnit is 1/64 DEVICE px = 1/(64k) CSS px.
  Auto table column edges are distributed on that grid
  (`table_column_edge_frac_milli`, 345 px table -> 158.4140625 CSS px, not
  158.40625); a 1/32 device px shift flips quarter-tie glyph phases
  (table_column_edge_device_layout_unit_4x_chrome159_spec). Horizontal margins
  and outline-offset now take that grid too, from the EXACT number: Chrome 159
  truncates the float length toward zero onto 1/(64 k) CSS px (8.484375px stays
  543/64; -8.495px is -543/64; 8.4883px at k=4 is 2173/256). A milli-px parse
  before the floor lost a step. `_css_length_layout_unit_milli` parses
  mantissa/exponent to one double; k comes from `layout_device_scale_set` via
  `css_layout_unit_device_scale_set` (margin_layout_unit_exact_parse_chrome159_spec;
  catalog 1x and 4x byte-identical). calc() margins, text-indent and vertical
  margins still floor milli-px to the CSS grid.
- Media volume icon is the Material `volume_up` SVG path through Skia AAA with
  cubic edges (`sfnt_aaa_fill_path_coverage`, verbs 0 move / 1 line / 3 cubic;
  SkAnalyticCubicEdge forward differencing, Y-extrema chop). Not circles: the
  chord snapping makes it top/bottom asymmetric
  (media_volume_icon_path_aaa_chrome159_spec). Animation 1x went 4 -> 0.
- Video timeline track (4 CSS px, x 16 .. w-16) is an rrect of radius 2 CSS
  px filled by Skia's convex AAA walk, not a stadium with exact x and 8
  sub-rows: at k=4 Chrome's end columns are top/bottom asymmetric (13 31 3e
  4a 48 39 2b 0d down the first column). `_mcc_append_aaa_track` takes
  `engine2d_rrect_fill_aaa_corner_cells` on the whole-device-px box
  (media_controls_paint_chrome159_spec AC-9; AC-6 1x still exact). The audio
  track keeps the stadium: its left end (129.27 CSS px) is not on a whole
  device px. 2026-12-04, seed bec67a7cec4, catalog 4x animation 13 -> 6 px
  (the 6 are the list discs, also on css-paint's 7).
- Gray glyph points use FreeType's SIZE SCALE, not the milli-px size
  (2026-12-05): FT_Set_Char_Size takes the 26.6 size and scales a unit by
  FT_MulFix(u, x_scale), x_scale = FT_DivFix(size26_6, upem) (16.16).
  `x_milli` is the 26.6 size rounded to milli-px, so it drops up to half a
  milli (3413/64 = 53.328125 -> 53.328). At a 13.3333 px label at k=4,
  Liberation Sans `m` control y 1012 became 1686 where FreeType has 1687
  (1012 x 3413 / 2048 = 1686.5, ties away). That moved an arch chord end
  across a quarter-row tie: the tab-bar `Forms`/`Animation` junction pixels
  were up to 37 levels light, and forms-media's input "S" too.
  `SfntLcdOutline.slo_ft_scale` holds x_scale / 2^22, which is exact in f64.
  `sfnt_gray_outline_raster` feeds it to `_aaa_device_points`
  (gray_glyph_ft_scale_26_6_size_k4_chrome159_spec). The frame
  still uses slo_scale, and the LCD lane is unchanged; its light-hinted
  points already equal FreeType's, which was checked for 13.33 px `A`.
  Seed bec67a7cec4, base
  5f73c81b490, px over tol 8: tab-bar 4x 7 -> 0, forms-media 4x 3 -> 0.
  Every 4x catalog page now has max_delta <= 8. 1x is byte-identical.
  Probe: a clang++ program against `libskia.a` + `libfreetype2.a` from the
  same out dir (`-I third_party/externals/freetype/include
  -I third_party/freetype2/include/freetype-no-type1`). FT_Load_Glyph
  (NO_HINTING), FT_Outline_Translate by the quarter phase, decompose into an
  SkPath, then drawPath AA into an A8 bitmap. That matches Chrome's
  junction cells; FT_Outline_Get_Bitmap (ftgrays) does not. Chrome's A8
  glyph is the AAA path fill: its stem top row is a quarter-snapped 0x40,
  where ftgrays gives 0x2c. Moving the two FreeType points down 1/64 px in
  the probe gave Simple's mask cell for cell, which proved the AAA port
  exact before any edit.
- Page LCD text above DSF 1 is UNHINTED (2026-12-05). The rule is the same
  as canvas `text_light_hint`, but page text had no switch. Every LCD glyph
  (48 device px or less) was light-hinted at every scale. Glyphs above 48 px
  were already gray and unhinted, which is why the 4x catalog stayed at 0.
  The fix: `draw_ir_composition_at_device_scale` tags each text command
  `text-hinting: none`. Draw IR then calls `Engine2D.set_lcd_hinting`,
  which forwards to `FontRenderer.set_lcd_hinting` and from there to
  `sfnt_lcd_glyph_outline_unhinted`.
  That outline has three parts, and all three are needed:
  - the 26.6 size on both axes (the gray `gray_frac` route);
  - a baseline-anchored frame;
  - points through FT_MulFix (`slo_ft26`) before the 4x horizontal scale.

  Unhinting alone made things worse (3x Alpha 515 -> 567). Without the
  26.6 points, 2x was still 17 px off.
  Shared glyph caches key the mode as `|u` (`_lcd_hint_tag`), and
  `font_renderer_lcd_hinting_mode_spec` fails without it. Results, px over
  tolerance 8, with the button_frame_dpr2_dpr3 page and seed 4782e31b6ea:
  2x 622 -> 0; 3x 898 -> 109; 1x stays 0. For 10/12 px Arial,
  2x went 506/592 -> 0 and 4x 1285/1088 -> 0
  (lcd_text_unhinted_above_dsf1_chrome159_spec).
  The 3x remainder is the size, not the raster.
  The UA control font is 13333 milli x 3 = 39.999 px, so its 26.6 size is
  2559, while Chrome's float 40.0 gives 2560. Forcing 40.000 takes 3x to 0.
  An authored `13.333px` really is 39.999 in Chrome, though (303 px
  different from the UA label). So only an exact UA size can fix this, never
  a remainder snap (`ua_control_font_size_milli_3x_2026-12-05.md`).
  Fixed 2026-12-05: the UA font carries `Style.font_size_thirds` = 40
  (40/3 px) beside milli 13333. Text commands emit Draw IR
  `font-size-thirds`, and `_dir_scale_style` sets device milli to
  floor(40000k/3): 13333, 26666, 40000, 53333. 4x moves 53332 -> 53333,
  which keeps the 26.6 size, so only 3x changes in pixels. An authored `font-size` or a sized
  `font` clears it (`_authored_font_size_thirds`), and a size that no
  longer matches drops it (`font_size_thirds_of`). 3x on the page went
  from 109 to 0 px (`ua_control_font_exact_third_dsf3_chrome159_spec`).
  Superseded 2026-12-05: thirds became `Style.font_size_nano`, Chrome's f32
  size (see "Authored float font size" below).
- Authored float font size at k > 1 (2026-12-05). Chrome keeps the size as
  an f32 and multiplies it by the scale in f32. Proof, Chrome against Chrome
  at 3x: `14.6666px` and `14.666666px` paint differently, while
  `14.666666px`, `14.666667px` and `14.67px` paint the same. f32(14.666666)
  x 3 is an exact f32 tie that rounds to even, giving 44.0.
  An em or % child is f32(parent f32 x factor), with the factor a double:
  `0.9em` of 13.333333px paints like `12px`, not like `11.999999px`.
  `Style.font_size_nano` carries the f32 in nano-px, only when no milli
  value equals it. `_apply_authored_font_size_nano` re-derives milli from
  it (0.9em of the UA font is 12000, not 11999).
  `draw_ir_font_device_size_milli` = floor(f32(size x k) x 1000), and it
  feeds BOTH the glyph raster (`font-size-milli`) and the device advances
  (`device-advance-widths`).
  Trap: the raster size alone took a 44.0 px run from 39 to 624 px off.
  Its advances were still measured at 43.998, so pen 5 crossed a half and
  `_lcd_apply_pen_phases` dropped every phase.
  Second fix: an unhinted (k > 1) LCD run's LAST advance absorbs
  `_dir_anchor_device_advances`, and only the gray lane exempted it. Every
  LCD run whose device width had been re-anchored lost all of its quarter
  phases (UA button "Alpha Bxg" at 3x: 904 -> 4 px).
  Results, seed 4782e31b6ea, px over tolerance 8: 8-run probe 3x 1804 -> 0,
  2x 1258 -> 0, 4x 2278 -> 182 (the remainder is the `10.666667px` run).
  Catalog 1x and 4x Simple PPMs are byte-identical to base
  (`authored_font_size_float_dsf_chrome159_spec`, 4/4 red on base).
  Probe trap: in `cells.spl` the seed's default (non-interpreter) mode
  miscompiled `val b = if cond: f() else: g()` over decoded images
  (garbage height). Bind in plain branches.
  Trap found on the way: the `_lcd_phase_glyphs` key (26.6 size, phase)
  lacked the atlas cell index (`-5 - phase - 4*size_milli`). Two sizes with
  one 26.6 size on a page (53332 and 53333 at 4x) shared an entry, and the
  second never placed its cell, so its glyphs fell back to whole px. The
  key now carries the cell.
  Trap: a 26.6 size key mismatch shows as ONE missing partial top row on
  some glyphs (`p` stem top), not as a shift.
  Not covered yet:
  - The gradient-text lane (`paint_gradients_text.spl`) is the framebuffer
    TTF painter. It has no device scale, and the device-scale entry never
    reaches it, so unhinting it changes nothing at k > 1. The real gap,
    Draw IR's missing `background-clip: text`, is FIXED: see
    "background-clip: text" below.
  - 11 px serif at 2x and 4x (388 and 932 px): FIXED, see "LCD run last
    advance" below.
  - android and iOS hosts, which get the tag too. They draw through GPU
    font kernels, where LCD (and so the hinting mode) is inactive.
- background-clip: text (2026-12-05): Blink paints the background masked
  by the text drawn black (PaintPhase::kTextClip). Measured on Chrome 159:
  the mask is gray A8 (0 non-gray px at 1x, 2x and 4x), and on a `#ffe000`
  box its blue channel equals plain BLACK A8 text byte for byte. So the
  mask is black-text coverage, never coverage of text in the background
  colour. A8 recipe = canvas fillText: hinted outline at 1x, unhinted at
  k > 1, `sfnt_gray_outline_raster` at quarter phases, level-0 preblend.
  Implementation: the producer (`paint_layout.spl`) tags the owner box and
  its CSS background images `text-clip-key=n<i>` and emits a black mask
  clone of each descendant text run before the real run. The engine
  (`draw_ir_adv.spl` `render_text_clip`) paints the owner with
  `ENGINE2D_BOX_PAINT_NO_BACKGROUND`. Per mask run it reads D, draws the
  run black on white with `FontRenderer.lcd_a8` (m = 255 - blue), restores
  D, paints the owner `BACKGROUND_ONLY` plus its images (B), and writes
  (D*(255-m) + B*m + 127)/255. It is tile-safe because the owners live in
  the loop state. `-webkit-text-fill-color` is a new inherited Style field
  (`text_fill_color_set`/`text_fill_color`). `color` still feeds
  currentColor, and `transparent` text under a clip ancestor is no longer
  culled as invisible. Probes, px over 8 (base -> fix): gradient 5668 ->
  1 at 1x, 84986 -> 0 at 4x; solid 4538 -> 0, 70066 -> 0; image clip rows
  1586 -> 0 at 1x. Vulkan is byte-identical to cpu_simd at 1x and 4x.
  Other GPU backends skip with `text-clip-background`, so the route falls
  back. Spec: `background_clip_text_chrome159_spec` (5/5 red on base),
  `background_clip_text_vulkan_chrome159_spec`.
  Gaps found on the way, not fixed:
  - Fixed 2026-12-07 (see "Gray text raster" below): the `text-lcd: 0`
    gray lane now reuses `lcd_a8`, with gray atlas cells.
  - `web_render_page_ppm.spl` loads no `url()` backgrounds (file or data
    URI). Test images through `..._with_images` and `image://` resources.
  - A plain repeated `url()` image is about 8400 px off at 4x (image
    scaling), so the clipped image is not asserted at 4x.
- LCD run last advance (2026-12-05): the anchor grew it, and the run lost
  its phases. The 11 px serif residual was not a pen model error. Chrome's
  glyph lefts at 2x (Range rects of single chars, device px) are exact
  Liberation Serif unit sums with the `1 1` kern of -74 units, and Simple's
  unit-grid pens agree. The run was DECLINED.
  - At k > 1, `_dir_anchor_device_advances` makes the device advances sum to
    k x the whole-CSS-px command width. When that is more than
    round(k x exact width), the last advance grows. At 2x that means a CSS
    width fraction in [0.5, 0.75).
  - `_lcd_apply_pen_phases` checks each advance against its own whole pens.
    It skipped the last one only for gray runs. An LCD run whose last
    advance was grown returned early, and every glyph sat on a whole px
    (phase 0).
  - The tell: the failures follow the run width, not its glyphs. At 2x
    `ri` (CSS 6.72), `serif` (19.55), `11` (10.60) and the full line (83.61)
    fail. `se` (9.17), `rif` (10.38), `seri` (15.88) and `Bxg` (18.33)
    are exact.
  - Only B, s, r, f and the second `1` were off in `Alpha Bxg serif 11`.
    Those are the glyphs whose quarter phase is not 0.
  The fix skips the last advance for every run, since it moves no glyph.
  The 11 px serif line went 2x 388 -> 0 and 4x 932 -> 0, and 1x stays 0
  (lcd_run_last_advance_device_anchor_chrome159_spec, red 1/4 -> 4/4).
  Probe trick: Chrome `--dump-dom` with a script that prints
  `Range(i, i+1).getBoundingClientRect().left * devicePixelRatio` per char
  gives the glyph lefts in device px on a 1/64 grid. That separates a pen
  error from a raster one without a Skia build.
- A `<select>` label is CLIPPED (2026-12-05), not an LCD raster bug. The
  last 1x catalog pixel (forms-media (111, 247), blue 0xe0 vs Chrome 0xef)
  was the `A` foot's LCD fringe one px left of the menulist inner content
  box. Chrome: select left 99.25, 13.3333px Arial (Liberation Sans), pen
  99.25 + 1 + 8 + 4 = 112.25 (quarter phase 1). A Skia probe of the path
  route (light-hinted FreeType outline -> SkPath ->
  `SkScalerContext::GenerateImageFromPath` LCD16 with the 0.2 / 1.2
  preblend, LCD16 blend) draws 0xe0 there too and matches Chrome on every
  other `A` pixel, so the raster is exact; a plain span at the same pen in
  Chrome also shows 0xe0. Blink clips menulist children to the select content
  box intersected with the inner block's content box (start pad 4, end pad
  16 = SELECT_ARROW_WIDTH_PX - 4), pixel-snapped with LayoutUnit round, ties
  up (lefts 99 / 99.25 / 99.5 / 99.75 cut at 112 / 112 / 113 / 113; a 50 px
  select's `WWWW...` label stops at 124 = round(140.25 - 16)).
  `_html_draw_ir_select_label_clip` (paint_draw_ir) narrows the label's
  x clip; y keeps the ancestor clip; at k > 1 it takes floor / ceil (never
  tighter than Chrome; device edges not modelled); rtl unclipped
  (select_label_control_clip_chrome159_spec). Seed bec67a7cec4, base
  e0a759b533e, px over tol 8: forms-media 1x 1 -> 0 (max_delta 15 -> 8);
  every other page at 1x and all 8 at 4x stay 0. Probe trap: Skia's own
  `drawString` LCD goes through FT_Render_Glyph (FreeType Harmony LCD) and
  does NOT match Chrome (crossbar 0e0e0e vs 000000); use the path route.
- Form-control text at a fractional ABSOLUTE left (2026-12-05). Chrome
  does not pixel-snap a select label / text input value / textarea value:
  pen = LayoutUnit left (CSS length truncated onto 1/(64 k) CSS px) + frame
  (+ inner start 4 for select), then the quarter glyph phase. Ruler proof
  (an abs span at an on-grid left is pixel-identical to the select row):
  1x select 99.12 == span 112.109375 / 112.12, not 112.125 (LU round); 4x
  select 99.03 == span 112.02734375 (1/256 floor), not 112.03125. Simple
  snapped the abs box (`box_x_snap`, halves up) and only recorded the
  remainder as `box_line_start_err`, which the control text paths never read
  (they read `pen_origin_milli`; the inline loop records it for in-flow
  controls). Fix: `abs_control_pen_origin_record` (layout_engine) forwards
  the snap remainder as the control's pen origin; `_decl_inset_exact_milli`
  takes the device LayoutUnit grid like margins (px / em / rem / bare only;
  other units keep the 1/64 floor). At k = 1 every abs `<input>` gets the
  pen (a button-type label sized to its box reads it, as in-flow), at k > 1
  only column-sized ones, matching the inline site
  (form_control_text_fractional_left_chrome159_spec, red 0/8 -> 8/8). Probe
  (4 abs selects at 99/99.25/99.5/99.75): 1x 1598 -> 0 px; it predates
  #14284 (pre-#14284 base e0a759b533e: 2225 px). Residuals, separate gaps: (a) the
  `examples/06_io/ui/web_render_page_ppm.spl` driver draws form-control
  labels GRAY at 1x when the page has no plain text node (Chrome LCD); the
  spec render API draws LCD on the same page; probe with a plain text node;
  (b) `<button>` at any left: FIXED, see the next entry; (c) `right:100.25px` select at 4x is 1
  CSS px off (4450 px, base too); (d) select label clip at k > 1 is CSS
  floor, not Chrome's device edge: 99.13 `jAlpha` hook keeps 8 px at 4x.
  Probed 2026-12-05 (after the `<button>` entry below): fixed, flex, grid, float.
- `<button>` (2026-12-05, button_abs_width_and_frame_chrome159_spec, red 1/3
  -> 3/3) was about 46 px off Chrome at every left. Two causes. (1) 1x width:
  an abs auto-width button is sized to max-content + the label correction
  (`form_control_button_label_correction_px` ceils the real-size label:
  `Alpha` 34.09 -> 35), so 51 px for Chrome's 50.09375, and
  `absolute_width_frac_milli` returned UNSET because its whole-px sum left
  the correction out. Counting it there gives frac -906, so the k = 1 snap
  paints round(left + 50.09375) - left = 50. In-flow buttons were already
  right (`inline_button_k1_snap_px`). (2) k > 1 corners: Chrome's push
  button is NativeThemeBase::PaintButton, a fill and an SkStroke of the
  rrect inset k/2, radius 2k, width k, filled by AAA. That walk is within 1
  level of Chrome at k = 2, 3 and 4; the 8 x 8 supersampled ring with the
  8.5 radius fit was 18-24 levels off on every corner.
  `engine2d_stroked_rrect_corner_blocks` walks the four corners on a
  6k x 6k proxy box with the real box's blitter flags. Disabled buttons and
  text fields keep the old path (unmeasured / aliased). Not modelled: a
  corner straddling a raster tile edge. At 2x and 3x (2026-12-05,
  button_frame_dpr2_dpr3_chrome159_spec) the frames of `<button>`,
  `<input type=submit>` and an empty `<button>` (the whole-mask blitter at
  2x) have 0 px over tolerance 8 against Chrome, max delta 2, including the
  1.5 px inset at k = 3. The LABELS at 2x/3x are off (Alpha 255 / 515 px)
  because LCD glyphs of 48 device px or less are light-hinted at every
  scale while Chrome drops hinting above DSF 1. Unhinting alone is worse
  (the ink-top frame floats about 0.2 px high); unhinted + baseline-anchored
  frame took 3x Alpha 515 -> 28 and 2x `x` 80 -> 0 in a probe:
  `doc/08_tracking/bug/lcd_text_hinted_at_dpr2_dpr3_2026-12-05.md`.
- Form-control text in FIXED, FLEX and POSITIONED-PARENT placements
  (2026-12-05). The pen rule is the same as for abs. Three sites never
  recorded it:
  - the post-pass branch that keeps a viewport-fixed box's main-pass x
    (`g_abs_fixed_x`);
  - `absolute_box_snap`, the main pass, for an abs box whose containing block
    IS its parent (`position:relative` wrapper), which the post-pass skips;
  - the flex item placement, where `exact_left_milli - draw_x` went only to
    `box_line_start_err`.

  All three now call `abs_control_pen_origin_record`; the flex one runs after
  the fractional branch, so a whole-px item re-records 0. Spec:
  form_control_text_fixed_flex_left_chrome159_spec, base 0/7 -> 7/7.

  Probes, base -> fix:

  | probe | 1x px | 4x px |
  |---|---|---|
  | fixed select / input at 99.12 | 59 -> 0 | 958 / 960 -> 0 |
  | fixed input right:100.5 | 244 -> 0 | 0 -> 0 |
  | flex select / input / textarea (99.5 or 99.12 item, margin 99.25) | 1872 -> 0 | 958/960/975 -> 180/182/146, see (d) |
  | flex input margin-left 99.12 | 59 -> 0 | 960 -> 0 |
  | abs select / input / textarea in a relative parent (99.12 / 99.5) | 1130 -> 0 | 2893 -> 0 |

  Verified scope: the FIRST fixed select or input (Chrome draws later ones
  and textareas gray, see (a)) and nowrap row flex. Flex `<button>` items
  (99.5 spacer, margin 99.25) are 0 at 1x and 4x on top of the button lane
  (d37cda24067).

  Gaps left, not fixed:
  - (a) Chrome paints some fixed text GRAYSCALE. The rule is still not
    derived, and Simple draws LCD everywhere. Measured 2026-12-05 at 1x
    (Chrome 159, `--disable-prefer-compositing-to-lcd-text`), with LCD
    meaning colored-fringe pixels > 0. The earlier "two fixed divs stay
    LCD" was wrong for transparent divs.
    - Gray:
      - a fixed div with a transparent background, alone or anywhere;
      - a fixed shrink-to-fit div with `background:#fff` (a 60 px or
        wider explicit width is LCD);
      - a fixed `<textarea>` (LCD with `overflow:hidden`, or when absolute);
      - the 2nd and 3rd fixed `<input>` stacked under the first at the same
        x, for both UA and author backgrounds, and also at an x offset of
        80 px.
    - LCD:
      - the first fixed input;
      - a 2nd input at an x offset of 160 px, at y + 240, in the same row
        180 px right, or wider than the first (`size=30` after `size=10`;
        the reverse is gray);
      - select then input, button then input, input then button;
      - input then a shrink-to-fit `#fff` div (the same div alone is gray).

    That fits Blink's PendingLayer merge (MaximumCoveredRect opaque rect,
    a merge refused when it would lose LCD text, sparsity tolerance,
    overlap stop) for most rows but not all (same-row input pair, input
    then div). Layer introspection failed: CDP `LayerTree` sent no events
    in headless, and `--show-composited-layer-borders` does not reach
    screenshots. Do not ship a tag-order heuristic. Derive it from
    pending_layer.cc first. Tracked in
    `doc/08_tracking/bug/fixed_position_text_lcd_vs_gray_rule_2026-12-05.md`.
  - (b), (c), (d): FIXED, see "Fractional gap / padding / grid track / float
    width / 4x flex width" below.
  - (e) FIXED, see "Fixed / float / grid `<button>` placement" below.
  - (f) A fixed select at `right:100.25px` is off by the whole box: 1917 px
    at 1x and 27119 at 4x, the same on base. That is the right-inset
    residual (c) above.
  - (h) FIXED, see "Fixed / float / grid `<button>` placement" below.
  - (g) A plain 10px Arial `x` at 4x was 142 px off: the hinted LCD glyph.
    Fixed by the unhinted-above-DSF-1 change (#14362): 142 on its parent
    554ddc875a7^1, 0 on the merge 554ddc875a7 itself and on b4d3901aed8
    (x at top 380 and at 5,5). Same ink box both sides; the 142 cells spread
    over all 20 columns and 20 rows of the glyph, a hinted-outline shape
    difference, not a shift. The fracfg table predates it (base 641bce43537
    lacks #14362).

  The ppm driver gray-label trap on controls-only pages is fixed (control-label
  pages now take the Draw IR lane, control_only_page_lcd_label spec).
- Fixed / float / grid `<button>` placement (2026-12-05,
  button_fixed_float_grid_placement_chrome159_spec, red 0/8 -> 8/8). Two
  root causes, neither about fractional position (whole-px lefts were off
  too):
  - An auto-width button is LAID OUT 51 px for Chrome's 50.09375 (the label
    correction ceils the label); only the abs and in-flow paths snapped the
    painted right edge back. `absolute_width_frac_milli` returned UNSET for
    every `position:fixed` box (which also left a fixed shrink-to-fit div one
    device column short at 4x), and a left FLOAT button never ran
    `inline_control_k1_snap_px`. Both now do.
  - The grid engine never read `justify-items` / `justify-self` (they were
    metadata-only), and auto rows never grew to a definite grid height
    (CSS Grid 12.8, stretch auto tracks). New `Style.justify_items` /
    `justify_self` (also the second value of `place-items` / `place-self`;
    in `copy_from`); `grid_item_justify` maps them to left / center / right /
    stretch; a non-stretch auto-width item is fit-content, placed from the
    exact area edges and snapped. A grid `<button>` records 0 device extra
    width for itself during layout, so the fit delta is re-recorded after
    each of its layouts. `grid_item_is_replaced` counts `<button>` (it means
    "atomic inline") and so blocked button stretch in grid; the grid stretch
    and justify tests now admit it.

  Probes (seed 4782e31b6ea, base b4d3901aed8 -> fix), px at 1x / 4x:

  | probe | base | fix |
  |---|---|---|
  | fixed controls (place/fx) | 1291 / 0 | 1199 / 0 (rest = gap (a), gray text) |
  | grid tracks (fracfg/gr) | 11037 / 175123 | 0 / 0 |
  | float width (fracfg/ft) | 92 / 0 | 0 / 0 |
  | fixed buttons at 99..100.5 (btnplace/bf) | 230 / 0 | 0 / 0 |
  | grid buttons, start + stretch (btnplace/bg) | 21806 / 342961 | 27 / 588 |
  | float buttons (btnplace/bt) | 184 / 0 | 0 / 0 |

  Residuals, not fixed (the 4x label and float width: FIXED, next entry): the bg rest is the LABEL of an 80 px (sized or
  stretched) button. At 4x every sized button label is 294 px off, normal
  flow included (base too); at 1x after a 99.25 track it is 27 px, where a
  normal-flow `width:80px;margin-left:99.25px` button is 230 px off. A grid
  or flex item centred in an odd free space keeps whole px (Chrome puts a
  21 px button in a 50 px row at 14.5, painted from 15). A fixed `<button>`
  placed by `right` alone kept UNSET (snapping trimmed the edge `right`
  pins: +46 px each), as abs did; closed by the `<button>` placed by
  `right` alone entry below. A right-FLOATED button is still 51 px, and
  what follows a left float button starts from its 51 px edge. A grid sized
  by `min-height` or a percent height does not stretch its rows. Select,
  input and textarea ignore `justify-*`. The GPU layout lane does not admit
  a grid with `justify-items`, an item with `justify-self`, or a grid with
  a definite height (adapter.spl), so the lanes cannot disagree.
- Sized `<button>` label and float `<button>` width (2026-12-05,
  button_label_centre_device_layout_unit_chrome159_spec red 2/8 -> 8/8,
  button_float_exact_width_chrome159_spec red 0/4 -> 4/4). Fixes the first
  and fourth residual above.
  - 4x label, 294 px: at k > 1 Chrome lays a centred or right-aligned line
    out in DEVICE LayoutUnits. It shapes the text at k x the font size
    (unhinted) and halves the slack in device 1/64. `Alpha` at 13.333 px is
    34.09375 at 1x but 136.40625 device px at 4x. So the label of an 80 px
    button (content 64) starts at device 59.796875, not 4 x 14.953125 =
    59.8125, and that 1/64 px moves the `l` and `h` across a quarter-px
    phase. `_html_draw_ir_aligned_pen_milli` does this in device units at
    k > 1. This was never button-specific: centred and right-aligned 64 px
    divs were 294 and 175 px off at 4x. A probe of 12 labels x (90 px
    button, centred 97 px div, right 97 px div) at 4x went from 2514 px to
    0, so returning the device delta as CSS milli-px leaves no tie residue.
  - 1x label: a sized button now records its line-start error, as an auto
    one did, and its centred label adds it (`ll <button
    style=width:80px>`: 242 / 963 -> 0 / 0). A `width:80.5px` button is laid
    out 81 px with box_frac_w +500, which no longer describes the box. The
    sized-button remainder then falls back to the authored width (230 /
    294 -> 0 / 0).
  - Float: an auto-width float `<button>` is its exact label wide. A right
    float snaps its left from 249.906 (paints 250..299, device 1000..1199)
    and keeps its right edge. A left float ends for its follower at its
    exact right edge, snapped (50, not 51). Device-edge extra width at
    k > 1. Probe fr: 661 / 7125 -> 46 / 1153.
  - Residuals:
    - A line beside a float opens at the float's whole-px edge
      (`inline_pen_err` returns the block's line_start_err, not the float
      edge's 94 milli). Chrome starts it at 50.09375 (device 200.40625).
      That is the rest of the fr probe.
    - An inline-block's own fractional `margin-left` is not in its box x:
      `margin-left:10.5px` paints from 10, Chrome 11. The fraction only
      reaches what FOLLOWS the box (inline loop, `margin_l_err_milli`).
      So a `width:80px;margin-left:99.25px` button label is still 230 px
      at 1x.
    - A centred div with a fractional width or padding (64.5 px,
      `padding-left:10.25px`) centres in its whole-px box: 690 / 2608 px
      over 3 rows. That is the fractional-layout lane's box geometry;
      aligned-pen only reads the button owner's remainder.
    - bg 1x 27 px (a grid-stretched button in a 99.25 track) is unchanged.
- Inline atomic margin-left, centred block, float line start (2026-12-05,
  inline_atomic_float_centre_layout_unit_chrome159_spec, red 0/8 -> 8/8).
  Closes the first three residuals of the sized-button entry and the
  generic inline-block one:
  - An atomic inline box (inline-block, `<button>`, replaced) starts at
    the line's exact pen PLUS its own `margin_l_err_milli`, snapped:
    k = 1 moves the box by the carry (`offset_layout_subtree`), k > 1 adds
    it to `box_pen_err`. The snap rest is recorded as the box's
    `box_line_start_err`, which a sized button's centred label and the
    box's own content read. `margin-left:10.5px` paints from 11; a
    `width:80px;margin-left:99.25px` label pens from 99.25 + 8 + 14.953;
    an inline-block after `padding-left:99.5px` paints from 100. Form
    controls keep their own branch (`ctrl_origin` adds the margin rest).
  - Centred / right lines in a plain block: `_html_draw_ir_aligned_pen_milli`
    adds the block's `box_line_start_err + pad_l_milli` (it did only for a
    button) and its exact content width (`_html_draw_ir_sized_block_frac64`;
    a `width:64.5px` block is laid out 65 px while its run keeps 64; an
    auto-width block keeps its whole-px right edge, so a right line does
    not move and a centred one moves half the left error).
  - A line shortened by the last-placed left float opens at that float's
    exact right edge (`float_line_start_err`, from `g_float_frac_err`):
    50.09375 after a float `<button>`. Only that one float is remembered.
  Probes (inlfrac), base 181030facd3 -> fix, px at 1x / 4x: centred div fd
  690 / 2608 -> 0 / 0; float line fr 46 / 1153 -> 0 / 0; buttons mf 566 /
  4319 -> 0 / 0; inline-block ib 80 / 320 -> 0 / 0.
  Review follow-ups (spec AC-9/10, red 8/10 on the first PR head):
  `float_line_start_err` uses the float's own fraction only when it was
  measured (`g_float_frac_known`); a whole-px float in a
  `margin-left:99.5px` block keeps the block's 500 (pen 149.5). The
  aligned-pen block rule skips flex / grid items: their right edge is
  fractional too (three `flex:1` items). A `<button>` moved by
  `atomic_dx` snaps its right edge from the moved box (`padding-left:
  99.5px` + `width:80px` paints 100..180). An inline input / select /
  textarea moves by its margin-left fraction as well (`ctrl_origin`).
  Residuals: an auto-width block with a fractional left at 4x still
  centres / right-aligns in its whole-px box (base too); text inside an
  inline-block with `margin-left:10.5px` after `ll ` is 242 px off at 1x
  (base too). Both closed by the next entry (the 242 px row was the
  `width:80px;text-align:center` inline-block, not the margin one).
- Aligned line in an exact box, right-anchored submit at 1x (2026-12-05,
  aligned_line_exact_box_right_submit_chrome159_spec, red 0/7 -> 7/7).
  Four whole-px stand-ins for an exact edge, all in the Draw IR pen:
  - Auto-width block at k > 1: `box_x_snap` puts the block on its device
    columns and records `box_device_extra_w` (device width minus k x the
    whole-px width). The aligned pen ignored it, so the line aligned in
    k x 301 px while the block spans 397..1600 (1203 device px): a right
    line ended 1 device px late, a centred one half. Now
    `_html_draw_ir_sized_block_frac64` adds extra_w / k. Covers
    `margin-left:99.25px`, `margin-left:0.5px` and a child of a
    `padding-left:10.25px` parent, and block-level flex / grid items.
  - Auto-width block with a fractional RIGHT edge: at k = 1 the right
    snap's rest is recorded as the block's `box_right_edge_err` (until
    now a table-cell record) and read the same way; the block's own
    `pad_r_milli` comes off like `pad_l_milli` at every k.
    `margin-right:10.5px` or `padding-right:10.5px` in 400 px: a right
    line ends at 389.5 (the engine: 390).
  - Sized inline-block: `_html_draw_ir_plain_block_owner` accepts
    `display:inline-block` with a width, so its centred line adds the
    atomic box's `box_line_start_err` (`ll ` ends at 9.63, the box paints
    from 10, `Alpha` centres from 9.63 + 22.95).
  - Button-type `<input>` placed by `right` alone: the k > 1 rule
    (`_html_draw_ir_right_anchored_label_pen_milli`) holds at k = 1 too,
    for a box sized to its label with whole-px padding (a `min-width`
    box keeps the centred pen; fractional padding is as on base, 152 px).
    `Go` is 33.79 px wide: under `right:40px` in 300 px the box paints
    226..259 and the label pens from 226.21 + 8.
  Probes (inltext), base 10d046f4555 -> fix, px at 1x / 4x: aligned blocks
  0 / 5659 -> 0 / 0; inline-block 242 / 893 -> 0 / 0; `right:40px` submit
  204 / 0 -> 0 / 0; `right:7.3px` / `12.6px` submits 208 / 0 -> 0 / 0;
  fractional right edges 1775 / 1854 -> 0 / 0.
  The "`Delta` input 187 px in flow" residual of the right-anchor entry
  no longer reproduces (0 px at 1x on base 10d046f4555; 2 px at 4x).
  Residuals: (1) `Wi Alpha` at 13.333px Arial, k = 4: 0 px in a plain
  block on 9279068b525 (the fractional-size unit grid landed since). The
  same 76-78 px came back for ANY spaced run, because
  `_lcd_apply_pen_phases` dropped the exact unit grid when letter- or
  word-spacing was set; fixed 2026-12-05, see "Spaced runs" below.
  (2) A viewport-FIXED `right:40px` submit at 1x: Chrome's label is gray
  because of Blink's layer merge, see "Fixed boxes: LCD or gray" below.
  (3) A LEFT-anchored fractional input / submit in a relative parent
  (`left:7.3px` / `12.6px`): 46 px at 1x, 616 at 4x, unchanged.
- Spaced runs (2026-12-05, input_value_letter_spacing_pen_chrome159_spec,
  red 0/3 -> 3/3):
  - A text `<input>` value did not carry `letter-spacing-milli` /
    `word-spacing-milli` (a `#text` run does), so its glyphs sat on the
    rounded whole-px pens; and a centred / right value aligned its unspaced
    width (Blink adds the spacing to every advance, the last one too).
    Six spaced values: 1133 / 11442 px at 1x / 4x -> 0 / 0.
  - `_lcd_apply_pen_phases` (font_renderer.spl) cleared the exact unit grids
    for a spaced run and took the milli pens: a pen within half a milli of a
    quarter tie rounded the wrong way (`Wi Alpha`, the `l`, 76-78 px a line
    at k = 4). The spacing is now a per-glyph milli term added exactly to
    each grid (1/1000 px = upem x 16 / (125 x upem x 128)).
  - The same loop declined the whole run when the END pen was over 3 px
    from the summed advances; at k > 1 the last advance absorbs the device
    rounding (`word-spacing:0.5px` at 4x lost every gray cell, 1202 px).
    The end pen moves no glyph and no longer declines.
  - Fixed 2026-12-06, see "Spaced intrinsic width" below: `letter-spacing`
    on a submit / `<button>` / `<select>` changes the control's WIDTH in
    Chrome; the engine kept the unspaced width (one row of three controls:
    1321 px at 1x, 16141 at 4x).
  - Open: `<span>Wi</span> Alpha` (13.333px Arial, k = 4): the ` Alpha`
    run after the span is 230 px off, a quarter device px on `l`, `p`, `a`
    (same ink columns at a 100 threshold). Unspaced, so not the grid above:
    the run's milli pen ORIGIN after the span, not established.
- Fixed boxes: LCD or gray (2026-12-05,
  fixed_layer_merge_lcd_text_chrome159_spec, red 0/5 -> 5/5). Chrome's choice
  is per cc layer, and the layers of fixed boxes come from Blink's
  PendingLayer merge, not from the DOM: chunk opaque rects, a 10000 px^2
  sparsity tolerance, "never merge away LCD text", and
  `gfx::MaximumCoveredRect`. Rule, sources and the rows it does not derive:
  `doc/08_tracking/bug/fixed_position_text_lcd_vs_gray_rule_2026-12-05.md`.
  Traps: (a) probe labels must be identical, a shrink-to-fit `#fff` div is
  LCD or gray by the FRACTION of its text width (`Div one` 51.11 gray,
  `Div two` 52 LCD); (b) a right decision can cost px: the engine's 1x gray
  glyph WAS not Chrome's light-hinted quarter-phase gray (`Go`: 102 px as
  wrong-LCD, 108 px as gray; fixed 2026-12-07, below), so count LCD / gray
  bands, not only px.
- Gray text raster (2026-12-07, gray_text_light_hint_quarter_phase_chrome159_spec,
  red 0/5 -> 5/5). Chrome 159 draws gray text (`text-lcd: 0`: fixed boxes
  whose layer is not opaque for text) with the SAME glyphs as its LCD lane --
  light hinted (vertical only) at device scale 1, unhinted above, at
  quarter-px x phases -- as an A8 mask through the luminance preblend. Base
  turned `lcd_text` off for the run and drew the plain whole-px path:
  x-hinted stems (`H` of Arial 16px a solid 0x00 column where Chrome has
  0x54 / 0x35) and a cap height one row short. Fix: `draw_ir_adv` keeps the
  run on the LCD lane with `set_lcd_a8(true, gray_cells)`; FontRenderer
  `lcd_a8_gray` writes those cells as plain gray atlas cells (rgb 0xFFFFFF,
  coverage in alpha; cache tag `|a8g`), so every composite takes the A8
  path (`engine2d_gray_preblend`). Writing them LCD-shaped (r = g = b, the
  `background-clip: text` mask form) went through the per-channel LCD s32
  tables: coloured text kept 219 px at delta 14. Probes (400x120, px over
  tol 8, base d45ca63b03c -> fix, seed 4782e31b6ea): Arial 12 / 13.333 / 16
  1055 / 1228 / 1590 -> 0; system-ui 12 / 13.333 / 16 1108 / 1294 / 1725
  -> 0; coloured 2277 -> 0; white on #1e293b 1654 -> 0; stacked fixed
  submit `Go` 322 -> 0; at 4x, 10 / 11 / 12px 4815 / 5582 / 5552 -> 0
  (max channel delta 1). The catalog has no gray text: byte-identical at 1x
  and 4x.
- Aligned line inside a flex / grid item, control margin fraction
  (2026-12-05, review follow-ups of #14450 / #14476 / #14485;
  flex_item_aligned_line_control_margin_chrome159_spec, red 0/4 -> 4/4):
  - A block in a flex or grid item, at ANY depth, aligns in the item's
    exact content box (`_html_draw_ir_block_right_edge_err64`). #14485
    guarded only a direct item, and dropped the direct grid item that
    #14476 had right (99.25px track: 90 / 964 px back).
  - Chrome rounds a flex item's CUMULATIVE edge onto the LayoutUnit grid,
    it does not floor each width: thirds of 1000 px lie at 333.328125 and
    666.671875, the middle item is 333.34375 wide. Flooring both (or
    using exact thirds) leaves one glyph a quarter px off in items 2 and
    3 (97 px); `_html_draw_ir_lu_round64` of left and of left +
    `box_frac_w` is 0. The engine lays the `<p>` out 333 px wide in a
    334 px item, so the width comes from the item, not the block.
  - Used only when every box between the block and the item has no
    horizontal margin, padding or border; otherwise the line keeps its
    whole-px box (the guard the review asked for).
  - A grid item's right snap rest is recorded as `box_right_edge_err`,
    as for a block child.
  - Inline loop: a button's k = 1 width snap takes `atomic_ml_err` also
    when the box did not move (`margin-left:10.4px;width:80.2px` paints
    81 px); a form control's origin is `atomic_origin` whatever its own
    text-align is (`ll ` + `margin-left:10.5px;text-align:center`
    paints from 20, was 21); the k > 1 text residual keys on that origin
    (`margin-left:10.3px` input / select at 4x).
  Probes (inlfu), base 7f38b0fb5e0 -> fix, px at 1x / 4x: flex / grid
  items 1292 / 9343 -> 0 / 0; controls 252 / 1148 -> 0 / 0.
  Residuals: (1) the VALUE of a centred text `<input>` is ~0.45 px left
  of Chrome with no fraction anywhere (244 px at 1x, 3250 at 4x; right:
  69 / 3427): the value centres its whole-px width in the whole-px
  content box. (2) Text in an auto-table cell at a fractional column
  edge (thirds of 1000 px) is off for a plain left-aligned run too
  (314 / 2147 px with a centred `<p>`), unchanged; a `<p>` in a cell
  takes the cell's two column edges when they are recorded.
- Block edge fallbacks, grid track floor, input value alignment
  (2026-12-05, second review round of #14506;
  item_block_own_edge_input_value_align_chrome159_spec, red 0/4 -> 4/4):
  - The item's exact width is kept only for a flex item with a
    fractional remainder (`frac_snapped`). Where it is not known the
    block uses its OWN recorded edge instead of no correction: a centred
    `<p style="padding-left:10.25px">` in a whole-px `flex:1` item had
    lost its padding fraction (172 px at 1x).
  - An unsnapped block child records the right edge it inherits
    (`block_child_right_edge_err`): the parent's own right edge in an
    auto-width in-flow block, grid item or cell; its LEFT error in any
    box that moves as a whole (a width, abspos, float, flex item). A
    centred `<p>` in a `left:10.5px;width:200px` box centres in
    10.5..210.5; recording 0 there made it 468 px off.
  - An abspos child of a flex / grid container is not an item.
  - Whole-px margins / paddings / borders between the block and the item
    come off the item's exact width (`margin:0 5px` in thirds).
  - Grid tracks are FLOORED one by one (three `1fr` in 1000 px start at
    333.328125 and 666.65625), flex thirds round the cumulative edge
    (666.671875). One model for both left one glyph a quarter px off (43
    px). At k > 1 the grid item's width is its two edges on the device
    LayoutUnit grid minus its device column (`_html_draw_ir_grid_item_rest64`).
  - A `justify-self` (fit-content) grid item records its right snap rest.
  - Text `<input>` value, centred or right: exact width (LayoutUnit
    ceil) in the content box, half slack floored
    (`_html_draw_ir_input_value_align_milli`; whole px move the run, the
    rest is its pen). At k > 1 the content box is the control's DEVICE
    width: a default input is 719 device px at k = 4, not 4 x 185, and
    base aligned in 740 (centred 9, right 18 device px off).
  Probes (inlfu2), base eec00b898b6 -> fix, px at 1x / 4x: blocks 704 /
  10391 -> 0 / 1546; input values 977 / 12294 -> 0 / 0.
  Residuals: (1) 4x: the LAST of three `1fr` tracks ends at 3999.984
  device px in Chrome (floored tracks do not fill 1000 px), the engine
  at 4000: 175 / 331 px; a `justify-self` item's second line 1040 px.
  (2) Sized flex items shrunk by the row (`width:400px` x 3 in 1000 px):
  the line box keeps the CSS width, text centres at 200 and the third
  item's text is lost (1135 px per row at 1x, on base too). (3) A column
  flex container with a fractional left / width hands neither to its
  items (502 / 3158 px, on base too). (4) Table: equal-share columns of
  a `width:1000px` table are laid out 333 / 334 / 333 with no edge
  fraction recorded (Chrome: 333.328 each, floored like grid tracks);
  `td{height:30px}` text sits at the top, Chrome centres it. The paint
  side has no cell-specific branch: a block in a cell reads the edge its
  own placement recorded. (5) `<input style="width:100.5px">`: box
  right edge 78 px (1x), value alignment not applied to fractional
  widths.
- Inherited block edges, fr track sums, shrunk flex items, column flex,
  table cells (2026-12-05, third review round, of #14514;
  block_edge_inherit_grid_track_table_cell_chrome159_spec, red 0/9 -> 9/9):
  - `_lay_grid_track_layout_inner` floors each `fr` track onto the device
    LayoutUnit grid and ADDS them (it rounded the cumulative share): three
    `1fr` in 1000 px end at 999.984375, at k = 4 3999.984375 device px.
    The k > 1 aligned pen takes the grid item's width in device 1/64 px
    (`_html_draw_ir_block_grid_dev_rest64`); rounding it to CSS 1/64 first
    left the last item 265 px off.
  - A block child inherits its parent's right edge only when it FILLS the
    parent (`block_child_right_edge_err`, `narrow`): `max-width:200px`
    under `margin-right:10.5px` ends at 200. Auto margins share the exact
    free space (box snapped from its exact left). A fractional CSS width
    parent adds what it holds past the whole-px line (`left:10.5px;
    width:200.5px` ends at 211). At k > 1 a filling child records its
    device width from the inherited edge (`block_child_device_extra_w_record`):
    a BFC beside a float under `margin-right:10.5px` was 1854 px off.
    Measured, not changed: a `<p>` in an `<li>` under
    `ul{padding-left:32.5px}` was already 0 px at 1x and 4x.
  - A flex item the row shrank below its CSS width is laid out with the
    USED width as its width (it kept 400 px for its lines).
  - A stretched column-flex item snaps both edges from its container's
    exact content box, like a block child.
  - Table: `table_cell_sole_text_run` also accepts `<td><p>text</p></td>`,
    so such columns get exact edges; the aligned pen treats a cell (and a
    block filling it) like a grid item: both edges floored
    (`_html_draw_ir_block_in_cell`). A cell with its own `height` centres
    its content: the half px is +1 at k = 1 and a device top at k > 1.
  - `value-align-milli` no longer stays in the emitted style. A shifted
    input value never coexists with a caret / selection: those come from
    the edit overlay, and an overlay target keeps the plan's flat value
    (`vector_fonts and not overlay_target`).
  Probes (inlfu3), base 0d82874956c -> fix, px at 1x / 4x: grid + shrunk
  flex 2718 / 25946 -> 0 / 0; child edges 976 / 3158 -> 0 / 0; column flex
  1477 / 8099 -> 0 / 0; auto tables 975 -> 0 (1x); td height 1940 / 17758
  -> 0 / 2191.
  Residuals: (1) shrunk / `flex:1 1 400px` thirds: Chrome's FIRST item is
  333.34375 px (grow thirds give the extra 1/64 to the middle one): one
  glyph, 195 px; left-aligned text in such items 471 px. (2) Tables at
  4x: rows differ vertically (2590..5778 px per table); `table-layout:
  fixed` records no column edges (133 px); `tr{height}` and
  `table{height}` do not centre. (3) `<input style="width:100.5px">`:
  Chrome paints 109 px (edge rounds), the engine 108; controls with
  fractional widths 40..226 px per row. (4) Letter-spaced input value:
  153 px left-aligned, centred ~0.9 px left (the alignment entry check
  does not hold for spaced values). (5) `justify-self` item's second line
  at 4x 1040 px. (6) `Wi Alpha` 4x and the viewport-fixed submit: not
  looked at again.
- vw widths, tag-keyed table `vertical-align`, collapsed cell margins
  (2026-12-06, after #14590;
  vw_width_valign_tags_cell_margin_chrome159_spec, red 0/5 -> 5/5):
  - `width:<n>vw` was stored as the `%` sentinel and resolved against the
    PARENT (50vw in a 388 px parent: 194 for Chrome's 200 at 400 px). It
    now resolves in the cascade against `css_cascade_viewport_w()` onto
    the device LayoutUnit grid (`_css_vw_width_layout_unit_milli`), held to
    the nearest milli like a px width: at a 600 px viewport `33.3vw` is
    199.796875 (k = 1 and 4), `12.34vw` 74.03125 at k = 1 and 18954/256 at
    k = 4 (measured with getBoundingClientRect). Outside a cascade pass (no
    viewport) the sentinel stays. Not done: `min-width` / `max-width` /
    `height` in vw still take the old readings.
  - The UA `tr, td, th { vertical-align: inherit }` keys on TAGS:
    `inherit_from` carries the parent's value and `tag_defaults` keeps it
    for those three only (thead/tbody/tfoot are `middle`, the rest
    `baseline`). Keying on the parent's display gave a `<td>` under
    `<tr style=display:block>` or `<tbody style=display:block>`
    `baseline` (Chrome: `middle`). `parse_html` inserts the implicit
    `<tbody>` and foster-parents a `<span>` out of a `<tr>`, so a `<tr>`
    never needs a parent-is-`<table>` case. Trap: author `display:table*`
    on a `<div>` is not applied at all (the display chain keeps `block`),
    so CSS table divs cannot show this gap yet.
  - The `td{height}` content probe adds `_block_collapsed_margin_b`: the
    child's margin-bottom collapsed (max positive + min negative) with the
    ones that collapse through its last in-flow block chain
    (`block_bottom_margin_collapses_through`). The cell flow's own
    `trailing_margin_b` is 0 for a cell (a formatting-context root adds it
    to its height), so it cannot be reused. A vh margin (`<= -1000`
    sentinel) goes through `resolve_vertical_margin_px`.
  - The odd-slack half px at k > 1 (`box_device_top_record(.., 500)` on
    the cell's child) did not reach a nested block: paint takes a
    descendant's OWN cursor top over its ancestor's
    (`box_device_top_inherited_milli`), so `<div><p>` sat 2 device px high
    (88 for 90). The grandchildren's records now move with
    `box_device_top_shift(.., 500)`. Bisect trick: give the cell an even
    slack (81 px instead of 80); if the row goes to 0, it is the half px.
  Probes (vwva), base 373601fddc8 -> fix, px at 1x / 4x: vw rows 9790 /
  156824 -> 0 / 0; collapsed-margin cells 996 / 9952 -> 92 / 1654 (the
  Alpha rows are 0 / 0; what remains is the sole-text `Bravo` cells, as
  on base); CSS-table / td vertical-align page 330 / 3106 -> 330 / 3106
  (none in the changed rows). Residual not looked at: an inline-block +
  span `<td>` in a 60 px row is off by 1 px at its edges (286 px at 1x).
- Shrink-to-fit line of several inline runs, and a fractional-width input
  (2026-12-05, shrink_fit_inline_runs_and_fractional_input_chrome159_spec,
  red 0/4 -> 4/4). (a) `Under gypsy <span>strike</span>` in an absolute
  `width:auto` block wrapped `strike` at 15 / 14.666666 / 14.5 / 14.25 px.
  Not kerning and not the glyph advances: the max-content walk
  (`flex_item_max_content_width`) adds each run's whole-px rounding and,
  for a space before an inline element, `style_space_advance` of the
  PARENT (a flat half cell: 2 px at 15px Arial for the face's 4.167, 5 at
  16px for 4.445), so the box was 122 px for Chrome's 124.21875.
  `absolute_outer_width` now takes `inline_line_exact_milli` (exact run
  widths + the pen's own edge spaces, one LayoutUnit ceil) for such a line
  and `absolute_width_frac_milli` carries its fraction; a sole text run,
  a button and flex / grid / table boxes keep their arms. The inline loop
  also keeps a mid-line run that fits at its exact pen (`run_fits_exact`):
  `Yo <span>frac</span>` at `left:30.4px` is pen 22 + 25 in a 46 px box in
  whole px, 21.25 + 24.6 in 46.16 exactly. Probe px (1x / 4x): 4 sizes page
  2022 -> 0 / 18391 -> 1398, ten-variant page 14704 -> 4110 / 223289 -> 33996.
  (b) A text-field `<input>` (no `type`, or `type=text`) with an authored
  fractional width paints round(left + its exact border box):
  `width:100.5px` is 109 px at a whole-px left (was 108), `100.25px` 108.
  Form controls were left out of the authored fractional-width
  `box_device_extra_w_record` and the control paint read it at k > 1 only
  (`input_fractional_width_text_field` scopes both). A right- or
  centre-aligned value of any text input now uses the exact content box
  (`width_milli`) instead of skipping. Measured against base, per band:
  block, inline after text (two leads), absolute at left 20.3 / 20.7 and a
  centred 60.5 px input are 0 px at 1x and 4x (base 40 / 40 / 40 / 40 / 0 /
  263 at 1x, 324 x 3 / 2 / 0 / 2436 at 4x); `type=email` right-aligned
  251 -> 42 (1x), 1783 -> 324 (4x), its box still 1 px short.
  The catalog does not exercise either rule: all 8 pages render
  byte-identical to base at 1x and 4x.
  Open, measured, not fixed: the spec pins 1x only; at 4x the four-size
  page keeps 1398 px (glyph residue of the fractional sizes). The walk's
  flat parent space and per-run rounding still size flex / grid / table
  items and plain inline elements (`intrinsic_text_width`):
  `ab <b>ef <i>gh</i></b>` wraps `gh` even in a 200 px block (334 px; the
  `<b>` box is 33 px for 34.2) and, shrink-to-fit, its box is now the right
  width but still two lines (1099 -> 1134 px), and 16px
  `aaa <span>bbb</span>` items are +1 px. A shrink-to-fit line with
  `letter-spacing` or `word-spacing` wrapped; fixed 2026-12-06 (see
  "Spaced intrinsic width" below). A
  right-anchored shrink-to-fit box with a fractional `right` paints its
  left edge 1 px late (sole run too: 231..280 for Chrome's 230..279). A
  block input at `margin-left:10.5px` keeps the old width and its value
  sits 1 px right (217 px). `ab<span> cd</span> ef` text is ~1 px off
  (315 px, base 321).
- Spaced intrinsic width (2026-12-06,
  spaced_control_and_shrink_fit_width_chrome159_spec, red 0/4 -> 4/4).
  Blink adds letter-spacing after every glyph (the last one too: a
  `letter-spacing:2px` `Go now` submit is 12 px wider, six codepoints) and
  word-spacing after each space, and a control's or a shrink-to-fit box's
  max-content width is that spaced width. Fixes:
  - Control labels: the measurers (`form_control_label_width_px`,
    `_measure_button_label_width_milli`, and
    `input_button_label_spaced_exact_milli` for the k = 1 button-input
    arms) add `spaced_extra_milli` before their ceil / LayoutUnit step (k x
    the spacing at k > 1). A `<button>` was already widened by its spaced
    `#text`; its pen error (`inline_button_width_err_milli`) now takes the
    spaced exact label, so it is not 1 px wide. A button input centres its
    label on the spaced width (`_html_draw_ir_input_label_pen_milli`).
  - Shrink-to-fit: a spaced run keeps no `resolved_font_width_milli` /
    `resolved_space_milli` (they stay -1 / 0 on purpose; paint readers treat
    >= 0 as unspaced). `spaced_run_exact_milli` gives its exact width and
    its collapsed space (face space + letter + word), used by
    `_inline_line_exact_walk`, `resolved_space_advance` (the space between
    two runs was the bare half cell), `lead_space_exact_milli` and
    `_spaced_item_width_err_milli` (the pen error now carries past a spaced
    run). A spaced run on a line whose whole content is one exact line that
    fits the box sets `run_fits_exact` (Chrome breaks on exact widths); only
    for a box that owns its line, not an inline element on its parent's line.
  Probe px (1x / 4x): controls 5548 -> 164 / 69519 -> 2387; shrink lines
  (`Blpha` page) 5617 -> 0 / 78076 -> 699; with `Alpha` 5567 -> 611 /
  77403 -> 5434; eight `Yo frac end` variants 0 at 1x.
  Catalog: 0 px on all 8 pages at 1x and 4x. Space kerning follow-up
  (2026-12-06, `spaced_run_space_kerning_chrome159_spec`, red 0/2 -> 2/2):
  fixed (1) — spaced runs now populate `resolved_lead_space_milli` /
  `resolved_trail_space_milli` (via `edge_space_kerned` + spacing delta) and
  `_xnode_edge_leaf` / `_xnode_kern_pair` carry cross-node `(space, glyph)`
  kerning onto the left spaced `#text` run's `resolved_trail_space_milli` so
  `foo <span>A</span>` / `Under gypsy <span>At</span>` (`letter-spacing:1.3px`
  and `word-spacing:2px`) match Chrome 159 at 1x and 4x. `lead_space_exact_milli`,
  `_inline_line_exact_walk`, and `_spaced_item_width_err_milli` now read those
  kerned edge spaces instead of overwriting with flat unkerned `run[1]`. (3) A float or
  inline-block of several spaced runs still wraps, as its unspaced twin
  does (the whole-px max-content walk, not this rule). A spaced span on its
  parent's line wraps its last word early (`xxxx <span>Under gypsy
  <b>strike</b></span> yy` in 190 px: `yy` on a third line), unchanged.
  (4) Negative spacing is clamped to 0 in the control measurers (a
  `-1px` `Go now` submit stays unspaced-wide; Chrome narrows it). (5) At 4x an
  unspaced submit right after a `letter-spacing:3px` button input has the
  right box but inks its label 1 device px left (1031 px); the select
  residual is 3 device px at 4x, also pre-existing unspaced. (2) `<select>` with `Choice
  A` is 1 px narrow with or without spacing (76 vs 77 px), pre-existing.
- Fractional gap / padding / grid track / float width / 4x flex width
  (2026-12-05, fractional_gap_padding_grid_float_chrome159_spec, red 0/9 ->
  9/9). Chrome keeps each as a LayoutUnit (length truncated onto 1/(64 k)
  CSS px), snaps only the painted box, and pens control text from the exact
  left. Fixes:
  - grid: `normalized_grid_track_list` keeps a fractional px track as
    `<whole>.<3 digits>px` (`parse_int` readers see the floor);
    `grid_px_track_exact_milli` gives its LayoutUnit; the track layouts
    (`_lay_grid_track_layout_inner`, `_grid_exact_track_layout` for `auto`
    lists) carry exact edges and size tracks as snapped-edge differences;
    the grid item records its control pen (`abs_control_pen_origin_record`).
  - gap: `_decl_gap_exact_milli` (px / em) -> `column_gap_px` +
    `column_gap_milli`; the nowrap flex row adds it to `frac_adj_milli`.
    `parse_supported_nonnegative_px` rejected `0.25px`, so the gap was 0.
  - padding: `Style.pad_l_milli` (`_resolve_authored_padding_left_milli`);
    `content_edge_err_at` feeds block / inline / flex / grid / float content
    edges, and a block child snaps from it.
  - float: `g_float_frac_err` counts the float's own `width_milli`; a
    control float records its pen.
  - 4x width: `_decl_width_frac_milli` takes the device LayoutUnit
    (99.12px -> 99.1171875 at k = 4), ROUNDED to the nearest milli
    (`_css_length_layout_unit_milli(.., round_milli = true)`): truncation lost
    up to 1 milli per width and three `33.3px` siblings summed 2.6 milli
    short, which flipped a 1/64 device px glyph phase (one 99.890625 sibling,
    or three 33.25, were fine). Margins keep the truncated milli:
    fractional_horizontal_margin_chrome159_spec pins 0.4em -> 6390, and a
    global rounding failed its AC-8/9.

  Probes (fracfg), base 641bce43537 -> fix, px at 1x / 4x:

  | probe | base | fix |
  |---|---|---|
  | grid tracks (gr, 8 rows) | 29281 / 449946 | 11037 / 175265, all in the 2 `<button>` rows (fenced) |
  | flex gap (fl) | 2557 / 19315 | 0 / 142 |
  | float width (ft) | 2557 / 19315 | 92 / 142 (92 = float `<button>` right column) |
  | padding-left (pd) | 1038 / 7481 | 82 / 142 |
  | float, plain boxes (ff) | 180 / 2062 | 0 / 142 |
  | flex/grid plain boxes (fg) | 7260 / 116062 | 0 / 142 |
  | 4x flex width (fq) | 0 / 508 | 0 / 0 |
  | off-grid 0.13 / 0.37 / 99.13 (og) | 11351 / 172433 | 0 / 142 |

  142 at 4x is the probes' 10px Arial `x` marker (residual (g) above).
  Catalog 1x + 4x stays 0 px on all 8 pages (pixel_diff --pair).
  The residuals this left (input after padding-left at 1x, `fr`+`auto`
  mixed with a fractional track, grid `column-gap`, row gaps,
  `padding-right`) are fixed by the next entry.
- Fractional padding-top/bottom/right, row-gap, grid column-gap, inline
  input at 1x (2026-12-05, fractional_padding_rowgap_colgap_chrome159_spec,
  red 0/9 -> 9/9). Same LayoutUnit rule, vertical axis included:
  - padding: `Style.pad_t_milli/pad_r_milli/pad_b_milli`
    (`_resolve_authored_padding_side_milli`, all shorthand/logical forms).
    Block flow starts `cy_frac` from `pad_t_milli` (via
    `cursor_advance_px/frac` on the origin fraction) and ends with
    `pad_b_milli`; content-box explicit height adds both. The margin-collapse
    predicates must test the milli fields too, or a 0.5px padding-top lets a
    child margin collapse through. Flex rows: `item_top_milli += pad_t_milli`
    and subtract it from `item_outer_milli` (else 2 device rows double
    count at 4x); `pad_l + pad_r` milli feed `margin_err_total`.
  - row-gap: `Style.row_gap_milli` (`row-gap`, and two-value `gap` via
    `_decl_gap_pair_exact_milli` - previously unparsed, so whole px). Flex
    column, flex-wrap lines and grid rows carry a milli cursor, set
    `g_origin_frac_milli` + `box_device_top_record` before each child, and
    return `end_frac_milli`.
  - grid columns: `column_gap_milli` and `pad_l+pad_r` milli reduce the fr
    space in `_lay_grid_track_layout_inner` / the explicit-auto fr branch;
    the last `auto` track gives the fraction back.
  - inline input/select/textarea at k = 1: shift by
    `inline_pen_err_carry_px(run_pen_origin)` (99.5 -> 100).

  Probes (fracrest), base b374ee3bd03 -> fix, px at 1x / 4x:

  | probe | base | fix |
  |---|---|---|
  | stacked padding-top/bottom (pt) | 12100 / 167200 | 0 / 0 |
  | padding page (pu) | 5240 / 56480 | 0 / 0 |
  | row-gap (rg) | 2700 / 33600 | 100 / 1200 |
  | row-gap page (rh) | 3340 / 43272 | 0 / 1600 |
  | column-gap + fr/auto (cg) | 200 / 3280 | 0 / 0 |
  | padding-right (pr) | 100 / 2000 | 0 / 240 |
  | input after padding-left (in) | 204 / 0 | 40 / 0 |
  | #14370 padding-left (pd) | 82 / 142 | 0 / 142 |

  Residuals: a `flex:1` column with a fractional row-gap (whole-px flex
  targets do not give the gap back, so the gap fraction is skipped when
  `col_targets` is set); `row-reverse` + `padding-right`; `align-content:
  stretch` rows of a fixed-height grid; a generic inline-block after a
  fractional line start at 1x (only form controls snap).
- Grid stretch / min-height / centring / flex:1 column gap (2026-12-05,
  grid_flex_stretch_centre_layout_unit_chrome159_spec, red 0/2 -> 2/2).
  Same LayoutUnit rule on the block axis:
  - Stretched auto rows (CSS Grid 12.8, `align-content: normal|stretch`)
    each take free / n truncated onto 1/64 (`grid_row_extra` holds the
    milli rest); rows and items snap from exact edges, so a 51 px grid's
    two rows paint 0..26 and 26..51 (the engine shared 25 + 26). The
    second pass re-lays an item whose origin fraction moved and records
    `box_device_top`/`box_device_extra_h` for it.
  - With no `height`, a definite `min-height` sizes that free space (was
    ignored: 10200 / 163200 px on one row); `min-height > height` clamps.
  - A content-box grid `height` ends past its `padding-top/bottom` milli.
  - Centring in an odd free space (grid `align-items:center`, flex row
    `align-items:center`) puts the item at half the free space in
    LayoutUnits: a 21 px item in 50 px starts at 14.5, painted from 15.
  - `flex:1` column items with a fractional `row-gap`: Chrome grows into
    the free space minus the gap fraction (36 px, gap 0.5: 17.75 each,
    second at 18.25). `col_flex_target_heights` leaves the exact targets
    in `g_col_target_milli` (read right after the call); each item's
    height is its snapped bottom minus top.
  - The GPU layout adapter now fences a `min-height` grid too (the CPU lane
    stretches its rows).
  Probe (inlfrac/av, 10 rows), base 181030facd3 -> fix: 17760 / 281080 ->
  200 / 1800 at 1x / 4x; ac (centred buttons / text): 1597 / 16806 -> 551 /
  9528. Residuals: a grid with `height:50%` of a 61 px parent (30.5 px) -
  percent heights resolve to whole px before layout; an AUTO-height flex
  item is centred from an estimated height (a flex `<button>` 2 px low, so
  the half-px rule is applied to definite heights only); flex-wrap line
  centring (`al_free / 2`, `sl_free / 2`) stays whole px; the row share is
  truncated on CSS 1/64, not device 1/(64k) (4x cells pass).
  Catalog 1x + 4x byte-identical to base.
- Percent / fractional definite heights, flex-wrap fractions, device row
  share, stretched button label (2026-12-05,
  grid_flex_percent_wrap_share_layout_unit_chrome159_spec, red 0/14 ->
  14/14, 16/16 after the review round). Closes the four residuals of the entry above:
  - A percent height is exact: `style_with_percent_height` keeps the whole
    px in `height_px` and the 1/64 rest in `Style.height_frac_milli` (a
    used value, never authored, zeroed by `style_with_height`), and
    `authored_height_frac_milli` reports it like an authored `30.5px`.
    `height:50%` of 61 px paints 0..31 and the next sibling starts at 30.5
    (the block cursor test reads the RESOLVED style, the stored one still
    holds the negative percent sentinel).
  - Grid, flex row, flex column and flex-wrap containers dropped the
    fraction of ANY definite height (an authored `height:30.5px` grid was
    800 px off per row at 1x). `container_height_frac_milli` /
    `container_content_frac_milli` feed it to: the grid free space (minus
    row-gap fractions and a border-box height's padding fractions), the
    flex-row cross size (centre, flex-end, and a stretched item gets the
    fraction as its own `height_frac_milli`), the `flex:1` column free
    space (`g_col_target_milli`, now also without a row-gap fraction), and
    each container's own height and `end_frac_milli`.
  - Flex-wrap: `align-content` shares the exact free space in LayoutUnits
    (two 20 px lines centred in 55 px start at 7.5 / 27.5; `space-around`
    3.75 / 31.25); the rests ride `wrap_frac` and `line_frac[]`. A
    definite-height item is centred / end-aligned on its exact offset in
    the line and its subtree is moved with `box_device_top_shift` (no
    re-layout). The auto-height single-line row does the same in its
    `sl_free` pass, from the exact line size `flex_max_outer_milli` (a
    10 px item beside a 21 px one starts 5.5 down). An auto-height ITEM
    keeps whole px in both.
  - Stretched-row share: truncated on a DEVICE LayoutUnit (free x 64k / n),
    and the LayoutUnits the division leaves go one each to the LAST rows
    (measured: 11 px / 6 rows puts edge 3 at 5.484 -> 5, so not exact and
    not first-rows; 49 px / 50 rows ends on 49 with the last four rows 4
    device px each at k = 4). This matches a per-track `free / tracks
    left` loop. Row extras are differences of cumulative edges, each
    converted to milli once.
  - A `<button>` stretched by a grid track (auto width, 80 px track after
    99.25) had its label pen = whole-px centre + the button's line-start
    error (122.25), because layout records that error as the label's pen
    origin for an auto-width button. Paint now drops that origin when the
    aligned pen finds slack (`_html_draw_ir_stretched_button_label`), so
    the sized-button path pens it at 99.25 + 8 + 14.953125.
  - Review fixes for the entry above: the stretched item's device extra
    height passes only the fraction through `box_device_top_px` (the whole
    height in milli device px overflowed i32 past ~16,700 px); the column
    free space is clamped at 0 (a negative share could hit the -1
    sentinel).
  - The GPU layout adapter fences a percent-height grid too.
  - Review round (gridres/rv, 1936 / 28688 -> 0 / 0, ACs 15-16): the
    auto-height row's free space is the exact line minus the item's own
    LAID-OUT outer size (`flex_item_outer_millis`), never rebuilt from the
    style (a border-box `height:32px;padding:4px` item beside 60 px sits at
    14, a `height:10px;min-height:20px` one at 20). Centre / end offsets
    subtract the item's own height fraction (a 10.5 px item end-aligned in
    30.5 px starts at 20; wrap lines use `wrap_item_frac`), and at k = 1 a
    moved fractional item re-snaps its height from its new top. A flex
    column's definite base keeps its fraction for the growers
    (`base_frac_sum`), and its cursor takes the px of a child ending half
    a px or more past its box. `align-content` never falls back to the
    whole-px share; centre / end go negative when the gap fractions
    overflow (five 6 px lines, `row-gap:0.75px`, in 32 px start at -0.5).
    The GPU adapter also fences any percent height, a flex container with
    a definite height, and `align-items: center | flex-end | end`
    (gpu_web_layout_flex_height_admission_spec, red 2/4 -> 4/4).
  - Follow-up (gridres/fu, 1260 / 20720 -> 0 / 0, ACs 17-18): a column
    grower's exact target adds back its OWN base fraction (`base_frac[k]`;
    10.5 px + 10 px growers in 61 px are 30.75 + 30.25, not 30.25 each),
    and the fraction counts only when the base IS the height: a zero basis
    or a `flex-basis` has none (measured: `flex:1;height:10.5px` grows
    from 0). A content-box base includes its padding fractions. The
    half-px carry applies to non-target items only (it double-counted with
    the exact-target block), and at k = 1 a target that its own padding
    fraction rounded 1 px up takes the target. The `sl_free` / `al_free`
    passes gate on the EXACT free space (at k = 1 a 10.5 px item is an
    11 px box with no whole-px room beside an 11 px sibling, and still
    ends at 0.5). Wrap lines keep an exact cross size (`line_exact`: a
    10.5 px item makes a 10.5 px line, the next line starts there, an
    auto-height container ends on it). The GPU adapter also fences
    `align-self: center | flex-end | end`.
    (The two cases left open here are taken up in round 3 below.)
  - Round 3 (gridres/fy, 8050 / 131000 -> 0 / 0, ACs 19-20): a column
    item that is not flexed is its definite `flex-basis` high, not its
    `height` (`flex:0 0 20px;height:30px` is 20 px; this was wrong for
    whole px too). When the base fractions push the bases past the main
    size the growers SHRINK by flex-shrink x base (two
    `height:10.75px;flex-grow:1` in 21 px are 10.5 each) instead of
    clamping the share to 0 and still adding the fractions. The k = 1
    target fixup needs a definite `height`; an item that could not take
    its exact target carries its own half px. A percent height of an
    ABSOLUTE box is exact (`absolute_child_style`: 50% / 25% of 61 px are
    30.5 / 15.25). The GPU adapter's `align-self` fence is limited to flex
    items.
    Measured, NOT fixed (gridres/fz): a `flex:1` item whose content is
    taller than its share keeps its content height but the siblings do not
    give the space back (auto minimum, Flexbox 9.7 freeze loop;
    `col_flex_shrink_floor_h` knows no min-content for element children):
    0 / 4800. A `flex:1` item with an exact share under 1 px is 1 px
    (`style_with_height(.., 0)` means auto): 200 / 1600; Chrome paints it
    1 px at 1x too, from the rounded top. `align-content: stretch` with an
    AUTO-height item taller than its estimated line shares the free space
    from the estimate (line 2 at 29.75, Chrome 31.25): 180 / 3600; it
    needs the items measured before the share.
  - Round 3 review (gridres/gx, 3300 / 50800 -> 0 / 0, ACs 21-22):
    - `flex-basis` over `height` never goes under the item's automatic
      minimum (Flexbox 4.5): with visible overflow and no min-height the
      used size is max(basis, min(height, content)). The content height
      comes from one trial layout at `height:auto` (floats rolled back).
      `flex:0 0 20px;height:30px` around a 54 px child is 30 px; clipped,
      or around a 10 px child, 20 px.
    - The exact shrink is the Flexbox 9.7 loop over EVERY item with a
      flex-shrink (not only growers): weight = flex-shrink x inner base
      (outer base minus padding and border), frozen at the floor
      (`col_flex_shrink_floor_h` plus `authored_min_height_frac_milli`).
      In 21 px: `height:10.75px;flex-grow:1` beside a plain
      `height:10.75px` are 10.5 each; two with `min-height:10.75px` stay
      10.75. It runs only in the grow branch (whole-px bases under the
      main size AND a grower present, `grow_total > 0`) when the
      fractions do not fit. It does NOT run when the whole-px bases equal
      the main size (`main == sum` returns early) or when nothing grows;
      a whole-px deficit takes the older whole-px loop. Only an item the
      loop really shrank gets an exact target: an item left at its base is
      not a flexed item (an empty sibling stays 0 px, a `flex:0 0 N` one
      keeps its automatic minimum; ACs 23-24, 3480 / 56000 -> 0 / 0).
    - The automatic minimum is one helper (`col_flex_basis_auto_min_milli`)
      and NEVER changes the flex base. A column line that holds an item
      with one is resolved by `col_flex_resolve_auto_min`, the Flexbox 9.7
      loop in milli px for grow and shrink alike: hypothetical size =
      max(base, minimum); grow or shrink chosen from the sum of the
      hypothetical sizes; items with no factor for that direction, or
      (shrinking) a base under their hypothetical size, frozen there;
      then share, clamp, freeze the min violators, repeat. Every other
      line keeps the older paths. Patching the minimum into the older
      paths was wrong three times (raised base: 55 / 45 for two
      `flex:1 1 20px`; a freeze pre-pass that stopped after one freeze; a
      shrink floor that is -1 for items with element children), because
      the caller renders an untargeted item at its minimum while the sums
      counted its base. Measured, with A = `flex:1 1 20px;height:30px`
      around a 54 px child and B = an empty `flex:1 1 20px`: A,B in
      100 px 50 / 50, in 50 px 30 / 20, in 45 px 30 / 15, in 40 px
      30 / 10, in 35 px 30 / 5; A,A,B in 70 px 30 / 30 / 10; `flex:0 1`
      beside B in 100 px 30 / 70; `flex:1 0` beside B in 40 px 30 / 10
      (ACs 27-30). An item gets an exact target when its used size differs
      from its hypothetical size or when it is a grower; an inflexible
      item at its hypothetical size is left to its own layout. An authored
      `min-height` or `min-block-size` switches the minimum off, an
      explicit 0 included; `auto`, `inherit` and the CSS-wide keywords do
      not (read from the raw geometry tokens, `!important` stripped; the
      style value alone cannot tell 0 from auto). Not covered: max-height
      clamps inside the loop, and the container's own min- / max-height
      still picks the main size from the base sum. The trial rolls back
      floats and the inline-entry state.
    - A bottom-anchored absolute box with a fractional height starts that
      fraction higher (`bottom:0;height:50%` in 61 px spans 30.5..61):
      `absolute_box_snap` takes the RESOLVED style's height fraction
      (`h_frac`; `cst` there still holds the percent sentinel).
    - The GPU adapter fences `align-self` centre / end on grid items too
      (the CPU grid honours it, the CUDA grid port does not read it).
    Found while probing, NOT fixed: Chrome paints a flex item like an
    inline-block (atomic, after the block backgrounds of its stacking
    context), so an item overflowing its container shows OVER a later
    block sibling's background; the engine paints in tree order (100 px on
    one probe row at 1x). Probes of overflowing flex items must not put a
    block sibling under the overflow.
  Probes (gridres), base (b9701455790 + #14449 + #14450) -> fix, px at
  1x / 4x:

  | probe | base | fix |
  |---|---|---|
  | percent heights (p1) | 3050 / 29640 | 0 / 0 |
  | authored 30.5px containers (p2) | 5650 / 46720 | 0 / 0 |
  | stretch / end / gap / column / wrap extras (p3) | 3350 / 30240 | 0 / 0 |
  | flex-wrap centring + align-content (w2) | 960 / 10080 | 0 / 0 |
  | auto-height row centring / end (sl) | 180 / 1920 | 0 / 0 |
  | row share, device LayoutUnit (s3) | 0 / 3000 | 0 / 0 |
  | row share remainder (r6, r5) | 400 + 700 / 12400 + 20800 | 0 / 0 |
  | grid buttons (btnplace/bg) | 27 / 0 | 0 / 0 |
  | #14449 probe (inlfrac/av) | 200 / 1800 | 0 / 0 |
  | row-gap (fracrest/rg) | 200 / 1600 | 0 / 0 |

  Residuals: a percent height of an ABSOLUTE box (`absolute_child_style`)
  and of the root still resolve to whole px; a percent of a fractional
  containing height uses the parent's whole px; a stretched flex-wrap item
  and an auto-height centred item keep whole px; `align-content` shares on
  CSS 1/64 (not device); a flex COLUMN's definite height does not add its
  padding fractions; ac (centred auto-height buttons) is unchanged at
  551 / 9528.
- Uniform rounded border at k > 1 is ONE stroked rrect: Blink
  `GraphicsContext::FillDRRect` strokes a "simple" DRRect (same width on all
  sides, isotropic corners, inner radius = outer - width; here width >= 2
  device px and radius > width) as the box inset by w/2, radius r - w/2,
  stroke width w. Skia CPU: SkPathStroker::conicStroke offsets each conic
  corner into quads (tolerance 1/4 device px, split in conic t, not angle),
  then one non-convex nonzero AAA walk over both contours
  (`engine2d_draw_ir_render_stroked_rrect_border`, per-corner part path
  through `sfnt_aaa_fill_path_part_coverage`, quad verb 2, open-move verb 4;
  rrect_stroke_border_4x_chrome159_spec). 1x never reaches
  `_engine2d_draw_ir_render_borders` (1x frames byte-identical); the raster
  lane twin in `simple_web_html_layout_renderer_paint_primitives.spl` keeps
  the ring model, so a 2px rounded border at 1x still differs.
- Select label clip at k > 1 (2026-12-05, closes residual (d) above;
  select_label_clip_device_edge_4x_chrome159_spec, red 0/2 -> 2/2): Blink
  snaps the menulist control clip in DEVICE px, each x edge round(k x exact
  LayoutUnit edge), halves up. Measured at 4x on nine 90 px selects at lefts
  99 .. 99.88: first ink 448 448 449 449 449 450 450 451 452, last ink 655
  655 656 656 656 657 657 658 659. The Draw IR clip stays whole CSS px
  (floor / ceil); `_html_draw_ir_select_label_device_clip_x` adds
  `device-clip-x` = "dl,dr", which `_dir_scale_command` adds to the scaled
  clip after `device-clip`, only for an edge the select sets. Probe 205 -> 0
  px at 4x.
- Right-anchored form control at k > 1 (2026-12-05, closes residual (c)
  above; select_right_inset_device_left_4x_chrome159_spec, red 0/1 -> 1/1):
  Chrome's device left is the right edge minus the DEVICE width (a 72.25 px
  select is 289 device px: `right:100px` spans 511..799). The containing-block
  pass (`abspos_containing_block_pass`) placed it from the whole CSS width
  (73) and the control then shrank by 3 device px, so it sat 3 px left.
  `abs_right_anchor_device_dx` moves the box's device dx by minus its
  device extra width (select, input, textarea; not `<button>`). Probe of four
  right-inset selects: 17825 -> 0 px at 4x. One select whose containing
  block is its parent already matched (shifting it broke it), so that path
  is unchanged; a textarea there is unmeasured. Residuals: a right-anchored
  `type=submit` label sits in the right column but 37 px of glyph phase
  differ; the mixed probe (input / textarea / submit) is still ~29900 px
  off at 4x and 2603 at 1x (same at 1x on base), undiagnosed.
- Right-anchored control in a positioned PARENT, flex parent or the
  viewport (fixed) (2026-12-05, closes the mixed-probe residual above;
  right_anchor_mixed_controls_chrome159_spec, red 0/5 -> 5/5): when the
  parent is the containing block the main pass places the box from
  `absolute_outer_width`, whose shrink-to-fit arm measured the control's TEXT
  max-content (an input's is 0, a select's its label), not its intrinsic
  width, so the box sat that difference right of Chrome (input 177 px,
  textarea 135, select 21 at 1x). An auto-width input / textarea now uses
  `text_control_auto_outer_w`, a select widest option + arrow + frame (a
  control's min = max content). The containing-block pass skips such a box
  (and only restores a viewport-fixed one), so the four main-pass sites
  (block, flex, two wrap paths) call `abs_parent_cb_right_anchor_device_dx`
  after the control's layout. The "select in a relative div already
  matched" note above was wrong (21 px off). Submit label at k > 1: Chrome
  pens it from the EXACT left (right edge minus k x (label + frame)); the
  box paints from right minus its ROUNDED device width, so the label sits
  (device_w - exact)/k off the box column
  (`_html_draw_ir_right_anchored_label_pen_milli`; `right:40px` `Go`:
  0.31 device px). Probe `rt2` on f0c5de073d0 (with #14302): 29863 -> 0 px
  at 4x, 2607 -> 102 at 1x (the 102 is the `Go` label, as on base).
  Left at 1x (any placement, so not right-anchoring): value / label glyph
  phase depends on the text -- `Delta` input 187 px in flow, left- and
  right-anchored alike, `Beta` 0; the same `Go` submit 102 px in one page
  and 158 in another. At 4x the right-anchored text pens in a positioned
  parent are 0 once #14302 records them in the main pass; a LEFT-anchored
  fractional input / submit there is still 252 / 365 px off (submit right
  edge 1 px short), unchanged by this fix.
- `<button>` placed by `right` alone (2026-12-05, closes the fixed / abs
  button residual above; right_anchor_mixed_controls AC-6/7): Chrome keeps
  the edge `right` sets and starts the box at right minus its EXACT width
  (`Alpha`, 1 px border: 48.094 px, 152..199 under `right:100px`). The
  engine placed it the whole 49 px back and snapped the exact width from
  the left, trimming the right edge (151..198). `abs_right_button_w_frac`
  moves the left by -(exact - whole) in `absolute_box_snap` and in the
  containing-block pass (`abs_right_button_x_snap`), and the button's own
  layout keeps that device width (`abs_right_anchored_button`). At k > 1
  the exact width is the DEVICE-shaped one (48.102): the 0.008 px moves
  the label pen across a quarter-device-px glyph phase (Skia rounds the
  pen to 1/4 device px; 635.625 sits on the boundary). Probe 1x 1603 -> 0,
  4x 19102 -> 0; default-border twin 1683 -> 0, 20097 -> 1.
- Chrome raster tiles (measured 2026-12-04): 256 x 256 with ONE border
  texel, pitch 254. Tile i owns device px [254i + (i>0), 254i + 255) and is
  rastered under clip [254i, 254i + 256); a path not contained in that clip
  has its edges chopped there (SkEdgeClipper; inferred from source, the
  pitch is measured: clusters at y 255 / 1017 / 1271 / 1525 / 2033). A
  corner straddling a tile edge moved 40+ levels until clipped per tile
  (`_e2d_path_clip_open`). Any other AAA fill that crosses a tile edge
  (rrect fills, glyphs) is still unclipped.
  2026-12-04, seed f43f68c218e, catalog 4x px over tol 8 (base -> head):
  overview 263 -> 259, html 230 -> 220, css-layout 471 -> 471 (10 new,
  10 fixed, all <= 10 levels on a gradient corner at y ~1530), css-paint
  262 -> 262, forms-media 672 -> 501, animation 459 -> 350, evidence
  57 -> 53, tab-bar 518 -> 336; 1x all identical.
- Inline box / underline x edges at k > 1 (2026-12-04): both come from the
  run's exact DEVICE rect (k x (pen origin + resolved width), milli), not
  k x the whole-CSS-px box. An inline background (`<mark>`) is pixel-snapped,
  each edge rounded on its own: [round(l), round(r)) (53.375..195.59 ->
  53..195; `_html_draw_ir_inline_box_device_x`, via `device-x-offset` +
  `device-extra-width`; only a box without horizontal padding/border that
  starts at its sole run). An underline is NOT snapped: the exact rect is
  anti-aliased, a partly covered end column takes floor(coverage x 256) as
  alpha (409.09375 -> column 409 at 232; `_html_draw_ir_underline_edge`).
  Wrapped runs and runs with edge spaces keep the old k x CSS box
  (inline_box_underline_device_edges_4x_chrome159_spec). Seed f43f68c218e,
  catalog 4x px over tol 8 (base cb625e2d45c -> head): overview 190 -> 4,
  the other 7 frames and all of 1x byte-identical.
- **Chrome reference flag (owner 2026-12-04):** every Chrome CPU reference
  capture adds `--disable-prefer-compositing-to-lcd-text`
  (`check-chrome-catalog-pixel-diff.shs`, both the viewport probe and the
  capture; the three-way gate's CPU frames come from it; the canvas fixture
  headers name it). Chrome CPU raster stays THE reference; the flag only keeps
  an `overflow:auto` scroller in the page raster. Measured seed f43f68c218e on
  release 286f3f83cd8, px over tol 8 (old -> flag): css-layout 4x 70 -> 6 (the
  6 are the list discs). Every other catalog frame at 1x, 4x and 3840x2160,
  and the page_canvas / two_canvas fixtures, are byte-identical with the flag.
  The GPU leg of the three-way gate (`chrome_web_bench.mjs gpu`) does NOT take
  it: it is compared, never the reference. Any new Chrome CPU capture must
  carry the flag, or css-layout 4x is back to 70 px.
- RESOLVED by the flag above (css-layout 4x, 70 px; 2026-12-04, seed f43f68c218e,
  Chrome 159): 64 of the 70 px came from Chrome COMPOSITING the
  `overflow:auto` `.scroll` box at k=4. With the scroller composited, the
  badge pill and the nested section's border land in a cc layer whose
  254-pitch tile grid starts at that layer's ink left. For css-layout that is
  the inventory section's blurred shadow, `4 * (left - 1.5 * blur)` = x 72.
  A seam at x 3122 then chops the pill's left cap. The corners also vanish
  with the flag below; the same mechanism is presumed (no y origin measured).
  - **Proof:** with `--disable-prefer-compositing-to-lcd-text`,
    Chrome vs Simple is 6 px (only the discs).
  - **Predictive:** fitted on the default and blur 12/16/18 captures, the rule
    then called these sweeps before capture. Moving the inventory 14 px left moved the cut to the RIGHT cap only;
    -4 px cut both caps; +6 px cut neither. Blur 13-15 and >= 28 is clean,
    16-24 is dirty.
  - **Not ported:** which layer a chunk joins and what bounds it (Blink
    PaintArtifactCompositor overlap/merge) is not established. The origin rule
    did not transfer to two minimal pages with a composited scroller plus a
    shadowed box. An `overflow:hidden` inventory is an unexplained
    counterexample (0 px where 34 is predicted). A css-layout-specific offset
    would overfit.
  - **Trigger matrix, probes, rejected hypotheses and port outline:**
    `doc/08_tracking/bug/css_layout_4x_composited_scroller_tile_origin_2026-12-04.md`.
  - **Probe trick:** diff Chrome against Chrome with and without that flag at
    tolerance 0 to see what layerization touched.
  other residual, cause not established.
- Canvas text (Chrome on Linux): quarter-px glyph origins at EVERY device
  scale (Blink `WebFontRenderStyle::ApplyToSkFont` forces `setSubpixel`
  unless hinting is full); light autohint (kSlight, y only) at DSF 1, none
  at DSF > 1 (gfx `font_render_params_linux.cc` drops hinting when it turns
  subpixel positioning on). `text_light_hint` in `canvas_api.spl`; two_canvas
  1x 375 -> 0. A stroked path (check mark, radio ring) is ONE SkStroke path
  through one AAA fill: summing convex parts or subtracting an inner oval
  left 17 px a part at 4x (`engine2d_stroked_rrect_path`, `_fcc_mark_path`).
- Traps: a bare `<audio controls>` page paints nothing at 1x (put a block
  before it). Before 2026-12-05 a page whose only text was form-control
  labels (`<input>` value, `<select>` option, `<textarea>`) had no flow text,
  so the 1x router (`_simple_web_engine2d_render_html_pixels_resolved`) sent
  it to the software raster lane and its labels came out GRAY (R = G = B,
  535 px off Chrome). That is why older probe pages carry a dummy
  `<div>x</div>`. Such pages now take the Draw IR lane
  (`_simple_web_engine2d_control_label_document`,
  control_only_page_lcd_label_chrome159_spec). In the interim seed `text.to_int().unwrap_or(..)` returned wrong
  values in a tool ("280" -> 35), parse digits by hand in probes.
- Chrome's tiled CPU raster is already ported: `draw_ir_box_effects.spl`
  (`_E2D_TILE_PITCH` 254, `_e2d_path_clip_open` = SkEdgeClipper). Any AAA
  path that can straddle a tile seam goes through it; every DrawIR
  `path-fill` uses `engine2d_path_fill_tiled_coverage`. Skia makes every
  choice from the WHOLE path, not the clipped part: convex walk only for a
  single convex contour (`sfnt_aaa_path_is_convex`), and then edges wholly
  right of the clip stay as verticals; a non-convex path culls them and its
  general walk fills the open winding to the clip's right. The blitter /
  walk bounds are the whole path's bounds intersected with the tile clip
  (`sfnt_aaa_fill_clipped_coverage` `box`): the part's own bounds dropped
  the open-winding spans (RLE row check), and treating a concave or
  two-contour path as convex was hundreds of px off
  (path_fill_tiled_nonconvex_skia_spec, 0 delta vs a Skia per-tile probe).
  The disclosure triangle's points are 1/1024 px, rounded: on the 1/64 grid
  the 1x tip (0.86 x 675/64 = 580.5/64) lost half a step and one pixel went
  9 levels off (disclosure_triangle_tile_seam_4x_chrome159_spec,
  disclosure_chevron_aa_1x).
- Catalog regression bisect (2026-12-05): the #14272 merge `33244e81645`
  (perf commit `b19e17a4d3c`) took overview/forms-media/animation off 0.00;
  #14324 fixed the aliasing hunks but overview kept 16 px (1x) / 140 px (4x),
  hidden by the gate's 2-decimal %. Cause: alias-free copies use
  `Style.copy_from`, which skipped the nine `resolved_*_milli`/`_q20` and
  `used_face_units` fields, so `_xnode_kern_pair`'s copy kerned from -1 and
  `<a>working anchor</a>.` grew 100 -> 135 px. Any new field on `Style` must be
  added to `copy_from` (style_copy_from_resolved_metrics_spec). To bisect a
  page, `--simple-only` with saved Chrome refs and compare PPM md5 / px with
  `pixel_diff.spl --ref-viewport-rows <H*K> --pair`, not the gate %.
- Table cell vertical-align (2026-12-06, #14531 follow-up): html.css gives
  `thead, tbody, tfoot` the value `middle` and `tr, td, th` the value
  `inherit`, so a plain `<td>` is `middle`. A `<tr>` placed directly in a
  `<table>` sits in the parser's implicit `<tbody>`. `Style.inherit_from` now
  passes the value down from a table, row group or row, and `valign=` maps
  to `vertical-align` on table parts. Chrome 159, `td{height:60px}`:
  - default and `middle`: centred (y 22.5);
  - explicit `baseline` and `valign=top`: top (in a single-line row,
    baseline alignment is the top);
  - `bottom` and `valign=bottom`: bottom (y 45);
  - `<tr valign=top>`: top;
  - an authored `vertical-align` beats `valign`.

  Previously the code centred every value except `top`, because the old
  td default was `baseline`. The cell's content probe must count the last
  child's `margin_b`: the cell is a BFC (Chrome 159 puts
  `<p style="margin:0 0 20px">` at 12.5).

  1x is exact. At 4x (2026-12-06 follow-up, fixed): Chrome's `normal` line
  box for 13.333px Arial is 61/4 = 15.25 px (ascent, descent and gap each
  rounded at size x k). Two separate consumers dropped it:
  - The table-cell slack used the WHOLE-px content height, although the
    block cursor already ended a single line at 15.25 (`cy_frac` 250). The
    cell now records its exact content (`cell_content_exact_record`), and
    the row puts the fraction in the device-top residual
    (`box_device_top_add_milli`). Bottom cells were 1 device px low and the
    1em-margin `<p>` (41.906 px of content) 2 px high; `td{height:40px}`
    with two `<p>` was 2191 px off. All three are now 0.
  - `line_h_frac_milli` returned 0 for `normal` lines, so a wrapped run
    stacked k x the whole CSS line. Chrome stacks device lines: at k=4,
    16px gives 74/4 = 18.5, 13.333px gives 15.25 and 12px gives 55/4 =
    13.75 (negative). It now answers (device line - k x CSS line) / k at
    k > 1, and 0 at k = 1. Blocks of 3-4 wrapped lines went from 18000 px
    to 0 px.

  Row and table heights keep their fraction at k > 1 (2026-12-06, fixed):
  Chrome rows are LayoutUnit tall (a 2-line 13.333px cell row 30.5, a
  1-line row 15.25; rows of 30.5 / 15.25 / 30.5 end at 76.25). The row takes
  the largest `cell_content_exact_at(cell) - cell height` of its tallest
  no-`height` cells, adds it to `table_resid` (milli px the true row top is
  past the whole-px `table_y`, normalised to [-500, 500) by moving
  `table_y`), and each row's cells are laid out with `g_origin_frac_milli =
  table_resid` so their content starts at the true edge. The table returns
  `end_frac_milli = table_resid` (valid only without an authored table
  `height`), so the following block continues from 76.25, not 77. Probe
  (2026-12-06, table_row_height_fraction_4x_chrome159_spec): bars after
  three stacked tables were at 308 / 456 / 540 device px and are 305 / 451 /
  536 (Chrome). Rows with a row-span or `table_resid` outside the cursor
  window keep whole px. Authored `td`, `tr`, and `table` `height` values also
  carry their LayoutUnit fraction at `k > 1` (2026-12-06,
  `table_authored_height_fraction_4x_chrome159_spec`): `td { height: 20.5px }`,
  `td { height: 20.25px }`, `tr { height: 20.5px }`, `table { height: 50.5px }`,
  overflowed `table { height: 20.5px }` (CSS table `height` acts as a minimum,
  so 30.5 px content wins), `position: relative` on an authored-height table,
  and `border-collapse: separate` all land on Chrome 159's exact device rows
  (82 / 187 / 293 / 519 / 665 / 771 / 877 device px). The `Beta` run
  in the second auto column of the valign page is a horizontal glyph phase
  (512 px), which has been there since the base.
- A child with a percent width (2026-12-06) does not fill its parent: it
  ends at the percent of the EXACT room, floored to 1/64 px, so `width:50%`
  of 389.5 ends at 194.75. Inheriting the parent's .5 edge gave 194.5, and
  a whole px gave 194. `width:100%` still lands on the parent's edge. vw
  is stored like % and resolved against the parent (50vw gives 194 at a
  400 px viewport; Chrome gives 200): open.
- Separate open gap, found while probing: auto-table column sizing ignores
  a cell's block child `min-width` / `max-width` (Chrome sizes the column
  to 100 px for `<p style="min-width:100px">`; Simple uses the text width).
  `table_cell_sole_text_run` now refuses such blocks, but the column width
  itself is still wrong.

## Pixel-compare resolution rule (owner, 2026-11-15)

- **Never lower resolution to meet a perf budget or to make a compare pass.**
  Low resolution itself is the problem, on BOTH sides: the Simple render AND
  the reference capture (Chrome, Skia). A low-res reference is as invalid as a
  low-res Simple render. Downscaling, a smaller viewport, a lower DPI, blur or
  widened tolerance that
  hides a real difference is a defect, not a fix. Fix the renderer or the perf.
- **Text compares:** a rasterized vector (outline) font must be rendered at
  **300 DPI or more** (CSS device scale >= 3.125, i.e. 16px text >= 50 device px)
  so glyph shape, not hinting noise, is compared. Otherwise use a
  **pixel-based (bitmap) font** at its native size, where every pixel is exact
  and tolerance can be 0.
- A text compare must assert a pass bar (differing pixels / max channel delta).
  A diagnostic that only checks "it ran" is not a compare.
- Inspect pairs with `SIMPLE_COMPARE_VIEW=stay|auto` (A / B / DIFF panes).

Current gap (checked 2026-11-15):
`test/03_system/gui/pixel_compare/chromium_vs_simple_text_spec.spl` renders a
vector font (Liberation Mono 16px, smoothing off) at 1x / 96 DPI into 320x240
and only asserts `diff >= 0` — it violates both rules. Its Chrome capture
`build/pixel_compare/electron_simple_text.json` is also absent on Windows, so it
cannot run here. Fix: capture at device scale >= 3.125 (or switch the fixture
to a bitmap font) and assert a real threshold.
- Skia oracle for raster AA questions (2026-12-04): a clang++ scratch program
  against `~/skia-n2/skia/out/simple-upstream-ganesh-vulkan/libskia.a` is
  Chrome-exact only with Chromium's config: rebuild `SkGeometry.cpp` with
  `-DSK_SUPPORT_LEGACY_CONIC_CHOP` and take Chrome 159's (8a40104d31d)
  `aaa_walk_convex_edges`; link with `-fno-rtti`. With that, the 19 px disc
  equals Chrome in every cell and `engine2d_oval_fill_aaa_grid` /
  `engine2d_rrect_fill_aaa_corner_cells` are bit-exact against it; the last
  4x disc pixels (overview 4, html 2, css-layout 6, css-paint 7) went to 0.
  Detail: web_render_css_parity skill.md, 2026-12-04 AAA walk section.
- Fractional font size residuals (2026-12-05): neither was the computed
  size. (1) At 1x the stager hangs glyphs from the face ascent at the
  WHOLE px size of the command, layout from the float size; where the two
  round apart (14.666666 px: 13 against 14; 16.5 px: 15 against 14) the
  ink was one row off. `_html_draw_ir_resolved_text_command` carries the
  difference at k = 1, as `text_device_painter_dy` does at k > 1. Measure
  it with a 1 px inline-block on the baseline: if the marker row matches
  Chrome and the ink does not, it is the painter, not layout. (2) A
  fractional run's pens must stay exact (font units x 26.6 size), not
  milli: 4099 units at 2730/64 px is 85.37498 px, 1/65536 px under a
  quarter tie, and milli rounding put it on the tie and up a phase. To
  place a Chrome pen against a tie, move the run by 1/64 device px
  (`left` in 1/256 CSS px at 4x) and watch which row flips.
  Detail: `doc/08_tracking/bug/authored_font_size_sub_milli_3x_2026-12-05.md`.

## Vulkan lane on the catalog (2026-12-05)

Vulkan (NVIDIA GB10) is byte-identical to cpu_simd on the 8 catalog pages and
the 8 canvas_chrome probe pages at 1x and 4x, and at odd, narrow and 4K
viewports, so a catalog gap against Chrome CPU is never Vulkan-specific today.
Numbers and traps: `../engine2d_vulkan_parity/skill.md`, same date.

## Arabic autohint style (2026-12-07)

- **Cause of the k=1 Arabic extra top row** (`glyph_vertical_raster_phase_chrome159`
  AC-3, row 40 vs Chrome 41): the light autohinter had no `arab` style, so
  Noto Sans Arabic codepoints fell to `none` and its shaped glyph ids (which
  have no cmap entry) took the Latin default. Latin zones fit the alef top to
  768 (12 px); FreeType's Arabic zones fit it to 704 (11 px).
- **Port** (`sfnt_af_latin.spl`, `sfnt_glyf.spl`): `AF_STYLE_ARAB` = 7
  (`none` stays 6, so cache keys do not move). Blue zones from `afblue.dat`
  (top ا إ ل ك ط ظ, bottom ت ث ط ظ ك, neutral joining ـ), standard chars
  ل ح ـ, bottom-to-top, `af_arab_uniranges` / nonbase ranges from
  `afranges.c`. A neutral zone keeps flat extrema only (aflatin.c, skrifa
  `blues.rs`); applied to `arab` alone so `deva` stays byte-identical.
- **GSUB coverage** (skrifa `Shaper::compute_coverage`, `autohint_shaping` is
  a default feature): output glyphs of every lookup under script `arab` (all
  LangSys + default, FeatureVariations alternates, contextual lookups followed
  into nested lookups, Extension unwrapped) take `arab` unless a cmap
  codepoint of another scanned style reaches them. A font without an `arab`
  GSUB script takes no extra step.
- **Exactness check:** a clang-built probe over the system FreeType 2.13.2
  (`FT_LOAD_TARGET_LIGHT | FT_LOAD_FORCE_AUTOHINT`) gives the same hinted
  y (26.6) as `af_style_hint_points(AF_STYLE_ARAB, ...)` for 26 Noto Sans
  Arabic glyphs at 13 sizes (11..40 px, 338 outlines), and the same for 13
  Noto Sans Devanagari glyphs at 4 sizes (the Devanagari row-81 gap is not
  the cmap-glyph hinter).
- **Not modelled, stated:** skrifa assigns still-unassigned glyphs to `hani`
  (afglobal.h `AF_STYLE_FALLBACK`); Simple keeps its dominant-script default
  (`latn` for Noto Sans Arabic, e.g. the space). Scripts Simple has no style
  for (hebr, armn, ...) are not part of the cmap-first exclusion.
