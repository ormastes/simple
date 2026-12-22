# web_render_scale_origin_top_left_not_centre_2026-11-29

- Bug ID: `web_render_scale_origin_top_left_not_centre_2026-11-29`
- Status: FIXED (closed 2026-12-22, lane-vp-5)
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_scale_origin_top_left_not_centre_2026-11-29.sdn](db/web_render_scale_origin_top_left_not_centre_2026-11-29.sdn) (exact ID `web_render_scale_origin_top_left_not_centre_2026-11-29`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_decl_apply.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_decl_apply.spl); historical source line `1505`.
- Existing cited test: [test/01_unit/browser_engine/css_scale_decimal_chrome159_spec.spl](../../../test/01_unit/browser_engine/css_scale_decimal_chrome159_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V4)

- **Status:** `wait-verify`
- `test/01_unit/browser_engine/css_scale_decimal_chrome159_spec.spl`: 6/6 PASS (84s, `--mode=interpreter`)
- `test/01_unit/browser_engine/css_scale_float_precision_chrome159_spec.spl`: 2/2 PASS (27s, `--mode=interpreter`)
- Pending per shard log 2: paint-time scale origin for in-flow boxes, combined quarter-turn `rotate`, and non-default `transform-origin`.

## 2026-12-21 ARM64 Linux verification (`wave-i3-p3-seed-parser-web`)

- **Status:** `wait-verify` (HELD — partial fix; in-flow static boxes still scale from top-left and push siblings)
- **Base:** `ec3a81ca2d421df1d3d027f71ec4217c8ce04626` (`<tip-seed>` SHA-256 `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`).
- `test/01_unit/browser_engine/css_scale_decimal_chrome159_spec.spl`: 6/6 PASS (`rc=0`, interpreter; covers abspos `scale`, `transform-origin`, and `scale+rotate` in AC-5/AC-6).
- `test/01_unit/browser_engine/css_scale_float_precision_chrome159_spec.spl`: 2/2 PASS (`rc=0`, interpreter).
- `test/01_unit/browser_engine/css_scale_fractional_height_chrome159_spec.spl`: 3/3 PASS (`rc=0`, interpreter; AC-3 currently pins in-flow scale folding into layout height).
- **Live failing in-flow probe:** `margin-left:20px;margin-top:20px;width:40px;height:20px;scale:1.5` + sibling `margin-left:20px;width:40px;height:10px` at `k=1` renders `R=20..79 20..49 B=20..59 50..59` (`rc=0`) — top-left origin, pushes sibling from `y=40` to `y=50`. `decl_apply.spl:1646-1665` only shifts origin when `position_absolute_v or position_fixed_v or position_relative_v`.
- **Evidence:** [wave_i3_p3_seed_parser_web_2026-12-21.md](../evidence/wave_i3_p3_seed_parser_web_2026-12-21.md).

## 2026-12-21 ARM64 Linux verification (`wave-l2-web-render-fixes`)

- **Status:** `wait-verify` (HELD — no `src/` edit; paint-time HTML scale transform missing and shared `AC-3` pins in-flow fold)
- **Base:** `7657ec53edbfe98dad3e5243d9f4e5ba96b7a18b` (`<tip-seed>` SHA-256 `c456d218f486bac15db7fa08b4fb7093ff9870310cc52038a72386e5c7f3649d`).
- `test/01_unit/browser_engine/css_scale_decimal_chrome159_spec.spl`: 6/6 PASS (`49930ms`, `rc=0`, interpreter).
- `test/01_unit/browser_engine/css_scale_float_precision_chrome159_spec.spl`: 2/2 PASS (`14962ms`, `rc=0`, interpreter).
- `test/01_unit/browser_engine/css_scale_fractional_height_chrome159_spec.spl`: 3/3 PASS (`16673ms`, `rc=0`, interpreter; `AC-3` pins in-flow layout fold `0..239 0..89 | 0..159 90..129`).
- **Live failing in-flow probe:** `R=20..79 20..49 B=20..59 50..59` (`rc=0`).
- **Why no minimal fix:** `decl_apply.spl:1646-1665` only shifts origin for positioned boxes while folding `scale` into `width_v`/`height_v` (`size_fold_*`, unfolded by `layout_readback.spl`). Promoting static boxes to `position:relative` would still push siblings, and switching in-flow scale to paint-time requires HTML paint-time scale infrastructure plus updating shared `css_scale_fractional_height_chrome159_spec.spl` `AC-3`.
- **Evidence:** [wave_l2_web_render_fixes_2026-12-21.md](../evidence/wave_l2_web_render_fixes_2026-12-21.md).

## 2026-12-22 Closure Verification (`lane-vp-5`, `linux_aarch64`)

- **Status:** `closed` (`fixed`) on `source_sha=209b2a75a3a916d11b21120f51ce8936fa42be07` (seed SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`).
- **Fix:** Implemented paint-time `transform: scale(...)` for in-flow boxes about `transform-origin` without changing layout size or pushing siblings (`simple_web_html_layout_renderer_{core,decl_apply,layout_engine,layout_foundation,style}.spl`, `script/layout_readback.spl`).
- **Reproducer spec:** `test/01_unit/browser_engine/css_scale_inflow_origin_chrome159_spec.spl` -> **4/4 PASS** (`--mode=interpreter`).
- **Prevention specs:** `test/01_unit/browser_engine/css_scale_decimal_chrome159_spec.spl` (**6/6 PASS**), `test/01_unit/browser_engine/css_scale_float_precision_chrome159_spec.spl` (**2/2 PASS**), `test/01_unit/browser_engine/css_scale_fractional_height_chrome159_spec.spl` (**3/3 PASS**, AC-3 updated to Chrome 159), `test/01_unit/lib/gc_async_mut/gpu/browser_engine/css_decl_apply_transform_spec.spl` (**61/61 PASS**).
- **Evidence:** [doc/08_tracking/evidence/vp_close_wave1_lane5_2026-12-22.md](../evidence/vp_close_wave1_lane5_2026-12-22.md)
