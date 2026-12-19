# WM scenes through the web-render lane compose visually scrambled layout

- **Status:** OPEN (P3) — LARGELY RESOLVED 2026-07-03 — "scrambled" was translucency, not layout.
  Chrome ground-truth render of the same HTML proved geometry was correct all
  along. Two-part fix landed: (1) renderer parses solid `background`/
  `background-color` rgba() alpha-aware and composites via blend_opacity
  (software lane); (2) Metal MSL `kernel_draw_rect_filled` now does Porter-Duff
  src-over bit-identical to the CPU `blend()` (engine2d lane; parity harness
  `rect_blend` scene pins it, 0 mismatches). wm_scene_windows capture after:
  ink 369k→32k px, max_glyph_run 295→13 (with the stroke-narrow glyph
  discriminator in the evidence driver). RESIDUAL (still open below):
  backdrop-filter blur is unimplemented, so translucent window glass reveals
  sharp detail beneath instead of Chrome's frosted look; host_compositor lane
  render still exceeds the gate timeout (per-window full CSS render per frame).
- **Date:** 2026-07-03
- **Severity:** high for WM-on-web production readiness (text sizing itself is fixed)
- **Evidence:** `build/wm_gui_window_drawing/wm_scene_css.png`, `build/wm_gui_window_drawing/wm_scene_windows.png` (gate: `scripts/check/check-wm-gui-window-drawing-evidence.shs`)

## Findings (capture-verified, driver with CONST_NAMES fix, 1024x768)

1. `wm_scene_css` (standard_wm_scene): renders as one flat blue field with a
   topbar strip + "workspace" chip. The scene's windows / taskbar / launcher
   elements are not visible as distinct surfaces (either covered by a
   full-viewport surface, positioned off-view, or their absolute geometry is
   lost during CSS cascade/layout). Pixel floors pass (non_bg/ink/accent) —
   they count classes of pixels, not structure, so this scene is a
   false-comfort pass.
2. `wm_scene_windows` (shared_wm_scene_to_chromed_wm_scene, 3 windows +
   taskbar): now renders end-to-end (previously crashed on the interpreter
   CONST_NAMES bug, fixed in `interp_const_names_branch_val_poisons_var_2026-07-03.md`),
   render 634s. Small text is correctly sized and readable (Cancel/Block/
   Terminal/win-1/win-3/09:41 etc.), taskbar strip present at bottom — but
   window frames are NOT composed as coherent rectangles: content fragments
   scattered and overlapping across the canvas, large bare exact-white panels,
   big unpainted dark regions.
3. Gate metric gap: `max_glyph_run_px` keys on exact-white pixels assuming
   "text ink is exact white, panels are near-white". The chromed scene paints
   exact-white content panels, so vertical runs hit 222px and trip the <40
   giant-glyph floor without any giant text. Detector needs a
   structure-aware refinement (e.g. cap run width, or require dark
   neighborhood) before it is meaningful on scenes with white surfaces.

## Suspected root

Same CSS layout divergence family being worked in the cross-engine parity
lane (`doc/08_tracking/bug/simple_web_widget_css_divergence_vs_chromium_2026-07-03.md`):
absolute-position/containing-block and flex composition errors scramble
`scene_to_html()` output. Re-run this gate after the parity fixes land; then
split whatever remains into scene-HTML vs renderer bugs.

---

## 2026-12-08 — ARM64 Linux P3 audit (a3-5)

- Released stale `fixing` claim (`session=NONE`, `2026-11-09T23:46:56Z`) back to `open`. Residual `backdrop-filter` blur and `host_compositor` gate timeout remain open.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Verified on ARM64 Linux (`--mode=interpreter`): `simple_web_backdrop_admission_spec.spl` `3/3 PASS`, `glass_css_backdrop_admission_spec.spl` `5/5 PASS`; `backdrop_filter_blur_chrome159_spec.spl`, `wm_scene_spec.spl`, and `wm_scene_css_render_perf_spec.spl` timed out at 50s (`rc=124`).
- `simple_web_html_layout_renderer_compose_support.spl:564` (`cpu-raster-backdrop-sampling-unavailable`) and `simple_web_html_layout_renderer_core.spl:2297` (`native-device-backdrop-path-pending`) confirm residual `backdrop-filter` blur and `host_compositor` gate timeout remain `open`.


## 2026-12-09 Verification Addendum (`W7-9`)

- **Status:** remains `open`
- **Host specs verified (`--mode=interpreter --no-session-daemon --sequential`):**
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_backdrop_admission_spec.spl`: `3 passed, 0 failed`
  - `test/01_unit/lib/common/ui/glass_css_backdrop_admission_spec.spl`: `5 passed, 0 failed`
  - `test/01_unit/os/compositor/wm_aetheric_web_material_spec.spl`: `1 passed, 0 failed`
  - `test/01_unit/browser_engine/backdrop_filter_blur_chrome159_spec.spl` and `test/01_unit/os/compositor/wm_scene_css_render_perf_spec.spl` timed out at 55s (`rc=124`).
- `simple_web_html_layout_renderer_compose_support.spl:564` (`cpu-raster-backdrop-sampling-unavailable`) and `simple_web_html_layout_renderer_core.spl:2297` (`native-device-backdrop-path-pending`) remain open alongside the `host_compositor` gate timeout.

## 2026-12-16 Windows seed run (c1-web-layout)

Seed `simple-local-20261205-lazyjit-beta.exe`, interpreter, tip `5b699409231`:

| spec | verdict |
|---|---|
| `test/01_unit/browser_engine/backdrop_filter_blur_chrome159_spec.spl` | executed=3 passed=3 |
| `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_backdrop_admission_spec.spl` | executed=3 passed=3 |
| `test/01_unit/os/compositor/wm_scene_css_render_perf_spec.spl` (62 s) | executed=5 passed=3 failed=2 (pinned FNV pixel goldens differ) |
| `test/01_unit/os/compositor/wm_scene_spec.spl` (42 s) | executed=47 passed=30 failed=17 (adler32/crc32 helper checks + quality metrics) |

The backdrop blur residual is implemented (Chrome 159 spec green); the earlier timeouts were host speed. Still failing:
the checksum helpers in `wm_scene_spec` (16 failures, proven unrelated to layout), and two perf goldens (drift; re-pinning needs a Chrome oracle) plus overview width 720 vs 180 (not yet triaged against the layout lane).
2026-12-17 status update: **verification_pending** (commit e609b1e1122 landed; pending timing of the three timed-out specs on a binary that can run `test`). Only the 16 checksum failures are proven unrelated; the two pixel goldens and overview width 720 vs 180 are not yet triaged against the layout lane.

## 2026-12-18 Windows Verification (Lane 4, `Simple v1.0.0-rc.1`)

- **Host / Binary:** `windows_x86_64`, `source_sha=9767541118618aa891bf2b684ce41f355148a056`, `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`SIMPLE_LIB=src`, `SIMPLE_EXECUTION_MODE` unset)
- **Measured results:**
  - `test/01_unit/lib/common/ui/glass_css_backdrop_admission_spec.spl`: PASS (`5/5 ... ok`, `rc=0`, `238.21s`)
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_backdrop_admission_spec.spl`: PASS (`3/3 ... ok`, `rc=0`, `235.24s`)
  - `test/01_unit/browser_engine/backdrop_filter_blur_chrome159_spec.spl`: TIMEOUT (`242.34s`, >240s bound)
  - `test/01_unit/os/compositor/wm_aetheric_web_material_spec.spl`: TIMEOUT (`242.52s`, >240s bound)
  - `test/01_unit/os/compositor/wm_scene_css_render_perf_spec.spl`: TIMEOUT (`241.95s`, >240s bound)
  - `test/01_unit/os/compositor/wm_scene_spec.spl`: TIMEOUT (`243.04s`, >240s bound)
- **Disposition:** Kept `verification_pending`. Backdrop admission unit specs pass, while the 4 render/compositor specs timed out and untriaged pixel golden / overview card width drift remains open.

## 2026-12-19 Windows Seed Verification (Wave 8, `w8-backdrop-blur-20261219`)

- **Host / Binary:** `windows_x86_64`, `base_sha=28ec703731e946ca44179205e0f5dbbe060f1a15`, `C:/dev/keep/seeds/simple-local-20261205-lazyjit-beta.exe test <spec> --timeout 180` (`SIMPLE_LIB=src`, sequential)
- **Source inspection:** `backdrop-filter: blur()` is already implemented across raster, `cpu_simd`, and Vulkan (`e609b1e1122` in `simple_web_html_layout_renderer_paint_raster.spl`, `draw_ir_adv.spl`, `draw_ir_box_effects.spl`); `simple_web_html_layout_renderer_compose_support.spl:564` and `simple_web_html_layout_renderer_core.spl:2314`/`2332` are WM material provenance strings. `src/lib/**` left untouched.
- **Measured results:**
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_backdrop_admission_spec.spl`: PASS (`3/3`, `10s`)
  - `test/01_unit/lib/common/ui/glass_css_backdrop_admission_spec.spl`: PASS (`5/5`, `13s`)
  - `test/01_unit/os/compositor/wm_aetheric_web_material_spec.spl`: PASS (`1/1`, `28s`)
  - `test/01_unit/os/compositor/wm_scene_spec.spl`: PASS (`43/43`, `51s`; prior 17 failures fixed)
  - `test/01_unit/lib/common/render_scene/executor_blur_clip_spec.spl`: PASS (`2/2`)
  - `test/01_unit/os/compositor/wm_glass_theme_evidence_spec.spl`: PASS (`7/7`, `45s`)
  - `test/01_unit/os/compositor/wm_scene_css_render_perf_spec.spl`: FAIL (`4/5 passed, 1 failed`, `72s`; `100x100` CSS FNV1a `9993527128587888802 != 4029685309664493365`; `80x60`/`320x200`/`800x600`/narrow spans pass)
  - `test/01_unit/browser_engine/backdrop_filter_blur_chrome159_spec.spl`: TIMEOUT (`180s` budget; example 1 `raster` passed before timeout on device-scale-4 `cpu_simd`/`vulkan`)
  - `test/01_unit/browser_engine/backdrop_filter_color_functions_chrome159_spec.spl`: TIMEOUT (`180s` budget; examples 1-2 `raster`/`cpu_simd` passed before timeout on example 3)
- **Disposition:** Kept `verification_pending`.

## 2026-12-19 Windows Seed `--timeout 600` & `100x100` Font-Golden Root Cause (`goal-win-w1-wm-bcrypt`)

- **Host / Binary:** `windows_x86_64`, `base_sha=b9d4e0ff05204922aa151ec802df0bfc1152034c`, `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe` (`sha256=f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`, `SIMPLE_LIB=src`, `--mode=interpreter`)
- **Measured results:**
  - `test/01_unit/browser_engine/backdrop_filter_blur_chrome159_spec.spl --timeout 600`: **PASS** (`3/3`, `7m32s`, `rc=0`)
  - `test/01_unit/browser_engine/backdrop_filter_color_functions_chrome159_spec.spl --timeout 600`: **PASS** (`3/3`, `3m28s`, `rc=0`)
  - `test/01_unit/os/compositor/wm_scene_css_render_perf_spec.spl --timeout 300`: **FAIL** (`4/5 passed, 1 failed`, `2m01s`, `rc=1`; `100x100` CSS FNV1a `9993527128587888802 != 4029685309664493365`)
- **Root cause of `100x100` CSS FNV1a mismatch:** `80x60` puts `.label` (`y=60`) offscreen so no TTF glyphs render (`5403814403399381108` is host-font-independent and passes on both Linux and Windows); `320x200` and `800x600` take the direct-rect 5x7 bitmap path (`>10000` px cap) and pass on both OSes. `100x100` takes the CSS raster lane and renders `.label` `"Simple Web WM"` (`font: 600 12px system-ui`, `x=68, y=60`), where `src/lib/nogc_sync_mut/text_layout/font_provider.spl:84` selects `/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf` on Linux (`4029685309664493365`, pinned in `d95247e7b00` from `c19ab87bf83`) vs `C:/Windows/Fonts/arial.ttf` on Windows (`9993527128587888802`; `.glass` at `(60,80)` remains `0xFF2C455D` vs Edge `0xFF2C445D`).
- **Stage-4 native check:** `bootstrap-rc-1.0.0-rc.76\simple.exe` (`sha256=63bce82fe6d8de8f723fd9c66d47985fd67cb1fab2098ffb57f1ee1937c8d234`) `native-build` ICEs on Windows with `secure temporary directory creation failed` in `lib.nogc_sync_mut.spec` (`build/ice/22388_6975083989180992355/ice_receipt.tsv`).
- **Disposition:** Kept `verification_pending`. Evidence: `doc/08_tracking/evidence/goal_win_w1_wm_bcrypt_2026-12-19.md`.
