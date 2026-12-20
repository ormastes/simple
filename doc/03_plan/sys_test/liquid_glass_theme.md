# System Test Plan: Optical Liquid Glass v2 (`liquid_glass_theme`)

**Feature:** `liquid_glass_theme` ("Optical Liquid Glass v2 — Prism Hydro & Analytical Spring Motion")
**Requirements:** [liquid_glass_theme.md](../../02_requirements/feature/liquid_glass_theme.md)
**NFRs:** [liquid_glass_theme.md](../../02_requirements/nfr/liquid_glass_theme.md)
**Architecture:** [liquid_glass_theme.md](../../04_architecture/liquid_glass_theme.md)

## 1. Planned Test Suites

- **Unit — Optical Config, Concentric Geometry & Spring Physics:**
  `test/01_unit/lib/common/ui/liquid_glass_v2_spec.spl`
  `test/01_unit/lib/common/animation/spring_analytical_spec.spl`
- **Unit — Engine2D 3-Pass Gaussian, Meniscus Snell, Fresnel & Scrim Audit:**
  `test/01_unit/lib/gc_async_mut/gpu/engine2d/liquid_glass_v2_material_spec.spl`
- **Unit — TUI Escape Fix, `SgrState` & `TuiLiquidPalette`:**
  `test/01_unit/lib/nogc_sync_mut/tui/tui_style_escape_spec.spl`
  `test/01_unit/app/ui_tui/tui_liquid_glass_spec.spl`
- **Integration — Theme Package, DrawIR, Compositor Animation & 8 App Migrations:**
  `test/02_integration/app/ui/liquid_glass_theme_apps_spec.spl`
- **System Feature Spec (SPipe):**
  `test/03_system/app/ui/feature/liquid_glass_theme_spec.spl`
- **Generated SPipe Manual:**
  `doc/06_spec/03_system/app/ui/feature/liquid_glass_theme_spec.md` (auto-generated Markdown + embedded screenshot references; zero `.spl` files under `doc/06_spec/`)

## 2. Requirements & NFR Traceability Matrix

| ID | Verification Scope & Concrete Oracle | Spec Suite |
| --- | --- | --- |
| `REQ-LIQUID-001` | `load_theme_package("liquid_light")` & `"liquid_dark"`, `validate_theme_package` = 0 issues, v1 aliases (`fluid_light`, `fluid_dark`, `liquid`) resolve cleanly | `liquid_glass_v2_spec.spl`, `liquid_glass_theme_spec.spl` |
| `REQ-LIQUID-002` | `g2_squircle_sdf` smooth corner coverage (`p=4600`) & `concentric_corner_radius` hierarchy (`24 -> 16 -> 8 -> 6`) | `liquid_glass_v2_spec.spl`, `liquid_glass_v2_material_spec.spl` |
| `REQ-LIQUID-003` | DrawIR emits `backdrop-filter-realized-blur-radius-px = 24 / 36` (no `cpu-blur-radius-bounded-to-4`); checkerboard variance reduction `> 95%` | `liquid_glass_v2_material_spec.spl`, `liquid_glass_theme_spec.spl` |
| `REQ-LIQUID-004` | Horizontal calibration line behind panel: `0px` vertical shift for `d_sdf > meniscus_width_px`, non-zero Snell curvature for `0 <= d_sdf <= meniscus_width_px` | `liquid_glass_v2_material_spec.spl`, `liquid_glass_theme_spec.spl` |
| `REQ-LIQUID-005` | Inset shadow preservation (`box-shadow-inset-count >= 1`), dual-angle Schlick Fresnel TL highlight > interior > BR rim, clamped pointer specular boost | `liquid_glass_v2_material_spec.spl`, `liquid_glass_theme_spec.spl` |
| `REQ-LIQUID-006` | `LiquidGlassOpticalAuditV2` over white `#FFFFFF`, black `#000000`, and 2px striped backdrops passes `worst_contrast_milli >= 4500` (AA) & `>= 7000` (AAA/body) | `liquid_glass_v2_material_spec.spl`, `liquid_glass_theme_spec.spl` |
| `REQ-LIQUID-007` | Analytical `SpringConfig.{snappy,smooth,gentle,tactile}` presets, velocity-continuous `spring_set_target`, `LiquidPillIndicator` & `LiquidRippleWave`, `AnimationController` wired into `compositor.spl` | `spring_analytical_spec.spl`, `liquid_glass_theme_spec.spl` |
| `REQ-LIQUID-008` | `prefers-reduced-motion` <= 80ms collapse (`overshoot == 0.0`), `reduce_transparency` mineral porcelain fallback (`contrast >= 7000` milli) | `spring_analytical_spec.spl`, `liquid_glass_theme_spec.spl` |
| `REQ-LIQUID-009` | `nogc_sync_mut/tui/style.spl` emits `0x1B` ESC; `Screen._scan_token_style` `SgrState` preserves Z2 BG across colored FG splice; `render_tui_panel` emits directional TL/BR RGB borders | `tui_style_escape_spec.spl`, `tui_liquid_glass_spec.spl`, `liquid_glass_theme_spec.spl` |
| `REQ-LIQUID-010` | Eighth-block (`\u{258f}..\u{2588}`) progress rendering across 128 sub-steps, `TrueColor`/`256`/`Ansi16`/`NO_COLOR` fallback matrix, `idle_redraws == 0` when settled | `tui_liquid_glass_spec.spl`, `liquid_glass_theme_spec.spl` |
| `REQ-LIQUID-011` | All 8 GUI apps (Browser, Office, IDE, Caret, Dashboard, WM Showcase, UI Showcase, Desktop Shell) adopt active `ThemeRenderSnapshot` (`liquid_light` & `liquid_dark`) with zero hardcoded slate leaks | `liquid_glass_theme_apps_spec.spl`, `liquid_glass_theme_spec.spl` |
| `REQ-LIQUID-012` | Flagship `liquid_showcase` launches at `1280x800` GUI + TUI companion for both `liquid_light` & `liquid_dark`, producing deterministic pixel & ANSI evidence | `liquid_glass_theme_spec.spl` |
| `NFR-LIQUID-001..006` | Contrast audit (`>=4.5:1` / `>=7.0:1`), `O(1)/px` timing ratio (`r=36 / r=4 <= 1.15`), `dt`-invariance `< 1e-6`, `0` idle TUI wakes, `<= 80ms` reduced motion, 100% v1 `Engine2dGlassMaterialConfig` / wire parity | `spring_analytical_spec.spl`, `liquid_glass_v2_material_spec.spl`, `tui_liquid_glass_spec.spl`, `liquid_glass_theme_spec.spl` |

## 3. Screenshot & TUI Capture Plan

### 3.1 Artifact Output Locations
- **Committed SPipe Manual Evidence Images (PNG + ANSI renders referenced by `doc/06_spec/...`):**
  `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/`
- **Raw / Ephemeral Test Capture Artifacts (PPM, JSON audit logs, raw ANSI dumps):**
  `build/test-artifacts/03_system/app/ui/feature/liquid_glass_theme_spec/`

### 3.2 Capture Matrix

| Capture ID | Mode & Resolution | Theme & Flags | Committed PNG / Evidence Asset | Automated Verification Checks |
| --- | --- | --- | --- | --- |
| `CAP-GUI-DARK` | `liquid_showcase` GUI `1280x800` | `liquid_dark` ("Abyssal Prism"), normal motion | `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/gui_liquid_dark_1280x800.png` | Non-blank checksum, meniscus refraction vs 0px interior grid stability, TL Fresnel rim > interior, WCAG badge `>= 4.5:1` / `>= 7.0:1` |
| `CAP-GUI-LIGHT` | `liquid_showcase` GUI `1280x800` | `liquid_light` ("Crystal Daylight"), normal motion | `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/gui_liquid_light_1280x800.png` | Polarity check (`desktop_fill` light), adaptive scrim contrast proof over dark/striped test strip, squircle corner AA |
| `CAP-GUI-REDUCED` | `liquid_showcase` GUI `1280x800` | `liquid_dark`, `reduced_motion=1`, `reduce_transparency=1` | `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/gui_liquid_mineral_reduced_1280x800.png` | Mineral frosted fallback `#121B2E` rendered, specular hairline retained, transition settle `<= 80ms` |
| `CAP-GUI-MOTION` | Headless spring timeline capture | `snappy` pill transition + `LiquidRippleWave` keyframes (`t=0, 40, 120, 240ms`) | `build/test-artifacts/03_system/app/ui/feature/liquid_glass_theme_spec/motion_keyframes/*.ppm` | Pill `x_spring` monotonic/calm settle (`overshoot <= 0.5%`), velocity continuity on retarget |
| `CAP-TUI-TRUE` | `liquid_showcase --tui` `100x32` | `liquid_dark`, `COLORTERM=truecolor` | `doc/06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/tui_truecolor_dark.txt` | `\u{001b}[48;2;...m` Z0..Z4 background preservation across splices, TL/BR lit `╭─╮` & `┏━┓`, eighth-block `▏..█` progress |
| `CAP-TUI-FALLBACK` | `liquid_showcase --tui` `100x32` | `256color`, `16color`, and `NO_COLOR=1` | `build/test-artifacts/03_system/app/ui/feature/liquid_glass_theme_spec/tui_fallback_{256,16,nocolor}.txt` | `NO_COLOR=1` contains 0 `\u{001b}[` color SGR bytes; `256color` emits `38;5;`/`48;5;`; idle redraw counter == `0` |

## 4. Required Verification Gates Before Completion

- `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged`
- `bin/simple run src/app/check/wm_lane_boundary_check.spl --baseline=...` (0 new violations in `common.ui` / `common.animation`)
- `bin/simple run src/app/gpu_lint/gpu_runnable_scan.spl` (GPU kernels remain offloadable)
- `bin/simple check src/lib` and `bin/simple check src/app`
- `bin/simple test` on all unit, integration, and `liquid_glass_theme_spec.spl` + existing v1 theme regression specs
- `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`
