# Feature Requirements: Optical Liquid Glass v2 (`liquid_glass_theme`)

**Feature:** `liquid_glass_theme` ("Optical Liquid Glass v2 — Prism Hydro & Analytical Spring Motion")
**Architecture Doc:** [liquid_glass_theme.md](../../04_architecture/liquid_glass_theme.md)
**Design Doc:** [liquid_glass_theme.md](../../05_design/liquid_glass_theme.md)
**GUI Design:** [liquid_glass_theme_gui.md](../../05_design/liquid_glass_theme_gui.md)
**TUI Design:** [liquid_glass_theme_tui.md](../../05_design/liquid_glass_theme_tui.md)

## Functional Requirements & Acceptance Criteria

### REQ-LIQUID-001 — Prism Hydro Theme Identity, Packages & v1 Aliases
- **Requirement:** Register canonical Optical Liquid Glass v2 theme packages `liquid_light` ("Crystal Daylight") and `liquid_dark` ("Abyssal Prism") in `config/themes/theme.sdn` and `theme_package.spl`, exposing optical v2 metadata (`LiquidGlassOpticalConfigV2`) alongside `ThemeRenderSnapshot` while preserving v1 alias compatibility (`fluid_light`, `fluid_dark`, `liquid`, `simple_liquid_light`, `simple_liquid_dark`).
- **Acceptance Criteria:**
  - `load_theme_package("liquid_light")` and `load_theme_package("liquid_dark")` resolve valid packages with 0 `ThemeValidationIssue` entries.
  - Existing v1 theme `material_sha256` fingerprints remain unchanged when optical v2 extensions are absent/defaulted.
- **BDD Scenario:**
  - *Given* the theme registry at `config/themes/theme.sdn`
  - *When* `load_theme_package("liquid_light")` and `load_theme_package("liquid_dark")` are invoked
  - *Then* both return non-empty `ResolvedThemePackage` instances with `LiquidGlassOpticalConfigV2` tokens populated and `validate_theme_package` reports zero issues.

### REQ-LIQUID-002 — G2 Continuous Squircle Geometry & Concentric Corner Radii
- **Requirement:** Replace circular-arc corner clipping in `draw_ir_glass_material.spl`, `desktop_chrome.spl`, and Engine2D rounded surface painters with G2 continuous superellipse SDF geometry ($p \in [4.2, 5.0]$) and enforce concentric inner-corner radii $R_{\text{inner}} = \max(r_{\min}, R_{\text{outer}} - \text{padding})$ across nested containers.
- **Acceptance Criteria:**
  - `g2_squircle_sdf(px, py, w, h, radius, exponent)` produces smooth continuous sub-pixel alpha AA along corner transitions when `squircle_exponent_milli > 2000`.
  - Concentric helper `concentric_corner_radius(outer_r, padding, min_r)` computes deterministic inner radii across windows, panels, cards, inputs, and segmented pills.
- **BDD Scenario:**
  - *Given* a glass window with `outer_radius = 22px` (or `30px` XL shell) and `padding = 8px`
  - *When* nested panel and card corner radii are computed
  - *Then* the inner card resolves `14px` and a `4px`-padded compact control resolves `10px`, and squircle edge sampling produces anti-aliased transition coverage rather than $C^1$ circular arc steps.

### REQ-LIQUID-003 — O(1)/px 3-Pass Separable Sliding-Window Gaussian Blur (up to 36px)
- **Status:** implemented by RW-8 of `doc/05_design/theme_pro_four_config.md`; verification pending. The realized radius limit is 135 px (`src/lib/common/ui/glass_blur_limits.spl`). The value is a CSS standard deviation, as in Chromium.
- **Requirement:** Lift the hardcoded 4px CPU/DrawIR blur clamp in `theme_draw_ir_material.spl` (`cpu-blur-radius-bounded-to-4`) and `draw_ir_glass_material.spl` (`_glass_clamp(config.blur_radius, 0, 4)`), implementing an $O(1)\text{/pixel}$ 3-pass separable sliding-window Gaussian blur supporting `blur_radius` up to `36px` on CPU/SIMD and matching compute shader twins (`glass_material.comp` / `glass_material_v2.comp`).
- **Acceptance Criteria:**
  - Requesting `backdrop_blur_px = 24` or `36` emits `backdrop-filter-realized-blur-radius-px` equal to `24` or `36` without `cpu-blur-radius-bounded-to-4`.
  - Pixel output at `r = 24` smoothly blurs high-frequency checker/grid backdrops with no horizontal/vertical box-blur banding.
- **BDD Scenario:**
  - *Given* a 1px alternating black/white checkerboard backdrop and a `LiquidGlassOpticalConfigV2` surface with `blur_radius_px = 24`
  - *When* DrawIR + Engine2D renders the glass rectangle
  - *Then* `backdrop-filter-realized-blur-radius-px` is `"24"` and the blurred interior channel variance drops below 5% of the unblurred checkerboard variance.

### REQ-LIQUID-004 — Confined Outer-Meniscus Snell Lensing & Zero-Distortion Reading Zone
- **Requirement:** Implement Snell's Law refraction (`ior_milli = 1490`, $n_2 = 1.490$) and optional micro chromatic dispersion (`dispersion_milli = 28`) strictly within the outer meniscus SDF band ($0 \le d_{\text{sdf}} \le w_{\text{meniscus}}$, $w_{\text{meniscus}} \in [4, 10]\text{ px}$ on rasterizer / `12px` optical CSS bevel), while guaranteeing **exact 0 px geometric distortion** across the entire interior reading zone ($d_{\text{sdf}} > w_{\text{meniscus}}$).
- **Acceptance Criteria:**
  - Interior pixels at distance `d > meniscus_width_px` sample with `dx == 0, dy == 0` displacement relative to the unlensed blurred backdrop.
  - Meniscus rim pixels (`0 <= d <= meniscus_width_px`) refract edge backdrop colors toward the boundary normal and optionally apply bounded R/B chromatic offset (`dispersion_milli`).
- **BDD Scenario:**
  - *Given* a horizontal 2px reference line rendered behind a glass panel with `meniscus_width_px = 6` and `ior_milli = 1490`
  - *When* the panel is composited
  - *Then* interior pixels (`d > 6px`) preserve the exact horizontal Y coordinate of the reference line (`0px` shift), while rim pixels (`0 <= d <= 6px`) exhibit non-zero refractive curvature.

### REQ-LIQUID-005 — Dual-Angle Schlick Fresnel Rim, Preserved Inset Shadows & Calm Pointer Light
- **Requirement:** Preserve inset shadows (`inset 0 1px 0 ...`) in `theme_draw_ir_material.spl` instead of dropping them in `_theme_draw_ir_engine_shadow`, and render dual-angle Schlick Fresnel edge lighting ($F_0 = 0.04$, warm/bright top-left key light + cool bottom-right bounce rim) with bounded pointer-proximity specular response.
- **Acceptance Criteria:**
  - `theme_draw_ir_surface_style` emits non-empty inset specular/shadow metadata andEngine2D paints both outer elevation drop shadow and inner top-left highlight rim.
  - Pointer proximity shifts the peak rim highlight toward the cursor direction within clamped intensity (`pointer_specular_boost_milli <= 350`) without washing out surface labels.
- **BDD Scenario:**
  - *Given* a `liquid_dark` panel with an active `inset 0 1px 0 rgba(255,255,255,0.22)` shadow and cursor at `(px, py)`
  - *When* DrawIR styles and renders the panel
  - *Then* the top-left inner border luminance exceeds the panel interior luminance and `box-shadow-inset-count` is `>= 1`.

### REQ-LIQUID-006 — Adaptive Luminance + Variance Scrim & Real-Time Optical Contrast Audit
- **Requirement:** Compute local backdrop mean luminance $\mu_L$ and luminance standard deviation $\sigma_L$ under each translucent surface prior to text rendering, dynamically tightening scrim alpha $\alpha_{\text{eff}}(\mu_L, \sigma_L)$ and selecting polarity-safe ink so every surface provably satisfies WCAG AA ($\ge 4.5:1$) and body/high-contrast targets ($\ge 7.0:1$), exposed as `LiquidGlassOpticalAuditV2`.
- **Acceptance Criteria:**
  - Over worst-case white (`#FFFFFF`), black (`#000000`), and high-frequency striped backdrops, `audit.contrast_ratio_milli >= 4500` (AA) for controls and `>= 7000` (AAA) for body copy / `high_contrast` mode.
  - `audit.passes_aa` and `audit.interior_distortion_px == 0` are recorded per audited surface.
- **BDD Scenario:**
  - *Given* a `liquid_light` panel over a high-contrast `0xFF000000` / `0xFFFFFFFF` striped wallpaper
  - *When* adaptive scrim compositing runs
  - *Then* `LiquidGlassOpticalAuditV2.applied_scrim_alpha_milli` increases above base alpha so effective text-to-backdrop contrast meets `>= 4500` milli (`4.5:1`) and `>= 7000` milli (`7.0:1`) for body text.

### REQ-LIQUID-007 — Closed-Form Analytical Spring Physics, Presets, Interactive States & Compositor Wiring
- **Requirement:** Upgrade `src/lib/common/animation/spring.spl` from Euler integration to closed-form analytical damped harmonic oscillator evaluation, add `SpringAnimation.create` and curated presets (`snappy`, `smooth`, `gentle`, `tactile`, `default_config`, `bouncy`, `stiff`), preserve velocity continuity on retargeting, implement `LiquidInteractionState` / `LiquidRippleWave` / `LiquidPillIndicator`, and wire `AnimationController` (`src/os/compositor/animation_controller.spl`) into `compositor.spl` with dirty/idle gating.
- **Acceptance Criteria:**
  - `spring_step(anim, 0.100)` matches `10` steps of `0.010` to `< 1e-6`.
  - Velocity-continuous retargeting mid-flight (`spring_set_target`) shows zero position discontinuity and zero velocity sign inversion glitch.
  - `compositor.spl` ticks `AnimationController` only while `has_active()` is true and drives open/close/focus/pill/ripple properties.
- **BDD Scenario:**
  - *Given* an active `SpringAnimation` with `SpringConfig.snappy()` retargeted from `100.0` to `250.0` at `t = 0.04s`
  - *When* stepped across variable frame deltas (`dt = 0.008`, `dt = 0.032`)
  - *Then* the final trajectory matches the closed-form analytical solution within `1e-6`, settles without distracting overshoot (`overshoot <= 2%`), and `AnimationController.has_active()` returns `false` once settled.

### REQ-LIQUID-008 — Accessibility: `prefers-reduced-motion` <= 80ms Collapse, High Contrast & Mineral Fallback
- **Requirement:** Support `prefers-reduced-motion` across CSS (`html_css.spl`), compositor (`AnimationController`), Engine2D ripples/pills, and TUI progress shimmer by collapsing motion duration to `<= 80ms` (or `0ms` instant snap when `motion=off`), and support `Reduce Transparency` / `prefers-contrast: more` via a frosted-porcelain mineral fallback that retains tonal borders, specular hairline, and soft shadows.
- **Acceptance Criteria:**
  - When `reduced_motion == true`, `spring_collapse_reduced_motion` completes any active spring within `<= 0.080s` with zero spatial overshoot.
  - When `reduce_transparency == true`, glass surfaces blend over an opaque mineral tint preserving `>= 7.0:1` contrast and subtle top-edge specular hairline.
- **BDD Scenario:**
  - *Given* `reduced_motion = true` and `reduce_transparency = true` in the active profile
  - *When* a window opens and a tab pill switches
  - *Then* all transitions settle within `<= 80ms` with no spatial bounce and surfaces render with the frosted-porcelain mineral palette (`contrast >= 7.0:1`).

### REQ-LIQUID-009 — 24-Bit TrueColor Porter-Duff TUI Glass Layering, Escape Fix & Directional Lit Borders
- **Requirement:**
  1. Fix all `"\033[..."` octal escape literals in `src/lib/nogc_sync_mut/tui/style.spl` to `"\u{001b}[..."`.
  2. Refactor `Screen._scan_token_style` (`src/app/ui.tui/screen.spl`) into an orthogonal attribute-preserving `SgrState` (`fg`, `bg`, `bold`, `dim`, `italic`, `underline`) so foreground SGR sequences never overwrite active background SGR or modifiers across splices.
  3. Upgrade `TuiLiquidPalette` and `Screen` box rendering (`draw_box`, `draw_box_rounded`, `draw_box_heavy`, `render_tui_panel`) to emit 24-bit TrueColor Porter-Duff `Z0..Z4` background mixing and directional lit borders (`╭─╮│╰─╯` / `┏━┓` with brightened top/left specular highlight and darkened bottom/right shadow).
- **Acceptance Criteria:**
  - `nogc_sync_mut/tui/style.spl` emits byte `0x1B` (`\u{001b}`) on every SGR sequence.
  - Writing colored foreground text inside a `Z2` glass panel preserves the `Z2` RGB background color before, inside, and after the splice boundary.
  - Top/left border glyphs of `render_tui_panel` carry brighter specular RGB values than bottom/right border glyphs.
- **BDD Scenario:**
  - *Given* a `Z2` TrueColor glass panel (`bg = #1C263B`) rendered onto a `Z0` backdrop (`#080D17`)
  - *When* text styled with accent foreground `#4DA3FF` is spliced into row 2 of the panel
  - *Then* the cell sequence preserves `\u{001b}[48;2;...` background across both the styled text and trailing panel cells.

### REQ-LIQUID-010 — TUI Eighth-Block Liquid Progress Shimmer, Capability Fallback & Zero Idle Wakes
- **Requirement:** Upgrade `app/ui.render/progress.spl` and `core_widgets.spl` (`render_tui_progress`) to render eighth-block (`▏▎▍▌▋▊▉█`) sub-cell liquid shimmer bars using `TuiLiquidPalette`, implement terminal capability probing (`TrueColor` -> `256` -> `16` -> `NO_COLOR`) across `colors.spl` / `ansi.spl` / `TuiBackend`, and ensure `TuiBackend` executes 0 idle redraw wakes when all springs are settled and no input/dirty flag is set.
- **Acceptance Criteria:**
  - Sub-cell fill renders `8 * width` discrete precision steps using Unicode `U+258F..U+2588`.
  - Setting `NO_COLOR=1` strips 100% of ANSI color SGR escapes while retaining crisp Unicode borders and percentage readouts.
  - Idle loop metric records `idle_redraws == 0` over an idle interval once springs settle.
- **BDD Scenario:**
  - *Given* a progress bar at 53% width-10 in `TrueColor` mode and then with `NO_COLOR=1`
  - *When* rendered through `render_tui_progress`
  - *Then* `TrueColor` emits sub-cell eighth-block glyphs (`\u{258b}`/`\u{258c}` range) with RGB gradient SGR, whereas `NO_COLOR=1` emits zero `\u{001b}[` color escapes.

### REQ-LIQUID-011 — Unified Adoption Across All 8 GUI Surfaces
- **Requirement:** Migrate Browser, Office, IDE, Caret, Dashboard, WM Showcase, UI Showcase, and Desktop Shell away from hardcoded hex/RGB literals so every surface resolves colors, materials, optical v2 radii/blur/rims, and spring transitions from the active `ThemeRenderSnapshot` / `ThemeService`.
- **Acceptance Criteria:**
  - Switching active theme from `liquid_dark` to `liquid_light` updates all 8 GUI apps without restart or hardcoded dark slate leaks.
  - Browser CPU rasterizer no longer strips glass material depth unconditionally; it routes through v2 optical/mineral fallback rules.
- **BDD Scenario:**
  - *Given* each of the 8 GUI surfaces rendered under `liquid_light` and `liquid_dark`
  - *When* frame pixels or generated CSS/DrawIR styles are inspected
  - *Then* surface background, accent, text ink, border rim, and corner radius match the active `ThemeRenderSnapshot` rather than legacy hardcoded slate (`0xFF181A21` / `#0b1020` / `#2563EB`) constants.

### REQ-LIQUID-012 — Flagship `liquid_showcase` Dual-Mode Verification App
- **Requirement:** Provide a flagship `liquid_showcase` application (1280x800 GUI + companion TUI mode) showcasing `liquid_light` ("Crystal Daylight") and `liquid_dark` ("Abyssal Prism"), interactive spring-animated segmented pill switcher, ripple action buttons, live Snell outer-meniscus lens over striped/gradient backdrop with 0px interior distortion, live `LiquidGlassOpticalAuditV2` WCAG ratio badge, and interactive `prefers-reduced-motion` / `reduce-transparency` toggles.
- **Acceptance Criteria:**
  - Launches cleanly in headless capture mode (`--gui-frame-once --capture-png` / PPM + `--tui`) for automated SPipe verification.
  - Produces reproducible pixel & ANSI artifacts covering all optical and physics invariants.
- **BDD Scenario:**
  - *Given* `liquid_showcase` invoked for `liquid_light` and `liquid_dark` at `1280x800`
  - *When* GUI and TUI snapshots are captured
  - *Then* GUI captures render floating menu, glass cards, spring pill, and WCAG audit badge (`>= 4.5:1`), and TUI captures emit valid `Z0..Z4` TrueColor boxes and eighth-block progress bars.
