# Local Research: Optical Liquid Glass v2 (`liquid_glass_theme`)

**Feature:** `liquid_glass_theme` ("Optical Liquid Glass v2 — Prism Hydro & Analytical Spring Motion")
**Knowledge Receipt:** [.spipe/liquid_glass_theme/knowledge_selection.sdn](../../.spipe/liquid_glass_theme/knowledge_selection.sdn)
**Date:** 2026-12-09

## 1. Existing Theme Packages & Config Registry (`config/themes/**`)

The repository ships a folder-based theme registry rooted at `config/themes/theme.sdn` (`default_theme: fluid_light`) with three families (`aetheric`, `fluid`, `liquid`) and six concrete packages (`glass_dark`, `aetheric_dark`, `fluid_light`, `fluid_dark`, `liquid_light`, `liquid_dark`), plus legacy `*.simple-theme` presets and design references under `config/themes/raw/`.

| Asset Path | Role | Observed Capabilities & Gaps |
| --- | --- | --- |
| `config/themes/theme.sdn` | Central registry & alias table | Registers `families.liquid`, `liquid_light`, and `liquid_dark`; maps aliases `liquid` / `liquid_light` / `simple_liquid_light` -> `liquid_light` and `liquid_dark` / `simple_liquid_dark` -> `liquid_dark`, while keeping `fluid` / `fluid_dark` distinct. Requires 27 widgets and 36 icon roles. |
| `config/themes/families/liquid/{theme.sdn,shape.css}` | Liquid Glass family geometry & optical CSS | Declares concentric radii (`--radius-sm: 10px`, `--radius-md: 14px`, `--radius-lg: 22px`, `--radius-xl: 30px`, `--radius-pill: 999px`), blur scale (`--blur-subtle: 16px`, `--blur-surface: 28px`, `--blur-elevated: 40px`), and CSS optical tokens (`--optical-ior-milli: 1490`, `--optical-bevel-px: 12`, `--optical-dispersion-milli: 28`, `--optical-fresnel-milli: 780`, `--optical-specular-power: 36`, `--optical-min-contrast-milli: 7000`). **Gap:** `theme_package.spl` and `ThemeRenderSnapshot` do not yet parse or carry these `--optical-*` tokens into DrawIR/Engine2D. |
| `config/themes/liquid_light/base.css` & `widgets/*.css` | Crystal Daylight tokens | Uses `--ui-bg: #eef3fa`, `--app-bg: #f6f9fe`, `--ui-fg: #091326`, `--ui-accent: #0062d6`, `--app-surface: rgba(255, 255, 255, 0.68)`, `--glass-backdrop-saturation: 185%`, `--ui-surface-shadow: var(--app-shadow), inset 0 1px 0 rgba(255, 255, 255, 0.84)`, `--motion-ease: cubic-bezier(0.22, 1.18, 0.36, 1)`. |
| `config/themes/liquid_dark/base.css` & `widgets/*.css` | Abyssal Prism tokens | Uses `--ui-bg: #060a14`, `--app-bg: #091020`, `--ui-fg: #f2f7ff`, `--ui-accent: #5cc2ff`, `--app-surface: rgba(14, 23, 42, 0.66)`, `--glass-backdrop-saturation: 190%`, `--ui-surface-shadow: var(--app-shadow), inset 0 1px 0 rgba(255, 255, 255, 0.20)`, `--motion-ease: cubic-bezier(0.22, 1.18, 0.36, 1)`. |
| `config/themes/raw/liquid_glass/DESIGN.md` & `raw/fluid_os/DESIGN.md` | Optical & brand references | `liquid_glass/DESIGN.md` specifies Prism Hydro optical parameters (`n = 1.490`, 7:1 contrast floor, concentric nesting, spring curve). |

## 2. Theme Package Loader & Snapshot Material Pipeline

### 2.1 `src/lib/nogc_sync_mut/ui/theme_package.spl` & `src/app/cli/theme_sync.spl`
- `load_theme_package(theme_id)` resolves aliases (`_theme_alias_cache`), reads `theme.sdn`, family `shape.css`, `icons.sdn`, `base.css`, and widget CSS into `ResolvedThemePackage`, hashing paths (`source_manifest_sha256`) and `ThemeMaterialSemantics` (`material_sha256`).
- `validate_theme_package` validates every registered theme (including `liquid_light` and `liquid_dark`) and accepts `var(--token, fallback)` expressions; `theme_sync.spl` adds `cmd_compile_snapshot_to_spl` (`--snapshot=<theme_id>`) for freestanding generated snapshots.
- Uses `contains_key` + bracket indexing intentionally (avoiding `.get()` Option struct ABI issues under Cranelift JIT).
- Scalar accessors (`theme_package_fingerprint`, `theme_package_color_*`, `theme_package_render_snapshot`) keep `ResolvedThemePackage` inside its owning module.
- **Gaps:**
  - `_material_from_css` (L725-770) extracts `backdrop_blur_px` (28 for `liquid_*`, 24 for `fluid_*`), `backdrop_saturation_milli`, `corner_radius_px`, `active_shadows`, `inactive_shadows`, and `fallback_contrast_milli`, **without** parsing `--optical-ior-milli`, `--optical-bevel-px`, `--optical-dispersion-milli`, `--optical-fresnel-milli`, `--optical-specular-power`, `--optical-min-contrast-milli`, G2 squircle curvature, or spring preset metadata into a typed `LiquidGlassOpticalConfigV2`.
  - `ThemeRenderSnapshot` (`src/lib/common/ui/theme_render_snapshot.spl`) freezes `ThemeMaterialSemantics` under `normalized_theme_material_text` (`"theme-material-v2"`). Any optical v2 config must coexist without invalidating v1 `material_sha256` hashes for unmodified v1 scenes.

### 2.2 `src/lib/common/ui/theme_draw_ir_material.spl` — 4px Blur Cap & Dropped Inset Shadows
1. **Hard 4px CPU/DrawIR blur cap:**
   - Lines 117-123 force:
     ```simple
     val realized_blur = if material.backdrop_blur_px < 4: material.backdrop_blur_px else: 4
     ...
     if material.backdrop_blur_px > realized_blur:
         style.push(draw_ir_style_prop("backdrop-filter-reduction-reason", "cpu-blur-radius-bounded-to-4"))
     ```
   - `fluid_light`/`fluid_dark` request `backdrop_blur_px = 24` (`--blur-elevated: 36px`), and `liquid_light`/`liquid_dark` request `backdrop_blur_px = 28` (`--blur-elevated: 40px`), so 83%–89% of the requested blur radius is silently truncated away in DrawIR.
   - Downstream in `src/lib/gc_async_mut/gpu/engine2d/draw_ir_glass_material.spl:337`, `engine2d_draw_ir_glass_material_pixels` also hard-clamps `val blur_radius = _glass_clamp(config.blur_radius, 0, 4)` with a single-pass separable box blur mirrored by `shaders/glass_material.comp` (single pass box blur -> boxy ringing artifacts and 4px limit).
   - Meanwhile `src/lib/gc_async_mut/gpu/engine2d/helpers/blur_kernel.spl:11-55` (`engine2d_backdrop_blur_pixels`) already implements Skia-matched `_e2d_triple_box` for `sigma >= 2.0`, proving multi-pass sliding/triple-box blur is viable in pure Simple, yet DrawIR glass material does not use a 3-pass sliding Gaussian filter up to 36px.
2. **Dropped inset shadows:**
   - `_theme_draw_ir_engine_shadow` (L35-39) and `_theme_draw_ir_engine_shadow_blur` (L41-45) iterate `shadows` and skip every `shadow.inset == true` layer (`if not shadow.inset: return ...`).
   - Consequently, `inset 0 1px 0 rgba(255,255,255,0.72)` and `inset 0 1px 1px rgba(255,255,255,0.12)` inner specular highlights declared in `fluid_light` and `fluid_dark` are serialized into `box-shadow-raw` only and completely dropped from `box-shadow` and Engine2D rendering.
3. **Absent optical lensing & contrast guarantees:**
   - Neither `theme_draw_ir_material.spl`, `draw_ir_glass_material.spl`, nor `shaders/glass_material.comp` supports G2 continuous squircles (only circular arc `_glass_inside_rounded_rect` at L148), Snell outer-meniscus refraction, Fresnel specular rim shading, or runtime backdrop luminance/variance adaptive contrast scrimming.

## 3. Animation & Spring Physics Gaps

### 3.1 `src/lib/common/animation/spring.spl` — Euler Integration & Missing Presets
- Defines `SpringConfig(stiffness, damping, mass)` and `SpringAnimation(config, from_value, to_value, velocity, current, elapsed, is_complete)`.
- `spring_step(anim, dt)` (L17-46) uses **semi-implicit Euler integration**:
  - `new_velocity = anim.velocity + acceleration * dt`
  - `new_current = anim.current + new_velocity * dt`
  - Euler integration is `dt`-dependent (drifts or diverges when `dt` spikes on slow frames or high `stiffness`) and cannot evaluate arbitrary `t` in $O(1)$.
- **Missing API & Presets:** `spring.spl` exports only `spring_step`, `spring_is_at_rest`, `spring_is_at_rest_values`, and `spring_progress`. It does **not** define `SpringAnimation.create(...)` or presets `SpringConfig.default_config()`, `SpringConfig.bouncy()`, `SpringConfig.smooth()`, `SpringConfig.stiff()`, `snappy()`, `gentle()`, or `tactile()`.

### 3.2 `src/os/compositor/animation_controller.spl` — Unwired & Broken Calls
- Defines `AnimationController`, `AnimationTarget`, `WindowAnimation`, `animate_window_open`, `animate_window_close`, and `animate_window_focus`.
- Calls `SpringAnimation.create(config, from, to)`, `SpringConfig.default_config()`, `SpringConfig.bouncy()`, `SpringConfig.smooth()`, and `SpringConfig.stiff()` — none of which exist in `spring.spl` yet.
- Repo search across `src/os/`, `src/lib/common/`, and `src/app/` confirms `AnimationController`, `animate_window_open`, `animate_window_close`, and `animate_window_focus` have **zero callers** in `src/os/compositor/compositor.spl`, `wm_scene.spl`, `window_scene_draw_ir.spl`, or any GUI host.
- `prefers-reduced-motion` is handled in Web CSS (`src/app/ui.web/html_css.spl:139`, `src/app/ui.web/wm_quality_contract.spl:239`, `src/app/browser/gui_theme_v1.spl:8`), but native Engine2D/compositor springs lack a `<= 80ms` analytical collapse path.

## 4. GUI App Hardcoded Theme Audit (8 Surfaces)

All eight major GUI surfaces diverge from a single theme-package authority:

| # | Surface | Inspected Files | Hardcoded / Partial Theme Findings |
| --- | --- | --- | --- |
| 1 | **Browser** | `src/app/browser/gui_theme_v1.spl`, `src/app/ui.browser/backend.spl` | `gui_theme_v1.spl` maps aliases to `BrowserChromePaletteV1` using hardcoded color branches (`0xFFF4F7FC`, `0xFF101828`, `#0B1F33`, `#F0F6FC`) and an inline `_aqua_light_render_snapshot`. `backend.spl:92-105` (`browser_cpu_raster_css_overrides`) injects `backdrop-filter: none !important; box-shadow: none !important;`, stripping glass depth on CPU raster paths. |
| 2 | **Office** | `src/app/office/theme.spl`, `src/app/office/render_adapter.spl` | `theme.spl` ignores `ThemeRenderSnapshot` and delegates solely to `ios_light()` / `ios_dark()`. `render_adapter.spl:38-56` hardcodes per-app brand colors (`#2b579a`, `#217346`, `#b7472a`, `#1f2937`) in inline HTML styles. |
| 3 | **IDE** | `src/app/editor/ide_gui_frame.spl`, `src/lib/editor/70.backend/gui_backend.spl` | `_ide_draw_gui_frame` (`ide_gui_frame.spl:158-170`) hardcodes dark slate Engine2D literals (`bg_root = rgb(24,26,33)`, `bg_activity = rgb(20,22,28)`, `bg_editor = rgb(31,34,44)`, `primary_blue = rgb(37,99,235)`). `gui_backend.spl:34` hardcodes `theme: "dark"`. |
| 4 | **Caret** | `src/app/llm_caret/cs_gui.spl`, `src/app/llm_caret/gui.spl`, `src/app/llm_caret/claude_full/components/design_system/ThemeProvider.spl` | `cs_render_gui_frame` (`cs_gui.spl:119-130`) hardcodes `bg_root = rgb(11,16,32)`, `bg_sidebar = rgb(17,24,39)`, `bg_card = rgba(21,27,46,228)`. `caret_gui_native_html` (`gui.spl:89-101`) hardcodes `#0b1020`, `#151b2e`, `#2563eb`. |
| 5 | **Dashboard** | `src/app/llm_dashboard/gui/dashboard_glass_css.spl`, `src/app/dashboard/dashboard_export_runtime.spl`, `src/app/web_dashboard/dashboard_html.spl` | `dashboard_glass_css.spl` hardcodes `#0B0F14`, `rgba(255,255,255,0.08)`, `#0A84FF`, `blur(18px)`. `dashboard_export_runtime.spl:126-134` hardcodes `#f5f5f5`, `#fff`, `#1565c0`. `dashboard_html.spl` omits theme package CSS entirely. |
| 6 | **WM Showcase** | `src/os/compositor/simple_gui_hosted_wm.spl`, `src/os/compositor/wm_scene.spl`, `src/os/compositor/wm_gui_window_drawing_evidence.spl` | `SimpleGuiHostedWm.render_frame` (`simple_gui_hosted_wm.spl:81-102`) hardcodes `0xFF0F172A` clear, `0xFF2563EB` focused title, `0xFF1E293B` body, `0xFFCC3333` close button. `wm_gui_window_drawing_evidence.spl:61-63` pins Aqua desktop RGB `90, 127, 181`. `wm_scene.spl` mixes modern radii (`window_radius_px: 18`) with static transitions (`standard_motion_ms`) and no optical v2 specular/meniscus tokens. |
| 7 | **UI Showcase** | `src/app/ui_showcase/showcase_core.spl`, `src/os/apps/showcase_catalog/showcase_catalog.spl` | `showcase_build_sized` (`showcase_core.spl:166`) hardcodes `"glass_dark"` with screens `overview/fonts/shapes/scroll/blend` and no optical glass/spring showcase mode. `ShowcaseCatalogApp.new` (`showcase_catalog.spl:14`) hardcodes `"dark"`. |
| 8 | **Desktop Shell** | `src/os/desktop/shell.spl`, `src/os/compositor/desktop_chrome.spl`, `src/os/compositor/glass_effects.spl`, `src/os/compositor/glass_effects_pure.spl` | Uses `GlassConfig` / `GlassPortConfig` backed by `common.ui.glass.numeric_tokens` (`GLASS_BLUR_SURFACE = 12`, `GLASS_RADIUS_MD = 12`). `desktop_chrome.spl` paints flat `cap_blend_rect` edges (`L247-250`) and dock notch (`L265-266`) without G2 squircles, outer-meniscus Snell refraction, adaptive luminance/variance scrim, or analytical spring dock/pill motion. |

## 5. TUI Rendering & Styling Gaps

Inspecting the terminal UI pipeline exposes four structural blockers for 24-bit TrueColor Porter-Duff TUI glassmorphism:

1. **`src/lib/nogc_sync_mut/tui/style.spl` `\033` escape bug:**
   - `fg_ansi_code` (L165), `bg_ansi_code` (L179), `fg_rgb_ansi_code` (L190), `bg_rgb_ansi_code` (L201), `style_to_ansi` (L222, 226, 230, 234), and `styled` (L269) all emit `"\033[..."` instead of the canonical `"\u{001b}[..."` used by `src/app/ui.render/ansi.spl:11` (`ESC = "\u{001b}"`) and `src/app/ui.tui/screen.spl:85`.
   - In Simple string literals, `\033` is non-canonical compared to `\u{001b}`, causing escape-prefix mismatches against `Screen._split_visible` / `_scan_token_style` (which scan specifically for `"\u{001b}"`) and raw literal leakage on backends that do not decode C octal `\033`.
2. **`Screen._scan_token_style` SGR overwrite (`src/app/ui.tui/screen.spl:77-105`):**
   - `_scan_token_style(tok, current_style)` extracts the CSI sequence up to the trailing ASCII letter and **replaces** the entire string: `style = esc` (L103).
   - Emitting a foreground SGR (`\u{001b}[38;2;R;G;Bm`) completely wipes out any active background RGB SGR (`\u{001b}[48;2;R;G;Bm`) or attribute (`[1m`, `[2m`) when `_splice_row` restores `suffix_restore` (L273-279). Layered `Z0..Z4` surfaces cannot retain a panel background tint across foreground text writes until `_scan_token_style` tracks orthogonal SGR channels (`fg`, `bg`, `bold`, `dim`, `italic`, `underline`).
3. **Unstyled box borders (`Screen` & `core_widgets.spl`):**
   - `Screen.draw_box` (L406-441), `Screen.draw_box_double` (L443-478), and `Screen.draw_box_rounded` (L480-514) draw all border glyphs using unstyled `s.put_text(...)` (only `title` receives `put_styled(..., BOLD)`).
   - In `src/app/ui.render/_TuiWidgets/core_widgets.spl:163-169`, `render_tui_panel` resolves `val border_style = ...` and **never uses it**, calling `s.draw_box(rect.y, rect.x, rect.w, rect.h, title)`. Similarly `src/app/ui.render/border.spl` stores glyphs only (`top_left`..`cross`) with zero top/left specular highlight vs bottom/right shadow styling.
4. **4-bit `src/app/ui.render/colors.spl` & coarse progress/idle loop:**
   - `get_dark_theme_color` and `get_light_theme_color` (`colors.spl:15-143`) return 4-bit ANSI strings (`DIM`, `WHITE`, `CYAN`, `BLUE`, `BRIGHT_CYAN`, `BRIGHT_GREEN`) for all UI roles, mapping `glass_light`/`ios_light` to `light` and `glass_dark`/`fluid_dark` to `dark`. Only `agent_*`/`room_*` roles use `fg_256(...)`.
   - `src/app/ui.render/progress.spl:35-55` renders `[====   ]` ASCII bars, and `core_widgets.spl:315-327` renders coarse whole-cell `█`/`░` blocks (`\u{2588}`/`\u{2591}`) instead of eighth-block (`▏`..`█`) sub-cell gradients.
   - `TuiBackend` (`src/app/ui.tui/backend.spl`) lacks `COLORTERM` / `TERM` / `NO_COLOR` capability probing and dirty-flag idle gating (settled animations must incur 0 idle CPU wakeups).
