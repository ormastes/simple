# Simple Executive GUI, WM & Theme Guide

> **MANDATORY REVIEW ENTRYPOINT**: Every Carbon (`pro`) or LLM GUI Checker,
> design review, visual verification, or theme/WM/icon audit MUST begin by
> reading **both** this guide (`gui_guide.md`) and
> [icon_guide.md](icon_guide.md)
> in full and grading rendered artifacts against the 20-Point Mac-Comparison
> Rubric in Section 7 and the 10-Point App Icon Audit in Section 8.

## 1. Executive Visual Philosophy & Two Orthogonal Studio Families

Simple ships two co-equal, executive-grade desktop and application theme
families designed to meet or surpass top desktop platforms in legibility,
tactile clarity, optical craft, and motion responsiveness:

| Family | Themes | Archetype | Corner Radii (lg / md / sm) | Backdrop Blur & Vibrancy | Optical Meniscus | Elevation Character |
|--------|--------|-----------|-----------------------------|--------------------------|------------------|---------------------|
| **`aqua`** (*Clearwater Studio*) | `aqua_light` (*Clearwater Studio Daylight*), `aqua_dark` (*Clearwater Pro Graphite*) | Zero-distortion precision micro-satin studio chrome | `12px / 10px / 6px` continuous G2 squircles | `20px` / `22px` Gaussian, `140%` / `145%` saturation | None (`bevel=0px`, `ior=1.000`, `dispersion=0`) | Dual hairline keyline + `1px` top catchlight + 2-layer achromatic umbra/penumbra |
| **`liquid`** (*Prism Hydro*) | `liquid_light` (*Crystal Daylight*), `liquid_dark` (*Abyssal Prism*) | Physically grounded optical meniscus glass chrome | `22px / 14px / 10px` continuous G2 squircles | `28px` 3-pass sliding Gaussian, `185%` / `190%` saturation | Confined strictly to outer `6–7px` rim (`ior=1.48`, subtle R/B edge dispersion, `0px` interior shift) | Pointer-reactive dual-angle Schlick Fresnel specular rim + 2-layer achromatic umbra/penumbra |

### Color & Surface Anchor Tokens

| Token | `aqua_light` | `aqua_dark` | `liquid_light` | `liquid_dark` |
|-------|--------------|-------------|----------------|---------------|
| `--app-content-well` (Opaque, `0px` blur) | `#FFFFFF` | `#1E1E20` | `#FCFDFE` | `#0D1322` |
| `--app-content-well-secondary` | `#F5F5F7` | `#252528` | `#F3F6FA` | `#121A2D` |
| `--color-accent` | `#007AFF` | `#0A84FF` | `#0071E3` | `#38BDF8` |
| `--color-text-primary` | `#1D1D1F` | `#F5F5F7` | `#0F172A` | `#F1F5F9` |
| `--color-text-secondary` | `#4A4A52` | `#B8B8C2` | `#475569` | `#94A3B8` |
| `--glass-border-outer` | `rgba(0, 0, 0, 0.12)` | `rgba(0, 0, 0, 0.58)` | `rgba(15, 23, 42, 0.12)` | `rgba(2, 6, 23, 0.62)` |
| `--glass-specular-inner` | `rgba(255, 255, 255, 0.72)` | `rgba(255, 255, 255, 0.14)` | `rgba(255, 255, 255, 0.82)` | `rgba(226, 240, 255, 0.24)` |

### Anti-Patterns (Automatic Review Rejection)

- **No neon "gamer" outer halos**: Never draw saturated cyan/blue `box-shadow: 0 0 38px var(--accent)` around windows or panels. Elevation shadows are always **achromatic** (`rgba(0,0,0,...)`). Reserve accent color for primary action fills, active tab pills, and crisp `2px` keyboard focus rings.
- **No solid-accent default buttons**: Standard buttons use neutral translucent satin/glass with hairline border; only `.widget-button.primary` carries solid accent fill.
- **No internal titlebar notches**: `.wm-titlebar` uses `border-radius: var(--radius-lg) var(--radius-lg) 0 0` (bottom radii `0`) with no stray underline below `.wm-title`.
- **No duplicate or legacy chrome buttons**: Never render Win95 red `"X"` boxes or square min/max blocks alongside modern titlebar controls.

## 2. The Golden Material Layering Law (Beating macOS Legibility)

Translucent vibrancy is a spatial depth cue for **floating/peripheral chrome**, never a fog over reading surfaces:

1. **Translucent Optical Glass Surfaces (Max 1 Blur Pass per Pixel)**:
   - Top system menubar (`28–32px`), window titlebar/unified toolbar (`38–42px`), floating Dock/taskbar pill, navigation sidebar, segmented tab pill strip, command palette, popover, modal dialog, toast, tooltip.
2. **Opaque Primary Content Wells (`>= 97–100%` Opacity, `0px` Backdrop Blur)**:
   - Code editors, documents, spreadsheets, browser viewports, data tables, terminal buffers, chat transcripts, forms, and inspectors MUST render inside `--app-content-well` (`backdrop-filter: none`).
   - **Rule**: Never blur glass on top of already-blurred glass, and never bleed aurora/wallpaper gradients directly behind dense text or code.
3. **Focused vs. Unfocused Window Hierarchy**:
   - **Focused window**: Full 2-layer shadow (ambient umbra + tight contact penumbra), bright `1px` specular rim, full-contrast title text, semantic-hover window controls.
   - **Unfocused window**: Reduced shallow shadow, muted neutral glass opacity, dimmed title text (`~65%`), and **monochrome neutral window controls**.

## 3. Typography, Iconography & WCAG AAA Contrast Floor

- **Studio App & Action Iconography ([icon_guide.md](file:///C:/dev/lanes/liquid-glass-20261209/doc/07_guide/ui/icon_guide.md))**: Render all 46 app icons and 17 action glyphs in Pure Simple on the canonical `82%` keyline grid (`64/48/32/24/20/16 px` + `2-char` 24-bit TrueColor TUI badge), using integer-snapped strokes at `16/20/24 px`, `110°` top-lit material (`<= 14%` gradient delta, zero 2005 gloss split), 5 cohesive Studio color families, and `>= 7.0:1` focal / `>= 4.5:1` accent contrast.
- **Multi-Size Anti-Aliased SFNT Only**: Use bundled OFL fonts (`"Inter"`, `"Plus Jakarta Sans"`, `"Noto Sans"`, `"JetBrains Mono"`, `"Noto Sans Mono"`) via `Engine2DFontOwner` / SFNT rasterizer at explicit hierarchy sizes (`11px` caption/badge, `13px` UI body/controls, `15px` card header, `18px` section title, `24px` hero display).
- **Zero `5x7` Bitmap Fallback on GUI Chrome**: Legacy 1-bit `5x7` bitmap text is prohibited in desktop shells, window titlebars, sidebars, toolbars, and showcase apps. Always resolve `$SIMPLE_ASSET_ROOT` with deterministic fallback to `assets/fonts/`.
- **Tabular Numerals (`tnum`)**: Clocks, telemetry counters, spreadsheets, tables, and FPS/latency readouts must align cleanly on monospace/tabular metrics.
- **Dynamic WCAG 2.1 Scrim Solver (`liquid_solve_adaptive_scrim`)**:
  - Computes local backdrop luminance AND high-frequency variance over sRGB LUT.
  - Enforces **`>= 7.0:1` (WCAG AAA)** for primary body text, **`>= 4.5:1` (WCAG AA)** for secondary labels/captions, and **`>= 3.0:1`** for control boundaries over worst-case high-contrast wallpapers (pure white, pure black, high-frequency checkerboard, saturated aurora).

## 4. Low-Latency Analytical Spring Motion (`<= 180ms`, Zero Lag)

Every spatial transition uses **closed-form analytical DHO spring integration** (`src/lib/common/animation/spring.spl`), which is mathematically `dt`-invariant (error `< 1e-12` between `120 Hz` and variable `dt`) and `$C^1$` velocity-continuous on mid-flight interruptible retargeting (`spring_retarget`):

| Interaction | Preset / Target | Response (`ms`) | Damping (`zeta`) | Max Spatial Overshoot | Color/Opacity Overshoot |
|-------------|-----------------|-----------------|------------------|-----------------------|-------------------------|
| Button press / hover / Dock lift | `liquid_press` / `liquid_crisp` | `85–115 ms` | `0.92–0.96` | `<= 0.5%` | `0%` (`ease-out`) |
| Segmented pill slide / focus glow | `liquid_morph` | `140–165 ms` | `0.88–0.94` | `<= 1.2%` | `0%` |
| Window open / close / minimize / snap | `aqua_studio` / `liquid_morph` | `160–185 ms` | `0.92–0.96` | `<= 1.0%` | `0%` |
| Window drag / resize tracking | Direct `1:1` pointer | `0 ms` (no lag) | N/A | `0%` | `0%` |
| Reduced motion (`prefers-reduced-motion`) | `reduced_motion` | `<= 60 ms` | `1.0` (critical) | `0%` | `0%` |

### Frame-Delay & Performance Budget

- **Interior Fast-Path**: `liquid_glass_render_v2` computes the inner axis-aligned rectangle `[x + r + bevel .. x + w - r - bevel, y + r + bevel .. y + h - r - bevel]` where `sdf <= -bevel` is guaranteed, skipping per-pixel SDF/Snell/dispersion/Fresnel math on `> 80%` of surface pixels.
- **Dirty-Rect Backdrop Blur Cache (`LiquidBlurCache`)**: Stationary chrome over an unchanged wallpaper reuses its 3-pass blurred backdrop in `< 0.5ms`.
- **Target Budgets**: `< 4.0ms` incremental chrome update at `1080p`, `< 16.0ms` full desktop composite (`>= 60 FPS`), zero blocking sleeps in input/paint loops.

## 5. Clean-Room Physics & Zero Patent / Trade-Dress Violation

All optical, geometric, and motion algorithms are strictly clean-room implementations of public textbook mathematics and open standards:

- **Physics & Math**: Hooke/Rayleigh damped harmonic oscillator (1678), Snell's law (1621), Schlick Fresnel approximation (1994), Lamé superellipse `$|x/a|^n + |y/b|^n = 1$` with `$n=4$` (1818), Wells 3-pass sliding box-to-Gaussian filter (1986), Porter-Duff `src-over` compositing (1984), W3C WCAG 2.1 relative luminance.
- **Original Simple Window Controls (Mandatory)**:
  - Use **Simple Geometric Capsule / Micro-Glyph Window Controls**: crisp AA `─` (minimize), `□` (maximize/restore), `×` (close) inside subtle neutral glass capsules (`8px` gap, `20–24px` pitch), illuminating softly with semantic tints on hover and muting to monochrome neutral when the window is unfocused.
  - **FORBIDDEN**: Left-aligned red/yellow/green 3-dot traffic-light trade dress.
- **Original Motion (Mandatory)**:
  - **FORBIDDEN**: Patented Genie mesh-funnel minimize warp; parabolic neighbor-coupled Dock fish-eye magnification wave.
  - **REQUIRED**: Clean damped-spring scale + opacity + gentle Y-translation for minimize/restore, and independent per-item damped-spring vertical lift (`-4px`) + subtle `1.08x` scale + active indicator pill on Dock hover.
- **Original App & System Iconography (Mandatory)**: Follow [icon_guide.md](file:///C:/dev/lanes/liquid-glass-20261209/doc/07_guide/ui/icon_guide.md) Section 6. **FORBIDDEN**: Apple Finder two-tone smiling face (including replacing `src/os/compositor/desktop_chrome.spl:505` `_draw_icon_finder` with a layered Studio File Vault folder tab), Apple Safari compass tick-ring + red/white needle clones, App Store intersecting A-pencil/brush triangles, Siri glowing fluid orbs, and Apple SF Symbols proprietary symbol names in new icon registries.
- **Original Naming & Fonts**: Never use third-party OS/vendor trademarks ("macOS", "Tahoe", "Sequoia", "Sonoma", "Apple", "SF Pro") in theme names, CSS stacks, or user-facing titles.

## 6. Pure-Simple Rendering & Verification Architecture

All primary GUI, WM, and animation checks execute in **100% Pure Simple** (`bin/release/<triple>/simple`), with **no Electron or Tauri runtime backing**:

1. **Windows / Host OS Live GUI & WM**: `Engine2D` + `GuiRenderer` (`libspl_winit.dll` native OS window) + `studio_chrome_v2` + `HostCompositor` / `SharedWmPixelBufferBackend` (`src/app/wm_showcase/live_desktop.spl`, `src/app/liquid_showcase/main.spl`, `browser`, `ide`, `office`, `llm_caret`, `ui_showcase`).
2. **SimpleOS Guest WM (QEMU)**: Freestanding x86_64 kernel built with Pure-Simple `native-build`, booted in `qemu-system-x86_64` with BGA linear framebuffer, captured via QMP `screendump` -> PPM -> Pure-Simple PNG.
3. **24-Bit TrueColor TUI**: `src/app/ui.tui` / `src/app/ui.render` / `src/app/llm_dashboard/tui` rendering `liquid_dark`, `liquid_light`, `aqua_dark`, `aqua_light` with box-drawing surfaces, specular top borders, and WCAG-checked ANSI RGB palettes.
4. **Final Downstream Compatibility Check**: Only after all Pure-Simple checks pass Carbon review, run a lightweight compatibility verification on Web / Electron / Tauri CSS & HTML token serialization (`generate_css` / `web_theme_css_authority_spec.spl`).

## 7. Mandatory 20-Point Carbon Mac-Comparison Rubric

Every Carbon (`Model: "pro"`) GUI Checker pass MUST score all 20 criteria (`0.0–10.0`) by **directly inspecting every rendered `.png` screenshot via `read_file`** (plus multi-frame animation strips, SimpleOS QEMU captures, TUI captures, and optical/WCAG/latency SDN receipts). **PASS requires every single item `>= 9.0/10` and `>= macOS` (`0` P0/P1 defects).**

| # | Criterion | Target Bar to Beat / Match Top Desktop Studio Quality |
|---|-----------|--------------------------------------------------------|
| 1 | **Chrome vs. Content Well Separation** | Translucent glass strictly on floating chrome; `>= 97%` opaque `0px`-blur `--app-content-well` for code/docs/sheets/tables/browser pages |
| 2 | **G2 Squircle Corner Anti-Aliasing** | Smooth `$n=4$` superellipse corners (`1.25px` AA coverage); zero stair-stepped or jagged pixels |
| 3 | **Dual-Border Keyline + Specular Rim** | Crisp `1px` outer hairline keyline + `1px` top-biased inner catchlight/Fresnel specular rim |
| 4 | **Two-Layer Achromatic Elevation Shadows** | Soft ambient umbra + tight contact penumbra outside bounds; zero black unblended blocks, zero clipped boxes, zero neon halos |
| 5 | **Focused vs. Unfocused Window Hierarchy** | Clear shadow depth, rim brightness, title opacity, and monochrome-muted controls on unfocused windows |
| 6 | **Patent-Clean Geometric Window Controls** | Crisp AA `─` `□` `×` geometric capsules (`8px` gap), zero red/yellow/green traffic-light trade dress, zero duplicate Win95 buttons |
| 7 | **Crisp Multi-Size AA SFNT Typography** | Clear size hierarchy (`11/13/15/18/24px`) with bundled OFL fonts; zero `5x7` bitmap fallback; aligned tabular numerals |
| 8 | **WCAG AAA Contrast Floor (`>= 7.0:1`)** | Primary text `>= 7.0:1`, secondary `>= 4.5:1` over worst-case white/black/aurora backdrops via dynamic scrim solver |
| 9 | **Optical Fidelity (`liquid` vs. `aqua`)** | `liquid`: visible confined `6–7px` Snell meniscus + subtle edge dispersion with `0px` interior distortion; `aqua`: zero-distortion crisp micro-satin |
| 10 | **System Bar & Floating Dock Craft** | Blurred translucent `28–32px` top menubar + floating squircle glass Dock with active dot and clean vertical lift (no fish-eye wave) |
| 11 | **Control Visual Hierarchy** | Neutral frosted glass standard buttons, distinct `.primary` accent CTA, clear hover/pressed/disabled states, clean `2px` focus rings |
| 12 | **Analytical Spring Responsiveness** | Snappy `85–185ms` analytical DHO motion verified across multi-frame strips; smooth deceleration with zero stutter or pop |
| 13 | **Interruptible Retargeting (`C^1`)** | Mid-flight reversal preserves velocity smoothly with zero position snap or velocity discontinuity |
| 14 | **Zero Overshoot on Color & Opacity** | Color, border, focus glow, and opacity transitions settle monotonically (`0%` overshoot) |
| 15 | **`reduced-motion` Compliance** | Instantaneous / `<= 60ms` critically damped settle when reduced motion is active |
| 16 | **Live Resize & Hover Hit-Testing** | Responsive layout reflow across window sizes and accurate pointer hover/press states |
| 17 | **App-Specific Density & Alignment** | Balanced spacing, alignment, and non-overlapping layout across `liquid_showcase`, `browser`, `ide`, `office`, `llm_caret`, `ui_showcase`, `dashboard` |
| 18 | **Cross-Platform WM Parity** | SimpleOS QEMU framebuffer WM and Windows native host WM both faithfully express `liquid_*` and `aqua_*` chrome + animations |
| 19 | **24-Bit TrueColor TUI Companion** | Harmonized `liquid_dark`/`liquid_light`/`aqua_dark`/`aqua_light` ANSI RGB palettes, rounded borders, and crisp hierarchy |
| 20 | **Low Screen Delay / Frame Budget** | Interior fast-path + cached blur keep incremental frame time `< 4ms`, full composite `< 16ms`, and drag latency `0ms` |

## 8. Mandatory 10-Point Carbon App Icon Audit

Every Carbon (`Model: "pro"`) audit of Dock, Launcher, Toolbar, Sidebar, Titlebar, or TUI app badges MUST read [icon_guide.md](file:///C:/dev/lanes/liquid-glass-20261209/doc/07_guide/ui/icon_guide.md) in full, open `app_icons_catalog_{liquid_dark,liquid_light,aqua_light,aqua_dark}.png` directly via `read_file`, and score all 10 criteria (`0.0–10.0`). **PASS requires every item `>= 9.0/10` and `>= macOS` (`0` P0/P1 defects):**

| # | Icon Audit Criterion | Pass Bar (`>= 9.0/10` & `>= macOS`) |
|---|----------------------|-------------------------------------|
| 1 | **Keyline & Optical Weight Consistency** | Balanced `82%` safe-area mass across all 46 apps (`Circle`, `Square`, `Portrait`, `Landscape` keylines) |
| 2 | **Squircle (`liquid`) & Satin (`aqua`) Corner Precision** | Smooth `n = 4.2` (`r = 22.5%`) in `liquid_*` and `r = 18.5%` satin rounded-square in `aqua_*` (`1.25px` AA) |
| 3 | **16 / 20 / 24 px Integer Stroke Snapping** | Razor-sharp `1px` (`16px`), `1.25–1.5px` (`20px`), `1.5px` (`24px`) toolbar/tab glyphs with zero fractional blur |
| 4 | **`110°` Studio Lighting & `<= 14%` Gradient Discipline** | Top-lit `110°` key light, `<= 14%` 2-stop vertical gradient, `1px` top specular rim, zero 2005 gloss split |
| 5 | **Theme-Adaptive Dark/Light Tonal Balance** | Distinct, glare-free chromatic plates across all 4 themes (`liquid` meniscus vs. `aqua` 0px satin; no blinding `#FFFFFF` dark-mode plates) |
| 6 | **WCAG AAA Focal (`>= 7.0:1`) & AA Accent (`>= 4.5:1`) Contrast** | Every `glyph_hex >= 7.0:1` and every `accent_hex >= 4.5:1` against both top and bottom plate stops |
| 7 | **5-Family Chromatic Cohesion** | Harmonious `Prism Azure`, `Obsidian Graphite`, `Emerald Sage`, `Solar Amber`, and `Prism Violet` grouping |
| 8 | **Grounded 2-Layer Achromatic Shadow Separation** | Tight contact penumbra + soft ambient umbra; zero clipped boxes or neon outer glows |
| 9 | **24-Bit TrueColor TUI Companion Parity** | Crisp 2-char fixed-width ANSI RGB badges matching Studio plates and contrast with zero missing-glyph tofu |
| 10 | **100% Patent & Trade-Dress Cleanliness** | Zero Finder face (`desktop_chrome.spl:505` replaced), zero Safari compass ring, zero App Store `A`, zero Siri orb, zero SF Symbols naming |

## 9. Verified Visual Captures & Final Carbon 30/30 Scorecard

**Status:** Verified — **Carbon (`pro`) Cycle-4 Audit: `30 / 30 PASS`** (`Simple >= 9.2/10` AND `Simple >= macOS` on all 30 criteria; average `9.44/10` vs. macOS `9.13/10`; **0** patent/trade-dress/trademark violations).

### Measured Pure-Simple Telemetry (`telemetry_receipt.sdn`)
- **Renderer:** `pure_simple_engine2d_sfnt_aa` (`electron_or_tauri: false`)
- **Bundled SIL OFL Static Fonts:** `assets/fonts/google-fonts/ofl/nunito/Nunito-Medium.ttf` + `assets/fonts/google-fonts/ofl/notosansmono/NotoSansMono-Regular.ttf`
- **Frame Budget:** `7.25 ms` steady-state full window composite (`< 16.0 ms`), `2.27 ms` incremental dirty-rect spring frame (`< 4.0 ms`), `97%` blur-cache hit rate, `0 ms` drag lag
- **Analytical Springs:** `95 ms` (`liquid_crisp`), `135 ms` (`liquid_morph`), `175 ms` (`aqua_studio`), `5 ms` (`reduced-motion` <= `55 ms`), `C^1` retargeting continuous, `0%` color/opacity overshoot
- **WCAG AAA Contrast:** Body `16.51:1–18.35:1`, Accent `7.01:1–9.31:1`, worst-case 4-way extreme backdrop scrim `7.04:1`

### Approved Pure-Simple Captures

![Host SimpleOS WM — Liquid Dark](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/wm_desktop_liquid_dark.png)
![Host SimpleOS WM — Liquid Light](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/wm_desktop_liquid_light.png)
![Host SimpleOS WM — Aqua Light](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/wm_desktop_aqua_light.png)
![Host SimpleOS WM — Aqua Dark](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/wm_desktop_aqua_dark.png)
![Real OVMF UEFI + Limine SimpleOS x86_64 QEMU WM — Liquid Dark](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/simpleos_qemu_wm_liquid_dark.png)
![Real OVMF UEFI + Limine SimpleOS x86_64 QEMU WM — Aqua Light](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/simpleos_qemu_wm_aqua_light.png)
![Live Windows Desktop — Pure-Simple Liquid Showcase](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/live_showcase_window.png)
![Live Windows Desktop — Pure-Simple Browser](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/live_browser_window.png)
![Real-Time Compositor & Telemetry Dashboard — Aqua Light](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/dashboard_aqua_light.png)
![Analytical Spring & C^1 Retargeting Strip](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/spring_strip_6frame.png)
![4-Way Extreme Backdrop WCAG AAA Scrim Stress Proof](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/backdrop_stress_scrim_4way.png)
![24-Bit TrueColor TUI 4-Theme Companion](../../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/tui_4themes.png)

---

## 9. Mobile GUI Dev Environment & Default Verification Tools

When developing and verifying Simple GUI apps on **phones and tablets**, use these default host tools alongside Pure-Simple Engine2D captures:

| Target | Default Tool | Local Install & Usage |
|--------|--------------|-----------------------|
| **Android Phone & Tablet** | **Google ARTEMIS** (`google/artemis`) — autonomous multimodal mobile agent + native MCP server | Clone to `~/.local/share/artemis`, sync via `uv sync`, install `adb` + `scrcpy` + `ffmpeg`, mount MCP with `uv run artemis mcp --install antigravity\|claude\|codex`, and run `artemis doctor` / `artemis run "<prompt>" --profile flash\|pro` / `artemis ui`. (Android only.) |
| **iOS iPhone & iPad** | **Apple Xcode 27+ iOS Simulator** (`xcodegen`, `xcodebuild`, `xcrun simctl`) + `simple ui ios` | Stage Universal (`TARGETED_DEVICE_FAMILY: "1,2"`, `iOS >= 15.0`, `UIApplicationSceneManifest` + `SimpleSceneDelegate`) builds, launch on iPhone & iPad Simulators (`xcrun simctl install\|launch`), and visually inspect PNGs from `xcrun simctl io <udid> screenshot`. |
| **Cross-Platform Headless / CI** | `simple ui ios --export-ppm` & Chrome CDP mobile emulation | Render Engine2D iOS presets (`iphone`, `ipad`, `ipad_split_half`, portrait/landscape) or Tauri mobile HTML (`tauri_entry.spl --html-out`) when Xcode or an Android device is unavailable. |
