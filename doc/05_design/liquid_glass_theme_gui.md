# GUI Design: Optical Liquid Glass v2 ("Prism Hydro")

**Feature:** `liquid_glass_theme` ("Optical Liquid Glass v2 — Prism Hydro & Analytical Spring Motion")
**Architecture Doc:** [liquid_glass_theme.md](../04_architecture/liquid_glass_theme.md)
**Detail Design:** [liquid_glass_theme.md](liquid_glass_theme.md)
**Feature Requirements:** [liquid_glass_theme.md](../02_requirements/feature/liquid_glass_theme.md)

## 1. Optical Cross-Section Architecture (Prism Hydro Surface Stack)

Unlike uniform-lens glassmorphism that distorts interior typography, **Prism Hydro** separates the surface into an optically refracting **Outer Meniscus** ($0 \le d_{\text{sdf}} \le w_m$) and a distortion-locked **Interior Reading Zone** ($d_{\text{sdf}} > w_m$):

```
+======================================================================================+
| 7. FOREGROUND INK & GLYPHS   Sharp crisp text/icons (0 px lens displacement)         |
+--------------------------------------------------------------------------------------+
| 6. DUAL-ANGLE SCHLICK FRESNEL + POINTER RIM                                          |
|    - Top-Left Incident Highlight: F(theta) = F0 + (1-F0)*(1-cos theta)^5, F0=0.04   |
|    - Bottom-Right Cool Bounce:    subtle opposing rim tint                           |
|    - Pointer Proximity Boost:     clamped <= 35% around cursor                       |
+--------------------------------------------------------------------------------------+
| 5. OUTER-MENISCUS SNELL LENS (ONLY 0 <= d_sdf <= w_m, w_m = 4..10 px)                |
|    <-- [ Meniscus Rim: Snell n2=1.490, micro dispersion (28 milli) ] -->               |
|    |                    INTERIOR READING ZONE (d_sdf > w_m)                 |        |
|    |                    EXACT 0.00 px GEOMETRIC DISTORTION                  |        |
+--------------------------------------------------------------------------------------+
| 4. SURFACE TINT + VERTICAL CAUSTIC SHEEN GRADIENT (premuliplied src-over)            |
+--------------------------------------------------------------------------------------+
| 3. ADAPTIVE LUMINANCE + VARIANCE SCRIM                                               |
|    Samples (mu_L, sigma_L) -> raises alpha_eff where backdrop is bright or busy      |
|    Guarantees WCAG AA >= 4.5:1 (controls) & >= 7.0:1 (body text / high contrast)     |
+--------------------------------------------------------------------------------------+
| 2. O(1)/px 3-PASS SEPARABLE SLIDING-WINDOW GAUSSIAN BLUR (radius r in [0..36] px)    |
+--------------------------------------------------------------------------------------+
| 1. OUTER ELEVATION SHADOW + G2 SQUIRCLE SDF CLIPPING (p = 4.6)                       |
+======================================================================================+
| 0. UNDERLYING DESKTOP / WALLPAPER / LOWER WINDOWS                                    |
+======================================================================================+
```

## 2. G2 Continuous Squircle SDF & Concentric Corner Radius Rules

### 2.1 Superellipse SDF Geometry
Circular arcs (`p = 2.0`) have discontinuous curvature at straight-to-curve tangent joints, causing specular edges to kink. Prism Hydro clips and computes rim normals using a G2-continuous superellipse SDF ($p = 4.6$, stored as `squircle_exponent_milli = 4600`):

$$d_{\text{squircle}}(px, py) = r \cdot \left(\left(\frac{\max(|dx|, 0)}{r}\right)^p + \left(\frac{\max(|dy|, 0)}{r}\right)^p\right)^{1/p} - r$$

evaluated inside each quadrant corner box $[0, r] \times [0, r]$ with smooth sub-pixel anti-aliasing across $[-0.5, +0.5]$ px.

### 2.2 Concentric Corner Radius Hierarchy
Every nested glass surface calculates its corner radius from its enclosing parent container and padding so border gaps remain parallel all the way around corners:

$$R_{\text{inner}} = \max\left(r_{\min},\ R_{\text{outer}} - \text{padding}\right)$$

| Hierarchy Tier | Container Role | `R_outer` (px) | Padding to Child (px) | Resolved Child `R_inner` (px) | Minimum Floor `r_min` (px) |
| --- | --- | ---: | ---: | ---: | ---: |
| Tier 0 | Floating Dock / XL Window Shell (`--radius-xl`) | `30` | `8` | `22` (`--radius-lg`: Window / Panel) | `6` |
| Tier 1 | Glass Window / Panel (`--radius-lg`) | `22` | `8` | `14` (`--radius-md`: Card / Control / Input) | `6` |
| Tier 2 | Inner Panel / Form Card (`--radius-md`) | `14` | `4` | `10` (`--radius-sm`: Compact Chip / Badge) | `6` |
| Tier 3 | Segmented Control / Dock Pill (`--radius-pill`) | `999` (Pill) | `4` | `999` (Sliding Active Pill) | `999` |

## 3. Canonical Theme Token Tables

### 3.1 `liquid_light` — "Crystal Daylight"
Cool pearl mist (`#EEF3FA` / `#F6F9FE`) with Cerulean Sapphire accents (`#0062D6`), crisp specular white meniscus, and deep midnight navy typography (`#091326`, exceeding 7:1 contrast).

| Token Category | Token Key | CSS / Symbolic Value | ARGB `u32` | Notes |
| --- | --- | --- | --- | --- |
| **Backdrop** | `--ui-bg` / `--app-bg` | `#EEF3FA` / `#F6F9FE` | `0xFFEEF3FA` / `0xFFF6F9FE` | Multi-radial caustic daylight aura (`#78D6FF`, `#CEE4FF`, `#B0EEE8`) |
| **Text Ink** | `--ui-fg` | `#091326` | `0xFF091326` | Primary text; `>= 7.0:1` (`min_contrast_milli = 7000`) over adaptive scrim |
| **Secondary Ink** | `--ui-dim` | `rgba(24, 38, 66, 0.76)` | `0xC2182642` | Muted metadata; `>= 4.5:1` AA floor |
| **Accent** | `--ui-accent` | `#0062D6` | `0xFF0062D6` | Cerulean Sapphire primary accent; success `#007A5A`, warn `#A85D00`, err `#BA1A1A` |
| **Surface Tint** | `--app-surface` | `rgba(255, 255, 255, 0.68)` | `0xADFFFFFF` | Base alpha `680` milli; adaptive floor up to `940` milli |
| **Elevated Tint** | `--app-surface-elevated` | `rgba(255, 255, 255, 0.92)` | `0xEBFFFFFF` | Floating overlays, command palette, active titlebar |
| **Specular Rim (TL)** | `--app-border-strong` | `rgba(255, 255, 255, 0.88)` | `0xE0FFFFFF` | Schlick $F_0 = 0.04$, grazing Fresnel `780` milli, specular power `36` |
| **Bounce Rim (BR)** | `--liquid-fresnel-bottom-right` | `rgba(140, 168, 206, 0.34)` | `0x578CA8CE` | Cool cerulean-slate caustic bounce rim |
| **Blur & Saturation** | `--blur-subtle` / `--blur-surface` / `--blur-elevated` | `16px` / `28px` / `40px` | `16` / `28` / `36` (Engine2D) | 3-pass O(1)/px sliding Gaussian (`185%` backdrop saturation) |
| **Meniscus & IOR** | `--optical-bevel-px` / `--optical-ior-milli` | `6px` raster (`12px` CSS) / `1490` | `6` / `1490` | Dispersion `28` milli (`0.028` spectral chromatic edge) |
| **Squircle & Radius** | `squircle_exponent_milli` / `--radius-lg` | `4.6` / `22px` | `4600` / `22` | Concentric `30 -> 22 -> 14 -> 10 px` (`min_inner_radius = 6px`) |
| **Mineral Fallback** | `--liquid-mineral-fallback` | `#EEF3FA` | `0xFFEEF3FA` | Frosted porcelain fallback when `reduce_transparency = true` |

### 3.2 `liquid_dark` — "Abyssal Prism"
Deep ocean obsidian (`#060A14` / `#091020`) with Prism Cyan accents (`#5CC2FF`), cool indigo aurora depth, and glacier-white ink (`#F2F7FF`).

| Token Category | Token Key | CSS / Symbolic Value | ARGB `u32` | Notes |
| --- | --- | --- | --- | --- |
| **Backdrop** | `--ui-bg` / `--app-bg` | `#060A14` / `#091020` | `0xFF060A14` / `0xFF091020` | Deep abyssal aurora (`#38BDF8`, `#5CC2FF`, `#6366F1`) |
| **Text Ink** | `--ui-fg` | `#F2F7FF` | `0xFFF2F7FF` | Primary text; `>= 7.0:1` (`min_contrast_milli = 7000`) over adaptive scrim |
| **Secondary Ink** | `--ui-dim` | `rgba(198, 216, 244, 0.76)` | `0xC2C6D8F4` | Muted metadata; `>= 4.5:1` AA floor |
| **Accent** | `--ui-accent` | `#5CC2FF` | `0xFF5CC2FF` | Prism Cyan accent; success `#2EE59D`, warn `#FFB84D`, err `#FF5F57` |
| **Surface Tint** | `--app-surface` | `rgba(14, 23, 42, 0.66)` | `0xA80E172A` | Base alpha `660` milli; adaptive floor up to `940` milli |
| **Elevated Tint** | `--app-surface-elevated` | `rgba(20, 32, 56, 0.90)` | `0xE6142038` | Floating overlays, command palette, active titlebar |
| **Specular Rim (TL)** | `--app-border-strong` | `rgba(210, 235, 255, 0.48)` | `0x7AD2EBFF` | Crisp top-left prismatic edge rim (`fresnel_milli = 780`, `power = 36`) |
| **Bounce Rim (BR)** | `--liquid-fresnel-bottom-right` | `rgba(148, 198, 255, 0.22)` | `0x3894C6FF` | Deep abyssal sapphire bounce |
| **Blur & Saturation** | `--blur-subtle` / `--blur-surface` / `--blur-elevated` | `16px` / `28px` / `40px` | `16` / `28` / `36` (Engine2D) | 3-pass O(1)/px sliding Gaussian (`190%` backdrop saturation) |
| **Meniscus & IOR** | `--optical-bevel-px` / `--optical-ior-milli` | `7px` raster (`12px` CSS) / `1490` | `7` / `1490` | Dispersion `28` milli (`0.028` spectral chromatic edge) |
| **Squircle & Radius** | `squircle_exponent_milli` / `--radius-lg` | `4.6` / `22px` | `4600` / `22` | Concentric `30 -> 22 -> 14 -> 10 px` (`min_inner_radius = 6px`) |
| **Mineral Fallback** | `--liquid-mineral-fallback` | `#121B2E` | `0xFF121B2E` | Frosted slate-obsidian fallback (`reduce_transparency = true`) |

## 4. Analytical Spring Physics Curves & Productivity Presets

Prism Hydro replaces bouncy cartoon Euler springs with calm, productivity-tuned closed-form damped harmonic oscillators (`mass = 1.0`):

| Preset Name | Stiffness $k$ | Damping $c$ | $\omega_0$ ($\text{rad/s}$) | Damping Ratio $\zeta$ | Overshoot (%) | 0.1% Settle (ms) | Intended UI Surface |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `snappy` | `420.0` | `37.7` | `20.49` | `0.92` | `0.09%` | `~210 ms` | Segmented pill switch, focus ring, menu pop |
| `smooth` (`default_config`) | `300.0` | `34.64` | `17.32` | `1.00` (critical) | `0.00%` | `~260 ms` | Window resize/move, panel collapse, dock shift |
| `gentle` | `180.0` | `23.6` | `13.42` | `0.88` | `0.31%` | `~360 ms` | Sheet presentation, drawer reveal, hover elevation |
| `tactile` | `520.0` | `37.4` | `22.80` | `0.82` | `1.12%` | `~215 ms` | Button press compression (`scale 0.97 -> 1.0`), toggle thumb |
| `stiff` | `640.0` | `48.0` | `25.30` | `0.95` | `0.02%` | `~175 ms` | Quick tooltip & titlebar focus sheen |
| `bouncy` (legacy compat) | `260.0` | `22.0` | `16.12` | `0.68` | `5.30%` | `~480 ms` | Retained ONLY for explicit `StartBouncy` legacy callers |
| `reduced_motion` | — | — | — | `1.00` | `0.00%` | `<= 80 ms` | Active whenever `prefers-reduced-motion` is set |

```
Normalized Displacement
1.05 |                  tactile (zeta=0.82, ~1.1% crisp settle)
1.00 |---------_.-~*^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^  <-- target
     |       .'  /   snappy (zeta=0.92)
0.75 |      /   /  _smooth (zeta=1.00, 0% overshoot)
     |     /   /  /   gentle (zeta=0.88)
0.50 |    /   /  /
     |   /   /  /
0.25 |  /  /  /
     | / / /
0.00 +-----------------------------------------------------------> Time (ms)
     0   60  120  180  240  300  360  420  480
```

## 5. Flagship `liquid_showcase` 1280x800 GUI Layout Mockup

```
+----------------------------------------------------------------------------------------------------------+
| (o) SimpleOS   Prism Hydro Showcase   [ Overview ] [ Optical Lab ] [ Motion ]   [ Light / Dark ]  14:32  |  <- Floating Top Bar (Z3, r=999 pill, blur=28px)
+----------------------------------------------------------------------------------------------------------+
|                                                                                                          |
|   +--------------------------------------------+   +-------------------------------------------------+   |
|   |  OPTICAL GLASS INSPECTOR (Z2, r=22, p=4.6) |   |  REFRACTION & READING CLARITY (Z2, r=22, p=4.6) |   |
|   |  ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~  |   |  =====[ 2px Calibration Grid Behind Panel ]==== |   |
|   |  | Theme: Abyssal Prism (liquid_dark)   |  |   |  |  <- Meniscus Rim (7px Snell n=1.490 lens)-> |   |
|   |  | Blur:  3-Pass Gaussian (r=28px)      |  |   |  |  +---------------------------------------+  |   |
|   |  | Edge:  Schlick Fresnel TL+BR (780m)  |  |   |  |  |  INTERIOR ZONE: 0.00px DISTORTION     |  |   |
|   |  +--------------------------------------+  |   |  |  |  Crisp 14px typography over calibrated|  |   |
|   |                                            |   |  |  |  adaptive luminance + variance scrim. |  |   |
|   |  Segmented Pill (snappy spring, zeta=.92): |   |  |  +---------------------------------------+  |   |
|   |  ( [ Crystal ] |   Abyssal   |  Mineral )  |   |                                                 |   |
|   |                                            |   |  WCAG CONTRAST AUDIT (LiquidGlassOpticalAuditV2)|   |
|   |  Interactive Controls:                     |   |  [AA PASS 5.8:1]  [AAA PASS 8.4:1]  [Dist: 0px] |   |
|   |  [ Ripple Primary ]   [x] Pointer Fresnel  |   |  Backdrop mu_L: 0.24   sigma_L: 0.19   Scrim:76% |   |
|   |  [x] Reduced Motion   [ ] Reduce Transp.   |   |  Build Progress:  [====================     ] 82% |   |
|   +--------------------------------------------+   +-------------------------------------------------+   |
|                                                                                                          |
|                             +--------------------------------------------+                               |
|                             |  [Term] [Code] [Web] [Office] [Showcase*]  |  <- Floating Glass Dock (Z4)  |
|                             +--------------------------------------------+                               |
+----------------------------------------------------------------------------------------------------------+
  Viewport: 1280x800 | Concentric corners: Shell r=30 -> Window/Card r=22 -> Control r=14 -> Chip r=10 -> Pill r=999
```

## Verified Pure-Simple GUI Captures (Carbon Cycle-4 `30 / 30 PASS`)

![Liquid Light Showcase](../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/showcase_liquid_light.png)
![Aqua Light Showcase](../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/showcase_aqua_light.png)
![Live Windows Desktop — Pure-Simple Liquid Showcase](../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/live_showcase_window.png)
![Live Windows Desktop — Pure-Simple Browser](../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/live_browser_window.png)
![Responsive Resize & Control States](../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/showcase_resize_states.png)
![Studio Telemetry Dashboard — Aqua Light](../06_spec/image/03_system/app/ui/feature/liquid_glass_theme_spec/dashboard_aqua_light.png)
