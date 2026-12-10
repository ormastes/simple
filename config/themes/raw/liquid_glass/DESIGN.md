---
name: Prism Hydro — Optical Liquid Glass v2
family: liquid
variants:
  - liquid_light (Crystal Daylight)
  - liquid_dark (Abyssal Prism)
optical:
  ior_milli: 1490
  bevel_px: 12
  dispersion_milli: 28
  fresnel_milli: 780
  specular_power: 36
  min_contrast_milli: 7000
colors:
  crystal_daylight:
    ui_bg: '#eef3fa'
    app_bg: '#f6f9fe'
    ui_fg: '#091326'
    ui_accent: '#0062d6'
    app_surface: 'rgba(255, 255, 255, 0.68)'
    glass_surface: 'rgba(255, 255, 255, 0.68)'
    backdrop_saturation: '185%'
    error: '#ba1a1a'
    success: '#007a5a'
    warning: '#a85d00'
    info: '#0062d6'
  abyssal_prism:
    ui_bg: '#060a14'
    app_bg: '#091020'
    ui_fg: '#f2f7ff'
    ui_accent: '#5cc2ff'
    app_surface: 'rgba(14, 23, 42, 0.66)'
    glass_surface: 'rgba(14, 23, 42, 0.66)'
    backdrop_saturation: '190%'
    error: '#ff5f57'
    success: '#2ee59d'
    warning: '#ffb84d'
    info: '#5cc2ff'
typography:
  font_main: '"Plus Jakarta Sans", "Inter", -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif'
  font_code: '"JetBrains Mono", "Fira Code", monospace'
  font_size_base: 14px
  font_weight_normal: 400
  font_weight_bold: 650
rounded:
  sm: 10px
  md: 14px
  lg: 22px
  xl: 30px
  pill: 999px
spacing:
  xs: 4px
  sm: 8px
  md: 12px
  lg: 16px
  xl: 24px
blur:
  subtle: 16px
  surface: 28px
  elevated: 40px
motion:
  fast: 140ms
  normal: 260ms
  spring_ease: 'cubic-bezier(0.22, 1.18, 0.36, 1)'
---

## Brand & Style

**Prism Hydro — Optical Liquid Glass v2** advances Simple OS from flat translucent panels to physically grounded optical glass lenses. Every window, floating bar, and interactive control behaves like precision-milled borosilicate crown glass (`n = 1.490`) suspended over a luminous aurora field.

Rather than relying on static white opacity or flat drop shadows, surfaces separate from their backdrop through four coordinated optical cues:

1. **Refractive Backdrop Saturation**: High-chroma backdrop blur (`16px / 28px / 40px` paired with `185%–190%` saturation boost) preserves vivid depth behind glass without muddying foreground typography.
2. **Specular Bevel & Fresnel Rim**: A `12px` optical edge bevel and `780` milli grazing Fresnel response produce crisp top-edge specular highlights (`inset 0 1px 0`) and refractive border separation.
3. **Chromatic Caustic Elevation**: Multi-layer elevation shadows pair a deep ambient caustic spread with a tight tinted contact glow and an inner specular top catchlight.
4. **Concentric Nesting & Spring Dynamics**: Nested radii step mathematically (`30px -> 22px -> 14px -> 10px`) across `4 / 8 / 12 / 16 / 24px` spacing tiers, animated by a responsive spring curve (`cubic-bezier(0.22, 1.18, 0.36, 1)`) with full `@media (prefers-reduced-motion: reduce)` fallbacks.

## Optical Physics Parameters

| Token | Value | Physical Role |
|---|---|---|
| `--optical-ior-milli` | `1490` | Index of refraction (`1.490`, PMMA/crown optical glass) |
| `--optical-bevel-px` | `12` | Curved perimeter lens bevel depth in pixels |
| `--optical-dispersion-milli` | `28` | Spectral edge chromatic dispersion factor (`0.028`) |
| `--optical-fresnel-milli` | `780` | Grazing-angle Fresnel rim reflectance (`0.780`) |
| `--optical-specular-power` | `36` | Specular highlight exponent for tight top-edge glints |
| `--optical-min-contrast-milli` | `7000` | Minimum 7.0:1 foreground-to-solid-fallback contrast target |

## Color Modes

### Liquid Glass Light — Crystal Daylight (`liquid_light`)
- **Canvas & Backdrop**: Cool pearl mist (`#eef3fa` / `#f6f9fe`) layered with radial pearl, cerulean, and glacier aurora pools.
- **Glass Material**: Frosted crystal white (`rgba(255, 255, 255, 0.68)`) with `185%` backdrop saturation.
- **Ink & Accents**: Deep midnight navy foreground (`#091326`, exceeding 7:1 contrast), Cerulean Sapphire accent (`#0062d6`), Emerald (`#007a5a`), Amber (`#a85d00`), and Crimson (`#ba1a1a`).

### Liquid Glass Dark — Abyssal Prism (`liquid_dark`)
- **Canvas & Backdrop**: Deep ocean obsidian (`#060a14` / `#091020`) layered with abyssal sapphire, cyan, and indigo aurora currents.
- **Glass Material**: Smoked deep-slate crystal (`rgba(14, 23, 42, 0.66)`) with `190%` backdrop saturation.
- **Ink & Accents**: Crisp glacier white foreground (`#f2f7ff`, exceeding 7:1 contrast), Prism Cyan accent (`#5cc2ff`), Mint (`#2ee59d`), Gold (`#ffb84d`), and Coral Red (`#ff5f57`).

## Shape, Concentric Geometry & Components

- **Windows & Panels (`.wm-window`, `.widget-panel`, `.widget-dialog`, `.widget-card`)**: `22px` (`--radius-lg`) corner radius, hairline border, `28px` surface blur, two-stop vertical glass luminance gradient on `.wm-window`, and multi-layer caustic elevation.
- **Menubars & Titlebars (`.widget-menubar`, `.wm-titlebar`)**: `22px` outer radius, `28px` blur, inset top specular sheen, and crisp focus-state rim intensification.
- **Statusbars & Docks (`.widget-statusbar`, `#wm-taskbar`)**: Elevated `40px` blur pill surfaces (`--radius-lg` / `--radius-pill`) floating cleanly over window chrome.
- **Controls & Inputs (`.widget-button`, `.widget-input`, `.widget-textfield`, `.widget-textarea`, `.widget-tab-bar`)**: `14px` (`--radius-md`) concentric inner radius (`22px - 8px`), spring micro-lift on hover (`translateY(-1px)`), spring tactile press (`scale(0.97)`), and instant suppression under `prefers-reduced-motion: reduce`.

## Verified Pure-Simple Captures (Carbon Cycle-4 `30 / 30 PASS`)

**Status:** Verified (`7.25 ms` full composite, `2.27 ms` incremental, `17.43:1` dark / `18.35:1` light WCAG AAA body contrast, `0` patent violations).

![Liquid Dark Showcase](showcase_liquid_dark.png)
![Liquid Light Showcase](showcase_liquid_light.png)
![Liquid Dark WM Desktop](wm_desktop_liquid_dark.png)
![Liquid Light WM Desktop](wm_desktop_liquid_light.png)
