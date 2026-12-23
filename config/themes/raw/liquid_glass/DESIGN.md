---
name: Liquid
family: liquid
design_brief: doc/05_design/theme_pro_four_config.md
variants:
  - liquid_light (Pearl drop)
  - liquid_dark (Ink drop)
optical:
  ior_milli: 1490
  bevel_px: 8
  dispersion_milli: 28
  fresnel_milli: 780
  specular_power: 36
  min_contrast_milli: 7000
colors:
  liquid_light:
    ui_bg: '#eef4fc'
    app_bg: '#edf3fb'
    ui_fg: '#0a1428'
    ui_dim: '#2b3850'
    ui_accent: '#0a6ae6'
    ui_accent_cta: '#0858c8'
    app_surface: 'rgba(244,249,255,0.58)'
    app_content_well: 'rgba(255,255,255,0.70)'
    app_surface_elevated: 'rgba(248,251,255,0.78)'
    ui_error: '#9c0f1a'
    ui_success: '#005a3a'
    ui_warning: '#703d00'
    ui_focus_ring: '#083f96'
  liquid_dark:
    ui_bg: '#060a18'
    app_bg: '#0f1629'
    ui_fg: '#f3f7ff'
    ui_dim: '#c6d0e2'
    ui_accent: '#62c6ff'
    ui_accent_cta: '#62c6ff'
    app_surface: 'rgba(12,18,36,0.70)'
    app_content_well: 'rgba(4,8,18,0.60)'
    app_surface_elevated: 'rgba(10,15,30,0.82)'
    ui_error: '#ffb9b9'
    ui_success: '#4be3a4'
    ui_warning: '#ffc861'
    ui_focus_ring: '#9bdcff'
typography:
  font_main: '"Nunito", system-ui, sans-serif'
  font_code: '"Noto Sans Mono", monospace'
  font_size_base: 14px
  line_height: 1.5
  font_weight_normal: 400
  font_weight_bold: 700
rounded:
  xs: 6px
  sm: 10px
  md: 14px
  lg: 20px
  xl: 26px
  pill: 999px
spacing:
  xs: 4px
  sm: 8px
  md: 12px
  lg: 16px
  xl: 24px
blur:
  subtle: 12px
  surface: 28px
  elevated: 40px
  saturation: '180%'
motion:
  fast: 120ms
  normal: 220ms
  slow: 360ms
  ease: 'cubic-bezier(0.22, 1, 0.36, 1)'
  exit: 'cubic-bezier(0.5, 0, 0.9, 0.4)'
  move: 'cubic-bezier(0.5, 0, 0.2, 1)'
---

## Idea

A thick, clear, tinted drop poured on the desktop. Large concentric radii, capsule controls, a chromatic tint at low alpha, and a backdrop that keeps the colour of whatever is behind it (blur 28 px, saturation 180%).

This file is the raw reference of the `liquid_dark` and `liquid_light` packages. The normative design, with every token, state and motion track, is `doc/05_design/theme_pro_four_config.md`; the values above are written from the same table as `base.css` and `shape.css`.

## What makes it liquid, without relying on blur

| Cue | Liquid |
|---|---|
| Geometry | Window and panel radius 26 px, wells 20 px, rows 14 px, controls and bars are capsules |
| Rim | 1 px white rim; an off-centre glint on the top edge that fades towards the corners; an accent caustic on the bottom edge |
| Sheen | A soft radial pool of light from the top-left |
| Shadow | Soft, long, tinted by the desktop |
| Accent | Azure (`#62c6ff` dark, `#0a6ae6` light) |
| Window controls | Three separate capsules at the right end of the titlebar; neutral fills, glyphs only, close turns to the error fill on hover |
| Motion | Springs with a small overshoot on position and size; pills and thumbs stretch; 120 / 220 / 360 ms |

## Material layers

| Layer | Token | liquid_dark | liquid_light |
|---|---|---|---|
| Shell (windows, bars, dock) | `--app-surface` | `rgba(12,18,36,0.70)` | `rgba(244,249,255,0.58)` |
| Well (content, lists, tables) | `--app-content-well` | `rgba(4,8,18,0.60)` | `rgba(255,255,255,0.70)` |
| Secondary well (trays, headers) | `--app-content-well-secondary` | `rgba(4,8,18,0.52)` | `rgba(255,255,255,0.50)` |
| Elevated (dialogs, menus, toasts) | `--app-surface-elevated` | `rgba(10,15,30,0.82)` | `rgba(248,251,255,0.78)` |

Body text sits only on a well or an elevated surface, where it keeps at least 7:1 against any backdrop; labels on the shell keep at least 4.5:1. Each floating surface has exactly one backdrop filter; everything inside it has none. With reduced transparency the layers become the solid `--ui-solid-*` colours and the rim, glint, shadow and geometry stay.

## Rules

- Window controls are geometric capsules with neutral fills. No coloured dots.
- The dock does not magnify: hover is a 2 px lift and a fill change, and neighbours do not move.
- Keyboard focus is a two-layer ring (a 2 px gap in the surface colour, then a 2 px ring), drawn as a shadow so it follows the radius.
- All motion is a function of time since its trigger, so any frame can be reproduced; reduced motion removes every transform and keeps 80 ms opacity fades.
