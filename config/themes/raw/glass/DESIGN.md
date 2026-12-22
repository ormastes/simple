---
name: Glass
family: glass
design_brief: doc/05_design/theme_pro_four_config.md
variants:
  - glass_light (Porcelain pane)
  - glass_dark (Graphite pane)
optical:
  ior_milli: 1520
  bevel_px: 2
  dispersion_milli: 0
  fresnel_milli: 520
  specular_power: 96
  min_contrast_milli: 7000
colors:
  glass_light:
    ui_bg: '#f3f3f5'
    app_bg: '#f3f3f5'
    ui_fg: '#111318'
    ui_dim: '#3d424e'
    ui_accent: '#4450d0'
    ui_accent_cta: '#4450d0'
    app_surface: 'rgba(250,250,252,0.74)'
    app_content_well: 'rgba(255,255,255,0.50)'
    app_surface_elevated: 'rgba(252,252,253,0.86)'
    ui_error: '#a1161d'
    ui_success: '#0a6040'
    ui_warning: '#784400'
    ui_focus_ring: '#2a3296'
  glass_dark:
    ui_bg: '#0b0c10'
    app_bg: '#16181d'
    ui_fg: '#eeeef1'
    ui_dim: '#b4b8c2'
    ui_accent: '#9ba8ff'
    ui_accent_cta: '#4f5bd5'
    app_surface: 'rgba(20,22,27,0.76)'
    app_content_well: 'rgba(9,10,13,0.46)'
    app_surface_elevated: 'rgba(24,26,32,0.86)'
    ui_error: '#ff8a8a'
    ui_success: '#4fd6a0'
    ui_warning: '#f5c063'
    ui_focus_ring: '#b9c2ff'
typography:
  font_main: '"Nunito", system-ui, sans-serif'
  font_code: '"Noto Sans Mono", monospace'
  font_size_base: 14px
  line_height: 1.5
  font_weight_normal: 400
  font_weight_bold: 700
rounded:
  xs: 4px
  sm: 6px
  md: 8px
  lg: 12px
  xl: 16px
  pill: 999px
spacing:
  xs: 4px
  sm: 8px
  md: 12px
  lg: 16px
  xl: 24px
blur:
  subtle: 20px
  surface: 44px
  elevated: 56px
  saturation: '125%'
motion:
  fast: 90ms
  normal: 160ms
  slow: 240ms
  ease: 'cubic-bezier(0.2, 0.8, 0.2, 1)'
  exit: 'cubic-bezier(0.6, 0, 0.9, 0.3)'
  move: 'cubic-bezier(0.45, 0, 0.15, 1)'
---

## Idea

A thin, frosted, cut architectural pane. Tight radii (12 / 8 / 6), rectangular controls, a neutral tint at higher alpha, and a backdrop that turns the desktop into a slow gradient (blur 44 px, saturation 125%).

This file is the raw reference of the `glass_dark` and `glass_light` packages. The normative design, with every token, state and motion track, is `doc/05_design/theme_pro_four_config.md`; the values above are written from the same table as `base.css` and `shape.css`.

## What makes it glass, without relying on blur

| Cue | Glass |
|---|---|
| Geometry | Window and panel radius 12 px, dialogs 16 px, wells 8 px, controls 6 px |
| Rim | 1 px white rim with a dark 1 px keyline outside it; a straight glint across the full top edge |
| Sheen | A hard-edged diagonal glare band, on the focused surface only |
| Shadow | Short and neutral, always with the keyline |
| Accent | Indigo (`#9ba8ff` dark, `#4450d0` light) |
| Window controls | One capsule divided into three segments at the right end of the titlebar; neutral fills, glyphs only, close turns to the error fill on hover |
| Motion | No overshoot; short decelerations; rigid slides; a glare sweep instead of a pulse ring; 90 / 160 / 240 ms |

## Material layers

| Layer | Token | glass_dark | glass_light |
|---|---|---|---|
| Shell (windows, bars, dock) | `--app-surface` | `rgba(20,22,27,0.76)` | `rgba(250,250,252,0.74)` |
| Well (content, lists, tables) | `--app-content-well` | `rgba(9,10,13,0.46)` | `rgba(255,255,255,0.50)` |
| Secondary well (trays, headers) | `--app-content-well-secondary` | `rgba(9,10,13,0.23)` | `rgba(255,255,255,0.25)` |
| Elevated (dialogs, menus, toasts) | `--app-surface-elevated` | `rgba(24,26,32,0.86)` | `rgba(252,252,253,0.86)` |

Body text sits only on a well or an elevated surface, where it keeps at least 7:1 against any backdrop; labels on the shell keep at least 4.5:1. Each floating surface has exactly one backdrop filter; everything inside it has none. With reduced transparency the layers become the solid `--ui-solid-*` colours and the rim, glint, shadow and geometry stay.

## Rules

- Window controls are geometric capsules with neutral fills. No coloured dots.
- The dock does not magnify: hover is a fill change, and neighbours do not move.
- Keyboard focus is a two-layer ring (a 2 px gap in the surface colour, then a 2 px ring), drawn as a shadow so it follows the radius.
- All motion is a function of time since its trigger, so any frame can be reproduced; reduced motion removes every transform and keeps 80 ms opacity fades.
