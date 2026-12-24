# Design Brief: Four Professional Theme Configs (liquid_light, liquid_dark, glass_light, glass_dark)

**Feature:** `theme_pro_four_config`
**Research:** [theme_pro_four_config.md](../01_research/domain/theme_pro_four_config.md)
**State:** `.spipe/theme_pro_four_config/state.md`
**Supersedes for these four configs:** `config/themes/raw/liquid_glass/DESIGN.md`, the colour and motion values in `config/themes/{liquid_dark,liquid_light,glass_dark}/base.css` (decision D2). `DESIGN.md` is rewritten from this brief afterwards.
**Date:** 2026-12-22

**Changed after rendering:** section 17 lists every value and rule that differs from sections 1 to 16, with the reason. Where they disagree, section 17 and the files under `config/themes/` are current.

Status words used below:

- **now**: the in-house web renderer paints it today, by code reading at base `0f8b7d784dc77`. Nothing was rendered for this brief, so every "now" still needs one pixel check.
- **work RW-n**: needs the renderer work item of that number (section 14).
- **full tier**: Electron-only enhancement with the stated fallback. It is switched off for equality captures.

## 1. Direction

Today's captures are near-opaque grey slabs: surface alpha 0.886, opaque content wells, a flat wallpaper with nothing to refract, corner artefacts from a non-anti-aliased glass mask, and no motion at all. The new design changes five things.

1. A wallpaper with colour and luminance range, so translucency is visible.
2. A three-layer material (shell, well, elevated) with alphas between 0.46 and 0.86, each proven against the worst backdrop instead of made opaque.
3. A rim made of border, glint and shadow that reads as an edge of a physical sheet.
4. Motion on every state change, defined as value(t).
5. Two materials that cannot be confused.

| Axis | Liquid | Glass |
|---|---|---|
| Idea | A thick, clear, tinted drop poured on the desktop | A thin, frosted, cut architectural pane |
| Geometry | Large concentric radii, capsule controls | Tight radii (12 / 8 / 6), rectangular controls |
| Tint | Chromatic (ink blue / pearl), lower alpha | Neutral (graphite / porcelain), higher alpha |
| Backdrop | blur 28 px, saturate 180%: colour comes through | blur 44 px, saturate 125%: frost, colour muted |
| Rim | White rim, off-centre glint that fades to the corners, accent caustic on the bottom edge | White rim, dark 1 px keyline outside, straight full-width glint |
| Sheen | Soft radial pool from the top-left | Hard-edged diagonal glare band |
| Shadow | Soft, long, tinted | Short, neutral, with keyline |
| Accent | Azure (#62c6ff / #0a6ae6) | Indigo (#9ba8ff / #4450d0) |
| Window controls | Three separate capsules | One capsule divided into three segments |
| Motion | Springs with small overshoot on position and size; stretch on pills and thumbs | No overshoot; short decelerations; rigid slides; glare sweep |
| Durations | 120 / 220 / 360 ms, springs 200–610 ms | 90 / 160 / 240 ms |

The difference survives a 4 px blur and reduced transparency because geometry, rim, sheen shape, accent and motion do not depend on blur.

Rules kept: no fish-eye dock (hover is a 2 px lift or a fill change, neighbours do not move); window controls are geometric capsules with neutral fills, never coloured dots. `glass_dark` currently ships red, amber and green circular controls; this brief removes them.

## 2. Decisions that close the pinned items

| Item | Decision |
|---|---|
| D1 | `glass_light` becomes a real package. `glass_dark` and `glass_light` move to a new `glass` family. aqua, fluid and aetheric are untouched. |
| D2 surface alpha | Per layer, section 5. Neither 0.66 nor 0.886. |
| D2 accent | Liquid keeps the azure of `DESIGN.md`. The lavender / indigo pair now in `liquid_dark/base.css` moves to glass. |
| D2 motion | Section 10. `--motion-fast` / `--motion-normal`: 120 / 220 ms liquid, 90 / 160 ms glass. |
| D2 bevel, IOR, dispersion | Liquid `--optical-bevel-px: 8`, `--optical-ior-milli: 1490`, dispersion 28. Glass 2, 1520, 0. These feed only the native optical path and the full tier. |
| D2 radius | Liquid xl 26 px, glass xl 16 px (section 6.2). |
| D2 blur | Liquid 12 / 28 / 40 px, glass 20 / 44 / 56 px. |
| D2 base font size | 14 px with line height 1.5 (21 px, an integer). |
| D3 | Section 10.1 and 10.7. |
| D5 | Snapshots are regenerated; no value here is to be typed into a `*_theme_snapshot.spl`. |

## 3. Files and pipeline rules

### 3.1 Layout

| File | Content |
|---|---|
| `config/themes/theme.sdn` | Add family `glass: config/themes/families/glass/theme.sdn`; add theme `glass_light: config/themes/glass_light/theme.sdn`; remove alias `glass_light: fluid_light`; keep every other alias. |
| `config/themes/families/glass/theme.sdn` | `id: glass`, `display_name: Glass`, `shape_css`, `icons` (copy of `families/liquid/icons.sdn`), `widget_css_dir`, same `shape_token_policy` as liquid. |
| `config/themes/families/glass/shape.css` | Section 6.2, glass column. |
| `config/themes/families/glass/widgets/defaults.css` | Rules and `@keyframes` of sections 7–10, glass values. |
| `config/themes/families/liquid/shape.css`, `widgets/defaults.css` | Rewritten from sections 6.2 and 7–10, liquid values. |
| `config/themes/glass_dark/theme.sdn` | `family: glass`, `source_raw_reference: config/themes/raw/glass/DESIGN.md`, `color_variant: graphite`. |
| `config/themes/glass_light/{theme.sdn,base.css,widgets/}` | New. `base.css` starts as a copy of the finished `glass_dark/base.css`, then takes the glass_light column. `color_mode: light`, `color_variant: porcelain`. |
| `config/themes/{liquid_dark,liquid_light,glass_dark,glass_light}/widgets/*.css` | Emptied to comments, or deleted if the loader allows an empty directory. All rules move to the family file so a family has one source. The hard-coded gradients in today's `statusbar.css` and `tab_bar.css` go away. |
| `config/themes/raw/liquid_glass/DESIGN.md`, new `config/themes/raw/glass/DESIGN.md` | Rewritten from this brief. |

### 3.2 Token placement

- `shape.css` holds only `--radius-*`, `--spacing-*`, `--blur-*`, `--border-width-*`, `--elevation-*`, `--optical-*`. It contains no `--ui-`, `--app-`, `--font-` or `--motion-` text. The `--wm-*` lines in today's liquid `shape.css` reference `--ui-*` and are deleted; nothing in `html_css.spl` reads them (check with a search before deleting).
- `base.css` holds `--ui-*`, `--app-*`, `--glass-*`, `--font-*`, `--motion-*`. It never contains the text `--radius-`, `--spacing-`, `--blur-`, `--border-width-` or `--elevation-`, so every radius, blur and shadow in a base token is a literal.
- Widget CSS defines no tokens. Every `var()` it uses is defined in base or shape.
- All tokens live on `:root` only. The renderer has one global variable pool, so no rule may redefine a token on an element or under an attribute selector. Variants (reduced transparency, contrast) are written as rules that pick a different token, never as token overrides.
- Because shape tokens are family-wide and cannot name a colour token, `--elevation-*` carries neutral geometry only. Mode-specific shadows are the base tokens `--ui-shadow-1` … `--ui-shadow-4`, and widget rules use those.

### 3.3 CSS subset for the parity tier

Write only this subset in the two family files (outside the full-tier block of section 9):

- Colours as hex or `rgba()`. No `color-mix`, `oklch`, `light-dark`, relative colours.
- Lengths in integer px for radius, shadow offsets, blur and spread, border width. A capsule is `border-radius: 999px`, never `50%`.
- Transparent gradient stops are written as the same colour with alpha 0, for example `rgba(255,255,255,0)`.
- No `filter`, `mix-blend-mode`, `mask`, `clip-path`, `conic-gradient`, `repeating-*`, `@property`, `@container`, `@starting-style`, `outline` for visible rings, `inset` shadows, element-scoped custom properties.
- One `backdrop-filter` layer per floating surface (section 5.2), value exactly `blur(Npx) saturate(N%)`.
- Font weight 400 or 700 only.
- State selectors are always written twice: the pseudo-class and the attribute hook of section 3.4.
- Each animated element has one animation with exactly two keyframes (`from`, `to`) and one timing function. No comma-separated animation lists.

### 3.4 Root attributes and state hooks

Root attributes, applied by the bridge:

| Attribute | Values | Effect |
|---|---|---|
| `data-wm-motion` | `standard` (default), `reduced`, `off` | Section 10.8 |
| `data-wm-transparency` | `standard`, `reduced` | Section 11.1 |
| `data-wm-contrast` | `standard`, `more` | Section 11.2 |
| `data-wm-fx` | `parity` (default), `full` | Enables section 9 |
| `data-wm-motion-driver` | `css` (default in Electron), `js` | Section 10.1 |

State hooks. `:hover`, `:active`, `:focus` and `:focus-visible` never match in the renderer, so every state rule lists both forms:

| State | Electron | Attribute hook (both engines) |
|---|---|---|
| hover | `:hover` | `[data-ui-hover="true"]` |
| pressed | `:active` | `[data-ui-pressed="true"]` |
| keyboard focus | `:focus-visible` | `[data-ui-focus-visible="true"]` |
| focus (fields) | `:focus` | `[data-focused="true"]`, `.focused` |
| selected / on / checked | — | existing classes `.active`, `.selected`, `.checked`, `.on`, `.tab-bar-item-active` |
| disabled | `:disabled` | `[disabled]`, `.disabled` |
| invalid | — | `.error`, `[aria-invalid="true"]` |

The motion runtime (section 10.6) mirrors pointer and keyboard state into the three `data-ui-*` attributes. Captures set them directly.

## 4. Renderer capability per effect

| Effect in this design | Status | Evidence or work item |
|---|---|---|
| Stacked radial + linear gradient wallpaper | now | `simple_web_html_layout_renderer_paint_primitives.spl:1355`, `…_paint_gradients_text.spl:531` |
| Translucent `rgba()` fills, 1 px rounded borders, per-corner integer radii | now | `engine2d/draw_ir_adv.spl:905`, `simple_web_css_box_effects.spl:83` |
| Outer multi-layer shadows with spread (elevation, keyline, focus ring, pulse ring) | now | `simple_web_css_box_effects.spl:399`, `engine2d/draw_ir_box_effects.spl:590` |
| `backdrop-filter: blur(Npx) saturate(N%)` on the generic CSS path, unclamped | now | `…_foundation.spl:179`, `engine2d/draw_ir_adv.spl:1385` |
| Same on the WM-material path (host WM, CPU WM, SimpleOS) | work RW-8 | blur clamped to 4 px, box kernel, binary corner mask |
| Sheen and glare as gradient layers over the tint | now on the generic path; work RW-8 on the WM-material path | WM material admits one two-stop linear gradient |
| Glint and caustic as 1 px absolutely positioned pseudo-elements | now | `…_foundation.spl:1630` |
| Window-control glyphs as literal `content` and gradient-drawn boxes | now | same |
| State by attribute hooks | now | `…_core_selectors.spl:340` |
| State by `:hover` / `:active` / `:focus-visible` | not used for parity; optional work RW-7 | `…_core_selectors.spl:514` |
| Opacity, `left`, `top`, `width`, `height` transitions | now | `script/layout_readback.spl:274` |
| Colour, shadow, transform transitions; comma lists | work RW-2 | lists are dropped, other properties jump |
| Two-keyframe animation of colour, single lengths, opacity | now | `style_block_parse.spl:166` |
| Keyframe animation of transform and box-shadow | work RW-3 | flips at 50% |
| Scale and fractional translate of a subtree | work RW-1 | transforms are folded into layout; scale does not scale children |
| Integer `translateY` (hover lift, enter offsets when sampled to whole px) | now | folded into `top` |
| `linear()` spring curves | work RW-4 | `common/animation/timing.spl` accepts no stop list |
| `cubic-bezier()` curves (all glass motion) | now | `common/animation/timing.spl` |
| Driven motion: runtime writes concrete inline values per frame from a virtual clock | now for opacity, left/top/width/height, colours, outer shadows; work RW-1 for scale | `web/browser_session_runtime.spl:2640` (`advance_time`), `web/browser_session.spl:521` |
| Fixed-timestamp render of CSS animations | now | `simple_web_engine2d_render_html_pixels_at_time(html, width, height, backend_name, animation_time_ms)` |
| `prefers-reduced-motion` | now | `…_core_css_rules.spl:581` |
| `prefers-reduced-transparency`, `prefers-contrast` media queries | not used for parity (root attributes instead); optional work RW-9 | group never applies |
| Inner soft glow (`inset` blurred shadow) | full tier; fallback none. Becomes parity after work RW-5 | inset paints a hard band; `inset 0 1px 0` paints nothing |
| Rounded visible `outline` | not used; ring is a spread shadow | outline is always square |
| Squircle corners (`corner-shape: squircle`) | full tier; fallback circular arcs | Chromium 139+ |
| Rim refraction (`backdrop-filter: url()` displacement) | full tier; fallback plain blur | Chromium only |
| Grain overlay (`feTurbulence`) | full tier; fallback none | no SVG filters |
| Pointer-tracked specular | full tier; fallback static sheen | needs element-scoped variables |
| Scroll-driven edge fade through `animation-timeline` | not used; edge fade is a runtime function of `scrollTop` | no implementation |
| View Transitions | not used | no implementation |
| Font weights 500 / 600, Inter for glass | work RW-10 | only 400 and bold; Inter not bundled |
| Vertical scrollbar colour and width | now | `…_paint_layout.spl:2217` |

Consequence. Static appearance of all four configs is inside "now" on the generic path. Motion reaches pixel equality through the driven mode (section 10.1) once RW-1 lands; the CSS mode needs RW-2, RW-3 and RW-4 as well. Glass needs fewer items than liquid because it uses no springs and almost no scale.

## 5. Material system

### 5.1 Layers

| Layer | Token | Carries | Where |
|---|---|---|---|
| Wallpaper | `--app-background-image` | nothing | `body`, `#wm-desktop` |
| Shell | `--app-surface` | labels, icons, controls | windows, top-level panels, menubar, statusbar, tab bar, dock, sidebar, navigation bar, command bar |
| Well | `--app-content-well` | body text, lists, tables, fields, code | window content, panel content, cards, list, table, textarea, tree, inspector content |
| Secondary well | `--app-content-well-secondary` | labels | sidebar lists, toolbar trays, table header, card header |
| Elevated | `--app-surface-elevated` | body text | dialog, sheet, menu, dropdown popup, context menu, command palette, toast, tooltip |
| State fill | `--ui-control-background`, `--ui-control-hover-background`, `--ui-state-pressed`, `--ui-accent-dim` | labels | on any of the above |

Text rules that make the contrast proof hold:

1. Body text sits only on a well or an elevated surface.
2. `--ui-dim` and accent-coloured text (`--ui-accent-fg`, status colours) sit only on a well or an elevated surface, not on the secondary well. On the shell and on the secondary well all text is `--ui-fg`; accent is shown by a fill or an indicator, not by text colour. `--ui-panel-title-text` is therefore `--ui-fg`.
3. An unfocused window keeps `--ui-fg` for its title. It is marked by shadow level 2 instead of 3, the plain rim, no sheen, and glint and control glyphs at 50% opacity.
4. A well always lies on a shell (it is never placed directly on the wallpaper).

### 5.2 One backdrop layer per floating surface

`backdrop-filter` is set on exactly these: `.wm-window`, `.wm-top-menu-bar`, `#wm-taskbar`, a `.widget-panel`, `.widget-menubar`, `.widget-statusbar`, `.widget-tab-bar`, `.widget-navigation-bar`, `.widget-command-bar`, `.widget-sidebar` or `.widget-glass-title-bar` that is a direct child of `#app` or of a layout box that is not inside another floating surface, and the root-mounted elevated set (`.widget-dialog`, `.widget-sheet-modal`, `.widget-context-menu`, `.widget-command-palette`, `.widget-toast`, the `.wm-*` popups).

Everything inside one of those has `backdrop-filter: none`. The family file states this after the adapter's rules:

```css
:is(.wm-window, .widget-panel, .widget-dialog, .widget-sheet-modal, .widget-command-palette, .widget-context-menu, .widget-toast, .wm-top-menu-bar, #wm-taskbar)
  :is(.widget-panel, .widget-menubar, .widget-statusbar, .widget-tab-bar, .widget-navigation-bar, .widget-command-bar, .widget-sidebar, .widget-glass-title-bar, .widget-card),
.widget-list, .widget-table, .widget-card, .wm-titlebar,
.widget-input, .widget-textfield, .widget-textarea, .widget-dropdown, .widget-search-bar {
  backdrop-filter: none; -webkit-backdrop-filter: none;
}
```

An inner shell element of that list (a menubar, statusbar, tab bar, navigation bar, command bar, sidebar or title bar inside a panel or window) also drops its own tint, rim and shadow: `background-color: transparent; border-color: transparent; box-shadow: none`, with a divider on its inner edge only. It is already on its parent's shell. Inner panels and cards are wells and keep the well fill.

Popups that are DOM descendants of a filtered surface (`.widget-dropdown-popup`, `.tooltip-content`, `.menu-submenu`) cannot see past that ancestor in Chromium, so they do not use a backdrop filter either: `background-color: var(--ui-solid-elevated); backdrop-filter: none`. Their contrast is the reduced-transparency column of section 12. Elevated surfaces mounted at the page root (dialog, sheet, context menu, command palette, toast, the `.wm-*` popups) keep the translucent elevated material.

`--ui-titlebar-backdrop-filter`, `--ui-input-backdrop-filter` and `--ui-dialog-overlay-backdrop-filter` are `none`. The dialog scrim is a plain dim.

### 5.3 Wallpaper

`--app-background-image` (also `--ui-body-background`, `--ui-desktop-background` through `var()`):

```css
/* liquid_dark */
radial-gradient(circle at 16% 18%, rgba(40,110,255,0.55) 0%, rgba(40,110,255,0) 42%),
radial-gradient(circle at 84% 12%, rgba(130,70,255,0.42) 0%, rgba(130,70,255,0) 38%),
radial-gradient(circle at 70% 86%, rgba(0,196,170,0.36) 0%, rgba(0,196,170,0) 40%),
radial-gradient(circle at 24% 92%, rgba(255,80,160,0.20) 0%, rgba(255,80,160,0) 30%),
linear-gradient(160deg, #060a18 0%, #0a1230 48%, #071a2c 100%)

/* liquid_light */
radial-gradient(circle at 14% 16%, rgba(90,170,255,0.60) 0%, rgba(90,170,255,0) 40%),
radial-gradient(circle at 86% 10%, rgba(190,150,255,0.46) 0%, rgba(190,150,255,0) 38%),
radial-gradient(circle at 72% 88%, rgba(80,220,200,0.42) 0%, rgba(80,220,200,0) 40%),
radial-gradient(circle at 22% 90%, rgba(255,170,130,0.36) 0%, rgba(255,170,130,0) 32%),
linear-gradient(160deg, #f4f9ff 0%, #e3efff 48%, #e6f7f4 100%)

/* glass_dark */
radial-gradient(ellipse at 20% 0%, rgba(79,91,213,0.46) 0%, rgba(79,91,213,0) 55%),
radial-gradient(ellipse at 90% 100%, rgba(213,138,79,0.24) 0%, rgba(213,138,79,0) 50%),
linear-gradient(145deg, #0b0c10 0%, #11131b 55%, #0d0f14 100%)

/* glass_light */
radial-gradient(ellipse at 20% 0%, rgba(99,110,230,0.30) 0%, rgba(99,110,230,0) 55%),
radial-gradient(ellipse at 90% 100%, rgba(255,176,120,0.30) 0%, rgba(255,176,120,0) 50%),
linear-gradient(145deg, #f7f6f3 0%, #eceef4 55%, #f1eff5 100%)
```

Liquid has four saturated pools so the high-saturation backdrop has colour to carry. Glass has two broad lights, one cool and one warm, so frost shows a slow gradient instead of colour patches. The wallpaper does not move. Gradient dithering may differ between engines; equality checks on wallpaper pixels use a tolerance of 2 per channel.

`--ui-body-overlay-before`, `--ui-body-overlay-after`, `--ui-desktop-backdrop-before`: `none`. `--ui-body-overlay-after-blend-mode`: `normal`. `--ui-desktop-backdrop-after`: a floor vignette that grounds the dock, `linear-gradient(180deg, rgba(0,0,0,0) 62%, rgba(0,0,0,0.26) 100%)` in the dark configs and `linear-gradient(180deg, rgba(255,255,255,0) 62%, rgba(255,255,255,0.30) 100%)` in the light ones, with `--ui-desktop-backdrop-opacity: 1`.

### 5.4 Rim, glint, caustic, sheen

A floating surface is drawn as:

1. `background`: sheen layer(s) over the tint, `var(--ui-sheen), var(--app-surface)` written as `background-image: var(--ui-sheen); background-color: var(--app-surface)`.
2. `border: 1px solid var(--ui-rim)`; focused windows and hovered cards use `--ui-rim-strong`.
3. `box-shadow: var(--ui-shadow-N)`. In glass the first shadow layer is the dark keyline.
4. `::before`, the glint: `position: absolute; top: 0; left: R; right: R; height: 1px; background: var(--ui-glint); pointer-events: none`, where R is the surface radius in px.
5. Liquid only, `::after`, the caustic: same at `bottom: 0` with `background: var(--ui-caustic)`.

The glint and caustic are applied to `.wm-window`, top-level `.widget-panel`, `.widget-dialog`, `.widget-sheet-modal`, `.widget-command-palette`, `.widget-toast`, `.widget-context-menu`, `.wm-top-menu-bar`, `#wm-taskbar`. Those elements need `position: relative` (or already are positioned) and must not use `::before` / `::after` for anything else. Controls get no pseudo-element rim; their top highlight is part of their background (section 7.1).

| Token | liquid_dark | liquid_light | glass_dark | glass_light |
|---|---|---|---|---|
| `--ui-rim` | rgba(255,255,255,0.14) | rgba(255,255,255,0.80) | rgba(255,255,255,0.10) | rgba(255,255,255,0.85) |
| `--ui-rim-strong` | rgba(255,255,255,0.24) | rgba(255,255,255,0.95) | rgba(255,255,255,0.18) | #ffffff |
| `--ui-glint` | linear-gradient(90deg, rgba(255,255,255,0) 0%, rgba(255,255,255,0.70) 24%, rgba(255,255,255,0.28) 62%, rgba(255,255,255,0) 100%) | linear-gradient(90deg, rgba(255,255,255,0) 0%, #ffffff 24%, rgba(255,255,255,0.60) 62%, rgba(255,255,255,0) 100%) | linear-gradient(90deg, rgba(255,255,255,0.22) 0%, rgba(255,255,255,0.22) 100%) | linear-gradient(90deg, #ffffff 0%, #ffffff 100%) |
| `--ui-caustic` | linear-gradient(90deg, rgba(98,198,255,0) 30%, rgba(98,198,255,0.45) 74%, rgba(98,198,255,0) 100%) | linear-gradient(90deg, rgba(10,106,230,0) 30%, rgba(10,106,230,0.30) 74%, rgba(10,106,230,0) 100%) | none | none |
| `--ui-sheen` | radial-gradient(ellipse at 18% 0%, rgba(255,255,255,0.06) 0%, rgba(255,255,255,0) 60%) | radial-gradient(ellipse at 18% 0%, rgba(255,255,255,0.30) 0%, rgba(255,255,255,0) 60%) | linear-gradient(115deg, rgba(255,255,255,0) 0%, rgba(255,255,255,0) 32%, rgba(255,255,255,0.04) 32%, rgba(255,255,255,0.04) 44%, rgba(255,255,255,0) 44%, rgba(255,255,255,0) 100%) | linear-gradient(115deg, rgba(255,255,255,0) 0%, rgba(255,255,255,0) 32%, rgba(255,255,255,0.30) 32%, rgba(255,255,255,0.30) 44%, rgba(255,255,255,0) 44%, rgba(255,255,255,0) 100%) |

The sheen alpha is included in the contrast proof (row "Label on chrome under top sheen").

### 5.5 Elevation

`--ui-shadow-1` … `--ui-shadow-4`, base tokens, literal:

| Level | liquid_dark | liquid_light | glass_dark | glass_light |
|---|---|---|---|---|
| 1 | 0 1px 2px rgba(0,0,0,0.30), 0 2px 6px rgba(0,0,0,0.20) | 0 0 0 1px rgba(20,50,110,0.06), 0 1px 2px rgba(20,50,110,0.10), 0 2px 6px rgba(20,50,110,0.08) | 0 0 0 1px rgba(0,0,0,0.40), 0 1px 2px rgba(0,0,0,0.40) | 0 0 0 1px rgba(17,19,24,0.08), 0 1px 2px rgba(17,19,24,0.08) |
| 2 | 0 2px 4px rgba(0,0,0,0.28), 0 10px 24px rgba(2,8,24,0.36) | 0 0 0 1px rgba(20,50,110,0.06), 0 2px 4px rgba(20,50,110,0.10), 0 10px 24px rgba(20,50,110,0.14) | 0 0 0 1px rgba(0,0,0,0.45), 0 6px 16px rgba(0,0,0,0.36) | 0 0 0 1px rgba(17,19,24,0.09), 0 6px 16px rgba(17,19,24,0.10) |
| 3 | 0 4px 8px rgba(0,0,0,0.30), 0 20px 48px rgba(2,8,24,0.46) | 0 0 0 1px rgba(20,50,110,0.07), 0 4px 8px rgba(20,50,110,0.10), 0 20px 48px rgba(20,50,110,0.18) | 0 0 0 1px rgba(0,0,0,0.50), 0 14px 32px rgba(0,0,0,0.44) | 0 0 0 1px rgba(17,19,24,0.10), 0 14px 32px rgba(17,19,24,0.14) |
| 4 | 0 8px 16px rgba(0,0,0,0.32), 0 36px 80px rgba(2,8,24,0.56) | 0 0 0 1px rgba(20,50,110,0.08), 0 8px 16px rgba(20,50,110,0.12), 0 36px 80px rgba(20,50,110,0.22) | 0 0 0 1px rgba(0,0,0,0.55), 0 24px 56px rgba(0,0,0,0.52) | 0 0 0 1px rgba(17,19,24,0.12), 0 24px 56px rgba(17,19,24,0.18) |

| Level | Used by |
|---|---|
| 0 (none) | controls at rest in dark configs, wells, rows |
| 1 | control hover, card, status chip, switch thumb, light-config controls at rest |
| 2 | panel, menubar, statusbar, tab bar, unfocused window, dock |
| 3 | focused window, menu, dropdown popup, context menu, tooltip, toast, dragged window in glass |
| 4 | dialog, sheet, command palette, dragged window in liquid |

## 6. Tokens

### 6.1 Base tokens: changes on top of the existing files

Starting files: `liquid_dark/base.css`, `liquid_light/base.css`, `glass_dark/base.css`; `glass_light/base.css` is a copy of the finished `glass_dark/base.css`. Every token of those files that is not listed below keeps its current value, with one exception: in the two glass files the nine tokens that exist only in the liquid files (`--app-content-well`, `--app-content-well-secondary`, `--glass-backdrop-saturation`, `--motion-color-ease`, `--ui-accent-cta`, `--ui-accent-fg`, `--ui-accent-text`, `--ui-border-control`, `--ui-surface-active`) are added, and `liquid_light` gains the five it lacks. A value written as one cell applies to all four.

Colour and material:

| Token | liquid_dark | liquid_light | glass_dark | glass_light |
|---|---|---|---|---|
| `--ui-bg` | #060a18 | #eef4fc | #0b0c10 | #f3f3f5 |
| `--ui-fg` | #f3f7ff | #0a1428 | #eeeef1 | #111318 |
| `--ui-dim` | #b7c3d9 | #34425c | #b4b8c2 | #3d424e |
| `--ui-accent` | #62c6ff | #0a6ae6 | #9ba8ff | #4450d0 |
| `--ui-accent-rgb` | 98,198,255 | 10,106,230 | 155,168,255 | 68,80,208 |
| `--ui-accent-dim` | rgba(98,198,255,0.14) | rgba(10,106,230,0.14) | rgba(155,168,255,0.16) | rgba(68,80,208,0.12) |
| `--ui-accent-cta` | #62c6ff | #0a62d8 | #4f5bd5 | #4450d0 |
| `--ui-accent-cta-hover` (new) | #86d4ff | #1f72e4 | #5c68de | #505cda |
| `--ui-accent-cta-pressed` (new) | #45b2f2 | #084fb4 | #434ec2 | #3943ba |
| `--ui-accent-fg` | #7fd1ff | #0046a8 | #aab5ff | #323cae |
| `--ui-accent-text` | #04121f | #ffffff | #ffffff | #ffffff |
| `--ui-border-control` | #8793ab | #5c6a85 | #858b99 | #636977 |
| `--ui-surface-active` | var(--ui-accent-dim) | same | same | same |
| `--ui-error` | #ff9a9a | #9c0f1a | #ff8a8a | #a1161d |
| `--ui-warning` | #ffc861 | #703d00 | #f5c063 | #784400 |
| `--ui-success` | #4be3a4 | #005a3a | #4fd6a0 | #0a6040 |
| `--ui-info` | var(--ui-accent-fg) | same | same | same |
| `--ui-error-fill` (new) | #ff6b6b | #b3261e | #c5343b | #c62828 |
| `--ui-error-fill-hover` (new) | #ff8585 | #a3221b | #b52e35 | #b32424 |
| `--ui-error-fill-pressed` (new) | #f25c5c | #8c1c16 | #a0272d | #9c1f1f |
| `--ui-on-error` (new) | #1f0306 | #ffffff | #ffffff | #ffffff |
| `--ui-error-tint` (new) | rgba(255,154,154,0.08) | rgba(156,15,26,0.08) | rgba(255,138,138,0.08) | rgba(161,22,29,0.08) |
| `--ui-chip-info` (new) | rgba(127,209,255,0.16) | rgba(0,70,168,0.16) | rgba(170,181,255,0.16) | rgba(50,60,174,0.16) |
| `--ui-chip-success` (new) | rgba(75,227,164,0.16) | rgba(0,90,58,0.16) | rgba(79,214,160,0.16) | rgba(10,96,64,0.16) |
| `--ui-chip-warning` (new) | rgba(255,200,97,0.16) | rgba(112,61,0,0.16) | rgba(245,192,99,0.16) | rgba(120,68,0,0.16) |
| `--ui-chip-error` (new) | rgba(255,154,154,0.16) | rgba(156,15,26,0.16) | rgba(255,138,138,0.16) | rgba(161,22,29,0.16) |
| `--app-bg` | #0f1629 | #edf3fb | #16181d | #f3f3f5 |
| `--app-surface`, `--glass-surface` | rgba(12,18,36,0.68) | rgba(244,249,255,0.56) | rgba(20,22,27,0.76) | rgba(250,250,252,0.74) |
| `--app-content-well` | rgba(4,8,18,0.50) | rgba(255,255,255,0.56) | rgba(9,10,13,0.46) | rgba(255,255,255,0.50) |
| `--app-content-well-secondary` | rgba(4,8,18,0.25) | rgba(255,255,255,0.28) | rgba(9,10,13,0.23) | rgba(255,255,255,0.25) |
| `--app-surface-elevated` | rgba(10,15,30,0.82) | rgba(248,251,255,0.78) | rgba(24,26,32,0.86) | rgba(252,252,253,0.86) |
| `--app-surface-hover` | rgba(255,255,255,0.11) | rgba(255,255,255,0.80) | rgba(255,255,255,0.12) | rgba(255,255,255,0.85) |
| `--ui-state-pressed` (new) | rgba(0,0,0,0.18) | rgba(10,20,40,0.10) | rgba(0,0,0,0.20) | rgba(17,19,24,0.08) |
| `--app-border` (dividers) | rgba(255,255,255,0.10) | rgba(10,20,40,0.10) | rgba(255,255,255,0.08) | rgba(17,19,24,0.10) |
| `--app-border-strong` | rgba(255,255,255,0.18) | rgba(10,20,40,0.18) | rgba(255,255,255,0.14) | rgba(17,19,24,0.18) |
| `--app-shadow` | var(--ui-shadow-3) | same | same | same |
| `--glass-accent` | var(--ui-accent-dim) | same | same | same |
| `--glass-backdrop-saturation` | 180% | 180% | 125% | 125% |
| `--ui-solid-shell` (new) | #0f1629 | #edf3fb | #16181d | #f3f3f5 |
| `--ui-solid-well` (new) | #0a0f1e | #fbfdff | #101115 | #fcfcfd |
| `--ui-solid-elevated` (new) | #141c33 | #f6f9fe | #1b1d23 | #f8f8fa |
| `--ui-backdrop-elevated` (new) | blur(40px) saturate(190%) | same | blur(56px) saturate(120%) | same |
| `--ui-scrollbar-thumb` (new) | rgba(255,255,255,0.28) | rgba(10,20,40,0.28) | rgba(255,255,255,0.24) | rgba(17,19,24,0.26) |
| `--ui-text-selection` (new) | rgba(98,198,255,0.32) | rgba(10,106,230,0.22) | rgba(155,168,255,0.32) | rgba(68,80,208,0.20) |
| `--ui-focus-ring` (new) | #9bdcff | #083f96 | #b9c2ff | #2a3296 |
| `--ui-focus-gap` (new) | #060a18 | #ffffff | #0b0c10 | #ffffff |
| `--ui-focus-ring-shadow` (new) | 0 0 0 2px var(--ui-focus-gap), 0 0 0 4px var(--ui-focus-ring) | same | same | same |

Plus `--ui-rim`, `--ui-rim-strong`, `--ui-glint`, `--ui-caustic`, `--ui-sheen` (5.4), `--ui-shadow-1…4` (5.5), `--app-background-image` and the overlay tokens (5.3).

Adapter tokens (the `--ui-*` names `html_css.spl` reads):

| Token | liquid (dark / light where they differ) | glass (dark / light where they differ) |
|---|---|---|
| `--ui-line-height` | 1.5 | 1.5 |
| `--ui-focus-outline` | 2px solid transparent | same |
| `--ui-focus-outline-offset` | 2px | 2px |
| `--ui-focus-border` | var(--ui-rim-strong) | same |
| `--ui-focus-shadow` | dark: 0 0 0 1px rgba(98,198,255,0.22), var(--ui-shadow-3); light: 0 0 0 1px rgba(10,106,230,0.18), var(--ui-shadow-3) | var(--ui-shadow-3) |
| `--ui-surface-text` | var(--ui-fg) | same |
| `--ui-surface-background` | var(--app-surface) | same |
| `--ui-surface-border` | var(--ui-rim) | same |
| `--ui-surface-radius` | 26px | 12px |
| `--ui-surface-shadow` | var(--ui-shadow-2) | same |
| `--ui-surface-backdrop-filter` | blur(28px) saturate(180%) | blur(44px) saturate(125%) |
| `--ui-surface-hover-transform` | none | none |
| `--ui-panel-title-padding` | 12px 20px | 8px 12px |
| `--ui-panel-title-text` | var(--ui-fg) | same |
| `--ui-panel-title-background` | transparent | transparent |
| `--ui-panel-title-border` | var(--app-border) | same |
| `--ui-panel-title-font` | 700 12px/18px var(--font-main) | same |
| `--ui-panel-content-padding` | 16px | 12px |
| `--ui-control-min-height` | 34px | 30px |
| `--ui-control-padding` | 6px 16px | 5px 12px |
| `--ui-control-text` | var(--ui-fg) | same |
| `--ui-control-background` | dark rgba(255,255,255,0.07); light rgba(255,255,255,0.55) | dark rgba(255,255,255,0.07); light rgba(255,255,255,0.60) |
| `--ui-control-border` | dark rgba(255,255,255,0.12); light rgba(10,20,40,0.14) | dark rgba(255,255,255,0.10); light rgba(17,19,24,0.14) |
| `--ui-control-radius` | 999px | 6px |
| `--ui-control-shadow` | dark none; light var(--ui-shadow-1) | dark none; light var(--ui-shadow-1) |
| `--ui-control-hover-text` | var(--ui-fg) | same |
| `--ui-control-hover-background` | var(--app-surface-hover) | same |
| `--ui-control-hover-border` | var(--app-border-strong) | same |
| `--ui-control-hover-shadow` | var(--ui-shadow-1) | var(--ui-shadow-1) |
| `--ui-interaction-transition` | background-color 120ms var(--motion-color-ease), border-color 120ms var(--motion-color-ease), box-shadow 120ms var(--motion-color-ease), color 120ms var(--motion-color-ease), transform 120ms var(--motion-ease) | same with 90ms |
| `--ui-selection-text` | var(--ui-fg) | same |
| `--ui-selection-background` | var(--ui-accent-dim) | same |
| `--ui-selection-border` | dark rgba(98,198,255,0.45); light rgba(10,106,230,0.40) | dark rgba(155,168,255,0.45); light rgba(68,80,208,0.40) |
| `--ui-selection-shadow` | none | none |
| `--ui-input-min-height` | 34px | 30px |
| `--ui-input-padding` | 7px 14px | 6px 10px |
| `--ui-input-text` | var(--ui-fg) | same |
| `--ui-input-background` | dark rgba(2,5,12,0.34); light rgba(255,255,255,0.50) | dark rgba(0,0,0,0.28); light rgba(255,255,255,0.55) |
| `--ui-input-border` | var(--ui-border-control) | same |
| `--ui-input-radius` | 999px | 6px |
| `--ui-input-shadow` | none | none |
| `--ui-input-backdrop-filter` | none | none |
| `--ui-disabled-text` | var(--ui-fg) | same |
| `--ui-disabled-background` | transparent | transparent |
| `--ui-disabled-border` | var(--app-border) | same |
| `--ui-disabled-shadow` | none | none |
| `--ui-disabled-opacity` | 0.45 | 0.45 |
| `--ui-readonly-text` | var(--ui-dim) | same |
| `--ui-readonly-background` | transparent | transparent |
| `--ui-readonly-border` | var(--app-border) | same |
| `--ui-error-text` | var(--ui-fg) | same |
| `--ui-error-background` | var(--ui-error-tint) | same |
| `--ui-error-border` | var(--ui-error) | same |
| `--ui-error-shadow` | 0 0 0 1px var(--ui-error) | same |
| `--ui-table-border`, `--ui-window-context-group-border` | var(--app-border) | same |
| `--ui-progress-radius` | 999px | 999px |
| `--ui-progress-track-background` | dark rgba(255,255,255,0.10); light rgba(10,20,40,0.10) | dark rgba(255,255,255,0.08); light rgba(17,19,24,0.10) |
| `--ui-progress-track-border-width` | 0px | 0px |
| `--ui-progress-track-border` | transparent | transparent |
| `--ui-progress-bar-background` | dark linear-gradient(90deg, #45b2f2 0%, #86d4ff 100%); light linear-gradient(90deg, #0a62d8 0%, #3d8bf0 100%) | var(--ui-accent) |
| `--ui-progress-bar-shadow` | none | none |
| `--ui-badge-text` | var(--ui-on-error) | same |
| `--ui-badge-background` | var(--ui-error-fill) | same |
| `--ui-badge-shadow` | none | none |
| `--ui-dialog-overlay-background` | dark rgba(2,4,10,0.48); light rgba(20,40,80,0.22) | dark rgba(0,0,0,0.52); light rgba(17,19,24,0.24) |
| `--ui-dialog-overlay-backdrop-filter` | none | none |
| `--ui-tree-toggle-color` | var(--ui-fg) | same |
| `--ui-tree-toggle-hover-color` | var(--ui-fg) | same |
| `--ui-tree-label-radius` | 14px | 6px |
| `--ui-tree-label-hover-background` | var(--app-surface-hover) | same |
| `--ui-window-transform-origin` | 50% 60% | 50% 50% |
| `--ui-window-transition` | box-shadow 220ms var(--motion-color-ease), border-color 220ms var(--motion-color-ease) | same with 160ms |
| `--ui-window-state-animation` | ui-window-open 450ms var(--motion-spring-morph) both | ui-window-open 160ms var(--motion-ease) both |
| `--ui-titlebar-height` | 40px | 36px |
| `--ui-titlebar-padding` | 6px 10px | 4px 8px |
| `--ui-titlebar-text`, `--ui-titlebar-focus-text` | var(--ui-fg) | same |
| `--ui-titlebar-background` | transparent | transparent |
| `--ui-titlebar-border`, `--ui-titlebar-focus-border` | var(--app-border) | same |
| `--ui-titlebar-shadow`, `--ui-titlebar-focus-shadow` | none | none |
| `--ui-titlebar-backdrop-filter` | none | none |
| `--ui-titlebar-focus-background` | transparent (the shell's sheen already covers it) | transparent |
| `--ui-traffic-order` | 2 | 2 |
| `--ui-traffic-gap` | 6px | 0px |
| `--ui-traffic-hit-size` | 24px | 24px |
| `--ui-traffic-hit-margin` | 0px | 0px |
| `--ui-traffic-hit-radius`, `--ui-traffic-radius` | 999px | 0px |
| `--ui-traffic-border-width` | 1px | 0px |
| `--ui-traffic-border` | var(--ui-control-border) | transparent |
| `--ui-traffic-hit-color` | var(--ui-fg) | same |
| `--ui-traffic-button-background` | var(--ui-control-background) | transparent |
| `--ui-traffic-button-shadow`, `--ui-traffic-dot-shadow` | none | none |
| `--ui-traffic-dot-inset`, `--ui-traffic-glyph-inset` | 0px | 0px |
| `--ui-traffic-glyph-color` | var(--ui-fg) | same |
| `--ui-traffic-glyph-font` | 700 14px/1 var(--font-main) | 400 14px/1 var(--font-main) |
| `--ui-traffic-glyph-opacity`, `--ui-traffic-glyph-hover-opacity` | 1 | 1 |
| `--ui-traffic-glyph-transform`, `--ui-traffic-glyph-hover-transform`, `--ui-traffic-hover-transform` | none | none |
| `--ui-traffic-hover-filter`, `--ui-traffic-command-filter` | none | none |
| `--ui-traffic-glyph-transition` | opacity 120ms var(--motion-color-ease) | opacity 90ms var(--motion-color-ease) |
| `--ui-traffic-transition` | background-color 120ms var(--motion-color-ease) | background-color 90ms var(--motion-color-ease) |
| `--ui-traffic-command-animation` | ui-press-release 400ms var(--motion-spring-pop) both | none |
| `--ui-traffic-command-ring-animation` | ui-pulse-ring 300ms var(--motion-color-ease) both | none |
| `--ui-traffic-command-ring-shadow` | 0 0 0 0 rgba(0,0,0,0) | same |
| `--ui-traffic-close`, `-minimize`, `-maximize` | transparent | transparent |
| `--ui-traffic-close-hover` | var(--ui-error-fill) | same |
| `--ui-traffic-minimize-hover`, `-maximize-hover` | var(--app-surface-hover) | same |
| `--ui-traffic-close-glyph` | '×' (U+00D7) | same |
| `--ui-traffic-minimize-glyph` | '–' (U+2013) | same |
| `--ui-traffic-maximize-glyph` | '' (the box is drawn by gradients, section 7.4) | same |
| `--ui-taskbar-preview-action-background` | var(--ui-control-background) | same |
| `--ui-taskbar-preview-action-border` | var(--ui-control-border) | same |
| `--ui-taskbar-preview-action-radius` | 999px | 6px |
| `--ui-taskbar-preview-action-transition` | background-color 120ms var(--motion-color-ease) | background-color 90ms var(--motion-color-ease) |
| `--ui-taskbar-preview-action-hover-background` | var(--app-surface-hover) | same |
| `--ui-taskbar-preview-action-hover-border` | var(--app-border-strong) | same |
| `--ui-taskbar-preview-action-hover-transform` | none | none |
| `--ui-taskbar-preview-meta-color` | var(--ui-fg) | same |
| `--ui-taskbar-preview-status-color` | var(--ui-fg) | same |
| `--ui-taskbar-bottom` | 16px | 12px |
| `--ui-overlay-background` | var(--app-surface) | same |
| `--ui-overlay-border` | var(--ui-rim) | same |
| `--ui-overlay-shadow` | var(--ui-shadow-2) | same |
| `--ui-overlay-backdrop-filter` | blur(28px) saturate(180%) | blur(44px) saturate(125%) |
| `--ui-overlay-active-background` | var(--ui-accent-dim) | same |
| `--ui-overlay-active-border` | var(--ui-selection-border) | same |
| `--ui-overlay-active-shadow` | var(--ui-shadow-3) | same |
| `--ui-command-selection-text` | var(--ui-fg) | same |
| `--ui-command-selection-background` | var(--ui-accent-dim) | same |
| `--ui-command-selection-border` | transparent | transparent |
| `--ui-command-selection-shadow` | none | none |
| `--ui-resize-indicator-background` | rgba(var(--ui-accent-rgb), 0.60) | same |
| `--ui-resize-indicator-shadow` | none | none |
| `--ui-resize-indicator-transition` | opacity 120ms var(--motion-color-ease) | opacity 90ms var(--motion-color-ease) |
| `--ui-resize-active-transform` | none | none |
| `--ui-reduced-motion-animation` | none | none |
| `--ui-reduced-motion-transition` | opacity 80ms linear | opacity 80ms linear |

`rgba(var(--ui-accent-rgb), 0.60)` is kept only because the existing files already use that form; if the renderer does not resolve it, write the literal.

Typography and motion tokens are in sections 6.3 and 10.2.

### 6.2 Shape tokens (`families/<family>/shape.css`)

| Token | liquid | glass |
|---|---|---|
| `--radius-xs` (new) | 6px | 4px |
| `--radius-sm` | 10px | 6px |
| `--radius-md` | 14px | 8px |
| `--radius-lg` | 20px | 12px |
| `--radius-xl` | 26px | 16px |
| `--radius-pill` | 999px | 999px |
| `--spacing-xs` / `-sm` / `-md` / `-lg` / `-xl` | 4 / 8 / 12 / 16 / 24 px | same |
| `--border-width-hairline` | 1px | 1px |
| `--blur-subtle` / `-surface` / `-elevated` | 12 / 28 / 40 px | 20 / 44 / 56 px |
| `--elevation-low` | 0 1px 2px rgba(0,0,0,0.16), 0 2px 6px rgba(0,0,0,0.12) | 0 0 0 1px rgba(0,0,0,0.12), 0 1px 2px rgba(0,0,0,0.14) |
| `--elevation-mid` | 0 2px 4px rgba(0,0,0,0.16), 0 10px 24px rgba(0,0,0,0.20) | 0 0 0 1px rgba(0,0,0,0.14), 0 6px 16px rgba(0,0,0,0.18) |
| `--elevation-high` | 0 4px 8px rgba(0,0,0,0.18), 0 20px 48px rgba(0,0,0,0.28) | 0 0 0 1px rgba(0,0,0,0.16), 0 14px 32px rgba(0,0,0,0.24) |
| `--optical-ior-milli` | 1490 | 1520 |
| `--optical-bevel-px` | 8 | 2 |
| `--optical-dispersion-milli` | 28 | 0 |
| `--optical-fresnel-milli` | 780 | 520 |
| `--optical-specular-power` | 36 | 96 |
| `--optical-min-contrast-milli` | 7000 | 7000 |

Concentric use:

| Element | liquid | glass |
|---|---|---|
| Window, top-level panel, dialog, sheet, command palette | xl 26 | lg 12 (dialog, sheet, palette: xl 16) |
| Dock, top menu bar | pill 999 | xl 16 / lg 12 |
| Card, list, table, menu, toast, inspector | lg 20 | md 8 |
| Row inside a list or menu, tree label, textarea, tooltip | md 14 | sm 6 |
| Button, field, dropdown, search bar, segmented control, tab bar item | pill 999 | sm 6 |
| Checkbox box | xs 6 | xs 4 |
| Switch track and thumb, radio, badge, status chip, progress | pill 999 | pill 999 |

`--elevation-*` exist to satisfy the shape policy and for any consumer outside the web path; the web rules use `--ui-shadow-*`.

### 6.3 Typography

| Token | Value (all four) |
|---|---|
| `--font-main` | "Nunito", system-ui, sans-serif |
| `--font-code` | "Noto Sans Mono", monospace |
| `--font-size-base` | 14px |
| `--font-weight-normal` | 400 |
| `--font-weight-bold` | 700 |

Nunito and Noto Sans Mono are the only UI families bundled in `assets/fonts/google-fonts/`, so they are the only ones both engines can resolve to the same file. The Electron page loads them from that directory by `@font-face` in the host shell, not from the system. Glass is meant to use Inter; that waits for RW-10 and is then a one-token change of `--font-main` in the two glass files.

| Role | Size / line height | Weight | Letter spacing | Used by |
|---|---|---|---|---|
| Caption | 12px / 18px | 400 | 0 | status bar, tooltip, helper and error text, badge, shortcut hints |
| Overline | 12px / 18px | 700 | 0.6px, uppercase in glass only | panel title, table header, inspector title |
| Body | 14px / 21px | 400 | 0 | text, list, table cells, fields, menu items |
| Label | 14px / 21px | 700 | 0 | buttons, tabs, window title, selected segment |
| Title | 16px / 24px | 700 | 0 | card title, dialog title, sheet title |
| Heading | 20px / 30px | 700 | liquid 0, glass −0.2px | `.widget-heading`, empty-state title |
| Display | 28px / 42px | 700 | liquid 0, glass −0.4px | showcase hero only |
| Code | 13px / 21px | 400 | 0 | code, terminal, numeric columns |

Text is rendered with grayscale anti-aliasing in both engines for captures (`SIMPLE_WEB_LCD_TEXT=0`; Electron with LCD text disabled).

## 7. Widgets and states

### 7.1 State recipes by control class

Values name tokens of section 6. "Ring" is `box-shadow: var(--ui-focus-ring-shadow)` (section 8). L = liquid, G = glass.

**A. Button-like** (`.widget-button`, `.menu-item` in a menubar, `.tab-item`, `.tab-bar-item`, `.ws-tab`, `.segment-item`, `.pill-item`, `.rail-icon`, `.wm-taskbar-item`, `.wm-control-button`, `.search-cancel`):

| State | Background | Border | Text | Shadow | Transform |
|---|---|---|---|---|---|
| Rest | control-background | control-border | fg | control-shadow | none |
| Hover | control-hover-background | app-border-strong | fg | shadow-1 | L: translateY(-1px); G: none |
| Pressed | state-pressed | app-border-strong | fg | none | L: scale(0.96); G: none |
| Focus-visible | as underlying state | as underlying | fg | Ring | none |
| Selected / active | accent-dim | selection-border | fg | none | none |
| Selected + hover | accent-dim (unchanged; the hover fill is not stacked on it) | app-border-strong | fg | shadow-1 | as hover |
| Disabled | transparent | app-border | fg at opacity 0.45 | none | none |
| Loading (`.loading`) | as rest; label opacity 0.6 | as rest | fg | as rest | none; a 2 px indeterminate bar (section 10.5) at the bottom edge |

Liquid controls also carry a top highlight in their background, part of rest, hover and selected: `background-image: linear-gradient(180deg, rgba(255,255,255,0.10) 0px, rgba(255,255,255,0.10) 1px, rgba(255,255,255,0) 1px)` in dark and the same with alpha 0.70 in light. Glass controls have none.

**Primary** (`.widget-button.primary`): background accent-cta, text accent-text, border transparent, shadow-1; hover accent-cta-hover and shadow-2 (L: translateY(-1px)); pressed accent-cta-pressed, shadow none (L: scale(0.96)); disabled as class A disabled. **Destructive** (`.widget-button.danger`): `--ui-error-fill` with `--ui-on-error`, border transparent, shadow-1; hover `--ui-error-fill-hover`; pressed `--ui-error-fill-pressed`, shadow none (L: scale(0.96)). The close control's hover uses the same fills.

**B. Field-like** (`.widget-input`, `.widget-textfield`, `.widget-textarea`, `.widget-dropdown`, `.widget-search-bar`, `.search-input`, `.palette-input`, `.table-filter`):

| State | Background | Border | Text | Shadow |
|---|---|---|---|---|
| Rest | input-background | border-control | fg; placeholder dim | none |
| Hover | input-background | fg | fg | none |
| Focus | input-background | focus-ring colour | fg | Ring |
| Filled | as rest | as rest | fg | none |
| Error | error-tint over input-background | error | fg; message below in error, caption | 0 0 0 1px error |
| Error + focus | as error | error | fg | 0 0 0 2px focus-gap, 0 0 0 4px error |
| Read-only | transparent | app-border | dim | none |
| Disabled | transparent | app-border | fg at opacity 0.45 | none |

Textarea radius is md, not pill. Text selection inside fields uses `--ui-text-selection`. `.required-indicator` is error-coloured.

**C. Toggle-like** (`.widget-checkbox` with `.check-box`, `.widget-radio` with `.radio-mark` / `.radio-dot`, `.widget-switch` with `.switch-track` / `.switch-thumb`):

| Part | Off | On | Hover | Pressed | Focus-visible | Disabled |
|---|---|---|---|---|---|---|
| Checkbox box 18×18 | input-background, border-control | accent-cta fill, no border, check glyph in accent-text | border fg (off); accent-cta-hover (on) | L: scale(0.92) | Ring on the box | opacity 0.45 |
| Radio 18×18, pill | as checkbox | border 2 px accent-cta, dot 8×8 accent-cta | as checkbox | L: scale(0.92) | Ring | opacity 0.45 |
| Switch track 40×24 (L), 36×20 (G), pill | control-background, border-control | accent-cta, no border | off: control-hover-background; on: accent-cta-hover | thumb widens by 4 px (L only) | Ring on the track | opacity 0.45 |
| Switch thumb 20×20 (L), 16×16 (G), pill | fg | accent-text | — | — | — | — |

The adapter styles `.widget-checkbox`, `.widget-radio` and `.widget-switch` as class A boxes; the family file resets those wrappers to `background: transparent; border-color: transparent; box-shadow: none; padding: 0; min-height: 24px` and styles the inner parts.

**D. Row-like** (`.widget-list li`, `.data-table tr`, `.tree-label`, `.context-item`, `.submenu-item`, `.palette-item`, `.menu-item` inside a popup, `.wm-command-item`, `.widget-radio-option`):

| State | Background | Text | Other |
|---|---|---|---|
| Rest | transparent | fg; secondary column dim | row divider app-border where the widget has dividers |
| Hover | app-surface-hover at 60% (L dark rgba(255,255,255,0.07), L light rgba(255,255,255,0.48), G dark rgba(255,255,255,0.07), G light rgba(255,255,255,0.51)) | fg | — |
| Pressed | state-pressed | fg | — |
| Selected | accent-dim | fg | 3 px accent bar at the left edge: L a capsule 3×16, G full row height |
| Focus-visible | as underlying | fg | Ring, inset by 2 px (the row is given `margin: 2px`) |
| Disabled | transparent | fg at opacity 0.45 | — |

**E. Surfaces**: rest as section 5.4. Window focused: rim-strong, focus-shadow. Card hover (only `.widget-card` that is clickable): rim-strong, shadow-2 (L: translateY(-1px)). Dragging window: shadow 4 (L) or 3 (G).

### 7.2 Every widget

| Widget (class) | Layer and radius | Class | Notes |
|---|---|---|---|
| panel (`.widget-panel`, `.panel-title`, `.panel-content`) | shell, window radius; content on a well with radius lg (L) / md (G) and margin 6px (L) / 4px (G) | E | Title is overline type |
| text (`.widget-text`) | — | — | Body; `.dim` variant uses dim and is allowed only on wells |
| heading (`.widget-heading`) | — | — | Heading type; bottom divider app-border, 8 px gap |
| label | — | — | Label type |
| list (`.widget-list`) | well, lg / md | D rows | No backdrop filter; rows 36 px (L), 32 px (G) |
| table (`.widget-table`, `.data-table`, `.table-filter`) | well, lg / md | D rows, B filter | Header row on the secondary well, overline type; no zebra |
| progress (`.widget-progress`, `.progress-track`, `.progress-bar`, `.progress-label`) | track 6 px (L), 4 px (G), pill | — | Label caption type, dim; indeterminate in 10.5 |
| menubar (`.widget-menubar`, `.menu-item`, `.menu-submenu`, `.menu-separator`) | shell, pill (L) / lg (G), height 40 / 36 | A items, D in submenu | Submenu is elevated, shadow 3 |
| statusbar (`.widget-statusbar`, `.status-left`, `.status-right`) | shell, pill (L) / lg (G), height 32 / 28 | — | Caption type, fg |
| tab_bar (`.widget-tab-bar`, `.tab-bar-item`, `.tab-bar-icon`, `.tab-bar-label`, `.tab-bar-badge`) | shell, pill / lg | A | Active item shown by the pill indicator (10.4) |
| tabs (`.widget-tabs`, `.tab-item`, `.tab-panel`) | tab strip on the secondary well, panel on a well | A | L: pill indicator; G: 2 px accent underline indicator |
| input, textfield, textarea, search_bar (`.search-icon`, `.search-input`, `.search-cancel`) | field | B | Search icon fg at 0.7 opacity |
| button | control | A | Primary and destructive variants |
| checkbox, radio (`.widget-radio-group`, `.widget-radio-option`), switch | — | C | |
| dropdown (`.widget-dropdown`, `.widget-dropdown-wrap`, `.widget-dropdown-popup`) | field; popup elevated, lg / md, shadow 3 | B, D | Chevron fg; popup opens with the menu effect |
| dialog (`.widget-dialog`, `.widget-dialog-overlay`, `.dialog-title`, `.dialog-content`) | elevated, xl, shadow 4; scrim token | E | Title type; actions right-aligned, primary last |
| tooltip (`.tooltip-content`) | elevated, md / sm, shadow 3, padding 6px 10px | — | Caption type, fg |
| tree (`.tree-toggle`, `.tree-label`, `.tree-node`) | on a well | D | Toggle glyph fg |
| scroll (`.widget-scroll`, `.widget-scroll-inner`) | — | — | `scrollbar-width: thin; scrollbar-color: var(--ui-scrollbar-thumb) transparent`; edge fade in 10.5 |
| card (`.widget-card`, `.card-header`, `.card-title`, `.card-subtitle`, `.card-content`) | well, lg / md, shadow 1 | E | Subtitle dim |
| command_palette (`.widget-command-palette`, `.palette-input`, `.palette-results`, `.palette-item`) | elevated, xl, shadow 4, width min(640px, 90vw) | B, D | |
| toast (`.widget-toast` + `info` / `success` / `warning` / `error`) | elevated, lg / md, shadow 3 | — | 3 px status bar at the left edge in the status colour; text fg |
| context_menu (`.widget-context-menu`, `.context-item`, `.context-separator`) | elevated, lg / md, shadow 3, padding 6px (L) / 4px (G) | D | Separator app-border |
| empty_state (`.empty-icon`, `.empty-title`, `.empty-subtitle`) | on a well | — | Icon fg at 0.7; title heading; subtitle dim |
| segmented_control (`.widget-segmented-control`, `.segment-item`) | track: secondary well, pill / sm, padding 3px | A | Pill indicator |
| navigation_bar (`.nav-left`, `.nav-right`), command_bar, glass_title_bar (`.titlebar-title`), sidebar, utility_rail (`.rail-icon`), workspace_tabs (`.ws-tab`) | shell | A items | Sidebar lists sit on the secondary well |
| divider | 1 px app-border | — | |
| image | radius md / sm | — | No border |
| **sheet_modal** (`.widget-sheet-modal`, `.sheet-handle`, `.sheet-title`, `.sheet-content`) | elevated; radius xl on the top corners, 0 on the bottom; shadow 4; `position: fixed; left: 0; right: 0; bottom: 0; max-height: 80vh` | E | Handle 36×4 px, pill, `--app-border-strong`, centred, margin 8px auto. Title type. Content padding 16px (L) / 12px (G) |
| **inspector** (`.widget-inspector`, `.inspector-title`, `.inspector-content`) | well (full, because its keys use dim text) with a left divider; radius lg (L) / md (G); width 280px; no shadow | — | Title overline in fg; content body; key in dim, value in fg, rows 28 px |
| **status_chip** (`.widget-status-chip` + status) | pill, height 22px, padding 0 8px, background `--ui-chip-<status>`, no border, shadow none | — | Caption type, bold, text fg; a 6×6 pill dot in the status colour before the label (`::before`). Without status: control-background |
| **selection_pill** (`.widget-selection-pill`, `.pill-item`) | track: secondary well, pill (L) / sm (G), padding 3px, gap 2px | A | Pill indicator; L items are capsules, G items radius 4 |

### 7.3 Window chrome

| Part | liquid | glass |
|---|---|---|
| Window | shell, radius 26, 1 px rim, shadow 2 (3 focused), glint and caustic | shell, radius 12, 1 px rim, keyline shadow 2 (3 focused), glint |
| Titlebar | 40 px, transparent, bottom divider, title label type centred in its grid cell | 36 px, transparent, bottom divider, title label type left-aligned |
| Content (`.wm-window-content`) | well; margin 0 6px 6px; radius 20 | well; margin 0; radius 0 0 11px 11px |
| Maximised | radius 0, no rim, no glint | same |
| Resize indicator | 2 px accent line, opacity 0 → 1 | same |
| Top menu bar | capsule, shell, shadow 2 | radius 12, shell, shadow 2 |
| Dock (`#wm-taskbar`) | capsule, shell with elevated backdrop, shadow 2, item 44 px, running dot 4×4 accent under the icon | radius 16, same, running mark a 12×2 accent bar |
| Dock item hover | translateY(-2px) and control-hover-background; neighbours do not move or scale | control-hover-background only |

### 7.4 Window controls

Markup stays `.wm-traffic-lights > button.wm-btn-{minimize,maximize,close}` with `::before` (fill) and `::after` (glyph). Order: minimize, maximize, close, at the right end of the titlebar.

- Liquid: three capsules. The family file sets `width: 34px` on the buttons (the token gives the 24 px height). Rest fill control-background with a 1 px control-border; hover fill `--app-surface-hover`; close hover fill `--ui-error-fill` with glyph `--ui-on-error`; pressed `--ui-state-pressed` and scale(0.94).
- Glass: one capsule. `.wm-traffic-lights { border: 1px solid var(--ui-control-border); border-radius: 999px; overflow: hidden; background: var(--ui-control-background); }`, buttons 32×24 with no border and no radius, `button + button { border-left: 1px solid var(--app-border); }`. Hover fills only that segment. No scale on press.
- Glyphs: close `×`, minimize `–`, both from Nunito. Maximize is a 10×8 px outline drawn on `::after` with four gradient layers (two 10×1 px, two 1×8 px, `background-repeat: no-repeat`, positioned around the centre) in `--ui-fg`; restore draws two offset outlines the same way.
- Unfocused window: glyph opacity 0.5; fills unchanged.
- Focus-visible: Ring on the button (liquid) or an inner 2 px ring-coloured border on the segment (glass, because the group clips overflow).
- No colour coding at rest, no dots, no left-side placement.

## 8. Focus ring

- Keyboard focus only (`:focus-visible` / `[data-ui-focus-visible="true"]`); fields also show it on pointer focus.
- `box-shadow: 0 0 0 2px var(--ui-focus-gap), 0 0 0 4px var(--ui-focus-ring)`. It follows the border radius in both engines; `outline` does not in the renderer. `--ui-focus-outline` stays `2px solid transparent` so forced-colours mode still shows a ring.
- While focused the ring replaces the element's own shadow. Surfaces at level 3 or 4 that take keyboard focus (dialog, palette) append their elevation after the ring layers.
- The gap is opaque, so the ring does not depend on the backdrop. Ring against gap: 13.22 (liquid_dark), 9.71 (liquid_light), 11.38 (glass_dark), 10.53 (glass_light). With a ratio R between ring and gap, any colour underneath differs from at least one of them by √R, which is 3.12 or more in every config, so the 3:1 change required by WCAG 2.4.13 holds over any backdrop. The indicator is 4 px thick, above the 2 px minimum.
- Rows use the same ring inside a 2 px margin. Segments of the glass window-control capsule use an inner border.
- Under `data-wm-contrast="more"` the ring is `0 0 0 2px gap, 0 0 0 5px ring`.

## 9. Full tier (Electron only)

One block per family file, every rule prefixed `:root[data-wm-fx="full"]`. Equality captures and the judged side-by-side use `parity`; `full` is shown as an extra.

| Enhancement | Liquid | Glass | Fallback in parity |
|---|---|---|---|
| Inner glow | `inset 0 0 24px rgba(255,255,255,0.06)` dark, `0.40` light, appended to surface shadows | `inset 0 0 0 1px rgba(255,255,255,0.05)` | none |
| Squircle | `corner-shape: squircle` on surfaces with radius ≥ 12 | none | circular arcs |
| Rim refraction | `backdrop-filter: url(#ui-liquid-rim) blur(28px) saturate(180%)`; displacement only in the outer 8 px band, scale 18, interior displacement exactly 0; map generated by the runtime per surface size | none | plain blur |
| Grain | none | fractal-noise overlay at opacity 0.025 on shells | none |
| Pointer specular | radial highlight, radius 240 px, alpha 0.10 dark / 0.35 light, centred exactly at the pointer (no smoothing, so it is a function of pointer position only); captured with the pointer at 30% / 20% of the surface | glare band shifts by (pointerX − centreX) × 0.04, clamped to ±12 px | static sheen |
| Scrim blur | dialog scrim `backdrop-filter: blur(6px)` | `blur(10px)` | plain dim |

The rim refraction must be measured before it ships in the full tier: if p95 frame time during window drag exceeds the budget of section 13, it is dropped.

## 10. Motion

### 10.1 Model

Every effect is a set of tracks. A track is (element, property, from, to, start delay, duration, curve). Its value is

value(t) = from + (to − from) × curve((t − delay) / duration), clamped to `from` before the delay and to `to` after the end,

where t is milliseconds since the trigger. There is no state carried between frames and no dependence on frame rate, so any frame can be produced from t alone.

Two executors run the same table:

- **CSS mode** (`data-wm-motion-driver="css"`): transitions and two-keyframe animations in the family file. Default in Electron for live use.
- **Driven mode** (`data-wm-motion-driver="js"`): the runtime of 10.6 evaluates the table against its clock and writes concrete inline values. All CSS animations and transitions are disabled by `:root[data-wm-motion-driver="js"] * { animation: none !important; transition: none !important; }`. This is the mode used for equality between Electron and the renderer.

Quantisation in driven mode, so both engines receive identical values: lengths, shadow offsets, blur and spread to whole px (round half away from zero); opacity and colour alpha to 0.01; colour channels to integers; scale to 0.001; translate to whole px.

Retargeting. If a new trigger arrives before the end, the track restarts with `from` = the value sampled at that instant, full duration, same curve. Captures are taken only from rest states.

Springs act on position, size and scale. Colour, opacity and shadow colour use non-overshooting curves, except that one element animating opacity together with a spring transform shares the spring (opacity clamps at 1).

### 10.2 Curves and durations (`--motion-*`, base tokens)

| Token | liquid | glass |
|---|---|---|
| `--motion-fast` | 120ms | 90ms |
| `--motion-normal` | 220ms | 160ms |
| `--motion-slow` (new) | 360ms | 240ms |
| `--motion-ease` (enter, decelerate) | cubic-bezier(0.22, 1, 0.36, 1) | cubic-bezier(0.2, 0.8, 0.2, 1) |
| `--motion-exit` (new) | cubic-bezier(0.5, 0, 0.9, 0.4) | cubic-bezier(0.6, 0, 0.9, 0.3) |
| `--motion-move` (new, point to point) | cubic-bezier(0.5, 0, 0.2, 1) | cubic-bezier(0.45, 0, 0.15, 1) |
| `--motion-color-ease` | cubic-bezier(0.3, 0, 0.2, 1) | cubic-bezier(0.3, 0, 0.2, 1) |
| `--motion-spring-press` (new) | list below, fixed duration 200ms | not defined |
| `--motion-spring-pop` (new) | list below, 400ms | not defined |
| `--motion-spring-morph` (new) | list below, 450ms | not defined |
| `--motion-spring-settle` (new) | list below, 610ms | not defined |

Spring lists. They were sampled at equal steps from the closed-form damped oscillator used by `SpringConfig.from_response(response_ms, damping_ratio)`, with the duration set to the time after which the response stays within 0.1% of the target. The list is the normative curve: both engines interpolate linearly between stops. A spring token is always used with its own duration.

```css
--motion-spring-press: linear(0, 0.0495, 0.161, 0.2956, 0.4305, 0.5535, 0.6591, 0.746, 0.815, 0.8685, 0.9088, 0.9384, 0.9598, 0.9747, 0.985, 0.9918, 0.9962, 0.9989, 1.0004, 1.0012, 1.0015, 1.0015, 1.0014, 1.0012, 1);
--motion-spring-pop: linear(0, 0.046, 0.1572, 0.3007, 0.4525, 0.5967, 0.7237, 0.8287, 0.9107, 0.9708, 1.0119, 1.0372, 1.0502, 1.0543, 1.0522, 1.0464, 1.0387, 1.0305, 1.0226, 1.0156, 1.0098, 1.0052, 1.0018, 0.9995, 0.9981, 0.9973, 0.9971, 0.9971, 0.9974, 0.9979, 0.9983, 0.9987, 1);
--motion-spring-morph: linear(0, 0.0295, 0.1027, 0.2011, 0.3108, 0.4219, 0.528, 0.6247, 0.71, 0.7828, 0.8434, 0.8924, 0.931, 0.9606, 0.9824, 0.998, 1.0085, 1.015, 1.0185, 1.0199, 1.0196, 1.0184, 1.0166, 1.0144, 1.0122, 1.0101, 1.0081, 1.0063, 1.0048, 1.0035, 1.0024, 1.0016, 1);
--motion-spring-settle: linear(0, 0.0316, 0.1078, 0.2072, 0.3152, 0.4221, 0.5222, 0.6121, 0.6905, 0.7571, 0.8126, 0.858, 0.8944, 0.9231, 0.9454, 0.9624, 0.9751, 0.9844, 0.9911, 0.9958, 0.9989, 1.0009, 1.0021, 1.0027, 1.003, 1.0029, 1.0027, 1.0024, 1.0021, 1.0018, 1.0015, 1.0012, 1);
```

| Spring | Response | Damping ratio | Duration | Stops | Peak | Largest gap between list and closed form | Bezier substitute before RW-4 (largest error) |
|---|---|---|---|---|---|---|---|
| press | 150 ms | 0.90 | 200 ms | 25 | 1.0015 | 0.011 | cubic-bezier(0.35, 0.65, 0.1, 1) (0.033) |
| pop | 240 ms | 0.68 | 400 ms | 33 | 1.0543 | 0.011 | cubic-bezier(0.4, 1.3, 0.1, 1) (0.059) |
| morph | 340 ms | 0.78 | 450 ms | 33 | 1.0199 | 0.007 | cubic-bezier(0.4, 0.9, 0.1, 1) (0.047) |
| settle | 440 ms | 0.88 | 610 ms | 33 | 1.0030 | 0.007 | cubic-bezier(0.35, 0.7, 0.1, 1) (0.039) |

The four spring tokens hold the `linear()` lists. A custom property is not validated when it is parsed, so a fallback declaration in front of it would never take effect; there is no fallback inside the tokens. Until RW-4 the renderer therefore has no spring effects in CSS mode, and equality for liquid uses driven mode, where the runtime carries the stop lists as data. The bezier column is for a build that must run CSS mode in the renderer before RW-4: it replaces the four token values in the liquid base files, with the errors shown.

Curve values at the capture timestamps (progress, 0 → 1), for building expected frames:

| Curve | 0 ms | 33 ms | 67 ms | 100 ms | 150 ms | 200 ms | 300 ms | 450 ms | 610 ms |
|---|---|---|---|---|---|---|---|---|---|
| spring-press (200 ms) | 0.0000 | 0.4251 | 0.8171 | 0.9598 | 1.0004 | 1.0000 | 1.0000 | 1.0000 | 1.0000 |
| spring-pop (400 ms) | 0.0000 | 0.2490 | 0.6424 | 0.9107 | 1.0502 | 1.0387 | 0.9981 | 1.0000 | 1.0000 |
| spring-morph (450 ms) | 0.0000 | 0.1368 | 0.3957 | 0.6342 | 0.8761 | 0.9859 | 1.0178 | 1.0000 | 1.0000 |
| spring-settle (610 ms) | 0.0000 | 0.0873 | 0.2628 | 0.4467 | 0.6802 | 0.8349 | 0.9718 | 1.0029 | 1.0000 |
| liquid ease, 220 ms | 0.0000 | 0.5540 | 0.8373 | 0.9449 | 0.9929 | 0.9999 | 1.0000 | 1.0000 | 1.0000 |
| liquid exit, 160 ms | 0.0000 | 0.0236 | 0.1032 | 0.2508 | 0.7502 | 1.0000 | 1.0000 | 1.0000 | 1.0000 |
| color-ease, 120 ms | 0.0000 | 0.4119 | 0.8522 | 0.9837 | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 1.0000 |
| glass ease, 160 ms | 0.0000 | 0.6942 | 0.9132 | 0.9758 | 0.9996 | 1.0000 | 1.0000 | 1.0000 | 1.0000 |
| glass exit, 90 ms | 0.0000 | 0.0485 | 0.3012 | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 1.0000 |
| glass move, 160 ms | 0.0000 | 0.1206 | 0.6647 | 0.9041 | 0.9981 | 1.0000 | 1.0000 | 1.0000 | 1.0000 |
| glass move, 240 ms | 0.0000 | 0.0431 | 0.2841 | 0.6606 | 0.9041 | 0.9851 | 1.0000 | 1.0000 | 1.0000 |

### 10.3 Effects, liquid

| # | Effect | Trigger | Element | Tracks (from → to) | Duration, curve |
|---|---|---|---|---|---|
| L1 | Window open | `.opening` | window | opacity 0 → 1; scale 0.92 → 1; translateY 12px → 0 | 450 ms, spring-morph |
| L2 | Window close | `.closing` | window | opacity 1 → 0; scale 1 → 0.96 | 160 ms, exit |
| L3 | Minimize | `.minimizing` | window | translate (0, 0) → (dx, dy) to the dock item centre; scale 1 → 0.18; opacity 1 → 0 | 360 ms, move |
| L4 | Restore | `.restoring` | window | reverse geometry of L3; opacity 0 → 1 | 610 ms, spring-settle |
| L5 | Snap or maximize committed | `.snap-committed` | window | scale 1.012 → 1 | 400 ms, spring-pop |
| L6 | Window focus | `.focused` added | window | shadow level 2 → 3; border rim → rim-strong; glint opacity 0.5 → 1 | 220 ms, color-ease |
| L7 | Hover | hover on | class A, cards | background, border, shadow to hover values; translateY 0 → −1px | 120 ms, color-ease (translate: ease) |
| L8 | Press | pressed on | class A | scale 1 → 0.96; background → pressed; translateY → 0 | 200 ms, spring-press |
| L9 | Release | pressed off | class A | scale 0.96 → 1; background → hover or rest | 400 ms, spring-pop |
| L10 | Pulse ring | release of a primary button, window-control command | same element | outer shadow `0 0 0 0 rgba(accent, 0.40)` → `0 0 0 10px rgba(accent, 0)` | 300 ms, color-ease |
| L11 | Focus ring | focus-visible on | any focusable | ring spread 7px → 4px with gap 2px constant; ring alpha 0 → 1 | 200 ms, spring-press |
| L12 | Pill indicator | active item changes | `.simple-tab-pill` | leading edge old → new with spring-morph (450 ms); trailing edge old → new with spring-settle (610 ms); left = min(edges), width = distance between edges | 610 ms total |
| L13 | Pill label | active item changes | item labels | colour and weight switch at t = 0; no fade | — |
| L14 | Switch | `.on` toggles | thumb | leading edge with spring-pop (400 ms), trailing edge with spring-morph (450 ms); track colour off ↔ on in 220 ms, color-ease | 450 ms total |
| L15 | Checkbox, radio | checked | glyph or dot | opacity 0 → 1; scale 0.6 → 1; box fill colour in 120 ms | 400 ms, spring-pop |
| L16 | Toast in | mount | toast | opacity 0 → 1; translateY 16px → 0; scale 0.96 → 1 | 450 ms, spring-morph |
| L17 | Toast out | dismiss | toast | opacity 1 → 0; translateY 0 → 8px | 160 ms, exit |
| L18 | Toast timer | mount | 2 px bar in the toast | width 100% → 0% | lifetime (5000 ms), linear |
| L19 | Dialog in | mount | scrim; dialog | scrim opacity 0 → 1 (220 ms, color-ease); dialog opacity 0 → 1, scale 0.94 → 1, translateY 8px → 0 | 450 ms, spring-morph |
| L20 | Dialog out | dismiss | scrim; dialog | opacity 1 → 0; dialog scale 1 → 0.97 | 160 ms, exit |
| L21 | Sheet in / out | mount / dismiss | sheet | translateY 100% → 0 (450 ms, spring-morph); out 0 → 100% (220 ms, exit); scrim as L19 | — |
| L22 | Menu, dropdown, context menu, palette | mount | popup | opacity 0 → 1; scale 0.96 → 1 from the corner nearest the anchor; palette also translateY −8px → 0 | 200 ms, spring-press; out 120 ms, exit, opacity only |
| L23 | Tooltip | hover or focus for 400 ms | tooltip | opacity 0 → 1; translateY 4px → 0 | 120 ms, ease; out 80 ms, linear |
| L24 | List stagger | list, menu or palette results mount | rows 1 … n | opacity 0 → 1; translateY 6px → 0; delay = min(index − 1, 10) × 24 ms | 220 ms, ease |
| L25 | Field focus | focus | field | border colour → ring colour; ring as L11 | 120 ms, color-ease |
| L26 | Field error | `.error` added | field; message | border and tint in 120 ms, color-ease; message opacity 0 → 1, translateY −2px → 0 in 220 ms, ease. No shake | — |
| L27 | Badge change | count changes | badge | scale 1.25 → 1 | 400 ms, spring-pop |
| L28 | Dock item hover | hover | dock item | translateY 0 → −2px; background → hover | 120 ms, ease |
| L29 | Dock item activate | click | dock item icon | scale 0.92 → 1 | 400 ms, spring-pop |
| L30 | Window drag | `.dragging` | window | shadow 3 → 4; scale 1 → 1.01 | 120 ms, ease; back 220 ms |
| L31 | Tree expand / collapse | toggle | child list | opacity 0 → 1 (120 ms, color-ease); collapse is immediate; the toggle glyph swaps without rotation | — |
| L32 | Progress, determinate | value changes | bar | width old% → new% | 220 ms, ease |
| L33 | Progress, indeterminate | `.indeterminate` | bar 30% wide | left −30% → 100% | 1400 ms, linear, infinite |
| L34 | Theme or mode switch | root attribute changes | — | no animation | — |

### 10.4 Effects, glass

Same numbering; only differences are listed. Everything not listed uses the liquid tracks with the transform tracks removed and glass durations (fast 90, normal 160, slow 240) on `--motion-ease` for enter, `--motion-exit` for leave, `--motion-color-ease` for colour.

| # | Glass |
|---|---|
| G1 | Window open: opacity 0 → 1; scale 0.98 → 1; translateY 6px → 0; 160 ms, ease |
| G2 | Window close: opacity 1 → 0; 90 ms, exit |
| G3 | Minimize: same tracks, scale 1 → 0.2, 240 ms, move |
| G4 | Restore: reverse, 240 ms, move |
| G5 | Snap committed: no transform; glare sweep G10 once |
| G6 | Window focus: shadow 2 → 3 and rim in 160 ms; glare sweep G10 once |
| G7 | Hover: background, border, shadow in 90 ms; no translate |
| G8 / G9 | Press and release: background only, 90 ms; no scale |
| G10 | Glare sweep (replaces the pulse ring): a band `::after`, width 40%, `linear-gradient(105deg, rgba(255,255,255,0) 0%, rgba(255,255,255,0.22) 50%, rgba(255,255,255,0) 100%)` (alpha 0.50 in glass_light), `left` −40% → 100%, 480 ms, move; the element clips overflow. On primary-button release, window focus and snap |
| G11 | Focus ring: ring alpha 0 → 1, no spread change, 90 ms, color-ease |
| G12 | Pill indicator: both edges on the same curve, so the pill slides rigidly; 160 ms, move. In `.widget-tabs` the indicator is a 2 px underline |
| G14 | Switch thumb: left only, 160 ms, move; track colour 160 ms |
| G15 | Checkbox, radio: glyph opacity 0 → 1, 90 ms; no scale |
| G16 | Toast in: opacity 0 → 1; translateY 8px → 0; 160 ms, ease |
| G19 | Dialog in: opacity 0 → 1; scale 0.98 → 1; 160 ms, ease; scrim 160 ms |
| G21 | Sheet: translateY 100% → 0, 240 ms, ease; out 160 ms, exit |
| G22 | Menu and popups: opacity 0 → 1; translateY −4px → 0; 90 ms, ease; no scale |
| G24 | Stagger: translateY 4px → 0; delay step 16 ms; 160 ms |
| G27 | Badge change: none |
| G28 / G29 | Dock hover: background only. Activate: none |
| G30 | Drag: shadow 2 → 3 only |

### 10.5 Scroll, progress and timers

| Effect | Definition (both families unless noted) |
|---|---|
| Scroll edge fade | A 16 px gradient overlay at the top and bottom of a scroll container, from the surface's solid colour at alpha 0.9 to alpha 0. Top opacity = clamp(scrollTop / 16, 0, 1); bottom opacity = clamp((scrollMax − scrollTop) / 16, 0, 1). A function of scroll position, not of time. |
| Header divider on scroll | The divider under a panel title or titlebar has opacity clamp(scrollTop / 8, 0, 1) of its content well. |
| Scrollbar thumb | Opacity 0.6 while scrolling and for 800 ms after the last scroll event, then 0.6 → 0 over 220 ms (color-ease). A function of (t − t_lastScroll). Under reduced motion it stays at 0.6. |
| Programmatic scroll (keyboard, focus into view) | scrollTop old → new in 360 ms, move (liquid: 610 ms, spring-settle). |
| Overscroll | None. Content stops at the edge. |
| Pinned capture | Captures state scrollTop and t_lastScroll explicitly. |

### 10.6 The runtime file

The runtime is `src/app/ui.electron/motion_runtime.js`, which already exists in this worktree with the contract this brief needs. It is injected once per page by the bridge (and by the renderer session); it is never placed in the page body. This section states what it must provide; where today's file differs, the file changes.

Existing contract, kept:

- `createMotionRuntime(env)` with `env.now()` (the injected clock), `env.requestAnimationFrame`, `env.matchMedia`, `env.document`.
- An effect is a pure function `(state, t) -> { style, done }`, t in ms since the effect started; `t === Infinity` asks for the final state. It reads nothing but its arguments. `state` holds measured geometry and trigger data (old and new rectangle, index, target point, scroll position, pointer position).
- `runtime.start(name, target, state)`, `runtime.seek(t)` and the frozen state used for captures.
- Elements the runtime creates carry `data-simple-owned`, and the DOM-patching bridge leaves them and their inline styles alone.

Required additions and changes:

| Topic | Requirement |
|---|---|
| Configuration | The runtime reads `data-wm-motion`, `data-wm-motion-driver`, `data-wm-fx` and the family (from the theme id) on the root, in addition to the media query. |
| Curves | Effects take their progress from the curve table of 10.2 (the four stop lists and the bezier values as data), not from a free-running spring, so that the fixed durations and the CSS mode agree. `springAt` stays available for tests that compare the lists with the closed form. |
| Quantisation | Values are rounded as in 10.1 before they are written. Positions are written as `left` / `top` / `width` / `height` in whole px, not as fractional `translateX`. |
| `tab-pill-slide` | Becomes the two-edge model of L12 for liquid and the rigid slide of G12 for glass. Today it springs `translateX` and `width` together with `liquidMorph`. |
| Pill coverage | The pill is created for `.widget-tabs`, `.widget-tab-bar`, `.widget-segmented-control` (`.segment-item.active`), `.widget-selection-pill` (`.pill-item.active`) and `.widget-workspace-tabs` (`.ws-tab.active`). Today only the first two are bound. |
| Pill switch | The runtime creates a pill only where `--simple-tab-pill-background` is set. Both families define it in `base.css` as `var(--ui-accent-dim)`. If the base validator rejects the `--simple-` prefix, rename the token to `--ui-tab-pill-background` in the runtime and here. While a pill exists, the family file makes the active item's own fill transparent (`:has(> .simple-tab-pill) > .active`, plus the attribute form `[data-ui-pill="on"] > .active` that the runtime sets on the strip for the renderer); without a pill the active item shows its selected fill. Pill radius, border (`1px solid var(--ui-selection-border)`) and, for glass tabs, the 2 px underline shape come from the family file on `.simple-tab-pill`. |
| State mirror | Sets `data-ui-hover`, `data-ui-pressed`, `data-ui-focus-visible` from pointer and key events. |
| Driven mode | With `data-wm-motion-driver="js"` the runtime evaluates every track of 10.3 / 10.4, not only the effects below. |

Effects the runtime owns in both drivers:

| Effect | Function of |
|---|---|
| Pill indicator (L12 / G12) | (old rect, new rect, t) |
| Switch thumb (L14 / G14) | (track width, on, t) |
| Minimize and restore target (L3, L4) | (window rect, dock item rect, t) |
| Scroll edge fade, header divider, scrollbar thumb (10.5) | (scrollTop, scrollMax, t − t_lastScroll) |
| Tooltip delay (L23) | (t − t_hoverStart) |
| Toast lifetime (L18) | (t − t_mount) |
| Full tier only: pointer specular, refraction map sizing | (pointer position, surface rect) |

### 10.7 Capturing a frame at a fixed time

- Trigger from rest, at t = 0, by setting the class or state attribute.
- Timestamps per effect: 0, 33, 67, 100, 150, 200, 300, 450, 610 ms, cut at the effect's end, plus one frame at end + 50 ms.
- Electron, CSS mode: `document.getAnimations().forEach(a => { a.pause(); a.currentTime = t; })`, wait two animation frames, capture. Same result through the DevTools protocol `Animation.seekAnimations`.
- Electron, driven mode: `runtime.seek(t)` with the injected clock frozen at t, wait two animation frames, capture.
- Renderer, driven mode: `advance_time(t)` once, then `render_to_pixels(width, height)` (`web/browser_session_runtime.spl`).
- Renderer, CSS mode: `simple_web_engine2d_render_html_pixels_at_time(html, width, height, backend_name, t)`.
- Equality is asserted between Electron driven and renderer driven. Electron CSS against Electron driven is a self-check with a tolerance of 1 px in position and 2 per channel.
- The infinite animation (L33) is captured at t = 0, 350, 700, 1050 ms.

### 10.8 Reduced motion

Active when `data-wm-motion` is `reduced` or `off`, or the media query `prefers-reduced-motion: reduce` matches.

| Mode | Behaviour |
|---|---|
| reduced | No transform, size or position track runs: elements take their final geometry at t = 0. Opacity tracks run as 80 ms linear fades. Colour changes are immediate. Stagger delay is 0. Pulse ring, glare sweep, badge pop and pointer specular are off. The pill indicator and switch thumb jump. Indeterminate progress is a static bar at 100% width and 0.5 opacity. Toast timer bar is hidden; the lifetime is unchanged. Scrollbar thumb stays visible. |
| off | As reduced, with opacity changes immediate as well. |

Mechanism: the adapter's rule already forces `animation: var(--ui-reduced-motion-animation)` (`none`) and `transition: var(--ui-reduced-motion-transition)` (`opacity 80ms linear`) on everything. The family file adds, after it, `:root[data-wm-motion="off"] *, :root[data-wm-motion="off"] *::before, :root[data-wm-motion="off"] *::after { transition: none !important; }`, the same pseudo-element coverage for `reduced`, and rules that set `transform: none` on the hover and pressed states. The runtime applies the same table when `motion` is not `standard`. The longest visible change is 80 ms, which meets REQ-LIQUID-008.

## 11. Reduced transparency and increased contrast

### 11.1 Reduced transparency

Active when `data-wm-transparency="reduced"`; in Electron also under `@media (prefers-reduced-transparency: reduce)` (the same rules written twice, because the renderer does not evaluate that query).

| Part | Change |
|---|---|
| All backdrop filters | `none` |
| Shell | `background-color: var(--ui-solid-shell)`; sheen kept |
| Well, secondary well | `var(--ui-solid-well)`; secondary: `var(--ui-solid-shell)` |
| Elevated | `var(--ui-solid-elevated)` |
| Scrim | unchanged |
| Rim, glint, caustic, keyline, shadows, radii, motion | unchanged |
| Control, input and state fills | unchanged (they are translucent over an opaque layer now) |
| Full tier | off |

The material identity stays: liquid is still large-radius with glint and caustic, glass still has the keyline and the glare band. Ratios are in the last column of section 12.

### 11.2 Increased contrast

Active when `data-wm-contrast="more"`; in Electron also under `@media (prefers-contrast: more)`.

- Everything in 11.1.
- `--ui-dim` text uses `--ui-fg`.
- Control, field and divider borders use `--ui-fg` at 1 px; wells get a 1 px `--ui-border-control` border.
- Sheen, glint, caustic and glare sweep are removed.
- Focus ring 5 px (section 8).
- Selected rows add a 1 px `--ui-fg` border.

### 11.3 Forced colours (Electron)

`@media (forced-colors: active)`: backdrop filters, shadows, sheen, glint and caustic are removed, and system colours apply. The transparent outline of section 8 becomes the visible focus ring.

## 12. Contrast proof

Method. WCAG 2.x relative luminance. Each background is the alpha composite, in sRGB, of the listed layers over the backdrop. The worst case is the backdrop that minimises contrast: pure white for the dark configs, pure black for the light ones. Blur and saturation cannot produce a backdrop outside that range. The wallpaper columns use conservative colours: darkest and brightest pool at full strength (liquid_dark #060a18 and #3b6fe0, liquid_light #7fb6f2 and #f4f9ff, glass_dark #0b0c10 and #4f5bd5, glass_light #9aa3ea and #f7f6f3). The last column uses the solid tokens of 11.1. All numbers were computed by script from the token values in this brief; none was measured from pixels.

Layer stacks: shell = backdrop + `--app-surface`; well = shell + `--app-content-well`; elevated = backdrop + `--app-surface-elevated`; state fills are added on top.

#### liquid_dark (worst case = pure white behind the surface)

| Pair | Foreground | Need | Worst case | Wallpaper, darkest | Wallpaper, brightest | Reduced transparency |
|---|---|---|---|---|---|---|
| Body text on reading well | fg | 7:1 | 11.77 | 18.20 | 15.71 | 17.78 |
| Body text on selected row (well) | fg | 7:1 | 8.83 | 14.34 | 11.76 | 13.82 |
| Input text in field (well + input fill) | fg | 7:1 | 14.57 | 18.48 | 17.04 | 18.23 |
| Body text on elevated surface (menu, toast, dialog, tooltip) | fg | 7:1 | 10.54 | 17.90 | 14.90 | 15.73 |
| Body text on selected item (elevated) | fg | 7:1 | 7.99 | 13.96 | 11.09 | 11.78 |
| Secondary text on well | dim | 4.5:1 | 7.11 | 11.00 | 9.49 | 10.75 |
| Placeholder in field | dim | 4.5:1 | 8.81 | 11.17 | 10.30 | 11.02 |
| Secondary text on elevated | dim | 4.5:1 | 6.37 | 10.82 | 9.00 | 9.51 |
| Label on chrome (titlebar, sidebar, menubar, dock) | fg | 4.5:1 | 6.04 | 17.70 | 11.96 | 16.76 |
| Label on chrome under top sheen | fg | 4.5:1 | 5.22 | 15.48 | 10.03 | 14.40 |
| Label on secondary well (sidebar list, toolbar tray) | fg | 4.5:1 | 8.46 | 17.96 | 13.84 | 17.30 |
| Control label, rest, on chrome | fg | 4.5:1 | 5.10 | 15.06 | 9.73 | 13.98 |
| Control label, hover, on chrome | fg | 4.5:1 | 4.64 | 13.35 | 8.59 | 12.32 |
| Control label, pressed, on chrome | fg | 4.5:1 | 7.87 | 18.08 | 13.59 | 17.38 |
| Control label, selected, on chrome | fg | 4.5:1 | 5.00 | 13.73 | 8.94 | 12.72 |
| Control label, rest, on well | fg | 4.5:1 | 9.47 | 15.71 | 12.95 | 15.16 |
| Control label, hover, on well | fg | 4.5:1 | 8.33 | 13.98 | 11.39 | 13.43 |
| Control label, pressed, on well | fg | 4.5:1 | 13.40 | 18.46 | 16.59 | 18.14 |
| Control label, rest, on elevated | fg | 4.5:1 | 8.51 | 15.30 | 12.19 | 12.93 |
| Control label, hover, on elevated | fg | 4.5:1 | 7.52 | 13.58 | 10.72 | 11.36 |
| Accent ink (links, active tab label) on well | accent-ink | 4.5:1 | 7.50 | 11.60 | 10.01 | 11.33 |
| Accent ink on elevated | accent-ink | 4.5:1 | 6.72 | 11.41 | 9.49 | 10.02 |
| Error text on well | error | 4.5:1 | 6.22 | 9.62 | 8.30 | 9.40 |
| Error text on elevated | error | 4.5:1 | 5.57 | 9.46 | 7.88 | 8.31 |
| Error text in error field (well + 8% error tint) | error | 4.5:1 | 5.36 | 8.66 | 7.27 | 8.38 |
| Success text on well | success | 4.5:1 | 7.71 | 11.93 | 10.30 | 11.66 |
| Warning text on well | warning | 4.5:1 | 8.23 | 12.74 | 10.99 | 12.44 |
| Status chip label (well + 16% status tint, worst of 4) | fg | 4.5:1 | 8.06 | 13.26 | 10.97 | 12.76 |
| Control border on well (non-text) | border-control | 3:1 | 4.09 | 6.32 | 5.45 | 6.17 |
| Control border on field fill (non-text) | border-control | 3:1 | 5.06 | 6.42 | 5.92 | 6.33 |
| Primary button label rest / hover / pressed (opaque fill) | cta-ink | 4.5:1 | 9.93 / 11.58 / 8.01 | same | same | same |
| Destructive button label rest / hover / pressed (opaque fill) | on-error | 4.5:1 | 7.05 / 8.33 / 6.02 | same | same | same |
| Focus ring vs gap ring (non-text) | ring / gap | 3:1 | 13.22 | same | same | same |
| Switch thumb vs on-track (non-text) | thumb / cta | 3:1 | 9.93 | same | same | same |


#### liquid_light (worst case = pure black behind the surface)

| Pair | Foreground | Need | Worst case | Wallpaper, darkest | Wallpaper, brightest | Reduced transparency |
|---|---|---|---|---|---|---|
| Body text on reading well | fg | 7:1 | 11.43 | 15.82 | 17.91 | 18.01 |
| Body text on selected row (well) | fg | 7:1 | 9.76 | 13.17 | 14.75 | 14.82 |
| Input text in field (well + input fill) | fg | 7:1 | 14.65 | 17.06 | 18.14 | 18.19 |
| Body text on elevated surface (menu, toast, dialog, tooltip) | fg | 7:1 | 10.47 | 15.28 | 17.62 | 17.40 |
| Body text on selected item (elevated) | fg | 7:1 | 9.02 | 12.76 | 14.52 | 14.36 |
| Secondary text on well | dim | 4.5:1 | 6.29 | 8.70 | 9.85 | 9.90 |
| Placeholder in field | dim | 4.5:1 | 8.05 | 9.38 | 9.97 | 10.00 |
| Secondary text on elevated | dim | 4.5:1 | 5.76 | 8.40 | 9.69 | 9.57 |
| Label on chrome (titlebar, sidebar, menubar, dock) | fg | 4.5:1 | 5.40 | 12.95 | 17.35 | 16.45 |
| Label on chrome under top sheen | fg | 4.5:1 | 8.26 | 14.43 | 17.65 | 17.01 |
| Label on secondary well (sidebar list, toolbar tray) | fg | 4.5:1 | 8.05 | 14.33 | 17.63 | 16.97 |
| Control label, rest, on chrome | fg | 4.5:1 | 11.30 | 15.76 | 17.90 | 17.49 |
| Control label, hover, on chrome | fg | 4.5:1 | 14.96 | 17.17 | 18.16 | 17.97 |
| Control label, pressed, on chrome | fg | 4.5:1 | 4.59 | 10.63 | 14.11 | 13.40 |
| Control label, selected, on chrome | fg | 4.5:1 | 4.99 | 11.00 | 14.32 | 13.64 |
| Control label, rest, on well | fg | 4.5:1 | 14.99 | 17.18 | 18.16 | 18.20 |
| Control label, hover, on well | fg | 4.5:1 | 16.81 | 17.83 | 18.27 | 18.29 |
| Control label, pressed, on well | fg | 4.5:1 | 9.41 | 12.89 | 14.55 | 14.63 |
| Control label, rest, on elevated | fg | 4.5:1 | 14.47 | 16.92 | 18.02 | 17.93 |
| Control label, hover, on elevated | fg | 4.5:1 | 16.56 | 17.71 | 18.21 | 18.17 |
| Accent ink (links, active tab label) on well | accent-ink | 4.5:1 | 5.36 | 7.41 | 8.39 | 8.44 |
| Accent ink on elevated | accent-ink | 4.5:1 | 4.91 | 7.16 | 8.25 | 8.15 |
| Error text on well | error | 4.5:1 | 5.24 | 7.24 | 8.20 | 8.25 |
| Error text on elevated | error | 4.5:1 | 4.80 | 7.00 | 8.07 | 7.97 |
| Error text in error field (well + 8% error tint) | error | 4.5:1 | 4.59 | 6.28 | 7.09 | 7.13 |
| Success text on well | success | 4.5:1 | 5.18 | 7.17 | 8.12 | 8.16 |
| Warning text on well | warning | 4.5:1 | 5.55 | 7.68 | 8.69 | 8.74 |
| Status chip label (well + 16% status tint, worst of 4) | fg | 4.5:1 | 8.75 | 11.81 | 13.30 | 13.37 |
| Control border on well (non-text) | border-control | 3:1 | 3.39 | 4.69 | 5.31 | 5.34 |
| Control border on field fill (non-text) | border-control | 3:1 | 4.34 | 5.06 | 5.38 | 5.39 |
| Primary button label rest / hover / pressed (opaque fill) | cta-ink | 4.5:1 | 5.60 / 4.58 / 7.53 | same | same | same |
| Destructive button label rest / hover / pressed (opaque fill) | on-error | 4.5:1 | 6.54 / 7.49 / 9.16 | same | same | same |
| Focus ring vs gap ring (non-text) | ring / gap | 3:1 | 9.71 | same | same | same |
| Switch thumb vs on-track (non-text) | thumb / cta | 3:1 | 5.60 | same | same | same |


#### glass_dark (worst case = pure white behind the surface)

| Pair | Foreground | Need | Worst case | Wallpaper, darkest | Wallpaper, brightest | Reduced transparency |
|---|---|---|---|---|---|---|
| Body text on reading well | fg | 7:1 | 11.62 | 16.53 | 14.92 | 16.29 |
| Body text on selected row (well) | fg | 7:1 | 8.57 | 12.65 | 11.03 | 12.38 |
| Input text in field (well + input fill) | fg | 7:1 | 13.81 | 17.00 | 16.02 | 16.86 |
| Body text on elevated surface (menu, toast, dialog, tooltip) | fg | 7:1 | 9.81 | 15.32 | 13.32 | 14.55 |
| Body text on selected item (elevated) | fg | 7:1 | 7.37 | 11.40 | 9.75 | 10.73 |
| Secondary text on well | dim | 4.5:1 | 6.77 | 9.64 | 8.70 | 9.50 |
| Placeholder in field | dim | 4.5:1 | 8.05 | 9.92 | 9.34 | 9.83 |
| Secondary text on elevated | dim | 4.5:1 | 5.72 | 8.93 | 7.77 | 8.48 |
| Label on chrome (titlebar, sidebar, menubar, dock) | fg | 4.5:1 | 7.20 | 15.96 | 12.54 | 15.34 |
| Label on chrome under top sheen | fg | 4.5:1 | 6.44 | 14.55 | 11.16 | 13.87 |
| Label on secondary well (sidebar list, toolbar tray) | fg | 4.5:1 | 9.20 | 16.25 | 13.76 | 15.80 |
| Control label, rest, on chrome | fg | 4.5:1 | 5.93 | 13.39 | 10.16 | 12.71 |
| Control label, hover, on chrome | fg | 4.5:1 | 5.18 | 11.42 | 8.63 | 10.80 |
| Control label, pressed, on chrome | fg | 4.5:1 | 9.19 | 16.47 | 13.93 | 16.02 |
| Control label, selected, on chrome | fg | 4.5:1 | 5.69 | 12.03 | 9.19 | 11.42 |
| Control label, rest, on well | fg | 4.5:1 | 9.34 | 14.07 | 12.31 | 13.78 |
| Control label, hover, on well | fg | 4.5:1 | 7.94 | 12.07 | 10.45 | 11.79 |
| Control label, pressed, on well | fg | 4.5:1 | 13.18 | 16.88 | 15.72 | 16.71 |
| Control label, rest, on elevated | fg | 4.5:1 | 7.91 | 12.69 | 10.80 | 11.92 |
| Control label, hover, on elevated | fg | 4.5:1 | 6.78 | 10.78 | 9.16 | 10.10 |
| Accent ink (links, active tab label) on well | accent-ink | 4.5:1 | 6.89 | 9.81 | 8.85 | 9.67 |
| Accent ink on elevated | accent-ink | 4.5:1 | 5.82 | 9.09 | 7.90 | 8.63 |
| Error text on well | error | 4.5:1 | 5.93 | 8.43 | 7.61 | 8.31 |
| Error text on elevated | error | 4.5:1 | 5.01 | 7.82 | 6.80 | 7.42 |
| Error text in error field (well + 8% error tint) | error | 4.5:1 | 5.16 | 7.58 | 6.71 | 7.43 |
| Success text on well | success | 4.5:1 | 7.34 | 10.44 | 9.43 | 10.29 |
| Warning text on well | warning | 4.5:1 | 8.07 | 11.49 | 10.37 | 11.32 |
| Status chip label (well + 16% status tint, worst of 4) | fg | 4.5:1 | 8.05 | 11.99 | 10.51 | 11.72 |
| Control border on well (non-text) | border-control | 3:1 | 3.94 | 5.61 | 5.06 | 5.53 |
| Control border on field fill (non-text) | border-control | 3:1 | 4.68 | 5.77 | 5.43 | 5.72 |
| Primary button label rest / hover / pressed (opaque fill) | cta-ink | 4.5:1 | 5.54 / 4.68 / 6.76 | same | same | same |
| Destructive button label rest / hover / pressed (opaque fill) | on-error | 4.5:1 | 5.35 / 6.16 / 7.44 | same | same | same |
| Focus ring vs gap ring (non-text) | ring / gap | 3:1 | 11.38 | same | same | same |
| Switch thumb vs on-track (non-text) | thumb / cta | 3:1 | 5.54 | same | same | same |


#### glass_light (worst case = pure black behind the surface)

| Pair | Foreground | Need | Worst case | Wallpaper, darkest | Wallpaper, brightest | Reduced transparency |
|---|---|---|---|---|---|---|
| Body text on reading well | fg | 7:1 | 13.56 | 16.55 | 18.12 | 18.12 |
| Body text on selected row (well) | fg | 7:1 | 11.58 | 13.97 | 15.20 | 15.20 |
| Input text in field (well + input fill) | fg | 7:1 | 16.20 | 17.65 | 18.37 | 18.37 |
| Body text on elevated surface (menu, toast, dialog, tooltip) | fg | 7:1 | 13.14 | 16.32 | 17.99 | 17.52 |
| Body text on selected item (elevated) | fg | 7:1 | 11.25 | 13.78 | 15.10 | 14.73 |
| Secondary text on well | dim | 4.5:1 | 7.34 | 8.96 | 9.81 | 9.81 |
| Placeholder in field | dim | 4.5:1 | 8.77 | 9.55 | 9.95 | 9.95 |
| Secondary text on elevated | dim | 4.5:1 | 7.11 | 8.83 | 9.74 | 9.48 |
| Label on chrome (titlebar, sidebar, menubar, dock) | fg | 4.5:1 | 9.48 | 14.67 | 17.66 | 16.77 |
| Label on chrome under top sheen | fg | 4.5:1 | 11.82 | 15.78 | 17.93 | 17.30 |
| Label on secondary well (sidebar list, toolbar tray) | fg | 4.5:1 | 11.40 | 15.59 | 17.89 | 17.21 |
| Control label, rest, on chrome | fg | 4.5:1 | 14.48 | 16.94 | 18.21 | 17.84 |
| Control label, hover, on chrome | fg | 4.5:1 | 16.97 | 17.96 | 18.44 | 18.30 |
| Control label, pressed, on chrome | fg | 4.5:1 | 8.17 | 12.49 | 14.98 | 14.24 |
| Control label, selected, on chrome | fg | 4.5:1 | 8.32 | 12.48 | 14.84 | 14.13 |
| Control label, rest, on well | fg | 4.5:1 | 16.45 | 17.75 | 18.39 | 18.40 |
| Control label, hover, on well | fg | 4.5:1 | 17.76 | 18.27 | 18.51 | 18.51 |
| Control label, pressed, on well | fg | 4.5:1 | 11.57 | 14.06 | 15.36 | 15.36 |
| Control label, rest, on elevated | fg | 4.5:1 | 16.26 | 17.65 | 18.34 | 18.15 |
| Control label, hover, on elevated | fg | 4.5:1 | 17.69 | 18.23 | 18.49 | 18.42 |
| Accent ink (links, active tab label) on well | accent-ink | 4.5:1 | 6.40 | 7.82 | 8.56 | 8.56 |
| Accent ink on elevated | accent-ink | 4.5:1 | 6.20 | 7.71 | 8.50 | 8.27 |
| Error text on well | error | 4.5:1 | 5.79 | 7.06 | 7.73 | 7.73 |
| Error text on elevated | error | 4.5:1 | 5.61 | 6.96 | 7.68 | 7.48 |
| Error text in error field (well + 8% error tint) | error | 4.5:1 | 5.07 | 6.15 | 6.72 | 6.72 |
| Success text on well | success | 4.5:1 | 5.55 | 6.78 | 7.42 | 7.42 |
| Warning text on well | warning | 4.5:1 | 5.84 | 7.12 | 7.80 | 7.80 |
| Status chip label (well + 16% status tint, worst of 4) | fg | 4.5:1 | 10.37 | 12.48 | 13.59 | 13.59 |
| Control border on well (non-text) | border-control | 3:1 | 4.01 | 4.90 | 5.36 | 5.37 |
| Control border on field fill (non-text) | border-control | 3:1 | 4.80 | 5.22 | 5.44 | 5.44 |
| Primary button label rest / hover / pressed (opaque fill) | cta-ink | 4.5:1 | 6.36 / 5.41 / 7.82 | same | same | same |
| Destructive button label rest / hover / pressed (opaque fill) | on-error | 4.5:1 | 5.62 / 6.57 / 7.99 | same | same | same |
| Focus ring vs gap ring (non-text) | ring / gap | 3:1 | 10.53 | same | same | same |
| Switch thumb vs on-track (non-text) | thumb / cta | 3:1 | 6.36 | same | same | same |

Minima over all four columns, printed by the same script: body text 7.99 (liquid_dark), 9.02 (liquid_light), 7.37 (glass_dark), 11.25 (glass_light); control and secondary text 4.64, 4.58, 4.68, 5.07; non-text 4.09, 3.39, 3.94, 4.01.

Outside the guarantee, by design:

- Disabled content (foreground at opacity 0.45) reaches 2.7–3.7 on a well in the worst case. WCAG exempts inactive components.
- `--ui-dim` and accent-coloured text on the bare shell or on the secondary well would fall to 2.5–5.1 in the worst case, which is why rule 2 of section 5.1 forbids them there.
- A selected control that is also hovered keeps the selected fill alone (section 7.1); stacking the hover fill on it would fall below 4.5 on dark chrome.
- Text placed by an application directly on the wallpaper.

An SPipe spec recomputes this table from the resolved packages and fails below the Need column; a second spec samples rendered pixels over white, black and striped backdrops.

## 13. Scoring rubric

The comparison page shows the gallery `examples/06_io/ui/widget_showcase_mobile.ui.sdn` and the WM desktop for each of our four configs and for each reference, in the same Electron build, at 1280×800, scale 1, parity tier.

How references are produced:

| Reference | Reproduction | Rows that apply |
|---|---|---|
| shadcn/ui, Radix Themes, Fluent 2 (web tokens), Material 3 | The same gallery markup styled from their published open tokens (MIT / Apache-2.0), marked as our approximation | all |
| Catppuccin, Nord, Tokyo Night | Their palette applied to a neutral flat stylesheet; no material or motion exists upstream | colour rows; motion rows score 0 as "not defined upstream" |
| Apple Liquid Glass, Linear, Vercel Geist, public liquid-glass demos | Not re-implemented (proprietary or single-component). The user compares against the real product or page side by side | subjective rows only; objective rows "not measured" |

`examples/06_io/ui/theme_gallery/reference_themes.json` already holds four approximations (shadcn light and dark, Fluent light and dark) with the fields bg, surface, control, fg, dim, accent, onAccent, border, radius, controlRadius, shadow, backdrop, focus, hover, pressed, motion, ease. The rubric needs the same record for Radix Themes (light, dark), Material 3 (light, dark), Catppuccin Mocha and Latte, Nord, and Tokyo Night Night and Day, from the values in the research document. A reference record has one duration and one curve, so its motion rows are judged on hover, press and open only.

### 13.1 Objective rows (measured, pass/fail or number)

| # | Row | Measurement | Target for ours |
|---|---|---|---|
| O1 | Body contrast, worst case | Lowest ratio of body text over white, black and a 2 px black/white stripe backdrop, from rendered pixels | ≥ 7.0 |
| O2 | Control and secondary contrast, worst case | Same for labels and secondary text | ≥ 4.5 |
| O3 | Non-text contrast | Field borders, switch thumb, focus ring | ≥ 3.0 |
| O4 | States covered | Count of distinct rendered states out of the matrix of section 7.1 (rest, hover, pressed, focus-visible, selected, disabled, error, read-only, loading where applicable) across the 31 gallery widgets | 100% |
| O5 | Focus indicator | Thickness in px; ratio against adjacent pixels; visible on every focusable widget | ≥ 2 px, ≥ 3.0, 100% |
| O6 | Reduced motion | Longest visible change after a trigger with reduced motion on; number of transform or position changes | ≤ 80 ms; 0 |
| O7 | Reduced transparency | Number of elements with a backdrop filter; body contrast | 0; ≥ 7.0 |
| O8 | Frame time, idle | p50 / p95 over 300 frames with nothing animating | p95 ≤ 8.3 ms |
| O9 | Frame time, motion | p50 / p95 during: window open, window drag over the wallpaper, list stagger of 40 rows, pill slide, dialog open | p50 ≤ 8.3 ms, p95 ≤ 16.7 ms |
| O10 | Motion determinism | Largest per-channel difference between two captures of the same effect at the same timestamp | 0 |
| O11 | Motion coverage | Effects of section 10 that have a defined, captured track | 34 / 34 |
| O12 | Target size | Smallest pointer target | ≥ 24×24 px |
| O13 | Validation | `ThemeValidationIssue` count for the package | 0 |
| O14 | Renderer equality (from step 3 on) | Mismatching pixels against Electron at rest and at each capture timestamp, with the device name and type recorded | recorded; 0 at rest outside wallpaper tolerance |

Frame time is taken from `requestAnimationFrame` timestamps with the real clock, three runs, median run reported, with the GPU or software rasteriser named. No frame-time number exists yet for ours or for any reference; these are budgets.

### 13.2 Subjective rows (judged by the user, 1–5 each, per config and per reference)

| # | Row | Question |
|---|---|---|
| S1 | Material depth | Does the surface read as a physical sheet above the desktop? |
| S2 | Material identity | Can liquid and glass be told apart at a glance, in both modes? |
| S3 | Edge quality | Are rims, corners and shadows clean at 100% zoom? |
| S4 | Colour and wallpaper | Is the palette coherent and does the wallpaper flatter the material? |
| S5 | Typography | Hierarchy, rhythm, legibility at a glance |
| S6 | Density and spacing | Comfortable and consistent |
| S7 | Motion character | Does motion feel intentional and matched to the material? |
| S8 | Motion restraint | Nothing distracting, nothing slow |
| S9 | Controls | Do buttons, fields and toggles look precise in every state? |
| S10 | Window chrome | Titlebar, controls, dock |
| S11 | Originality | Does it look like its own product and not a copy? |
| S12 | Overall preference | Which would you ship? |

Objective and subjective rows are reported in separate tables and never summed together. "Better than" for step 2 means: every objective target met, and the user's subjective judgement.

## 14. Renderer work items

| Item | Needed for | What | Files |
|---|---|---|---|
| RW-1 | Scale and sub-pixel translate in any driver; all liquid press, open, pop effects | Apply `transform` as a paint-time affine to the element's whole subtree, with `transform-origin`, instead of folding translate into layout and scale into width and height | `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_decl_apply.spl` (≈1459–1660), `simple_web_fractional_box_resolver.spl`, `simple_web_html_layout_renderer_paint_draw_ir.spl`, `simple_web_html_layout_renderer_paint_raster.spl` |
| RW-2 | CSS-mode equality of state changes | Transitions for colour, background-color, border-color, box-shadow, transform; accept comma-separated lists | `browser_engine/script/layout_readback.spl` (≈274), `simple_web_html_layout_renderer_foundation_values.spl` (≈1510–1553) |
| RW-3 | CSS-mode equality of keyframe effects | Interpolate transform and box-shadow in keyframes; apply the timing function per keyframe interval; accept comma-separated animation lists | `browser_engine/style_block_parse.spl` (≈166), `simple_web_html_layout_renderer.spl` (≈251–319), `simple_web_html_layout_renderer_foundation.spl` (≈2601–2704) |
| RW-4 | CSS-mode equality of liquid springs | Parse and evaluate `linear()` stop lists (even spacing and explicit percentages) | `src/lib/common/animation/timing.spl` (`parse_timing_function`, `evaluate_timing`, `TimingFunction`) |
| RW-5 | Moving the inner glow into the parity tier | Real inset shadows: offset, blur falloff, rounded inner edge; stop skipping them in the raster lane | `src/lib/gc_async_mut/gpu/engine2d/draw_ir_box_effects.spl` (≈1212–1281), `browser_engine/simple_web_html_layout_renderer_paint_primitives.spl` (≈832) |
| RW-6 | Optional | Rounded `outline` | `engine2d/draw_ir_adv.spl` (≈945–974), `simple_web_html_layout_renderer_paint_raster.spl` (≈1750) |
| RW-7 | Optional; removes the need for the state mirror in the renderer | Match `:hover`, `:active`, `:focus`, `:focus-visible` from session input state | `browser_engine/simple_web_html_layout_renderer_core_selectors.spl` (≈514–534) |
| RW-8 | Steps 4–6 (host WM, CPU WM, SimpleOS): the material itself | Lift the 4 px blur clamp to at least 56 px with a Gaussian (three box passes); anti-aliased rounded mask instead of the binary inside test; admit a multi-stop gradient layer (sheen, glare); paint every outer shadow layer | `browser_engine/simple_web_html_layout_renderer_foundation.spl` (208, 223), `engine2d/draw_ir_glass_material.spl` (152, 353), `engine2d/backend_vulkan.spl` (≈3797), `engine2d/backend_directx.spl` (≈1374), `engine2d/shaders/glass_material.comp`, `src/lib/common/ui/theme_draw_ir_material.spl` (58, 134, `_theme_draw_ir_engine_shadow`), `browser_engine/simple_web_html_layout_renderer_paint_draw_ir.spl` (250–299, 588–615) |
| RW-9 | Optional | `prefers-reduced-transparency` and `prefers-contrast` media features, and a setter beside `simple_web_configure_media_preferences` | `browser_engine/simple_web_html_layout_renderer_core_css_rules.spl` (≈581–695, 1057) |
| RW-10 | Glass typeface, medium weights | Bundle Inter through a fetch script (no binary in the repository); distinct 500 and 600 weights; confirm `@font-face` | `src/lib/nogc_sync_mut/text_layout/font_provider.spl` (≈344–422), `simple_web_html_layout_renderer_decl_apply.spl` (≈2299–2305) |
| RW-11 | Full tier in the renderer, later | Route the web backdrop path to the optical model (squircle mask, rim-confined refraction) that already exists for the native compositor | `src/lib/common/ui/liquid_glass_optical.spl`, `engine2d/draw_ir_adv.spl` (≈1052–1213) |
| RW-12 | Pointer specular and per-element parameters in parity | Element-scoped custom properties | `simple_web_html_layout_renderer_core_css_rules.spl` (≈208–246, 1229) |
| RW-13 | Interactive states | `:hover`, `:active`, `:focus`, `:focus-visible`, `:focus-within` and `:disabled` match from session-owned state; today they never match in the renderer. Until then the window manager sets the `data-ui-*` attributes | `simple_web_html_layout_renderer_core_selectors.spl` (512, ~1462), `simple_web_html_layout_renderer_core_rule_index.spl` |
| RW-14 | Opacity precision | `opacity_pct` holds whole percent, so 0.375 is painted as a rounded value and can miss Chromium by one or two levels; affects static pages and every fade. Store a finer value from parse to blend | `simple_web_html_layout_renderer_decl_apply.spl` (1439-1448), `simple_web_html_layout_renderer_compose_support.spl` (1104, 1424), `script/layout_readback.spl` (522, 589) |

Order: RW-1, then RW-8 (blocks steps 4–6), then RW-4, RW-2, RW-3, RW-5. Glass reaches equality with RW-1 alone in driven mode; liquid the same, because driven mode carries the spring lists.

## 15. Implementation order and checks

1. Registry and files of section 3.1; shape and base tokens of section 6. Check: four packages load with zero validation issues; every `var()` resolves.
2. Family widget rules: surfaces and rim (5), state recipes (7.1), each widget (7.2), chrome and controls (7.3, 7.4), focus ring (8). Check: gallery renders in Electron in all four configs with each state forced by attribute.
3. Reduced transparency, contrast, forced colours (11). Check: contrast spec of section 12 passes from tokens and from pixels.
4. Motion: tokens, keyframes and transitions (10.2–10.5), runtime (10.6), reduced motion (10.8). Check: captures at the timestamps of 10.7; determinism row O10.
5. Full tier (9), last, behind its attribute.
6. Reference pages and rubric (13); publish the side-by-side for the user (step 2 of the feature).
7. Regenerate snapshots; rewrite both `DESIGN.md` files from this brief.

Keyframe names used by the family files: `ui-window-open`, `ui-window-close`, `ui-window-minimize`, `ui-window-restore`, `ui-snap-settle`, `ui-press-release`, `ui-pulse-ring`, `ui-glare-sweep`, `ui-pop-in`, `ui-fade-in`, `ui-fade-out`, `ui-rise-in`, `ui-sheet-in`, `ui-sheet-out`, `ui-toast-in`, `ui-toast-out`, `ui-toast-timer`, `ui-progress-indeterminate`. The adapter applies `--ui-window-state-animation` to all five window state classes at once, so the family file overrides `animation` per class (`.wm-window.closing`, `.minimizing`, `.restoring`, `.snap-committed`) after it.

The dialog is centred by the adapter with `transform: translate(-50%, -50%)`. Its keyframes must repeat that translate in both frames, for example `from { transform: translate(-50%, -50%) translateY(8px) scale(0.94); }`.

## 16. Open points and assumptions

- Nothing in this brief was rendered. The "now" column of section 4 comes from reading the renderer source.
- `border-radius: 999px` on short elements is assumed to clamp to half the height in the renderer as CSS requires.
- A radial gradient on a rounded, backdrop-filtered box is supported by code trace only; one stale comment says otherwise.
- Whether the renderer honours a rule under `:root[data-…]` for descendant selectors was not checked; all variants in this brief rely on it.
- Whether the session JS engine exposes scroll position and scroll events to the runtime was not checked. If it does not, the scroll effects of 10.5 are Electron-only until it does, with no edge fade as the fallback.
- `rgba(var(--ui-accent-rgb), a)` resolution in the renderer was not checked.
- Electron is pinned at 42.5.0 in `tools/electron-shell/package.json`; the public schedule lists Chromium 148 for Electron 42. Stored comparison captures were made with Chrome 151 and renderer comments target Chrome 159. Fix one reference version before setting pixel baselines.
- The WM-material path (steps 4–6) cannot show this design until RW-8; until then those steps show a 4 px box blur, the tint and one gradient.
- Frame-time budgets are targets, not measurements.
- Which backdrop path a page takes decides every "now" in section 4. The WM-material attributes (`data-wm-theme-material-mode`, `data-wm-theme-fallback`, `data-wm-theme-bg`) are emitted by `src/os/compositor/simple_web_window_renderer.spl` and `src/app/browser/gui_theme_v1.spl`; no emitter was found in `src/app/ui.web/` or `src/app/ui.render/`. So the gallery of step 3 should take the generic path, and the WM pages of steps 4–6 take the WM-material path. Confirm from the Draw IR property `backdrop-filter-capability` of one rendered frame per step.
- Fonts. The renderer's font candidate list ends with `Nunito[wght].ttf` as a fallback, but nothing read here shows that the family name "Nunito" selects it first, or that weight 700 uses the variable axis instead of synthetic bold. Chromium uses the axis. Check one bold and one regular line before any text equality run.
- Decision for the user at step 2: glass uses Nunito until Inter is bundled (RW-10). Nunito's rounded terminals suit liquid more than glass, so the glass configs are judged with a typeface that is not their intended one unless RW-10 is done first.
- The `--simple-tab-pill-background` token name may not pass the base-file validator (section 10.6).
- `:is()` and `:has()` are used in two rules (5.2, 10.6); the renderer lists both as supported selectors, unverified by render.

## 17. Changes made after rendering (2026-12-22)

Everything above was written before any pixel existed. The items below were changed while iterating on Electron 42.5.0 captures. Token values in `config/themes/*/base.css` are the source of truth; the contrast table of section 12 is recomputed by `test/01_unit/lib/common/ui/theme_four_config_spec.spl`, so the printed numbers in section 12 are historical.

### 17.1 Material

| Item | Was | Now | Reason |
|---|---|---|---|
| liquid_dark well | `rgba(4,8,18,0.50)`, secondary 0.25 | `rgba(4,8,18,0.32)`, secondary 0.16 | With 0.50 the content area read as an opaque slab; nothing behind a window showed. 0.32 is the lowest value that keeps every row of the table. |
| liquid_dark `--ui-error` | `#ff9a9a` | `#ffb9b9` (tint, chip and toast bar follow) | The thinner well needs a lighter error ink for the 4.5:1 rows. |
| liquid_light well | 0.56 | unchanged | Already at its limit: the field edge, success and accent ink rows fail below about 0.50 over a black backdrop. |
| glass wells | 0.46 / 0.50 | unchanged | Glass keeps its frost on purpose; this is now one of the visible differences from liquid. |
| glass_light shell and `--ui-solid-shell`, `--app-bg` | `rgba(250,250,252,0.74)`, `#f3f3f5` | `rgba(232,234,240,0.72)`, `#e8eaf0` | A white shell under white wells looked like liquid_light without the capsules. A porcelain-grey shell lets the wells, the keyline and the glare band read. |
| glass_light keyline (first layer of `--ui-shadow-1..4`) | alpha 0.08 to 0.12 | 0.16 to 0.26 | The cut edge was invisible in light mode. |
| glass_light wallpaper | cool 0.30, warm 0.30 | cool 0.44, warm 0.40, slightly deeper base | Frost had nothing to show. |
| `--ui-sheen`, liquid | one pool from the top-left | corner light at the top-left, the pool, and an accent glow in the bottom-right corner | Light gathering in the corners is what makes the sheet read as thick. The proof row "label under sheen" now uses the sum of the two white pools (0.10 dark). |
| `--ui-sheen`, glass | band at 32% to 44%, alpha 0.04 / 0.30 | two bands at 58% to 70% and 74% to 77%, alpha 0.035 + 0.02 dark, 0.40 + 0.22 light; on windows, panels, dialogs and the palette only | The band crossed body text, and on a 36 px bar it was only a slash. |
| Glint and caustic | 1 px lines | liquid: a 1 px line plus a 9 px (glint) or 12 px (caustic) glow, new tokens `--ui-glint-glow`, `--ui-caustic-glow`; brighter line stops | The 1 px lines were not visible at 1x, and vanished in light mode. |
| `--ui-control-highlight`, liquid | 1 px top line | top line, a highlight pool in the upper half, a soft shade in the lower third | Capsules looked like flat fills, not the same material as the windows. |
| Switch | thumb `--ui-fg` / `--ui-accent-text`; track `--ui-control-background` | new tokens `--ui-switch-track-off`, `--ui-switch-track-off-hover`, `--ui-switch-thumb-off`, `--ui-thumb-color-on`, `--ui-thumb-highlight`; light themes: grey track with a white thumb | A near-black thumb on a faint track was the heaviest mark on a light page. Thumb against on-track stays above 3:1. |
| `--app-surface-hover`, liquid_dark | 0.11 | 0.10 | Margin for the control highlight on the "hover on chrome" row. |

### 17.2 Structure and widgets

| Item | Was | Now | Reason |
|---|---|---|---|
| Wells standing alone | "a well always lies on a shell" | a card, list, table, tree, inspector, empty state or tab panel that is not inside a floating surface draws the well tint over the shell tint in one element, with one backdrop (new token `--ui-well-layer`) | The gallery and real apps place cards directly on the page. |
| Window body | always a well with a 6 px frame | a well, unless the app brings its own sidebar, bars or panels: then the body stays shell and the app's panels are the wells | Otherwise the only glass in a window was the frame and the title bar. Uses `:has()` once more, plus the attribute form `data-ui-structured="true"`. |
| Scroll (7.2) | no layer | confirmed: no fill, no border; only the scrollbar colour | A framed list inside a framed scroller doubled every edge. |
| Field edge (7.1 B, rest) | 1 px `--ui-border-control` on all sides | 1 px `--ui-field-border` (new, quiet) on three sides, `--ui-border-control` on the bottom edge; hover: `--ui-border-control` all round; focus unchanged | A 3:1 line all round was the strongest line in every capture, stronger than the focused window. The 3:1 edge that identifies the field is kept on one side. |
| Tray items (tabs, segments, pills), hover | class A hover (lift, shadow) | fill only (`--ui-row-hover`), no transform | A lifted item inside a tray looked misaligned. |
| Window class and markup | `.wm-window-content`, title in a grid cell, controls drawn by adapter tokens | the WM emits `.wm-body`; the title bar is a flex row; the controls are fully specified in the family file | The adapter's `content` rule for the glyphs loses to its own `.wm-traffic-lights button::after`, and the compatibility sheet under the package would otherwise show coloured dots. |
| Title field | field-styled input plus a context label with the same text | the input is transparent until hovered or focused, and the context label is hidden when the input exists | The document name appeared twice and the title looked like a text box. |
| App icons | initial in a circle | original 16 px line glyphs (`--ui-glyph-*`, SVG data URIs) for files, terminal, editor, inspector and browser, keyed on `data-icon-source`; other apps keep the initial | Initials looked like placeholders. SVG data URIs are unverified in the in-house renderer; if it cannot draw them these five icons are blank there. |
| Tab bar badge | at the icon | at the item's top-right corner | It covered the label. |
| Theme-local widget files | emptied to comments | deleted | The loader and validator accept a missing directory. |
| Inline styles in `html_widgets.spl` | literal colours | `var(--ui-…, <old literal>)`; the four base files define the tokens | Section 3 did not list these; they beat every theme rule. |

### 17.3 Motion

| Item | Was | Now | Reason |
|---|---|---|---|
| Retarget (10.1) | restart from the sampled value, nothing else carried | position and velocity are carried: the track continues in the closed form of the same spring; a curve with no spring uses a critically damped spring of matching length whose entry speed is limited so it cannot overshoot | A pill that stops dead and restarts when the user clicks twice looks broken. From-rest effects still use the stop lists, so captures are unchanged. |
| Spring tokens in glass (10.2) | not defined | `--motion-spring-press/pop/morph` alias `--motion-ease`, `-settle` aliases `--motion-move` | Widget files may only reference defined tokens. |
| Switch thumb (L14) | runtime effect | CSS in both families: `left` and `right` transition on different springs, and the rule of the destination state names which edge leads | No server-node attribute has to be written. Driven mode still needs the runtime. |
| Tooltip delay (L23) | runtime | CSS: `ui-fade-in` with a 400 ms animation delay | A function of the time since hover started, with no script. |
| Row stagger (L24) | on mount | only under `.is-entering`, which nothing sets yet | A re-render would replay it. |
| Pulse ring, glare sweep on release (L10, G10) | on release | bound to `.released` / `.glare`, which nothing sets yet | Needs a release hook from the bridge. |
| Scroll thumb fade, programmatic scroll, header divider (10.5) | defined | functions exist in the runtime (`scrollThumbAt`); not wired to the page | Not done. |
| Driven mode (10.6) | every track | window open, close and snap, and the mount of dialog, toast, sheet, popups and scrim, through the Web Animations API from frames sampled from `effectAt`; press, hover, focus and the rest are CSS only | Not done. |
| Full tier (9) | six enhancements | inner glow, squircle and scrim blur only | Rim refraction, grain and pointer specular are not implemented. |

### 17.4 After the review of 2026-12-22

`tools/electron-live-bitmap/theme_four_config_state_check.js` holds one computed-style or pixel check per item; it passes 112 of 112 on the current files and 41 of 112 on the files before these fixes.

| Item | Was | Now | Reason |
|---|---|---|---|
| Focus ring (8) | one rule among the state rules | the ring rule is the last rule of the interaction layer and its shadow is `!important` | Later resets of equal specificity (`box-shadow: none` on bar and tray items, the hover shadow) removed the ring at rest on menu, tab, tab-bar and workspace-tab items and on hover elsewhere. |
| liquid_dark shell, sheen, hover fill | 0.68; pools 0.05 + 0.05; hover 0.10 | 0.72; pools 0.03 + 0.03; hover 0.07; control highlight pool 0.03 | Section 12 had no row for a control label under the sheen. With it, rest, hover and selected were 4.1, 3.9 and 4.1 (computed) and 3.85, 3.53 and 4.25 (rendered, white backdrop). Now 4.90, 4.81 and 5.03 rendered. The spec has the three rows for all four configs. |
| Increased contrast, both forms | every pseudo-element lost its background image | only the glint and caustic pseudo-elements do | The maximize box and anything else drawn on a pseudo-element vanished. |
| Forced colours | every background image removed | surfaces and their rims only; the maximize box becomes a `ButtonText` border and the select returns to its native arrow | Both glyphs vanished and the select had no arrow. |
| Hovered or pressed active item while the pill exists | own fill on top of the pill | transparent, like the resting active item | Double fill. |
| Glare sweep and indeterminate progress (10.4 G10, 10.5 L33) | `left` keyframes | `transform: translateX()` keyframes | Compositor-only motion in Chromium. In the in-house renderer keyframed transforms wait for RW-3, where `left` worked today; the brief's RW table already lists RW-3 for transform keyframes. |

| Edge glows (`--ui-glint-glow`, `--ui-caustic-glow`) | `radial-gradient(ellipse at …)`, farthest-corner size | explicit radius `26% 100%`, zero inside the pseudo-element; the caustic line ends at 98% | The glow was still visible where the pseudo-element ends before the corner, which drew a straight vertical cut. |
| Window controls (7.4) | minimise, maximise, close by token `--ui-traffic-order` only | the family file orders the three buttons minimise, maximise, close at the right end; the DOM order (close first) is unchanged | The token moves the group, not the buttons, so they read close, minimise, maximise. |
| Segmented control, selected | `.segment-item.active` | also `.segment-item.segment-active` | That is the class `html_widgets.spl` emits. The runtime's pill selector still looks for `.active` there (bridge lane). |
| Primary button | class `.primary` that nothing emitted | a button node with `variant: primary` or `variant: danger` gets the class | No page could show the leading action. |

### 17.5 Production path and tools

- `app.ui.web.html.generate_css` served every theme as the compatibility sheet (about 290 KB of legacy paint and layout) followed by the package, with no adapter. The four configs are written against the adapter of `html_css.spl`, as section 6.1 assumes; under the compatibility sheet their wallpaper, bars and buttons came out wrong (capture `build/theme_css/shots/compat0`). The four ids now take the adapter path; every other theme is unchanged.
- The rc.71 interpreter cannot run the theme loader or the widget store (an array index write makes the array unreadable; `text + char` fails), and `app.cli.theme_sync` does not build natively because of `std.play.wm.mod`. Snapshots were produced by the three generator functions of `theme_sync.spl`, copied by script into an untracked native entry, and checked against the source files by `build/theme_css/verify_snapshots.js`.
- Edits to `src/os` and `src/app/browser` (the four ids resolving to themselves in the compositor, the SimpleOS bootstrap, the theme service and the browser theme) are on the local branch `work/rel100-theme-css-frozen-20261222`; those paths are frozen and need the owner's approval.

### 17.6 Second pass (2026-12-22, after viewing every real-pipeline page and strip)

| Item | Was | Now | Reason |
|---|---|---|---|
| Liquid shell and label plates | shell 0.72 (dark) / 0.56 (light); labels directly on it | shell 0.45 / 0.35; a label on the shell carries a plate, `--ui-label-plate` (`rgba(4,8,18,0.50)` / `rgba(255,255,255,0.34)`, transparent in glass); wells 0.60 / 0.70 so body text keeps the same total | The worst-case rule fixed the opacity under text, not between texts. With plates the bare liquid shell passes 55% (dark) and 65% (light) of the backdrop instead of 28% and 44%, at the same or higher contrast: labels on a plate measure 8.0:1 (dark) and 8.9:1 (light) from pixels over the worst backdrop. Cost: every label on a bar is a small capsule. Glass keeps its dense shell and has no plates. |
| Control fills on the shell | `--ui-control-background` white 0.07; hover `--app-surface-hover`; selected `--ui-accent-dim`; pressed `--ui-state-pressed` | liquid_dark: `--ui-control-background` `rgba(37,40,49,0.54)`, new `--ui-control-hover-background`, `--ui-control-selected-background`, `--ui-control-pressed-background` (each the old fill composed over the plate); glass: aliases of the old tokens | A translucent white fill on a thin shell cannot hold 4.5:1. The table rows for controls use these tokens. |
| Glass glare | on the pane background (window, panel, dialog) | on the title strip of a focused window, on dialog and sheet titles | It still crossed the reading area. |
| Liquid edge glow | on every surface | windows, panels, dialogs, sheets and the palette; bars and small popups keep the 1 px line | On a 40 px bar the glow read as a smudge. |
| Named icons | none | `.icon[data-icon]`: original line glyphs in the label colour (home, search, profile, settings, files, terminal, editor, browser) and a generic glyph for any other name | Tab bar and buttons showed letters. No `mask`: every label is `--ui-fg` in every state, so a glyph in that colour follows it. |
| Shadow room for a top-level layout box | padding 32 px with equal negative margin | 16 px (inside the page padding) | It widened the page by 14 px and made a horizontal scrollbar. |
| Scroll | no radius | clips with the radius of a well | A cut list had square corners. |
| Panel title | 12 px above and below | closer to its well; in liquid it is a plate | A dead band between title and content. |
| Serving rule | in `html.spl` only | `html_css.generate_theme_css`, used by `generate_css`, `build_modern_theme_css` and the modern preview | The preview still used the compatibility sheet. |
| Generator | untracked | `tools/theme-four-config/` (`--check` reproduces every committed file) | Committed CSS nobody can regenerate is a defect. |

Still weak, not fixed here:

- Field edges keep the 3:1 mid-grey on the bottom side. It can only become lighter if the worst-case backdrop rule is dropped for non-text edges.
- liquid_dark switch: the thumb changes from dark (on) to light (off), so it passes through grey for about 60 ms.
- The window-focus change (rim and shadow) is too subtle to read in a small strip.
- The window manager's own surfaces: 615 `wm-*` classes used by `wm.js` are styled only by the compatibility sheet (`doc/05_design/theme_pro_four_config_wm_legacy_only_classes.txt`). On the adapter path their insides have no layout: quality dashboard, launcher, dock stack, stage rail, widget gallery, snap layout, live activity, system HUD, quick settings. This is for the window manager lane.

### 17.7 Known limits found while rendering

- The worst-case rule of section 12 (white behind dark themes, black behind light ones) caps how much shows through: the liquid shell passes 32% (dark) and 44% (light) of the backdrop and cannot go lower without failing "control label, hover, on chrome".
- The wallpaper shows Chromium's gradient dither (neighbouring pixels differ by 1 to 2 levels) when magnified. It is not banding: there are no flat steps.
- A top-level layout box has inline `overflow: hidden`, which cut bar shadows in a straight line. The family file gives it padding with an equal negative margin so shadows have room.
- Glass still uses Nunito (RW-10).


### 17.8 Third pass (2026-12-22, after the library comparison and the real application)

Supersedes 17.6 and 17.7 where they differ.

| Item | Before | Now | Why |
|---|---|---|---|
| Plates | a fixed list of label classes | inside a translucent shell every text-bearing widget (text, label, heading, switch, checkbox, radio group, progress, and in liquid the status chip) has a plate; cleared inside wells and elevated surfaces; a plate is as wide as its text | A sweep of every text run over the worst backdrop found unplated labels, breadcrumbs and paragraphs on the thin liquid shell below 4.5:1. Text on the page canvas needs no plate: the canvas is the theme's own and opaque. |
| Liquid field fill | 0.55 / 0.55 | `rgba(4,8,18,0.66)` / `rgba(255,255,255,0.70)` | A field on the shell (a search bar on a toolbar) was 5.5:1 for text and 3.4:1 for the placeholder in liquid_dark. |
| Secondary text | `#b7c3d9` `#34425c` `#b4b8c2` `#3d424e` | `#c6d0e2` `#2b3850` `#c2c6cf` `#353a46`; liquid plates 0.56 / 0.46 | Status text and breadcrumbs on the shell were 3.2 to 4.3:1. |
| liquid_light primary | `#0a62d8`, hover `#1f72e4` | `#0858c8`, hover `#1466d8` | The top highlight of the button lowered the label to 4.2:1. |
| Glass dark | shell `rgba(20,22,27,0.76)`, well 0.46, control 7 % white, elevated `rgba(24,26,32,0.86)` | shell `rgba(30,33,41,0.84)`, well `rgba(8,9,12,0.42)`, control 10 % white with an 18 % edge, hover 16 %, elevated `rgba(34,37,46,0.92)` | Page, panel and control were nearly the same black. Three clear steps; the shell now passes 16 % of the backdrop. |
| Glass light on a pane | two hard-edged diagonal bands | a soft fall-off from the top edge, on title strips only | A shape with hard ends read as stray grey blocks on bars, dialogs and sheets. |
| Field edge | light edge with a 3:1 bottom line | one even edge in the 3:1 colour; focus is the stronger state | The bottom line read heavier than the other three sides. |
| Toggles | hover changed the border only; glass had no pressed state | hover halo (5 px, `--ui-toggle-halo`), pressed state with its own fill and a 7 px halo, in both families | Hover changed about 85 pixels; pressed looked like hovered in glass. Now 480 to 1460 pixels for hover and 580 to 1710 more for press. |
| Dialog scrim | opacity animation on the overlay; blur on the overlay in the full tier | the scrim is `::before` of the overlay and fades by opacity; the overlay never has opacity, a filter or a backdrop filter | Either makes the overlay the backdrop root, and the dialog blurred only the scrim. The full-screen blur also cost frames. |
| Entering animations | fill `both` | fill `backwards` | The end state is the element's own style; nothing stays in force after the end. |
| Buttons in a column | stretched to the column | natural width (minimum 96 px) from 720 px; dialog actions at the right, the last one painted primary | Full-width buttons in a wide panel. |
| Radio group | column | column with zero specificity | An application layout class can make it a row. |
| Native parts | system colours | `color-scheme` per theme (`--ui-color-scheme`), page scrollbar in theme colours | A white page scrollbar in liquid_dark. |
| Glyphs | 10 | 16 (adds help, info, empty, star, tag, layers); `.icon[data-icon]` works in any place | Text was used as icons in the gallery. |

Checks added: `contrast_sweep.js` (every text run from its computed colour over the real pixels, in a desktop scene,
on the canvas and framed in a window over the worst backdrop), `frames.js`, reduced-mode counts in the state check,
and five rows per theme in the contrast table and its spec (secondary text on the shell, a field on the shell).

Still weak:

- Liquid is a field of capsules where an application puts much text straight on a window frame. It is the price of a
  shell that passes 55 % (dark) and 65 % (light) of the desktop. An application that wants calm text puts it in a panel.
- Glass passes 16 % (dark) and 28 % (light): it reads as a frosted, nearly solid pane. A thinner glass needs plates too.
- liquid_dark switch: the thumb crosses grey for about 60 ms when it turns off.
- The first dialog of a fresh process took one long frame (50 to 83 ms) in the light themes under software rendering.
- Field edges are mid-grey on all four sides; lighter edges fail 3:1 over the worst backdrop.

### 17.9 Fourth pass (2026-12-22, after pass 3 was looked at)

Supersedes 17.8 where they differ.

| Item | Before | Now | Why |
|---|---|---|---|
| Liquid light labels | every label on a pill, shell `rgba(244,249,255,0.35)` | plain text on a calmer shell `rgba(244,249,255,0.58)`; plate transparent, its padding 0 (`--ui-label-plate-padding`, `--ui-text-plate-padding`); secondary text on the shell uses `--ui-dim-on-shell` (the foreground colour) | Many small pills behind single words looked busy. Things one can press keep their fill. The shell now passes 42 % of the desktop instead of 65 %. Liquid dark keeps the thin shell with plates. |
| Chip on the shell | plate in liquid | `--ui-chip-shell-*`: the plate in liquid dark, the status tint elsewhere | Follows the plate decision per theme. |
| Control edge | opaque 3:1 colour | translucent: `rgba(255,255,255,0.40)`, `rgba(10,20,40,0.50)`, `rgba(255,255,255,0.38)`, `rgba(17,19,24,0.50)` | The edge is drawn over the fill it is compared with, so it follows the backdrop and can be as light as 3:1 allows everywhere (about `#8b919c` on a white field instead of `#5c6a85`). |
| Toolbar | one row | wraps | In liquid the last button of a full toolbar was cut by the window body. |
| Title field | `flex: 0 100 200px` | `flex: 1 1 0; max-width: 200px` | The title lost a fraction of a pixel and showed an ellipsis. |

Check added to `contrast_sweep.js`: a control may not cross the inner edge of its window, nor be cut at the side by a
clipping box (reported as OUTSIDE; it fails on the scene before the toolbar fix).

### 17.10 Hover fixes after the state pass of the comparison (2026-12-22)

| Item | Before | Now | Why |
|---|---|---|---|
| Field hover (input, textarea, select, search, filter) | the edge kept its rest colour | the edge takes the secondary text colour (`--ui-dim`); fill and text unchanged; focus stays the accent ring | Hover changed 0 pixels in all four themes. |
| Items on a bar (menu bar, tab bar, workspace tabs, top menu, taskbar, rail) | a later rule of equal specificity reset the hover and pressed fill | hover `--ui-control-hover-background`, pressed `--ui-control-pressed-background`, named after that rule | In glass they showed no hover at all. |
| `--ui-row-hover` | liquid light `rgba(255,255,255,0.48)`, glass dark `rgba(255,255,255,0.07)` | `rgba(8,88,200,0.08)`, `rgba(255,255,255,0.12)` | White on a white well changed 6 levels at most: the hover of tabs, segments and rows existed and could not be seen. |

State check: a hover must change at least 40 pixels of the control by more than 24 levels in sum, for fields, tabs,
segments, pills, rows and bar items (it fails 22 times on the commit before). A submenu opened by the class `open`
has the same display, animation and paint as one opened by hover, and no animation under reduced motion.

### 17.11 Tab hover (2026-12-22, follow-up)

The comparison measured the hover of an unselected tab on the application's own surface: largest summed RGB change 19
(glass light), 36 (liquid light), 52 (liquid dark), 85 (glass dark) of 765. The state check had counted the same tab over
the worst backdrop of the contrast rule (black behind a light theme), where a white tint shows more than on the real
wallpaper, and so passed.

| Item | Before | Now |
|---|---|---|
| Hover of an unselected tab, segment or pill | `--ui-row-hover` | `--ui-tab-hover`: `rgba(255,255,255,0.14)`, `rgba(10,20,40,0.10)`, `rgba(255,255,255,0.18)`, `rgba(17,19,24,0.11)` (a neutral tint; the selected one keeps the accent fill and bold) |
| `--ui-row-hover`, glass light | `rgba(255,255,255,0.51)` | `rgba(17,19,24,0.08)` |
| State check | hover counted over the worst backdrop only | also on the page as the application shows it (the theme's wallpaper), for a tab on a card and a tab in a window; a tab must change by at least 45; a hovered tab must differ from the selected one |

Largest change now: 104 (liquid dark), 73 (liquid light), 124 (glass dark), 73 (glass light).

### 17.12 Disabled tabs (2026-12-22, follow-up)

The renderer marks a disabled tab with `aria-disabled="true"` on `.tab-item`, `.tab-bar-item` and `.ws-tab`. Such a
tab has the disabled look of a button (45 % opacity, no fill), the default cursor, and no hover or pressed state.
State check: opacity under 0.6, cursor `default`, and not one pixel changes on hover or press (12 failures before the rule).

### 17.13 Keyboard focus on toggles (2026-12-22, follow-up)

With the renderer's tab stops, a focused switch, checkbox or radio showed two marks: the theme ring on the track or box
and the browser's own outline around the whole row. The row now has a transparent outline (still painted under forced
colours); the ring on the mark is the one focus mark. State check: with page focus emulated, switch, checkbox, radio and
tab are focused as the keyboard does; each must show the ring and no second outline (12 failures before the rule).

### 17.14 Group items disabled by aria-disabled (2026-12-22, follow-up)

The renderer disables a segment, pill, rail icon, list row, context, palette, menu and submenu item and a radio option
with `aria-disabled="true"` and writes no class. They are dimmed to 45 % like the `.disabled` class rules and take no
pointer, so no hover or pressed state can show. An option of a disabled radio group and anything inside a disabled item
is dimmed once. A disabled menu item keeps its submenu closed. Difference to the class rules: those show the
`not-allowed` cursor; an item that takes no pointer shows the cursor of what is behind it.

### 17.15 After the state pass on the merge with the keyboard markup (2026-12-23, follow-up)

| Item | Before | Now |
|---|---|---|
| Disabled controls | each kind had its own rule; a disabled checkbox and switch still reacted to the pointer | one rule for every control marked by `.disabled`, `[disabled]` or `aria-disabled="true"`: no pointer, 45 % once. No hover or pressed state can show. |
| Pressed tab, segment, pill | `--ui-state-pressed`, which equalled the new hover tint in the light themes | `--ui-tab-pressed`: `rgba(0,0,0,0.30)`, `rgba(10,20,40,0.22)`, `rgba(0,0,0,0.34)`, `rgba(17,19,24,0.24)` |
| Focused field | accent border, a gap line and a second accent ring | one ring: the border in the ring colour and one more pixel of it outside (`--ui-field-focus-shadow`). In liquid dark the ring has a dark edge outside, because a bright desktop can make the thin shell light and the ring would fall to 2:1 against it. |

State check rows, all failing before: a disabled checkbox, switch, button, field, segment and row do not change under a
real pointer (moved on, then pressed); a pressed tab and segment differ from the hovered one by at least 45; a focused
field has exactly one accent line. Contrast table and spec: label of a pressed tab; the field ring against its fill, the
well and the shell.

### 17.16 Window-title typography in the snapshots (2026-12-23, follow-up)

The window manager and SimpleOS draw window titles from the font fields of the snapshot's material. The generator took
them from the base tokens (`--font-weight-normal`, `--font-size-base`), so the snapshots said weight 400 while the
package CSS makes `.wm-title` bold.

| Value | Package CSS, `.wm-title` (all four) | Snapshot before | Snapshot now |
|---|---|---|---|
| weight | 700 | 400 | 700 |
| size | 14 px | 14 | 14 |
| colour | `var(--ui-fg)` | `text_rgba` = `--ui-fg` | same |
| family | inherited `--font-main` (Nunito) | `--font-main` | same |
| line height | 20 px | no field | no field |
| letter spacing | normal | no field | no field |

The generator (`_material_from_css`) now reads weight and size from the last exact `.wm-title` rule of the composed
package CSS and falls back to the base tokens. It accepts a plain number only. The composed CSS is unchanged.
`verify_snapshots.js` and `snapshot_title_font.js` compare both and fail on the old files.

Not changed: aetheric, fluid and aqua declare `font-weight: var(--font-weight-bold)` (650 or 600) on `.wm-title`, and
their snapshots say 400 too. An existing assertion pins 400 for the default theme and other lanes hold baselines of those
themes, so they keep the base weight until that is decided.

### 17.17 Desktop chrome block in the snapshots (2026-12-23)

Design of the reader: `doc/05_design/ui/wm_chrome_from_theme_snapshot.md` (SimpleOS lane). `ThemeRenderSnapshot.chrome`
(`ThemeDesktopChrome`, 51 fields; 54 since 17.20) carries wallpaper layers, the focused and idle window surface, title strip, window
buttons, content well, top bar and dock. It is outside `material`; `material_sha256`, `source_manifest_sha256` and the
composed CSS do not change.

- **Source:** the exact `.wm-*` rules of the composed package CSS with `var()` resolved, never a size token by name
  (`.wm-window` is 26 px where `--radius-lg` is 20 px). Rules inside at-rules do not count; a comma inside `:is()` does
  not split a selector list.
- **Switch:** a package gets the block when its own `base.css` declares `--ui-solid-shell`. Only the four configs do.
  A dedicated token is better and waits until the CSS is no longer frozen; a manifest key would change the
  fingerprint written into the served CSS.
- **Code:** resolver `_desktop_chrome_from_css` in `theme_package.spl`; print code in `theme_sync.spl`; reference
  `tools/theme-four-config/chrome_model.js`; check and stand-in writer `snapshot_chrome.js`, also run by
  `verify_snapshots.js` (all 51 fields of the four, and no trace of the block in the other five files).
- **Wire:** `theme_render_snapshot_wire_v2_*`: the version 1 fields, then `semantic.*` and `chrome.*`. Version 1 is
  unchanged; it never carried the semantic colours.

What the block cannot say (listed by `node tools/theme-four-config/snapshot_chrome.js --notes`):

| Theme | Not in the block |
|---|---|
| liquid dark, liquid light | the sheen of a window (a gradient image on `.wm-window`); the highlight of the window buttons (a gradient image) |
| all four | glint and caustic lines (pseudo-elements); hover, pressed and focus states; the label plate under a title |
| liquid, focused window | Chromium draws a 1 px separator under the title strip in the colour `--ui-titlebar-focus-border`, through a rule of the structural sheet that is more specific than the package rule. The package rule says transparent, and the block carries 0. |

Chromium check of the scene (computed styles of the focused window, bar and dock in liquid light and glass dark):
radius, rim, fill, blur, shadows, title height and padding, button size and gap, bar and dock rect all equal the block.
Bar and dock are `border-box`: the bar is 40 / 36 px high, the dock 56 / 54 px (item 44, padding, 1 px border).
### 17.18 Liquid dark: a calmer shell with plain labels (2026-12-23, follow-up)

In the comparison picture every label of liquid dark sat on its own small dark plate, which looked patchy. Liquid dark
now does what liquid light does: a denser, evenly tinted shell that carries plain text.

| Token (liquid dark only) | Before | Now |
|---|---|---|
| `--app-surface` | `rgba(12,18,36,0.45)` | `rgba(12,18,36,0.70)` |
| `--ui-label-plate`, plate paddings | `rgba(4,8,18,0.56)`, `2px 10px`, `4px 12px` | transparent, `0px` |
| `--ui-dim-on-shell` | `--ui-dim` | `--ui-fg` (secondary text on the shell is 3.9:1 in `--ui-dim` over a white desktop) |
| `--ui-chip-shell-*` | the plate | the status tints |
| `--ui-field-focus-shadow` | ring plus a dark edge outside | the ring alone: it is 3:1 or more against the denser shell |

Only `config/themes/liquid_dark/base.css` changes. The family widget file is shared with liquid light, so the other
choice of the request, one continuous reading surface behind the content column, would have needed a rule in that file
and changed liquid light's CSS. The shell now passes 30 % of the desktop (it was 55 %); rim, glint, caustic and the
wells inside keep the liquid character.

Contrast, every text run of the scene, the two comparison pages and the three gallery pages framed in a window:
over a white desktop lowest 4.97, over black 7.05, on the theme's wallpaper 7.05; nothing under 4.5.

Composed CSS of liquid light, glass dark and glass light: byte-identical (sha256 before and after), and so are their
served CSS files and gallery pages. For that reason `config/themes/raw/liquid_glass/DESIGN.md`, the design note that
both liquid themes name as their source, is NOT regenerated here: it is part of both manifests, and its change would
alter the fingerprint in liquid light's served CSS. It is regenerated in 17.19, where liquid light changes anyway.

### 17.19 Last change to the liquid family before the comparison (2026-12-23, follow-up)

| Item | Before | Now | Why |
|---|---|---|---|
| Sheen of both liquid themes | three layers: corner pool, wide ellipse, faint accent pool in the lower right corner | the first two | Faint vertical streaks on the shell. Measured in the comparison's still: 103 of 890 columns below the table departed from their neighbours in liquid light (64 in liquid dark), 2 in the reference libraries. The cause was not the saturation of the backdrop filter (100 % to 180 % all gave about 100 columns) but the accent pool: 10 % of a colour over 180 px is about 20 levels, and CSS gradients are not dithered, so every level shows as a ring. Without it: 6 of 890 in light, 1 in dark. The caustic line and the edge glow at the bottom stay. |
| Heading on the shell | the plate geometry applied to it: radius 14 px and the width of the text, so its rule was a short line bent up at both ends | radius 0, full width of the column, 8 px above the rule | It looked like a mistake. The rule that fixes it doubles the class to outrank the plate rule. |
| `--ui-titlebar-focus-border` | the hairline colour in all four | transparent in liquid, the hairline in glass | The structural sheet draws the separator of a focused title strip in this colour with a rule that outranks the package rule; liquid's package rule says none. Focused and idle now agree, and the chrome block's 0 is what Chromium draws. |
| `raw/liquid_glass/DESIGN.md` | stale since 17.18 | regenerated | `gen_design.js --check` is clean. |

Glass dark and glass light: composed CSS, served CSS and gallery pages byte-identical.
State check rows added, failing before: the heading's rule in a window (liquid), and the same separator focused and idle.
Open, glass only, because glass is frozen: a heading on the glass shell has the 4 px plate radius on its rule and no
gap above it.

### 17.20 App glyphs for window managers without SVG (2026-12-23)

The window managers drew the first letter of an app label where the package CSS draws a glyph. A window manager in
the kernel cannot read SVG, so the glyphs are flattened once, by a tool, into polylines.

| Part | Where | Content |
|---|---|---|
| Table | `config/themes/app_glyphs.sdn` | the six glyphs and the label rules, for readers that are not Simple |
| Generated module | `common.ui.generated.theme_app_glyphs` | `theme_app_glyph_text(name)`, `theme_app_glyph_names()`, `theme_app_glyph_name_for_label(label)`, `THEME_APP_GLYPH_BOX_256` = 4096, `THEME_APP_GLYPH_DEFAULT` = generic |
| Parser, hand-written | `common.ui.theme_app_glyph` | `theme_app_glyph_parse(text)` and `theme_app_glyph(name)` give `ThemeAppGlyph(ok, points, counts)` |
| Per theme | `ThemeDesktopChrome` | `glyph_rgba`, `glyph_stroke_256` (384 = 1.5 px), `glyph_px` (16), after `dock_dot_running_rgba` |

- **Shapes are shared.** The six glyphs are the same drawing in all four configs; only the stroke colour differs.
  `glyphs.js` stops if that ever changes. Glyphs: files, terminal, editor, inspector, browser (the ones the round
  icons of title bar and dock use) and generic.
- **Text of a glyph:** polylines separated by `;`, points separated by one space, a point is `x,y`, whole numbers in
  1/256 px of the 16 px box (0 to 4096). A closed shape repeats its first point. The parser reads bytes, makes no
  text pieces, sizes its lists once, and refuses anything else with `ok = false` and empty lists: other characters,
  a trailing separator, a polyline of one point, more than four digits, more than 64 polylines or 1024 points.
  `points` is flat (x0, y0, x1, y1, ...), `counts` has the number of points of each polyline. No nested lists.
- **Unknown name:** `theme_app_glyph` gives the default glyph. **No rule for a label:**
  `theme_app_glyph_name_for_label` gives "", and the first letter stays, as in the package CSS.
- **Label rules:** the CSS matches a part of the label without regard to case, and a later rule wins. The list is in
  the opposite order, so that the first match gives the same glyph: brows, web: browser; inspect, setting: inspector;
  edit, note: editor; term, shell: terminal; file, finder: files.
- **Stroke:** round caps and joins in every glyph. Colour and width are read from the `--ui-glyph-files` token of the
  theme's `base.css`, the size from `background-size` of the round icon rule. The glyph is centred in its tile
  (`title_icon_px` 20, `dock_icon_px` 26). `glyph_px` 0 means no glyphs.
- **Wire:** the three fields are the last lines of the `chrome.*` part of version 2. Nothing read version 2 before
  this change, so the version number stays.
- **No SVG parser in Simple.** The Simple generator prints three numbers per theme and nothing of the shapes; the
  module of shapes is written by `glyphs.js`, and `glyphs.js --check` (also run by `verify_snapshots.js`) fails when
  the tokens in `base.css` and the two files differ.

Flattening, measured by `tools/theme-four-config/test_glyphs.js` in Chromium (Electron 42.5.0), table against
original SVG, largest difference of any pixel in levels of 255:

| Segments per quarter turn / per cubic curve | 16 px | 20 px | 40 px |
|---|---|---|---|
| 4 / 8 | 20.6 | 34.8 | 68.6 |
| 8 / 16 | 4.9 | 7.0 | 18.4 |
| 16 / 32 (chosen) | 1.7 | 4.9 | 5.0 |

- These are area figures: each drawing is made 16 times larger and averaged down, 256 samples per pixel. With the
  chosen counts the table is as near to the original as Chromium's two ways of drawing the original are to each
  other (a `rect` or `circle` element against the same outline as a path: up to 4.7).
- Drawn directly at 16, 20 and 40 px the largest difference is 64 levels, and it does not fall with finer
  flattening (the same with 64 segments). Chromium's antialiasing works in steps of 32 levels there, and its two
  ways of drawing the original differ by up to 92 levels. So the direct figure does not measure the table.
- At the largest radius (5.5 px) a chord of the chosen flattening is 0.007 px from the arc.
- The same test checks the label rules: 16 labels, among them four that match two rules and two that match none,
  get in all four configs the glyph that Chromium computes from the package CSS.

Not done: the other ten glyphs of the packages (home, search, profile, settings as its own name, help, info, empty,
star, tag, layers); one name in `glyphs.js` adds one.

Native runs (rc.71, Windows): `theme_app_glyph_spec.spl` alone, 13 examples ok, 0 failed; the generator writes all
nine snapshot files byte-identical to the committed ones, with the three fields. Not run natively yet: wire
version 2 with the three fields (`theme_package_wire_chrome_spec.spl`).

### 17.21 Outline and text-only buttons (design only, 2026-12-23)

The comparison found that our library has no outline and no text-only button, which every reference library has.
This section is the design. No CSS changes while the themes are being judged.

**Names**

| Variant | Markup | Use |
|---|---|---|
| Outline | `.widget-button[data-variant="outline"]`, class `.outline` | second action beside a primary button |
| Text-only | `.widget-button[data-variant="text"]`, class `.text` | least important action: cancel in a row of three, an action inside a table row |

- The existing forms stay: plain (filled control), `primary`, `danger`.
- One name per variant. "Ghost" and "link" are not accepted as second names; a text-only button is not a link and
  is never underlined.
- Shape, height, padding, font size and focus ring are those of the plain button in the same config (pill in
  liquid, 6 px in glass). Only fill, edge and shadow differ, so a row of mixed variants keeps one baseline.

**States, the same in all four configs**

| State | Outline | Text-only |
|---|---|---|
| Rest | no fill, no highlight image, no shadow; 1 px edge `--ui-border-control`; label `--ui-fg`, weight 600 | no fill, no edge, no shadow; label `--ui-fg`, weight 600 |
| Hover | fill `--ui-row-hover`; edge and label unchanged | fill `--ui-row-hover` |
| Pressed | fill `--ui-control-pressed-background`; no movement and no scale | the same |
| Keyboard focus | the standard ring `--ui-focus-ring-shadow`, one mark only | the same |
| Disabled | `--ui-disabled-opacity`, no pointer, no hover, as every other control | the same |
| Reduced motion | colour changes only, no transition longer than `--motion-fast` | the same |
| High contrast (`forced-colors`) | edge `ButtonText`, label `ButtonText` | label `ButtonText`, edge `ButtonText` so that it can still be told from text |

- A danger form of either variant is not part of this design. A destructive action keeps the filled danger button.
- The label is the foreground colour, not the accent. On the thin shells the accent is not proven to reach 4.5:1 over the
  worst backdrop in every config, and the selected state of tabs already owns the accent.
- New tokens only if a value differs between configs: `--ui-button-outline-border` and `--ui-button-quiet-hover`
  start as aliases of the two tokens above, so that liquid light and dark can share the family file.

**Contrast, by the worst-backdrop rule of section 12** (white behind the dark configs, black behind the light ones)

| What | Need | Where it must hold |
|---|---|---|
| Label at rest, hover and pressed | 4.5:1 | on shell, on well and on elevated; pressed is the hardest case because the fill darkens or lightens under the label |
| Outline edge against the surface beside it | 3:1 | on shell, well and elevated; the field edge uses the same token and passes today |
| Text-only button at rest | none for a boundary | it has none; it must sit in a row with another button or carry an icon, so that it is not taken for plain text |
| Hover against rest | visible: largest change of a pixel at least 45 of 765, the rule of the tab hover | over the worst backdrop and over the real wallpaper |
| Pressed against hover | different picture | as for the other controls |
| Focus ring | 3:1 against both neighbours | unchanged, the shared ring |

No figure is claimed here. The rows are measured when the CSS is written; a row that fails changes the token, not
the need.

**Work when the freeze ends, tests first**

1. State check: rows for rest, hover, pressed, focus, disabled of both variants in all four configs, failing first.
2. Contrast rows in `contrast.js` and pins in `theme_four_config_spec.spl`.
3. Template and tokens; liquid light and dark differ by tokens only.
4. Gallery page: both variants beside plain and primary, enabled and disabled; markup through `data-variant`.
5. Contrast sweep over all pages, then the comparison lane's pass.

Not touched: `material`, the snapshots' hashes and the chrome block. The window manager draws no such buttons.

### 17.22 Beauty review of 2026-12-23: what changed and why

17.21 is built. Three of its rows changed against the design, each because a measured row failed:
`--ui-button-outline-border` and `--ui-button-quiet-hover` have own values instead of aliases (edge on the bare
shell was 2.4 to 2.8:1, text-button hover below 45 of 765), and pressed uses `--ui-button-quiet-pressed`, because
in glass light the common pressed tint equals the hover tint. A pressed outline button takes the label colour on
its edge; a pressed text-only button shows the outline edge.

| Topic | Rule now | Check |
|---|---|---|
| Switch | "off" is never the stronger picture: thumb against track is at most 1.25 times that of "on"; light off tracks are light with a 3:1 edge and an edged thumb | `theme_beauty_check.js` |
| Disabled | no box around a disabled toggle and its label; field and button keep an edge of 1.4 to 3:1 | same |
| Pressed | every control names `:hover:active`; pressed differs from hover by at least 30 of 765 with the real pointer over the theme's own wallpaper (`--ui-chrome-pressed`, `--ui-selected-pressed`, `--ui-row-pressed`, `--ui-tab-pressed`) | same |
| Selected tab | workspace tabs and bar tabs show their selected fill (a later rule of equal weight had reset it) | same, pressed rows |
| Focus ring | complete in its first frame (`--ui-focus-transition` leaves box-shadow out) | same |
| Press | liquid answers in 80 ms (was a 200 ms spring); the spring stays on release | same |
| Exits | `--motion-exit` is 46 % opaque after 60 % of its time (was 77 % liquid, 84 % glass) | same |
| Openings | window, dialog and liquid toast: opacity has its own keyframe (30 % liquid, 60 % glass), the transform runs the whole time | same |
| Open card | a card on the wallpaper outside any shell has `--ui-card-open-rim` and `--ui-card-open-well`; they differ in glass dark only (edge 2.5:1 against the gallery wallpaper) | same |
| Liquid material | button highlight without the 1 px top line; no accent line on context menu and toast; calmer `--ui-caustic` | pictures |
| Toast | status bar and timer inset from the corner; the timer is neutral | pictures |
| Tab pill | liquid: leading edge 220 ms ease-out, trailing edge the 450 ms spring; glass unchanged | `electron_bridge_dom_motion_test.js` |

`motion_runtime.js` holds the same curves and durations as the CSS (driven mode); its test pins them.

Round 4 took back two steps of round 1 after the motion judgement: the toggle halo is 5 px on hover and 7 px pressed again
(the 3 px halo read as feedback that vanishes), and a hovered off switch keeps its own edge, so the edge changes only with the
track. A pressed tab in the dark configs darkens like a pressed button. Items on a bar (menu bar, top menu, dock, rail) have
`--ui-bar-hover-background`, the hover fill from before the plain button got a stronger one in the light configs.

**A capture fault that looked like a design fault.** In the judging of rounds 2 and 3 the switch lost points for a hover halo that
"pops off" 33 ms after the click. It never did. The comparison harness takes its motion strips in a shown window; while it
plays the page in slow motion, the machine's real pointer can end the hover, and the halo is then missing from the later
frames. Measured: strips of round 1 (3 px halo) show the halo at 33 and 150 ms, strips of round 4 (5 px halo) taken the same
way show none, and a replay of the harness's own steps in a hidden window gives a hovered switch and a 5 px halo at every
time, for the old and the new CSS. Motion strips for judging are therefore taken in a hidden window (same steps, same clock),
and the tab indicator is frozen at the click: it runs in real time and can be over before the first frame on a busy machine.
The smaller halo of round 1 was a weaker cue, but it was not the cause of that criticism.

Not changed, by decision: the dark thumb of the liquid dark "on" switch (a variant picture exists), the glass light
shell, pill fields beside the 14 px textarea, the side of the switch label.

New CSS forms for the renderers: a keyframe at a percentage that names only some properties; two state
pseudo-classes on one compound (`:hover:active`), also before `::before`; `justify-self: start`.

### 17.23 Round 5: the faults of the first scoring on the locked sheet

Both scorers' fault lists were merged and every claim checked against pixels before a change. Rows L1, L12, L18 and L19 of
section 10 and four rows of 17.22 (openings, tab pill, pressed tab, toast timer) are replaced by this table.

| Topic | Before | Now | Check |
|---|---|---|---|
| Pressed tab, dark configs | `rgba(0,0,0,0.30)` / `rgba(0,0,0,0.34)`: darker than the tray, read as "at rest" | a weaker tint than hover (`rgba(132,144,168,0.11)`, `rgba(255,255,255,0.045)`) with the control edge (`--ui-tab-pressed-border`); never darker than rest | `theme_beauty_check.js`, state check (pressed against hover at least 30 of 765) |
| Tab hover and press, light configs | neutral grey | the accent as a tint: liquid light `rgba(8,88,200,0.10)` / `0.22`, glass light `rgba(68,80,208,0.14)` / `0.31` | contrast rows, state check |
| Window and dialog opening | opacity 0 to 1 with an own keyframe; text behind showed through the text at 16 to 33 ms | no opacity: opaque from the first frame, only the transform moves (two-frame keyframes again) | `theme_beauty_check.js`, runtime test |
| Tab pill, liquid | leading edge 220 ms ease-out, trailing edge the 450 ms spring; the trailing edge stood in the old label up to 150 ms | leading edge 150 ms ease-out, trailing edge the 200 ms press spring; the pill is up to 31 px wider at 16 to 33 ms and past the old label at 67 ms | runtime test |
| Switch colours, liquid | 220 ms | 120 ms, so knob and track are not grey on grey for several frames | pictures |
| Toast time bar | `width` 100 % to 0 %, left end inset, right end in the corner | inset alike at both ends, `transform: scaleX()` from the left end | `theme_beauty_check.js`, runtime test |
| Command bar inside a surface | own side padding and transparent border: first control 4 to 5 px right of the content beside it | no side padding or border; a tray in a bar is centred on the line of the buttons | `theme_beauty_check.js` |
| Button label | plain 700, outline and text 600 | 600; the primary button alone 700 | same |
| Segmented control | 36 / 34 px beside buttons of 34 / 32 px | 34 / 32 px (segment 26 / 24 px high) | same |
| Select arrow | two filled triangles | two strokes of a 5 px box each, the weight of the other icons | pictures |
| Minimise and close | font glyphs, centre 3 px (liquid) and 2 px (glass) under the centre of the button | drawn like maximise (`--ui-minimize-glyph`, `--ui-close-glyph`, `--ui-close-glyph-on-error`), centred by their own size: offsets 0 and 0.5 px | `theme_beauty_check.js`; measured at 4x |
| Inactive window | title as strong as the active one, selections in the accent | title weight 500 (glass also the dim colour; liquid keeps the full colour, the dim one fails 4.5:1 on its clear shell), selection in the neutral row tint | same |
| Liquid dark well | `rgba(4,8,18,0.60)` | `rgba(4,8,18,0.46)`: the drop shows through; all contrast rows hold | `contrast.js` |
| Glass dark floating surfaces | `rgba(34,37,46,0.92)`, the tone of a window | `rgba(41,45,56,0.94)`; lighter failed "body text on selected item" (7:1) | `contrast.js` |
| Glass light active window | shadow level 3 | a 1 px ring `rgba(17,19,24,0.30)` and `0 18px 40px rgba(17,19,24,0.24)` | pictures; frame intervals unchanged |
| Glass window content | 6 px under the title bar | 10 px | pictures |
| Pressed plain button, dark configs | strong neutral edge on a dark fill, read as a text field | selection edge (`--ui-control-pressed-border`) | `theme_beauty_check.js` |

Rule written down instead of a change, glass dark: lines and marks (focus ring, selected-row bar, checked radio, links) use
the light accent `#9ba8ff` (`--ui-accent`); fills that carry a white symbol (primary button, checked box, switch track) use the deep accent
`#4f5bd5` (`--ui-accent-cta`). A white symbol on the light accent would be 2.1:1 and the deep accent as a thin line on the dark shell 2.9:1.

**Glass does not move under the pointer, on purpose.** Liquid is a soft body: a held title button shrinks to 94 %, a button
to 96 %, a toggle mark to 92 %, a dock item rises 2 px on hover and settles when held. Glass is a rigid pane with a cut
edge, and a pane neither dents nor lifts: no control of the glass family has a transform on hover or on press (plain,
primary, outline and text buttons, title buttons, dock items, tabs, segments, toggles; the generated glass file holds no
such declaration). Glass answers with fill and edge in the first frame instead, and the state check holds every pressed
state at least 30 of 765 from its hover state over the real wallpaper. What moves in glass is only what changes place: the
switch knob and the tab indicator slide rigidly in 160 ms, and a window, dialog or toast arrives by 6 to 8 px. A 1 px
"push" of a pressed button was considered and left out: it would be the one deformation in a family whose identity is that
it has none, and at 1 px it reads as a rendering jitter more than as an answer.

Frame intervals of the desktop scene, three runs each, before and after (software raster on the measuring host, so an upper
bound): idle, window drag and dialog opening have a median of 17.6 to 17.8 ms and a 95th percentile of 18.1 to 18.8 ms in all
four configs on both sides; the dialog opening misses 0 to 1 display interval before and after.

After the second scoring (both scorers at 94.5 or more for each config) the small faults that pixels confirmed were fixed:

| Topic | Before | Now |
|---|---|---|
| Inactive window, document name | full text colour, stronger than the muted title (glass) | the title's muted colour |
| Secondary text on the liquid shell | the text colour itself | `--ui-dim-on-shell` `#dde4f1` / `#1c2740`: the strongest step the clear shell carries at 4.5:1 over white, black and wallpaper |
| Tool row under a title bar | 3 to 4 px to the first control, 9 to 10 px below it | 6 px body padding: 9 to 10 px above and below |
| Outline and text button, glass light | neutral hover and press | accent tint `rgba(68,80,208,0.21)` / `0.36` |
| Pressed plain button, dark configs | the common dark pressed fill, read as a text field | `--ui-button-pressed-background`, between rest and hover, with the selection edge; bar items and toggles keep the common fill |
| Liquid menu | opacity 0 to 1 in 200 ms: its text over the page's lines at 33 ms | no opacity, scale only; glass keeps its 90 ms fade |
| Liquid dark | well 0.46, floating surfaces `rgba(10,15,30,0.82)` | well 0.40, floating surfaces `rgba(20,27,48,0.84)` |

Tabs and view switch are two controls, on purpose. `.widget-tabs` names sections of a page and is underlined in glass;
`.widget-segmented-control` switches the view of one content and is a tray in both families. In liquid both are trays,
because a pill is that family's selection mark everywhere.

Struck after a check: "the tray sits lower than Share and Publish" (tray and both buttons measure the same top and bottom
in all four configs); "a file name is cut at the pane edge without ellipsis" (the cell is as wide as its text, the name runs
under the window in front); "no focus mark on the selected tab" (the picture page had set a class the themes do not use; a
row of `theme_beauty_check.js` now holds the ring).

**Gate G5: scales, a loud wallpaper, long strings, the opaque fallback.** Text contrast measured on the pictures, lowest run
per config (liquid dark, liquid light, glass dark, glass light; need 4.5): loud generated wallpaper 6.38, 5.01, 5.54, 5.26;
long strings over the worst backdrop 4.97, 4.69, 5.54, 4.84; opaque fallback 9.93, 5.68, 5.54, 6.36. Three faults were fixed:
a long toast wraps at 480 px, a long context-menu entry ends with an ellipsis in a menu of at most 360 px, and in the opaque
fallback a bar inside a surface has no fill of its own.

Thin edges at fractional scales. A rounded 1 px edge is drawn anti-aliased, and above 1 and below 1.5 device pixels per px the
sides that fall between device pixels are spread over two of them. Measured in a real window on every side of an unchecked box
and a text field, weakest side against the surface outside it: 1.80 to 2.06:1 at 1.1, 1.25 and 1.33, against 2.90 to 3.23:1 at
1, 1.5, 1.75, 1.9 and 2. The four configs therefore have a second edge value, `--ui-border-control-fractional`
(`rgba(255,255,255,0.57)`, `rgba(10,20,40,0.77)`, `rgba(255,255,255,0.60)`, `rgba(17,19,24,0.85)`: the weakest that holds
3:1 on every side, 3.03 to 3.13 at 1.25), taken by `--ui-border-control` inside
`@media (min-resolution: 1.01dppx) and (max-resolution: 1.49dppx)`. At 1, 1.5 and 2 the query does not match and the pictures of
the desktop scene are the same pixel for pixel. A renderer that does not know the resolution feature drops the block; the
chrome model for the snapshots skips rules inside `@media`. `theme_edge_scale_check.js <scale>` holds both sides. An offscreen
Electron page reports a device pixel ratio of 1 at every scale, so this check uses a real hidden window.
Rendered glyph strokes do not lose at these scales: the strongest stroke level of each text run against its background rises
from 1 to 1.25 to 1.5 in all four configs (small text, weakest run: 3.19, 4.13, 4.38 in liquid dark; 3.02, 3.36, 3.33 in glass
dark; light configs 3.86 to 6.48).

New CSS forms for the renderers in round 5: `transform: scaleX()` with `transform-origin: 0% 50%` in a keyframe; a
`@media` with `min-resolution` and `max-resolution` in dppx (may be dropped whole); `linear-gradient` with four colour stops at 45deg and 135deg as a drawn stroke (select arrow, close glyph); `align-self:
center` on a child of a bar. The keyframe with a property subset is now used by the liquid toast only.

### 17.24 Sheen, glint and caustic in the chrome block (2026-12-23)

`ThemeChromeSurface` gets three lists: `sheen` (the image on the surface), `glint` (the line at the top edge) and
`caustic` (the line at the bottom edge). They are read from the rules, not from the tokens by name:

- `sheen` from `background-image` of the surface; for glass, which lights only the title strip of the focused window,
  from `.wm-window.focused > .wm-titlebar`, as a strip without its separator line;
- `glint` from `::before` and `caustic` from `::after`, with their insets, height, `background-size` and opacity;
- the state rules count: an idle window has no sheen and half the glint, bars have the line without the glow.
- `button.sheen` carries the highlight of the window buttons by the same rule.

Each list is flat, `[i64]`, one record per layer, topmost first; the record is described at the class. A layer whose
stops are all transparent (the glow of glass) is left out, and so is one the record cannot say;
`snapshot_chrome.js --notes` names those. `theme_light_layers_count` checks a list and gives its number of layers, or
-1; a reader draws nothing for -1. Wire version 2 carries one line per list and refuses a broken one. Version 2 is not
in a release yet, so it grows in place; version 1 is unchanged.

Not touched: the package CSS, `material`, both hashes, and the five themes without a chrome block.

### 17.25 Pointer states in the chrome block (2026-12-23)

`ThemeDesktopChrome` gets 28 fields for a hovered and a pressed window button and dock item: overlay colours of the
buttons, the glyph colour of a hovered close button, fill and border of dock items (normal and active), scale and lift,
the shadow of a hovered active dock item, and duration and curve of the change, separately for colour and movement.

- "Pressed" is hovered and pressed together. Without the pointer on it neither part is shown pressed.
- A button's state colour is the `::before` layer over the resting button, inside its border, not a new fill.
- In a state several rules match one element. The value is the one CSS picks: `!important`, then specificity, then
  order. The generator matches the selectors against the element with its ancestors and states; which selectors it
  knows is said at the code (`theme_package.spl`, and `cascade()` in `chrome_model.js`, the reference).
- Rules inside `@media` and the reduced-motion variants (`data-wm-motion`) are not recorded. A reader that honours
  reduced motion leaves out scale and lift itself.
- `snapshot_chrome.js --notes` names what the fields cannot say: other transforms, or a part whose duration or curve
  differs from the recorded one.

The generated snapshots carry these fields, written once from the frozen package CSS. The glyph of a title button may be
drawn as gradients instead of a letter; its colour is then the first stop that is not transparent.

### 17.26 Thinner shadows and calmer effects (2026-12-24)

Two independent design reviews compared the four configs with current products. Where this section and an earlier one
differ, this section and `tokens.js` hold.

| Subject | Change | Reason |
|---|---|---|
| `--ui-shadow-1..4` | One contact shadow and one soft layer with negative spread; about half the blur of section 5.5 | A wide soft shadow under every surface reads as dated and as grey dirt on light wallpapers |
| `--ui-rim-strong` (dark) | 0.24 to 0.28 in liquid, 0.18 to 0.26 in glass | In the dark the one-pixel rim, not the shadow, separates two windows |
| `--ui-menu-surface` (new) | Liquid menus and palettes at 0.94 | Page lines showed through the menu text |
| Shell fill, backdrop saturation | Liquid 0.70 to 0.74 and 0.58 to 0.66, glass light 0.72 to 0.78; liquid saturation 160 % | Labels on the shell stay calm over a loud wallpaper |
| `--ui-button-border` (new), `--ui-button-pressed-border` | The filled secondary button has an edge of 3:1 against its own fill in rest, hover and press; pressed it is an accent edge in the dark configs | The edge was measured only against the well |
| `--ui-rim` in liquid dark, `--ui-row-hover` in liquid light | 0.18 and 0.12 | Inactive windows and hovered rows were hard to see |
| `--ui-cta-border` (new) | Glass dark only | The primary fill is under 3:1 on the graphite shell |
| `--ui-disabled-opacity` | 0.55 in dark, 0.62 in light, now read by every disabled rule | Disabled labels were hard to read |
| Scrim in light configs | 0.30 and 0.32 | The dialog did not stand out enough |
| Glint, caustic, sheen, thumb highlight | Weaker | Less shine on work surfaces |
| Table and panel heads in glass | Weight 600, 0.4 px tracking | Small capitals looked heavy |
| Exits | The scrim leaves with its dialog; menus, palettes and submenus fade and take no clicks while closing | They vanished in one frame |
| Liquid switch | Settles in 320 ms (was 450) | A toggle must not lag behind the pointer |
| Liquid window, dialog, toast, check mark | Shorter travel, same springs | The start position was seen as a jump |
| Primary button ring (L10), glare sweep (G10) | Removed | Nothing ever triggered them |

Not taken over from the reviews: another font for glass, a denser layout, stagger on lists that do not enter.

`tools/electron-live-bitmap/theme_state_pairs_check.js` measures gates G2 and G4 on pixels: 19 control kinds with their compound states (selected, error, disabled, focus), a focus mark of 3:1 on each, and every two states of a kind different, without exceptions. For that a chosen item and a field with an error answer the pointer with `--ui-hover-layer`, a layer of 7 % over the fill they have. The pressed edge of the liquid themes needs a margin in its value, because the press scales the button and thins the 1 px line on screen (measured 3.8:1 dark, 3.5:1 light).
