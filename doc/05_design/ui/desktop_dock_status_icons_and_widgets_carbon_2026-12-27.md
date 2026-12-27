# Carbon Desktop Shell Upgrade & Single-Source Showcase Reuse: Floating Studio Dock, Top-Right Status Icons, Desktop Running Widgets & Example Unification

- **Date:** 2026-12-27
- **Status:** Design Ready for Wave 6 Implementation (`W6-1`, `W6-2`)
- **Target Branch:** `ormastes/simple` `release/1.0.0` (lane `work/rel100-taskbar-dock-and-desktop-widgets`)
- **Canonical Default Theme:** **`liquid_light`** (*Crystal Daylight*) whenever no theme is explicitly specified (`config/themes/theme.sdn:1`, `src/lib/nogc_sync_mut/ui/theme_package.spl:97`, `tools/theme-four-config/showcase_shell.js:12`, `tools/electron-shell/simple_ide_gui_app.js:133`)
- **Normative Guides:** `doc/07_guide/ui/gui_guide.md`, `doc/07_guide/ui/icon_guide.md`
- **Related Designs & Plans:** `doc/05_design/ui/wm_chrome_from_theme_snapshot.md`, `doc/03_plan/ui/web_gui_theme_carbon_plan_2026-12-26.md`

---

## 1. Executive Summary & Problem Statement

The Simple Web, Electron, and Host Window Manager shell (`src/app/ui.web/`, `tools/theme-four-config/`, `tools/electron-live-bitmap/`, `tools/electron-shell/`, `src/lib/common/ui/window_scene.spl`) has four concrete desktop-craft and architecture gaps against top studio desktop standards (`gui_guide.md` §7, `icon_guide.md` §7):

1. **Undersized Pill Taskbar Instead of an Executive Floating Dock:** `#wm-taskbar` previously defaulted to `44px` horizontal pill items with `26px` micro-icons (`18px` glyphs), inline text labels, no visual divider between pinned launchers and running windows, and a `58px` bottom viewport reservation.
2. **Verbose Plain-Text Buttons in the Top-Right Menu Bar:** `.wm-top-menu-right` rendered five wide text buttons (`"Wi-Fi"`, `"Battery 96%"`, `"Focus off"`, `"Notifications"`, `"09:41"`), consuming `~365px` of menu-bar width instead of crisp `16x16` monochrome vector status glyphs and a tabular-nums clock.
3. **Static Toy Desktop Widgets & Top-Bar Overlap:** `.wm-desktop-widgets` rendered static demo placeholders (`Local`, `Motion`, `Workspace`) at `--ui-desktop-widget-top: 18px` (colliding with the `8px + 40px = 48px` `.wm-top-menu-bar`) instead of live **Background Tasks** and **System Telemetry** glass cards.
4. **Example-vs-Showcase HTML/CSS/JS Drift ("Reuse, Do Not Rewrite"):** Widget and `.ui.sdn` example runners (`tools/electron-live-bitmap/theme_gallery_*.js`, `theme_beauty_check.js`, `tools/electron-shell/*.html`, single-app `bridge.js` mounts) rebuilt ad-hoc bare `<div id="app">` HTML, duplicated regex `adapterCss()`/`packageCss()` readers, mixed in ~290 KB of legacy fallback CSS, omitted `@font-face` (`Nunito` / `Noto Sans Mono`), and skipped `src/app/ui.electron/motion_runtime.js` instead of reusing the Theme Showcase desktop shell directly.

This specification defines:
- Cohesive visual, geometric, token, and accessibility contracts across all four generated theme configs (**`liquid_light` [default]**, `liquid_dark`, `glass_light`, `glass_dark`) for the **Floating Studio Dock** (`W6-1`), **Top-Right Vector Status Icons** (`W6-1`), and **Desktop Running Widgets** (`W6-1`).
- **Single-Source Showcase Shell Reuse** (`tools/theme-four-config/showcase_shell.js`, `W6-2`), backed directly by `compose.js` `fullCss()` and `src/app/ui.electron/motion_runtime.js`, eliminating parallel HTML/CSS/JS rewrites across every Electron widget/SDN example and verification harness.
- Cross-backend parity from Web/Electron CSS through `src/app/ui.web/html_css.spl` to Pure-Simple `Engine2D` (`window_scene.spl`) and SimpleOS QEMU framebuffer WM (`desktop_chrome.spl`), gated by the 20+10 Carbon (`Model: "pro"`) audit rubrics.

---

## 2. Default Theme Policy (`liquid_light`) & Z-Plane Hierarchy

### 2.1 System-Wide Default Theme: `liquid_light`

Unless a caller, `.ui.sdn` manifest, CLI `--theme` flag, or `?theme=` URL query explicitly selects another theme ID, every renderer, generator, showcase, and Electron shell MUST resolve to **`liquid_light`** (*Crystal Daylight*):

| Layer | Authority File | Canonical Default |
|---|---|---|
| Theme Registry SDN | `config/themes/theme.sdn:1` | `default_theme: liquid_light` |
| Simple Theme Package Loader | `src/lib/nogc_sync_mut/ui/theme_package.spl:97` | Fallback `"liquid_light"` |
| Shared Showcase & Example Shell | `tools/theme-four-config/showcase_shell.js:12` | `DEFAULT_THEME = "liquid_light"` |
| Electron IDE App Launcher | `tools/electron-shell/simple_ide_gui_app.js:133` | `DEFAULT_THEME = argValue("--theme", "liquid_light")` |
| Remaining Legacy Fallbacks (Cleaned in `W6-2`) | `simple_ide_gui_shell.html:2,901,951`, `simple_ide_gui_app.js:490`, `studio_chrome_v2.spl:149` | Migrate remaining `"fluid_dark"` / `"liquid_dark"` fallbacks to `"liquid_light"` |

### 2.2 Z-Plane & Golden Material Layering Invariants (`gui_guide.md` §2)

```mermaid
flowchart TD
    Root[":root data-wm-theme='liquid_light' data-wm-taskbar-style='dock'"]
    Wallpaper["#wm-desktop Wallpaper & Veil (z-index: 0, 0 blur)"]
    Widgets[".wm-desktop-widgets: Tasks & Telemetry (z-index: 12, top: 60px/56px, 1 blur pass)"]
    Windows[".wm-window Shell + Opaque --app-content-well (z-index: 20..100+, 0px interior well blur)"]
    Dock["#wm-taskbar Floating Studio Dock (z-index: 12100, bottom: 16px/12px, 56px/44px/26px)"]
    TopBar[".wm-top-menu-bar + 16x16 Vector Status Tray (z-index: 12200, top: 8px)"]
    Popups[".wm-taskbar-tooltip / .wm-taskbar-preview / Control Center (z-index: 12220)"]

    Root --> Wallpaper
    Wallpaper --> Widgets
    Widgets --> Windows
    Windows --> Dock
    Dock --> TopBar
    TopBar --> Popups
```

- **Max 1 Backdrop Blur Pass per Pixel:** `.wm-top-menu-bar`, `#wm-taskbar`, `.wm-taskbar-tooltip`, and `.wm-desktop-widget` are peripheral chrome surfaces over `#wm-desktop`. Primary reading wells (`.wm-window > .wm-body`, `--app-content-well`) remain `>= 97–100%` opaque with `0px` backdrop blur in `Engine2D` (and `--ui-well-layer` in four-config CSS).
- **Zero Vertical Collisions at Rest:**
  - `--ui-desktop-widget-top` moves from `18px` to **`60px`** (`liquid_*`: `8px` top + `40px` bar + `12px` gap) and **`56px`** (`glass_*`: `8px` top + `36px` bar + `12px` gap).
  - `--ui-taskbar-reserved-height` tracks taskbar mode (**`88px`** in `dock`, **`68px`** in `compact`, **`72px`** in `icon-text`), protecting `.wm-window.maximized` and `.wm-desktop-items` from Dock overlap.

---

## 3. Upgrade 1 — Default Bigger Floating Studio Dock & Configurable Modes (`W6-1`)

### 3.1 Root Attribute & CSS Custom Property Contract

`wm_root_data_attrs(theme)` (`src/app/ui.web/html.spl`), `_preview_wm_root_data_attrs(theme)` (`src/app/ui.web/html_modern_preview.spl`), and `showcase_shell.js` emit `data-wm-taskbar-style="dock"` by default. CSS selectors match `:root[data-wm-taskbar-style="dock"], :root:not([data-wm-taskbar-style])` so pages omitting the attribute still render the default Studio Dock.

| CSS Custom Property | `dock` (**Default**) | `compact` | `icon-text` | Role |
|---|---|---|---|---|
| `--ui-taskbar-item-size` | `56px` | `42px` | `44px` | Square slot dimension (`dock`/`compact`) or pill `min-height` (`icon-text`) |
| `--ui-taskbar-icon-size` | `44px` | `32px` | `28px` | Squircle / micro-satin icon container width & height |
| `--ui-taskbar-glyph-size` | `26px` | `20px` | `18px` | Foreground vector glyph `background-size` & polyline draw size |
| `--ui-taskbar-icon-radius` | `10px` (`liquid`) / `8px` (`glass`) | `7px` (`liquid`) / `6px` (`glass`) | `6px` (`liquid`) / `5px` (`glass`) | `icon_guide.md` §2.1 `r = 22.5%` (`n=4.2` squircle) vs. `r = 18.5%` (satin) |
| `--ui-taskbar-divider-height` | `32px` | `24px` | `24px` | Vertical `1px` hairline rule height between `pinned`, `running`, and `tray` |
| `--ui-taskbar-reserved-height` | `88px` | `68px` | `72px` | Bottom viewport clearance for maximized windows & desktop items |

> **`chrome_model.js` Concrete-Pixel Rule:** `tools/theme-four-config/chrome_model.js:183` parses concrete `Npx` tokens and returns `null` on `calc(...)`. All six tokens above MUST resolve to concrete `px` literals per mode so `ThemeDesktopChrome` and `verify_snapshots.js` pass with zero unresolved-field warnings.

### 3.2 Default `dock` Geometry, Divider, Tooltip & Active Indicator (`56px / 44px / 26px`)

1. **Concentric Shelf & Icon Plate Curvature:**
   - `liquid_light` & `liquid_dark`: `44x44px` icon plate (`border-radius: 10px`, `n = 4.2` G2 superellipse in `Engine2D`); `#wm-taskbar` shelf uses `padding: 6px 10px`, `gap: 6px`, `border-radius: 22px` (`10px` inner + `6px` slot inset + `6px` shelf padding = concentric `22px` outer curvature), `backdrop-filter: var(--ui-backdrop-elevated)` (`blur(40px) saturate(160%)`), `1px` top `var(--ui-glint)`, `1px` bottom `var(--ui-caustic)`, `1px solid var(--ui-rim)`, and `var(--ui-shadow-3)`.
   - `glass_light` & `glass_dark`: `44x44px` satin icon plate (`border-radius: 8px`, `0px` refraction/dispersion); `#wm-taskbar` uses `padding: 5px 8px`, `gap: 4px`, `border-radius: 16px` (`8px + 8px`), `backdrop-filter: blur(56px) saturate(120%)`, and dual hairline keyline.
   - Inside each `56x56px` `.wm-taskbar-item`, `.wm-taskbar-icon` carries `margin-bottom: 2px` (`5px` top + `44px` icon + `2px` clear gap + `4px` dot + `1px` bottom = `56px`), guaranteeing clean separation above the running dot.
2. **Hairline Pinned / Running Section Divider:**
   - `.wm-taskbar-section.pinned:not(:empty) + .wm-taskbar-section.running:not(:empty)` (and `+ .wm-taskbar-section.tray:not(:empty)`) renders a `1px` wide x `var(--ui-taskbar-divider-height)` (`32px`) centered vertical rule in `var(--app-border-strong)` (`margin: 0 4px`). Empty sections collapse cleanly with no orphan divider.
3. **Patent-Clean Independent Hover Lift (`gui_guide.md` §4–5):**
   - **BANNED:** Parabolic/cosine neighbor-coupled fish-eye magnification waves and Genie mesh-funnel warps.
   - **Standard Hover (`[data-wm-dock-magnification="standard"]`):** Hovered `.wm-taskbar-item` lifts independently via `transform: translateY(-4px) scale(1.08)` over `120ms var(--motion-spring-press)` in `liquid_*` (`zeta = 0.92–0.96`, overshoot `<= 0.5%`) and `transform: translateY(-3px) scale(1.04)` over `90ms var(--motion-ease)` in `glass_*`; background/border color transitions settle monotonically (`0%` overshoot).
   - **Subtle (`subtle`):** `translateY(-2px) scale(1.03)`. **Pressed (`:hover:active`):** `translateY(-1px) scale(0.96)` (`80ms`).
   - **Magnification Off / Reduced Motion (`[data-wm-dock-magnification="off"]`, `[data-wm-motion="reduced"|"off"]`, `@media (prefers-reduced-motion: reduce)`):** `transform: none !important`; `<= 60ms` monotonic tint only.
4. **Floating Glass Hover Tooltip Label:**
   - In `dock` and `compact` modes, `.wm-taskbar-label` stays in the DOM for accessibility via visually-hidden SR-only clipping (`width: 1px; height: 1px; clip-path: inset(50%); overflow: hidden`).
   - Hovering or keyboard-focusing `.wm-taskbar-item[data-dock-label]` (when `.wm-taskbar-preview` is closed) reveals a centered floating glass tooltip `10px` above the slot (`600 12px/16px var(--font-main)`, `padding: 4px 10px`, `background: var(--ui-menu-surface)`, `color: var(--ui-fg)` `>= 7.0:1`, `border: 1px solid var(--ui-rim)`, `border-radius: 999px` in `liquid_*` / `6px` in `glass_*`, `box-shadow: var(--ui-shadow-2)`, `pointer-events: none`).
   - In `icon-text` mode, `.wm-taskbar-label` renders inline (`13px/20px`, `max-width: 148px`, `text-overflow: ellipsis`) and the floating tooltip is hidden.
5. **Centered Active / Running / Minimized Indicator Dot:**
   - Anchored at `left: 50%; bottom: 1px; transform: translateX(-50%); border-radius: 999px`.
   - **Active focused window (`.wm-taskbar-item.active::after`):** `6px x 4px` (`liquid_*`) / `10px x 3px` (`glass_*`) luminous `var(--ui-accent)` pill (`0px` outer neon halo).
   - **Running unfocused window (`.wm-taskbar-item.running:not(.active)::after`):** `4px x 4px` dot in `var(--ui-dim-on-shell)` (`liquid_*`) / `var(--ui-dim)` (`glass_*`, `>= 3.0:1`).
   - **Minimized window (`.wm-taskbar-item.running.minimized`):** `.wm-taskbar-icon` at `opacity: 0.78` + `4x4px` `1px` hollow ring dot (suppressing the raw `'[-] '` text prefix in `dock`/`compact` modes while preserving `aria-label="Restore <title>"`).

---

## 4. Upgrade 2 — Top-Right System Status Icons (`.wm-top-menu-right`, `W6-1`)

### 4.1 Monochrome `currentColor` Vector Cluster (`icon_guide.md` §2 & §5–6)

`.wm-top-menu-right` replaces the five plain-text buttons (`~365px`) with a calm `~192px` status tray using `16x16` containerless vector SVGs (`viewBox="0 0 16 16"`, `12x12` `[2..14]` safe box, `stroke="currentColor"`, integer-snapped H/V anchors, `>= 1px` clear gaps, zero proprietary SF Symbols names). Every button carries `.wm-top-menu-item.wm-status-icon-btn` (`min-width: 28px; min-height: 28px; padding: 0 6px`), inheriting four-config bar hover/press/focus-ring styling and preserving `data-menu-action` + `aria-label`:

| Order | Registry Key (`app_glyphs.sdn`) | `data-menu-action` & `aria-label` | Integer-Snapped `16x16` Vector Recipe (`glyphs.js`-compatible `path` / `rect` / `circle`) | TUI |
|---|---|---|---|---|
| 1 | `status_activity` | `activity` / `"Background activity: 2 running"` | Live `6x6px` dot (`var(--ui-accent)` when `count > 0`, `var(--ui-success)` idle) + `<path d="M2 8h3l1.5-4 3 8 1.5-4h3"/>` + `tabular-nums` count (`2`) | `[●2]` |
| 2 | `status_wifi` | `quick_settings` / `"Wi-Fi connected"` | `<path d="M2 6a8.5 8.5 0 0 1 12 0M4 8.5a5.7 5.7 0 0 1 8 0M6 11a2.8 2.8 0 0 1 4 0"/><circle cx="8" cy="13" r="1" fill="currentColor" stroke="none"/>` | `Wi` |
| 3 | `status_battery` | `quick_settings` / `"Battery 96%"` | `<rect x="2" y="4" width="10" height="8" rx="1.5"/><rect x="13" y="6" width="1" height="4" rx="0.5" fill="currentColor" stroke="none"/><rect class="wm-battery-fill" x="4" y="6" width="6" height="4" rx="0.5" fill="currentColor" stroke="none"/>` (`width = round(pct / 100 * 6)`, `--ui-error` at `<= 15%`) | `96%` |
| 4 | `status_control_center` | `control_center` / `"Control Center"` | `<path d="M2 5h6M12 5h2M2 11h2M8 11h6"/><circle cx="10" cy="5" r="2"/><circle cx="6" cy="11" r="2"/>` (absorbs `"Focus off"` text button; shows subtle accent indicator when `data-wm-focus-mode != "off"`) | `≡` |
| 5 | `status_notifications` | `notifications` / `"Notifications"` | `<path d="M5 7a3 3 0 0 1 6 0v2.5L12.5 11h-9L5 9.5V7Z"/><path d="M6.5 12.5a1.5 1.5 0 0 0 3 0"/>` + optional `5x5px` unread dot at `(12, 3)` (`var(--ui-accent)`) | `!0` |
| 6 | *(Clock)* | `control_center` / `"Local time 09:41"` | `.wm-top-menu-item.wm-status-clock` concise `09:41` (`font-variant-numeric: tabular-nums; font-feature-settings: "tnum" 1; font-size: 13px; font-weight: 600; 0px` tick jitter) | `09:41` |

---

## 5. Upgrade 3 — Desktop Background Running Widgets (`.wm-desktop-widget`, `W6-1`)

### 5.1 Live Background Tasks & System Telemetry Cards

Anchored inside `<section class="wm-desktop-widgets" aria-label="Desktop widgets">` at `top: var(--ui-desktop-widget-top)` (`60px` in `liquid_*`, `56px` in `glass_*`), `right: 18px`, `width: min(296px, calc(100vw - 36px))`, `gap: 12px`, `z-index: 12` (below windows, zero double-blur):

1. **Background Tasks Card (`.wm-desktop-widget.wm-widget-tasks`, `data-widget-kind="tasks"`):**
   - Header: `16x16` `status_activity` glyph + `BACKGROUND TASKS` (`11px`, `650` weight, `0.04em` tracking, `var(--ui-dim-on-shell)`) + live status chip (`<span class="wm-status-live-dot"></span>2 running`, `tabular-nums`) + `22x22px` vector `pin`/`remove` controls (`12x12` integer-snapped glyphs replacing raw `'P'`/`'X'` letters).
   - Body (`<= 3` rows): task name (`native-build`, `theme-sync` / `Workspace index`, `13px`, `var(--ui-fg)`) + `tabular-nums` percentage/state (`68%`, `watching`, `11px`, `var(--font-code)`) + `4px` determinate rounded meter (`var(--ui-progress-track-background)` / `var(--ui-progress-bar-background)`).
2. **System Telemetry Card (`.wm-desktop-widget.wm-widget-telemetry`, `data-widget-kind="telemetry"`):**
   - Header: `16x16` oscilloscope glyph + `SYSTEM TELEMETRY` (`11px`) + backend/cadence badge (`60 FPS · 7.2 ms`, `tabular-nums`, `var(--ui-accent-fg)`).
   - Body: `CPU` (`14%`), `MEM` (`11.4 / 61 GB`), and `COMP` (`7.2 ms · 97% cache`) tabular readouts with crisp determinate meters / `24px` SVG polyline sparkline (`1000ms` coarse update cadence; `0` idle `rAF` loops).

### 5.2 Four-Config Material, Contrast & Reduced-Motion Matrix

| Token / Policy | `liquid_light` (**Default**) | `liquid_dark` | `glass_light` (`aqua_light`) | `glass_dark` (`aqua_dark`) |
|---|---|---|---|---|
| **Fill & Rim (`1px`)** | `rgba(244,249,255,0.66)` + `rgba(255,255,255,0.80)` | `rgba(12,18,36,0.74)` + `rgba(255,255,255,0.18)` | `rgba(232,234,240,0.78)` + `rgba(255,255,255,0.85)` | `rgba(30,33,41,0.84)` + `rgba(255,255,255,0.28)` (`--ui-card-open-rim`) |
| **Radius & Blur** | `22px` G2 squircle; `blur(28px) saturate(160%)` | `22px` G2 squircle; `blur(28px) saturate(160%)` | `12px` satin rect; `blur(44px) saturate(125%)` | `12px` satin rect; `blur(44px) saturate(125%)` |
| **Meniscus & Light** | `6–7px` outer Snell rim (`Engine2D`) + glint/caustic | `6–7px` outer Snell rim (`Engine2D`) + glint/caustic | `0px` refraction/dispersion + `1px` top catchlight | `0px` refraction/dispersion + `1px` top catchlight |
| **Text Contrast** | `#0a1428` (`>= 11.8:1`) / `#1c2740` (`>= 8.4:1`) | `#f3f7ff` (`>= 12.4:1`) / `#dde4f1` (`>= 9.6:1`) | `#111318` (`>= 12.6:1`) / `#353a46` (`>= 7.5:1`) | `#eeeef1` (`>= 13.1:1`) / `#c2c6cf` (`>= 8.1:1`) |
| **`transparency=off`** | Opaque `#f6f9fe` (`--ui-solid-elevated`), `0px` blur | Opaque `#141c33` (`--ui-solid-elevated`), `0px` blur | Opaque `#f8f8fa` (`--ui-solid-elevated`), `0px` blur | Opaque `#22252e` (`--ui-solid-elevated`), `0px` blur |
| **`motion=reduced|off`** | `animation: none`, `<= 60ms` fade, static meter | `animation: none`, `<= 60ms` fade, static meter | `animation: none`, `<= 60ms` fade, static meter | `animation: none`, `<= 60ms` fade, static meter |

---

## 6. Single-Source Showcase Shell Reuse & Carbon Divergence Audit (`W6-2`)

### 6.1 Architectural Rule: Examples Reuse Showcase HTML/CSS/JS — Never Rewrite

Every Electron widget gallery page, `.ui.sdn` example preview, and four-config visual check MUST render through **`tools/theme-four-config/showcase_shell.js`** backed by:
1. **`tools/theme-four-config/compose.js` (`fullCss(theme, root, extraCss)`)** — single source for bundled `@font-face` (`Nunito[wght].ttf`, `NotoSansMono[wdth,wght].ttf`) + structural adapter CSS (`html_css.spl` + `html_css_wm_adapter.spl`) + theme package CSS (`shape.css` + `widgets/defaults.css` + `<theme>/base.css`).
2. **`src/app/ui.electron/motion_runtime.js`** — single source for analytical DHO spring curves, `.simple-tab-pill` sliding indicator, `.simple-scroll-fade` overlays, `.simple-toast-timer`, and `data-ui-{hover,pressed,focus-visible}` state mirroring, hydrated automatically on load via `window.dispatchEvent(new Event("simple-render"))`.
3. **Canonical `#wm-desktop` Shell (`renderExampleInDesktopShell`)** — mounts the example's widget markup inside `.wm-window.focused.showcase-example-window > .wm-body` surrounded by the exact same `topMenuBarHtml()`, `desktopWidgetsHtml()`, and `taskbarHtml()` as `capture.js scene`, defaulting to `DEFAULT_THEME = "liquid_light"` and `data-wm-taskbar-style="dock"`.

```mermaid
flowchart LR
    Compose["compose.js\nfontFace() + adapterCss() + packageCss()"]
    Motion["src/app/ui.electron/motion_runtime.js\n+ initial 'simple-render' event"]
    Shell["tools/theme-four-config/showcase_shell.js\nDEFAULT_THEME = 'liquid_light'\nrenderShowcaseDocument() / renderExampleInDesktopShell()"]

    Capture["capture.js\nscene / gallery / motion"]
    Gallery["theme_gallery_run.js +\ntheme_gallery_widgets.js"]
    Checks["theme_beauty_check.js\ntheme_button_variant_check.js\ntheme_four_config_state_check.js"]
    ElectronExamples["Electron .ui.sdn Examples &\ntools/electron-shell/*"]

    Compose --> Shell
    Motion --> Shell
    Shell --> Capture
    Shell --> Gallery
    Shell --> Checks
    Shell --> ElectronExamples
```

### 6.2 Carbon Check Report: Remaining Styling & Runtime Divergences Found

Direct read-only audit of `tools/theme-four-config/`, `tools/electron-live-bitmap/`, `tools/electron-shell/`, and `src/app/ui.electron/` identified **8 concrete divergences** to close in `W6-2`:

| # | Location | Current Divergence Against Theme Showcase | Required Unification Fix (`W6-2`) |
|---|---|---|---|
| **D1** | `tools/electron-live-bitmap/theme_gallery_widgets.js:171-175` (`pageHtml`) | Emits bare `<html>...<body><div id="app">${body}</div></body></html>` with **no** `data-wm-theme`, **no** `data-wm-taskbar-style="dock"`, **no** `#wm-desktop` wallpaper, **no** `.wm-top-menu-bar`, **no** `.wm-window.focused` shell, **no** `.wm-desktop-widget`, **no** `#wm-taskbar`, **no** `GALLERY_LAYOUT_CSS`, and **no** `motion_runtime.js` | Delegate `pageHtml` directly to `showcase_shell.renderExampleInDesktopShell({ theme, title, exampleBodyHtml: body })` (keeping `--bare-app` opt-in flag only if an isolated widget-bounds unit test explicitly requests bare `#app`) |
| **D2** | `tools/electron-live-bitmap/theme_gallery_run.js:33,77-96` & `theme_gallery_css.js:15-20,46` | (a) Default run (`!packageOnly`) calls `productionCss`, prepending ~290 KB of legacy `#FF5F57/#FFBD2E/#28CA41` CSS onto four-config themes in violation of `html_css.spl:64` (`_package_owns_all_paint`); (b) omits `compose.fontFace()` (`Nunito`/`Noto Sans Mono`); (c) default `--themes` list omits `glass_light` | For `FOUR_CONFIG.THEMES` (`liquid_light`, `liquid_dark`, `glass_light`, `glass_dark`), always call `compose.fullCss(theme, repo)` (never `productionCss`); update default `--themes` to `liquid_light,liquid_dark,glass_light,glass_dark` |
| **D3** | `tools/theme-four-config/showcase_shell.js:131-138` (`renderShowcaseDocument`) | Injects `motion_runtime.js` `<script>` at `</body>` (and leaves `cssBlock` unused on line 134), **without** dispatching `window.dispatchEvent(new Event("simple-render"))` on load — so `bindTabPills`, `bindScrollFades`, and `bindToastTimers` (`motion_runtime.js:559,675,705`) never mount `.simple-tab-pill` or `.simple-scroll-fade` in static example/showcase pages! Also `renderExampleInDesktopShell` omits `data-wm-taskbar-style="dock"` | Dispatch `window.dispatchEvent(new Event("simple-render"))` after `document.fonts.ready` + `requestAnimationFrame` inside `renderShowcaseDocument`, remove dead `cssBlock`, and include `"data-wm-taskbar-style": "dock"` in default root `attrs` |
| **D4** | `tools/theme-four-config/compose.js:16-21` (`adapterCss`) | Extracts `parts.push(...)` literals only from `src/app/ui.web/html_css.spl` and **skips** `src/app/ui.web/html_css_wm_adapter.spl` (`append_wm_shell_structural_adapter_css`, `1,316` lines), dropping adapter-owned `[data-wm-*]` rules (`dock-magnification`, `transparency=off`, `motion=reduced`, `.wm-desktop-widgets`) from Node-composed pages | Extend `compose.js` `adapterCss(root)` to also extract `parts.push(...)` from `src/app/ui.web/html_css_wm_adapter.spl` in call order so `compose.js` matches `app.ui.web.html.generate_css` byte-for-byte |
| **D5** | `tools/theme-four-config/showcase_shell.js:86-123` vs. `src/app/ui.web/wm.js:1586,2542,2773` | `showcase_shell.js` uses `.wm-status-icon-btn` without `.wm-top-menu-item` / `data-menu-action`, and places `<aside class="wm-desktop-widget" style="top:486px...">` directly in `#wm-desktop` instead of `<section class="wm-desktop-widgets"><article class="wm-desktop-widget ...">` | Harmonize class names (`wm-top-menu-item wm-status-icon-btn`, `<section class="wm-desktop-widgets">`, `data-dock-label`) across `showcase_shell.js`, `wm.js`, and `html_modern_preview.spl` so one CSS rule set styles all three identically |
| **D6** | `tools/electron-live-bitmap/{theme_beauty_check.js:14,theme_button_variant_check.js:14,theme_four_config_state_check.js:19}` | Three live-bitmap check scripts still contain copy-pasted regex implementations of `adapterCss()` + `packageCss()` without `fontFace()` or `showcase_shell.js` | Delete duplicate `adapterCss()`/`packageCss()` helpers in all three scripts and import `{ fullCss } = require("../theme-four-config/compose.js")` / `showcase_shell.js` |
| **D7** | `src/app/ui.electron/bridge_envelopes.js:31-40` & `bridge.js:732-748` | (a) `ROOT_ATTR_NAMES` omits `'taskbar-style'`, silently stripping `data-wm-taskbar-style="dock"` during Electron IPC renders; (b) `bridge.js` `openWindow` builds stripped `.wm-titlebar` markup missing `.wm-btn-*`, `.wm-titlebar-icon`, `.wm-title-input`, and `.wm-title-context`, while single-SDN `type: "render"` mounts bare `#app` with no optional showcase frame | Add `'taskbar-style'` (and `'battery-percent'`, `'clock-format'`) to `ROOT_ATTR_NAMES`, align `bridge.js` `.wm-titlebar` DOM with `wmWindowHtml()`, and add `--showcase-shell` (default on for `examples/**/*.ui.sdn`) wrapping single-SDN renders in the showcase desktop chrome |
| **D8** | `tools/electron-shell/simple_ide_gui_shell.html:2,7-800,901,951` & `simple_ide_gui_app.js:490` & `pure_simple_js_browser.html:8-70` | `simple_ide_gui_shell.html` still hardcodes `data-theme="fluid_dark"`, `<span id="status-theme">fluid_dark</span>`, `INITIAL_THEME = params.get("theme") || "fluid_dark"`, and `simple_ide_gui_app.js:490` resets `themeSel.value = "fluid_dark"`; both `.html` shells embed bespoke hardcoded CSS palettes and `-apple-system` fonts instead of `compose.js` tokens + bundled `Nunito`/`Noto Sans Mono` | Switch all remaining `"fluid_dark"` fallbacks to `"liquid_light"` (`DEFAULT_THEME`) and source base tokens, fonts, and window/dock chrome from `compose.js` / `showcase_shell.js` |

---

## 7. Cross-Backend Parity Roadmap (Web/Electron -> `html_css.spl` -> `Engine2D` / SimpleOS WM -> TUI)

1. **Stage 1 — Four-Config Package & `showcase_shell.js` Authority (`W6-1` + `W6-2`):**
   - `tokens.js`, `defaults.tpl.css`, `config/themes/*/base.css` (`56/44/26px` default `dock`, `compact`, `icon-text`, `--ui-desktop-widget-top: 60px/56px`, `--ui-taskbar-reserved-height: 88px`), `glyphs.js` (`status_*`, `widget_pin`, `widget_close` `1/256 px` polylines), `compose.js` (including `html_css_wm_adapter.spl`), and `showcase_shell.js` (`DEFAULT_THEME = "liquid_light"`).
2. **Stage 2 — Simple Web Adapter, Live WM & Theme Snapshots (`W6-1` + `W6-2`):**
   - `src/app/ui.web/{html.spl,html_css.spl,html_css_wm_adapter.spl,html_modern_preview.spl,wm.js}`, `src/app/ui.electron/{bridge.js,bridge_envelopes.js}`, and regenerated `src/lib/common/ui/generated/{liquid_light,liquid_dark,glass_light,glass_dark}_theme_snapshot.spl` + `theme_app_glyphs.spl`.
   - **Pack Blast Radius:** Private snapshot body updates preserve `ThemeDesktopChrome` public signatures (`iface_digest` unchanged -> **`simple_common` `RELINK_ONLY`**, zero `carbon_lib_packs.sdn` version bump).
3. **Stage 3 — Pure-Simple `Engine2D` Host WM & SimpleOS QEMU Framebuffer WM:**
   - `src/lib/common/ui/window_scene.spl` automatically picks up `dock_item_px: 56`, `dock_icon_px: 44`, `glyph_px: 26`, and `dock_hover_lift_px: 4` from the Stage-2 snapshots.
   - Extend `window_scene.spl`, `src/os/compositor/desktop_chrome.spl`, and `src/os/desktop/taskbar_shell.spl` to render the `1px x 32px` pinned/running divider, SFNT AA hover tooltip pill, 46 Studio Color Family plates (replacing `desktop_chrome.spl:505` `_draw_icon_finder` with Studio File Vault per `icon_guide.md` §6), top-right polyline status icons + tabular clock, and dirty-rect cached Background Tasks / System Telemetry widgets (`LiquidBlurCache` `< 0.5ms` hit, `< 4.0ms` incremental tick, fixed SimpleOS buffer pool).
4. **Stage 4 — 24-Bit TrueColor TUI Companion (`src/app/ui.tui/`, `src/app/llm_dashboard/tui/`):**
   - Default `liquid_light` (and `liquid_dark`/`aqua_light`/`aqua_dark`) 24-bit ANSI RGB status bar (`[●2] Wi 96% ≡ !0 09:41`), 2-char `tui_badge` dock strip, and compact Tasks/Telemetry pane.

---

## 8. Carbon (`Model: "pro"`) 20 + 10 Scoring Acceptance Gates

Both `W6-1` and `W6-2` achieve `VERDICT: PASS` only when direct `read_file` PNG inspection across all four configs (**`liquid_light` [default]**, `liquid_dark`, `glass_light`/`aqua_light`, `glass_dark`/`aqua_dark`) — covering **both** `capture.js scene` AND `renderExampleInDesktopShell` example captures — scores **`>= 9.0/10` AND `>= macOS` on all `20 + 10 = 30` rubric criteria (`0` P0/P1 defects)**:

| Gate Group | Criteria (`gui_guide.md` §7 & `icon_guide.md` §7) | Quantified Pass Requirement |
|---|---|---|
| **Material & Layering (GUI #1–4, #9)** | Single-pass peripheral glass (`#wm-taskbar`, `.wm-top-menu-bar`, `.wm-desktop-widget`), opaque reading wells (`--app-content-well`), concentric G2 squircles (`22px` shelf / `10px` plate in `liquid_*`, `16px` / `8px` in `glass_*`), `1px` keyline + glint/catchlight, 2-layer achromatic shadows | `0` double-blurred reading wells; `0` neon outer halos; `liquid_*` rim optics vs. `glass_*` `0px` distortion verified |
| **Dock, Status Bar & Widgets (GUI #10–11, #16–17)** | Default `56/44/26px` `dock` + `compact` (`42/32/20px`) + `icon-text` (`44/28/18px`) modes, `1px x 32px` divider, floating tooltip, centered active pill/dot, `16x16` vector status tray, live Tasks & Telemetry cards | `0px` top-bar/widget overlap (`top >= 56–60px`); `0px` maximized-window/dock overlap (`reserved >= 68–88px`); all pointer targets `>= 28px` (bar) / `>= 42–56px` (dock) |
| **Typography & WCAG Contrast (GUI #7–8, Icon #6)** | Bundled OFL `Nunito` + `Noto Sans Mono` (`@font-face` verified via `document.fonts.check`), strict `tabular-nums` on clock/counts/telemetry, dynamic contrast floor | `0` fallback to OS `Arial`/`system-ui` or `5x7` bitmap; primary text & `currentColor` status icons `>= 7.0:1` (AAA), secondary `>= 4.5:1` (AA), borders/dots `>= 3.0:1` (`contrast.js --min` + `contrast_sweep.js --mode desktop` exit `0`) |
| **Spring Motion & Accessibility (GUI #12–15)** | Independent `-4px` (`liquid`) / `-3px` (`glass`) dock hover lift, `motion_runtime.js` `.simple-tab-pill` & `.simple-scroll-fade` active in both showcase AND examples, `reduced-motion` & `transparency=off` compliance | `<= 0.5%` spatial overshoot, `0%` color/opacity overshoot, `<= 60ms` transform-free settle under `reduced-motion`, `0` neighbor fish-eye wave |
| **Studio Icon & Patent Cleanliness (Icon #1–5, #7–10, GUI #6)** | `82%` safe area, `16x16` integer stroke snapping (`>= 1px` gap), `110°` top-lit `<= 14%` gradient plates, 5 Studio Color Families, geometric `─` `□` `×` window controls | `0` fractional-pixel blur on `16x16` H/V status strokes; `0` `#FFFFFF` dark-mode icon boxes; `0` traffic lights, Finder face, or SF Symbols names |
| **Example-to-Showcase Parity (`W6-2` Zero-Drift Gate)** | Every example rendered through `showcase_shell.js` (`DEFAULT_THEME = "liquid_light"`) vs. `capture.js scene` | Identical computed CSS variables, identical `@font-face` load state, active `window.__simpleMotion` (`data-ui-pill="on"` on segmented/tab strips), and `0` duplicate `adapterCss()`/`packageCss()` implementations outside `compose.js` |

---

## 9. Open Design Decisions & Review Notes

1. **Dock Icon Plate Palette in Web CSS (`data-wm-dock-icon-tint="studio|monochrome"`):** Default `"studio"` applies the 5 Studio Color Family `<= 14%` vertical gradients (`Prism Azure`, `Obsidian Graphite`, `Emerald Sage`, `Solar Amber`, `Prism Violet`) keyed by `data-icon-source` / `data-app-id` with `--ui-accent-dim` fallback, while `"monochrome"` preserves single-tint glass badges.
2. **Optional Battery Percentage Text (`data-wm-battery-percent="hidden|shown"`):** Default `"hidden"` renders the clean `16x16` quantized battery cell (`aria-label="Battery 96%"` + tooltip), with `"shown"` appending a `12px` `tabular-nums` percentage inside `.wm-status-icon-btn`.
3. **Isolated Widget Unit-Test Escape Hatch (`--bare-app`):** `theme_gallery_run.js` and `bridge.js` default to `showcase_shell.renderExampleInDesktopShell` (`liquid_light`, full `#wm-desktop` chrome) for all user-facing examples and gallery sheets, while retaining an explicit `--bare-app` flag for low-level DOM unit specs that assert standalone `#app` bounding boxes.
4. **Stage-2 Snapshot `RELINK_ONLY` Freeze:** Keep `ThemeDesktopChrome` struct fields unchanged during `W6-1`/`W6-2` so `simple_common` remains `RELINK_ONLY`; batch any new native widget fields (`widget_top_px`, `dock_divider_rgba`) into the Stage-3 `Engine2D`/SimpleOS WM PR.
