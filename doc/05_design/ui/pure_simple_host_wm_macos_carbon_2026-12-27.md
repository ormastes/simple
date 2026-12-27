# Carbon Pure-Simple macOS (`aarch64-apple-darwin`) Native Host Window Manager: Metal/Winit Shell, Configurable Studio Dock, Vector Status Tray, Desktop Running Widgets & Multi-Window Wave 7 + Studio App Hosting

- **Date:** 2026-12-27
- **Status:** Design Ready for Wave 8 Implementation (`W8-1`, `W8-2`, `W8-3`) — **Follows & Depends on Wave 7**
- **Target Host & Branch:** Native macOS Apple Silicon (`aarch64-apple-darwin`) on `ormastes/simple` `release/1.0.0` (lane `work/rel100-pure-simple-macos-host-wm`)
- **Canonical Default Theme:** **`liquid_light`** (*Crystal Daylight*) whenever no theme is explicitly specified (`config/themes/theme.sdn:1`)
- **Default Stdlib Family Priority:** **`nogc_async_mut`** (`src/lib/nogc_async_mut/wm/` owning async WM session loop, analytical DHO spring ticks, `HostCompositor` window lifecycle, Retina HiDPI coordinate transforms, and zero-leak staging arenas)
- **Upstream Prerequisites:**
  - **Mandatory Wave 7 Dependency:** `doc/05_design/ui/pure_simple_widget_example_apps_carbon_2026-12-27.md` (`W7-1`, `W7-2`, `W7-3` — provides chrome-free Pure-Simple widget client apps, 43-`WidgetKind` `Engine2D` painter, and multi-backend provenance contract)
  - **Desktop Chrome Token Contract (Wave 6):** `doc/05_design/ui/desktop_dock_status_icons_and_widgets_carbon_2026-12-27.md`
  - **Normative Guides:** `doc/07_guide/ui/gui_guide.md` (§1–§9), `doc/07_guide/ui/icon_guide.md` (§1–§8)
  - **Master Plan:** `doc/03_plan/ui/web_gui_theme_carbon_plan_2026-12-26.md`

---

## 1. Executive Summary & Concrete macOS Host WM Gaps

Simple already ships a cross-platform Pure-Simple interactive desktop prototype (`src/app/liquid_showcase/wm_desktop_live.spl`), a `HostCompositor` session layer (`src/app/wm_showcase/session.spl`, `src/os/compositor/host_compositor_entry.spl`), an AppKit/Winit native SFFI window facade (`GuiRenderer` -> `build/sffi/libspl_winit.dylib`), and an Apple Metal GPU backend (`Engine2D` -> `MetalBackend` -> `build/sffi/libspl_metal.dylib`).

Direct code inspection on this macOS (`aarch64-apple-darwin`) host identified **seven concrete architectural and visual craft gaps** between the existing `wm_desktop_live.spl` / `wm_showcase` code and an executive Carbon-qualified macOS Host WM:

| # | Current Code Location | Concrete Gap Discovered | Wave 8 Resolution |
|---|---|---|---|
| **G8-1** | `src/app/liquid_showcase/wm_desktop_live.spl:486,563,2108,2175` | Hardcodes `Engine2D.create_with_backend(..., "software")` for every desktop base and window paint — bypassing Apple Metal (`libspl_metal.dylib`), Vulkan (MoltenVK/KosmicKrisp), and ARM64 NEON (`cpu_simd`), creating/destroying `Engine2D` instances per redraw, and emitting zero backend provenance receipts | Default `--backend=auto` on `aarch64-apple-darwin` to persistent **`metal`** (`libspl_metal.dylib`, `gpu_frame_complete == true`), with runtime/CLI selection for `vulkan`, `cpu_simd`, and `cpu`/`software` + full SDN provenance receipts (`W8-1`) |
| **G8-2** | `wm_desktop_live.spl:219,2080` & `src/lib/common/ui/studio_chrome_v2.spl:149` | Initializes `theme_idx = 0 -> "liquid_dark"` (pill `"1 Liquid Dark"`) and falls back to `"liquid_dark"` in `studio_chrome_palette_v2`, violating the system-wide **`liquid_light`** default | Make **`liquid_light`** (*Crystal Daylight*) index `0` and unconditional fallback across `studio_chrome_v2.spl` and Host WM (`W8-1`) |
| **G8-3** | `wm_desktop_live.spl:900-918` (Top Menu Bar) | Draws `"iceman"` avatar at `(14, 5)` instead of the **Simple Prism** brand mark, omits structured app menu triggers, and writes plain text `"Host WM Live"` at `w - 216` instead of monochrome vector status icons and a clock | Render top-left **Simple Prism** brand icon + active app menus + top-right **6-item `16x16` monochrome integer-snapped vector status tray** (live activity dot + count, Wi-Fi, Battery, Control Center, Notifications, concise `tnum` clock `09:41`) (`W8-1`) |
| **G8-4** | `wm_desktop_live.spl:226-237,920-959` (Bottom Dock) | Fixed `640x64` 10-icon strip with no `1px x 32px` pinned/running hairline divider, no configurable taskbar style (`dock` \| `icon-text` \| `compact`), no minimized hollow-ring dot, and a discrete `4px` step jump (`dy + 4` vs. `dy + 8`) instead of smooth analytical spring motion | Implement Wave-6-aligned configurable Floating Studio Dock (`dock` default `56/44/26px`, `icon-text` `44/28/18px`, `compact` `42/32/20px`), `1px x 32px` pinned/running divider, closed-form DHO spring lift (`spring.spl`, zero fish-eye wave), and frosted hover tooltip (`W8-1`, `W8-2`) |
| **G8-5** | `wm_desktop_live.spl` (Desktop Backdrop Plane) | Contains **zero** desktop background running widgets | Render live **Background Tasks** and **System Telemetry** glass cards (`top: 60px` `liquid_*` / `56px` `aqua_*`, `right: 18px`, `z-plane` below windows, single-pass `LiquidBlurCache` blur) (`W8-1`, `W8-2`) |
| **G8-6** | `wm_desktop_live.spl:2092-2189` vs. `examples/06_io/ui/wm_fullscreen_metal_gui.spl:152-177` | Renders fixed logical `1280x800` pixels on Retina (`scale_factor = 2.0`), causing soft `2x` upscaled typography/borders on macOS Retina screens despite pointer scaling via `g.scale_pointer_to_surface` | Allocate `Engine2D` backing surfaces at physical Retina dimensions (`phys_w = round(logical_w * scale)`, `phys_h = round(logical_h * scale)`) for razor-sharp 1:1 presentation while keeping hit-testing in logical points (`W8-3`) |
| **G8-7** | `wm_desktop_live.spl:485-895` & `src/app/wm_showcase/session.spl:90-145` | `wm_desktop_live.spl` draws static mock app interiors, while `wm_showcase/session.spl` uses `96x72` headless interpreted HTML snippets — neither hosts the real Wave 7 Pure-Simple Widget Example Apps nor full interactive Studio apps (`simple_browser`, `cs`, `ide`, `office`) | Unify `HostCompositor` window management with in-process `DrawIrV3Scene`/`Engine2D` client surfaces (+ `wm_app_process_contract.spl` IPC) to host all 4 Wave 7 widget apps and Studio apps (`simple_browser`, `cs`, `ide`, `office`) (`W8-2`) |

---

## 2. Explicit Dependency on Wave 7 & Pure-Simple macOS Stack (Zero Electron)

### 2.1 Why Wave 8 Strictly Follows Wave 7

Wave 8 (`W8-1`..`W8-3`) depends directly on Wave 7 (`W7-1`..`W7-3`, `doc/05_design/ui/pure_simple_widget_example_apps_carbon_2026-12-27.md`):
1. **Chrome-Free Managed Client Surfaces:** Wave 7 guarantees that every widget example app (`examples/06_io/ui/pure_simple_examples/{widget_controls_app,widget_data_layout_app,all_widgets_check_app}.spl`) renders **zero** desktop `#wm-taskbar` and **zero** `.wm-top-menu-bar`. Wave 8 mounts those exact client frames inside managed Studio windows without nested docks or double system bars.
2. **Shared 43-`WidgetKind` `Engine2D` Theme Painter:** Studio apps hosted inside Wave 8 (`simple_browser`, `cs` [Caret Studio], `ide`, `office`, `settings`, Control Center popovers) reuse Wave 7's `shared_runner.spl` / `shared_data_layout.spl` widget primitives (`SearchBar`, `WorkspaceTabs`, `Sidebar`, `Tree`, `Table`, `Switch`, `SegmentedControl`, `CommandPalette`, `Inspector`, `Toast`) instead of duplicating bespoke rectangle-and-text loops.
3. **Pre-Qualified Multi-Backend `Engine2D` Parity:** Wave 7 (`W7-3`) qualifies `metal`, `vulkan`, `cpu_simd`, and `cpu`/`software` pixel parity and `SIMPLE_ARRAY_FREE_QUARANTINE=1` readback ownership (`engine2d_readback_pixels_are_callers`) before Wave 8 composites 8+ concurrent windows at `2880x1800` Retina resolution.

### 2.2 Pure-Simple Native macOS (`aarch64-apple-darwin`) Architecture

**100% Pure Simple — NO Electron, NO Tauri, NO Chromium, NO Node/DOM runtime:**

```mermaid
flowchart TD
    Launcher["scripts/gui/macos-gui-run.shs (SimpleGui.app bundle, SIMPLE_GUI=1 main thread)\nOR --headless deterministic capture runner"]
    Winit["GuiRenderer (src/lib/nogc_sync_mut/ui/gui_renderer.spl)\nspl_dlopen('build/sffi/libspl_winit.dylib') | GUI_SURFACE_APPKIT = 4\nset_decorations(false) CSD | scale_factor (@2x Retina) | stage_blit_rect"]
    Session["MacosHostWmSession (src/lib/nogc_async_mut/wm/macos_host_wm_session.spl — DEFAULT FAMILY)\nHostCompositor z-order/focus/snap + analytical DHO springs (spring.spl)\nLiquidBlurCache + <4ms dirty-rect drag blitter + HostWmProvenanceReceipt"]
    Chrome["Desktop Chrome & Vector Icon Authority\nstudio_chrome_v2 (liquid_light default, liquid_dark, aqua_light, aqua_dark)\nstudio_icon_renderer (Simple Prism brand, 16x16 status tray, 46 Studio apps)\nstudio_font_kit (SIL OFL Nunito + Noto Sans Mono SFNT AA)"]
    Engine["Engine2D Multi-Backend HAL (src/lib/gc_async_mut/gpu/engine2d/)\nPrimary macOS: metal ('build/sffi/libspl_metal.dylib', gpu_frame_complete=true)\nAlternate lanes: vulkan (MoltenVK/KosmicKrisp) | cpu_simd (ARM64 NEON) | cpu/software"]
    Wave7Clients["Wave 7 Pure-Simple Widget Example Apps (Zero Nested Desktop Chrome)\ncontrols_forms | data_collections_layout | workspace_overlays | all_widgets_checker"]
    StudioClients["Pure-Simple Studio Applications (Opaque --app-content-well, 0px blur)\nsimple_browser (app/browser) | cs / Caret Studio (app/llm_caret) |\nide (app/ide) | office (app/office) | terminal | files | settings"]

    Launcher --> Winit
    Launcher --> Session
    Session --> Winit
    Session --> Chrome
    Session --> Engine
    Session --> Wave7Clients
    Session --> StudioClients
    Wave7Clients --> Engine
    StudioClients --> Engine
```

---

## 3. Full Executive Desktop Chrome Specification on macOS Host

### 3.1 Z-Plane Order & Golden Material Layering Law (`gui_guide.md` §2)

| Z-Plane | Surface | Material Policy (`liquid_light` Default, `liquid_dark`, `aqua_light`, `aqua_dark`) | Max Blur Passes |
|---|---|---|---|
| `z = 0` | **Desktop Wallpaper Canvas** | Calibrated Studio gradient + subtle radial prism bloom (`studio_chrome_v2` `wallpaper_top -> wallpaper_bot`) | `0` |
| `z = 12` | **Desktop Background Running Widgets** (`Tasks` & `Telemetry`) | `top: 60px` (`liquid_*`) / `56px` (`aqua_*`), `right: 18px`, `width: 296px` pt; single-pass `LiquidBlurCache` peripheral glass over wallpaper | `1` (cached `< 0.5ms`) |
| `z = 20..999` | **Managed Application Windows** (Focused & Unfocused) | Translucent titlebar (`38–40px` pt) & optional sidebar; **`100%` opaque `0px`-blur `--app-content-well`** for all client viewports (`#FCFDFE` / `#0D1322` / `#FFFFFF` / `#1E1E20`); 2-layer achromatic umbra + penumbra | `1` on titlebar/sidebar; **`0` on content well** |
| `z = 12100` | **Configurable Floating Studio Dock** (`dock` \| `icon-text` \| `compact`) | Concentric G2 squircle (`22px` `liquid_*`) / micro-satin (`16px` `aqua_*`) shelf anchored `12px` pt above bottom edge; `--ui-taskbar-reserved-height: 88px / 72px / 68px` | `1` (cached) |
| `z = 12200` | **Top System Menu Bar** (`32px` pt height) | Full-width or `8px`-inset floating peripheral glass bar + `1px` bottom hairline + `1px` top catchlight | `1` (cached) |
| `z = 12220` | **Floating Dock Tooltip, Control Center & App Menus** | Single-pass popover glass + `liquid_solve_adaptive_scrim` (`>= 7.0:1` AAA ink) | `1` |

### 3.2 Top System Menu Bar: Top-Left Simple Prism Brand Icon & Top-Right Monochrome Vector Status Tray

1. **Top-Left Cluster (`.wm-top-menu-left` equivalent, `x = 12..520` pt):**
   - **Simple Prism Brand Icon (`draw_studio_brand_prism`, `18x18` pt / `36x36` px `@2x`):** Original clean-room isometric three-facet refraction prism with a subtle accent Dispersion ray (`Prism Azure` / `text_primary` monochrome-adaptive), replacing the placeholder `"iceman"` icon and using **zero** Apple logo or OS vendor marks.Clicking opens the `Simple Studio` system menu (`About Simple Host WM`, `Theme: Crystal Daylight`, `Backend: Metal GPU`, `Quit`).
   - **Focused App Title & Structured Menus:** Bold `13px` SFNT AA `Nunito` active application name (`Simple IDE`, `Simple Browser`, `Caret Studio`, `Simple Office`, `Widget Checker`) followed by `28px`-tall hoverable menu items (`File`, `Edit`, `View`, `Window`, `Help`) with `6px` satin hover pills.
2. **Top-Right Monochrome Vector Status Tray (`16x16` pt integer-snapped strokes, `>= 28x28` pt hit boxes, `text_primary` `>= 7.0:1` AAA contrast):**
   All status icons render in Pure-Simple `Engine2D` vector primitives (`studio_icon_renderer.spl` `draw_studio_status_icon`), matching Wave 6 (`desktop_dock_status_icons_and_widgets_carbon_2026-12-27.md` §4.1) pixel-for-pixel with **zero** plain-text `"Wi-Fi"` / `"Battery 96%"` / `"Focus off"` clutter and **zero** proprietary SF Symbols names:

   | Slot | Status Icon ID | Pure-Simple `Engine2D` `16x16` Vector Recipe (Scaled `1x` / `2x` Integer-Snapped) | Interactive Action & Accessibility Tooltip |
   |---|---|---|---|
   | 1 | `status_activity` | Live `6x6` pt semantic dot (`pal.accent` when tasks > 0, emerald `#10B981` idle) + integer EKG pulse polyline `(2,8)-(5,8)-(6.5,4)-(9.5,12)-(11,8)-(14,8)` + `Noto Sans Mono` `tnum` active task count (`2`) | Focuses/highlights Background Tasks desktop widget (`"Background activity: 2 running"`) |
   | 2 | `status_wifi` | 3 concentric `draw_arc` signal waves (`r = 8.5, 5.7, 2.8`, `1px`/`2px` integer-snapped) + bottom apex disc `(8, 13, r=1)` | Toggles Network quick-status popover (`"Wi-Fi connected · Local Loopback Only"`) |
   | 3 | `status_battery` | Integer rounded cell `(2, 4, 10, 8, r=1.5)` + positive nub `(13, 6, 1, 4)` + quantized inner fill `(4, 6, round(pct*6/100), 4)` (switches to `--color-error` at `<= 15%`) | Host battery/AC readout (`"Battery 96% · AC Power"`) |
   | 4 | `status_control_center` | Dual horizontal tracks `y=5` & `y=11` with opposing `r=2` circular slider knobs at `x=10` and `x=6` | Opens **Studio Control Center Popover**: 1-click switches for **4 Themes**, **3 Dock Modes** (`dock`/`icon-text`/`compact`), **4 Backends** (`metal`/`vulkan`/`cpu_simd`/`cpu`), **Reduced Motion**, and **Transparency Off** |
   | 5 | `status_notifications` | Symmetric bell contour `(5,7..11)` + bottom clapper arc + `5x5` pt `pal.accent` unread indicator dot when notifications > 0 | Opens Notification & Provenance Receipt drawer (`"Notifications"`) |
   | 6 | `status_clock` | Concise `09:41` local wall clock rendered in `13px` `600`-weight SFNT AA with strict `tabular-nums` (`tnum`, `0px` horizontal tick jitter) | Toggles Calendar / Studio Clock popover (`"Local time"`) |
   | 7 | *(Windowed CSD Only)* | Right-aligned Simple Geometric Capsule Controls (`─`, `□`, `×`, `28x20` pt capsules, `8px` gap) when running as a floating CSD host window; auto-hidden in native fullscreen (`F11`) | Minimize / Fullscreen-Toggle / Quit Host WM |

### 3.3 Bigger Mac-Like Configurable Floating Studio Dock (`dock` Default | `icon-text` | `compact`)

The Host WM Dock projects live window state directly from `HostCompositor.taskbar_model()` (never a hardcoded static array: opening/closing/minimizing any Wave 7 or Studio window updates the Dock immediately) and supports three runtime-configurable modes via `--dock-mode=dock|icon-text|compact` or the Control Center popover:

| Metric / Behaviour | `dock` (**Default**) | `icon-text` | `compact` |
|---|---|---|---|
| **Slot / Item Size** | `56 x 56` pt square | `44` pt height x auto width (`<= 184` pt) pill | `42 x 42` pt square |
| **Icon Plate Size & Radius** | `44 x 44` pt (`r = 10` pt `n=4.2` squircle in `liquid_*`; `r = 8` pt satin in `aqua_*`) | `28 x 28` pt (`r = 6` pt `liquid_*` / `5` pt `aqua_*`) | `32 x 32` pt (`r = 7` pt `liquid_*` / `6` pt `aqua_*`) |
| **Foreground Vector Glyph** | `26 x 26` pt (`icon_guide.md` 5-layer Studio Color Family plate) | `18 x 18` pt + inline `13px` SFNT AA ellipsis title | `20 x 20` pt |
| **Shelf Outer Radius & Padding** | `22` pt (`liquid_*`) / `16` pt (`aqua_*`), `padding: 6px 10px`, `gap: 6px` | `18` pt / `12` pt, `padding: 6px 10px`, `gap: 6px` | `16` pt / `12` pt, `padding: 5px 8px`, `gap: 4px` |
| **Pinned / Running Hairline Divider** | `1 x 32` pt vertical rule (`pal.separator`) between pinned launchers, unpinned running Wave 7 windows, and `trash` | `1 x 24` pt vertical rule | `1 x 24` pt vertical rule |
| **Bottom Viewport Reservation** | `88` pt (maximized windows never overlap Dock) | `72` pt | `68` pt |
| **Hover Label Presentation** | Centered floating frosted glass tooltip pill `10` pt above slot (`12px` SFNT AA, `>= 7.0:1`) | Inline label (tooltip suppressed) | Centered floating frosted glass tooltip pill `8` pt above slot |

- **Patent-Clean Independent Analytical Spring Lift (`gui_guide.md` §4–5):**
  - Each Dock item owns an independent closed-form analytical DHO `Spring1D` (`src/lib/common/animation/spring.spl`, preset `liquid_press` / `liquid_crisp`, `85–115ms`, `zeta = 0.92–0.96`, max spatial overshoot `<= 0.5%`, `0%` color/opacity overshoot).
  - Hovering item `i` smoothly animates **only item `i`** to `dy = -4.0` pt, `scale = 1.08` (`liquid_*`) or `dy = -3.0` pt, `scale = 1.04` (`aqua_*`; `0.0` pt under `reduced-motion`).
  - **STRICTLY FORBIDDEN:** Neighbor-coupled parabolic/cosine Dock fish-eye magnification waves and Genie mesh-funnel minimize warps. Minimize/restore uses clean damped-spring scale (`1.0 <-> 0.88`) + opacity + vertical translation (`160–180ms`).
- **Active / Running / Minimized Indicators:**
  - Focused window: centered `6x4` pt (`liquid_*`) / `10x3` pt (`aqua_*`) `pal.accent` luminous pill at slot bottom (`0px` neon halo).
  - Open unfocused window: `4x4` pt neutral secondary dot.
  - Minimized window: `0.78` plate alpha + `4x4` pt `1px` hollow ring indicator; clicking restores and focuses the window.

### 3.4 Desktop Background Running Widgets (`.wm-desktop-widget` `Engine2D` Cards)

Rendered on the desktop plane (`z = 12`, strictly behind all managed windows and `>= 12` pt below the `32` pt top menu bar at `top = 60` pt in `liquid_*` / `56` pt in `aqua_*`, `right = 18` pt, `width = 296` pt, `gap = 12` pt):

1. **Background Tasks Widget (`wm_widget_tasks`):**
   - Single-pass `LiquidBlurCache` glass card (`22` pt G2 squircle in `liquid_*` with `6–7` pt outer Snell meniscus; `12` pt `0px`-refraction micro-satin in `aqua_*`; solid opaque `--ui-solid-elevated` when `transparency = off`).
   - Header: `16x16` `status_activity` glyph + `BACKGROUND TASKS` (`11px` uppercase) + live status pill (`● 2 running`, `tnum`) + `22x22` pt integer-snapped vector `pin` and `close` buttons.
   - Body: Up to 3 live subsystem rows (e.g., `Metal MSL Pipeline Warm`, `Workspace Symbol Index`, `Theme Snapshot Check`) with `13px` SFNT title, `11px` `Noto Sans Mono` `tnum` percentage (`100%`, `74%`, `idle`), and `4` pt rounded progress meters.
2. **System Telemetry Widget (`wm_widget_telemetry`):**
   - Header: `16x16` `system_monitor` oscilloscope glyph + `SYSTEM TELEMETRY` + live provenance badge (`Metal · 60 FPS · 6.2 ms`, `tnum`).
   - Body: Real measured host & compositor metrics updated on a coarse `1000ms` timer (`0` idle spin when stationary):
     - `BACKEND`: `metal (Apple GPU)` / `vulkan` / `cpu_simd (NEON)` / `cpu`
     - `COMPOSITE`: `full 6.2 ms (<16 ms) · drag 1.8 ms (<4 ms)`
     - `CACHE / DPI`: `97% blur hit · 2.0x Retina (2560x1600 px)`
     - `24` pt tall anti-aliased `Engine2D` polyline frame-time sparkline (`0` animation under `reduced-motion`).

---

## 4. Multi-Window Hosting of Wave 7 Widget Apps & Studio Apps (`W8-2`)

Every window managed by `MacosHostWmSession` implements a uniform `HostWmClientSurface` trait:
- **Window Chrome (`_draw_studio_window_chrome`)**: Translucent peripheral titlebar (`40` pt), `24x24` Studio app icon (`icon_guide.md` §4.2), SFNT AA title text, right-aligned patent-clean Geometric Capsule controls (`─`, `□`, `×`, `8px` gap — full semantic hover + 2-layer shadow when **focused**; shallow shadow, dimmed `65%` title, and **monochrome neutral capsules** when **unfocused**), and 8-edge live resize handles.
- **Client Viewport (`--app-content-well`)**: `100%` opaque (`0px` backdrop blur) client buffer sized `(win_w - 2, win_h - 41)` logical points (`x scale_factor` physical pixels), receiving routed pointer `(lx, ly)`, scroll wheel, `GUI_EVT_KEYBOARD`, and UTF-8 `GUI_EVT_TEXT_INPUT` events when focused.

### Canonical Hosted Application Matrix (`12` Pinned/Launchable Apps: 4 Studio Core + 4 Wave 7 Widget Apps + 4 System Utilities)

| Group | `app_id` | Window Title | Icon Key (`icon_guide.md` §4.2) | Backing Pure-Simple Client Module | Key Interactive Capabilities Verified in `W8-2` |
|---|---|---|---|---|---|
| **Studio Core** | `simple_browser` | `Simple Browser` | `browser` (`Prism Azure` Orbital Meridian Globe) | `src/app/browser/render_adapter.spl` + `Engine2D` web layout painter (`StudioTextFieldState` URL bar) | Back/Forward/Reload/Home `20x20` vector toolbar, editable URL bar, DOM/CSS page render inside opaque `--app-content-well` |
| **Studio Core** | `cs` | `Caret Studio` (`cs`) | `llm_caret` (`Prism Violet` Prism Neural Caret `^`) | `src/app/llm_caret/` studio adapter + Wave 7 `Sidebar`/`WorkspaceTabs`/`Textarea`/`Inspector` | Multi-room agent list sidebar, opaque conversation & diff transcript well, live UTF-8 prompt input, artifact receipt inspector |
| **Studio Core** | `ide` | `Simple IDE` | `ide` (`Obsidian Graphite` `{}` Split Pane) | `src/app/ide/` workspace adapter + Wave 7 `Tree`/`WorkspaceTabs`/`CommandBar`/`Statusbar` | Expandable `src/` file tree, closeable code tabs, syntax-highlighted `Noto Sans Mono` buffer (`0px` blur), Run action + `tnum` status bar |
| **Studio Core** | `office` | `Simple Office` | `office` (`Emerald Sage` Triple Document Stack) | `src/app/office/` unified Word / Sheets / Slides studio surface | Segmented mode switcher (`Word` editorial page, `Sheets` `tnum` formula ledger grid, `Slides` stage canvas + inspector) |
| **Wave 7 Example** | `w7_controls` | `Widget Controls & Forms` | `liquid_showcase` (`Prism Violet`) | `examples/06_io/ui/pure_simple_examples/widget_controls_app.spl` (`W7-1`) | Control, typography, selection & input `WidgetKind`s x 7 states (`rest`..`error`), **zero** nested dock or desktop top bar |
| **Wave 7 Example** | `w7_data` | `Widget Data & Layouts` | `sheets` (`Emerald Sage`) | `examples/06_io/ui/pure_simple_examples/widget_data_layout_app.spl` (`W7-1`) | Data, collection, navigation, workspace & overlay `WidgetKind`s (`Table`, `Tree`, `Scroll`, `Tabs`, `TabBar`, `NavigationBar`, `CommandPalette`, `Dialog`, `Toast`) |
| **Wave 7 Checker** | `w7_all_checker` | `All-Widgets Checker` | `devhub` (`Obsidian Graphite`) | `examples/06_io/ui/pure_simple_examples/all_widgets_check_app.spl` (`W7-2`) | Live 4-tab interactive inspection (`Controls`, `Data & Lists`, `Navigation & Panels`, `Overlays & States`) inside a movable/resizable Host WM window |
| **System Utility** | `terminal` | `Terminal` | `terminal` (`Obsidian Graphite` `>_`) | Interactive `StudioTextFieldState` command buffer | Live UTF-8 command entry (`help`, `ps`, `theme`, `backend`, `dock`, `clear`) |
| **System Utility** | `files` | `File Vault` | `files` (`Prism Azure` Layered Studio Tab — **zero Finder face**) | File Vault directory browser (`Sidebar` + `Table`) | Places navigation + file row selection |
| **System Utility** | `system_monitor` | `System Monitor` | `system_monitor` (`Obsidian Graphite` EKG) | Live compositor & backend profiler | Per-window texture memory, frame-time histogram, backend provenance inspector |
| **System Utility** | `settings` | `System Settings` | `settings` (`Obsidian Graphite` 8-Tooth Gear) | Live theme / dock / motion / HiDPI preferences | 4-theme cards, 3 dock-mode radio pills, `metal`/`vulkan`/`cpu_simd`/`cpu` backend selector, `reduced-motion` & `transparency` switches |

---

## 5. Retina HiDPI Scaling & `< 16ms` / `< 4ms` Performance Architecture (`W8-3`)

### 5.1 Native Apple Retina (`@2x`) Physical Backing & Pointer Scaling Contract

On Apple Silicon macOS displays (`aarch64-apple-darwin`, typical `scale_factor = 2.0`), softbuffer upscaling of a `1x` logical buffer introduces half-pixel blur on `13px` SFNT glyphs and `1px` keylines. Wave 8 eliminates upscaling blur completely:

1. **Dual Logical / Physical Coordinate Spaces:**
   - **Logical Space (`desk_pt_w x desk_pt_h`, default `1440 x 900` pt):** Used for all window positions `(win_x, win_y, win_w, win_h)`, Dock/menubar layout metrics (`32` pt bar, `56` pt dock slot), and hit-testing.
   - **Physical Backing Space (`phys_w = round(desk_pt_w * scale)`, `phys_h = round(desk_pt_h * scale)`, e.g. `2880 x 1800` px at `2.0x`):** Used for `Engine2D` surface allocation (`MetalBackend` `MTLTexture` / `VulkanBackend` image / `SoftwareBackend` tile buffer), SFNT glyph rasterization (`font_px = round(font_pt * scale)`), `1.25px` superellipse AA, and 1:1 `GuiRenderer.present_staged(phys_w, phys_h)`.
2. **Exact Pointer & Live Scale-Change Handling:**
   - Mouse events (`GUI_EVT_MOUSE_MOVED`, `GUI_EVT_MOUSE_BUTTON`, `GUI_EVT_MOUSE_WHEEL`) convert Winit physical/milli-unit coordinates to logical points via `g.scale_pointer_to_surface(ev.x, ev.y, st.desk_pt_w, st.desk_pt_h)` with `<= 0.5` pt error across windowed, resized, and native fullscreen (`F11`) states.
   - Moving the Host WM window between a `2.0x` built-in Liquid Retina display and a `1.0x` external monitor fires `GUI_EVT_SCALE_CHANGED` (`7`), cleanly reallocating the persistent `Engine2D` physical surfaces and invalidating `LiquidBlurCache` without losing window or client app state.

### 5.2 Frame-Time, Latency & Memory Guardrails

| Operation | Target Budget | Architectural Mechanism |
|---|---|---|
| **Incremental Window Drag / Spring Frame** | **`< 4.0 ms`** (`0 ms` 1:1 pointer lag) | Retained per-window raw staging buffers (`win_ptrs[wid]`) + `g.stage_blit_rect` dirty-union rect `union(old_bounds, new_bounds)` (`~1.6–2.4 ms` measured) — zero client re-render during pure translation |
| **Stationary Peripheral Glass Backdrop** | **`< 0.5 ms`** cache hit | `LiquidBlurCache` (`gui_guide.md` §4) caches the 3-pass Wells Gaussian backdrop for top menubar, Dock, and desktop widgets whenever wallpaper/occluder generation is unchanged (`>= 95%` hit rate) |
| **Full Multi-Window Desktop Composite** | **`< 16.0 ms`** (`>= 60 FPS`) | Persistent `Engine2D` (`metal` GPU shaders / `cpu_simd` ARM64 NEON rows) + interior fast-path skipping per-pixel SDF/Snell/Fresnel math on `> 80%` interior pixels |
| **Cold Startup to Hydrated Desktop** | **`< 450 ms`** (`< 120 ms` Stage-0) | Immediate Stage-0 frame presentation + lazy first-open rendering for closed Dock apps |
| **Long-Lived Residency (`>= 600` frames)** | **`0` unbounded RSS growth** | Pre-allocated staging arenas + `SIMPLE_ARRAY_FREE_QUARANTINE=1` verified caller-owned readback release (`<= +4 MB` steady-state plateau after warm-up) |

---

## 6. Carbon 30-Point Rubric Gates & macOS Host Verification Recipe (Zero Electron)

### 6.1 Host-OS Verification Recipe on `aarch64-apple-darwin`

All verification executes natively on macOS using Pure Simple + `libspl_winit.dylib` + `libspl_metal.dylib` — **never launching Electron, Chromium, or Tauri**:

```sh
# Step 1: Build/verify native macOS SFFI cdylibs (winit AppKit window + Apple Metal GPU)
sh scripts/build/build_spl_winit.shs
sh scripts/build/build_spl_metal.shs
sh scripts/gui/macos-gui-run.shs --self-test

# Step 2: Static typecheck, env-facade guard & Carbon library pack version check
bin/simple check src/lib/common/ui src/lib/nogc_sync_mut/ui src/lib/nogc_async_mut/wm src/app/liquid_showcase
sh scripts/audit/direct-env-runtime-guard.shs --working
sh scripts/build/build-carbon-libs.shs --plan --base origin/release/1.0.0
sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0

# Step 3: Headless deterministic 4-theme x 4-backend Host WM PNG + provenance SDN export
#   Exports liquid_light (default), liquid_dark, aqua_light, aqua_dark across metal, vulkan, cpu_simd, cpu
#   PLUS dock modes (dock, icon-text, compact) and 6-frame analytical spring strips
for backend in metal vulkan cpu_simd cpu; do
  for theme in liquid_light liquid_dark aqua_light aqua_dark; do
    bin/simple run src/app/liquid_showcase/wm_desktop_live.spl \
      --headless --strict-backend --backend="$backend" --theme="$theme" \
      --scale=2.0 --open-apps=ide,simple_browser,cs,office,w7_all_checker \
      --capture="build/ui_audit/wave8_host_wm/wm_${backend}_${theme}.png"
  done
done

# Step 4: Self-terminating native macOS AppKit + Metal live window & synthetic interaction check
#   Verifies GUI_SURFACE_APPKIT=4, @2x Retina backing, <16ms composite, <4ms dirty-rect drag,
#   dock mode switching, status tray clicks, and Wave 7 + Studio client routing (exits automatically)
SIMPLE_GUI_RUN_SKIP_NUDGE=1 sh scripts/gui/macos-gui-run.shs \
  src/app/liquid_showcase/wm_desktop_live.spl \
  --self-test-events --backend=metal --theme=liquid_light \
  --capture="build/ui_audit/wave8_host_wm/wm_live_macos_metal_liquid_light.png"

# Step 5: Automated spec suite
SIMPLE_LIB=src bin/simple test test/03_system/gui/macos_host_wm_pure_simple_spec.spl --mode=interpreter
```

### 6.2 Mandatory Carbon (`Model: "pro"`) 20 + 10 = 30-Point Audit Gates

Every captured PNG (`wm_{metal,vulkan,cpu_simd,cpu}_{liquid_light,liquid_dark,aqua_light,aqua_dark}.png`, dock-mode sheets `dock`/`icon-text`/`compact`, 6-frame spring strips, and `app_icons_catalog_*.png`) MUST be inspected directly via `read_file` alongside `wm_*.provenance.sdn` and `telemetry_receipt.sdn`. **`VERDICT: PASS` requires every single item (`30 / 30`) `>= 9.0/10` AND `>= macOS` (`0` P0/P1 defects):**

| Rubric Block | Criteria (`gui_guide.md` §7 & `icon_guide.md` §7) | Quantified Wave 8 macOS Pass Bar |
|---|---|---|
| **1. Layering, Squircles, Keylines & Shadows** | GUI #1, #2, #3, #4, #5, #9 | Translucent peripheral glass strictly on top bar, titlebars, sidebars, Dock, and desktop widgets; `100%` opaque `0px`-blur `--app-content-well` in `simple_browser`, `cs`, `ide`, `office`, and all Wave 7 windows; smooth `@2x` G2 squircles; 2-layer achromatic shadows (`0` neon halos); crisp focused vs. unfocused monochrome-capsule hierarchy |
| **2. Top Bar, Configurable Dock & Desktop Widgets** | GUI #10, #11, #16, #17 | Top-left **Simple Prism** brand icon + top-right `16x16` monochrome integer-snapped vector status icons (`activity` live dot + count, `wifi`, `battery`, `control_center`, `notifications`, `tnum` clock); configurable `dock` (`56/44/26` pt default), `icon-text` (`44/28/18` pt), and `compact` (`42/32/20` pt) modes with `1x32` pt divider & `0px` overlap; live Tasks & Telemetry desktop widgets at `top: 60/56` pt |
| **3. Retina SFNT Typography & WCAG AAA Contrast** | GUI #7, #8; Icon #6 | Native `@2x` physical SFNT AA rasterization (`Nunito` + `Noto Sans Mono`, `0` `5x7` bitmap fallback, `0` `2x` softbuffer upscaling blur); primary ink & status icons `>= 7.0:1` (AAA), secondary `>= 4.5:1` (AA) over worst-case backdrops via `liquid_solve_adaptive_scrim` |
| **4. Analytical Springs, HiDPI & Frame Budgets** | GUI #12, #13, #14, #15, #18, #20 | Independent `-4` pt / `-3` pt DHO spring Dock lift (`85–115ms`, `C^1` retargeting, `0%` color overshoot, `<= 60ms` `reduced-motion`), **zero** fish-eye wave, `< 16.0 ms` full composite, `< 4.0 ms` dirty-rect drag blit, `0 ms` pointer lag, verified Metal (`gpu_frame_complete == true`) + Vulkan + NEON `cpu_simd` + CPU parity |
| **5. Studio Icons, TUI Companion & Patent Cleanliness** | GUI #6, #19; Icon #1–#5, #7–#10 | All hosted Dock/titlebar/toolbar icons obey `82%` keyline, `n=4.2` (`liquid`) / `r=18.5%` (`aqua`), integer stroke snapping at `16/20/24` pt, `110°` `<= 14%` gradient plates across 5 Studio Color Families, 24-bit TrueColor TUI parity, geometric `─ □ ×` window capsules (`0` red/yellow/green traffic lights, `0` Finder face, `0` Safari compass, `0` Siri orb, `0` Electron/OS trademarks) |
