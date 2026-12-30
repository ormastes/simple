# Carbon Pure-Simple Multi-Backend Widget Example Apps: Complete 43-`WidgetKind` Coverage Across `cpu`, `cpu_simd`, `vulkan` & `metal`

- **Date:** 2026-12-27
- **Status:** Design Ready for Wave 7 Implementation (`W7-1`, `W7-2`, `W7-3`)
- **Target Branch:** `ormastes/simple` `release/1.0.0` (lane `work/rel100-pure-simple-widget-examples`)
- **Canonical Default Theme:** **`liquid_light`** (*Crystal Daylight*) whenever no theme is explicitly specified (`config/themes/theme.sdn:1`, `src/lib/nogc_sync_mut/ui/theme_package.spl:97`)
- **Default Stdlib Family Priority:** **`nogc_async_mut`** (`src/lib/nogc_async_mut/ui/` owning app/session state, async animation ticks, input reducers, and frame-arena lifecycles; `Engine2D` invoked strictly across a leaf HAL render-pass boundary)
- **Normative Guides:** `doc/07_guide/ui/gui_guide.md` (§1–§9), `doc/07_guide/ui/icon_guide.md` (§1–§8)
- **Companion Designs & Execution Plan:**
  - Upstream Desktop Token Contract (Wave 6): `doc/05_design/ui/desktop_dock_status_icons_and_widgets_carbon_2026-12-27.md`
  - Downstream Consumer (Wave 8 macOS Host WM): `doc/05_design/ui/pure_simple_host_wm_macos_carbon_2026-12-27.md`
  - Master Plan: `doc/03_plan/ui/web_gui_theme_carbon_plan_2026-12-26.md`

---

## 1. Executive Summary & Concrete Codebase Gaps

Simple defines **43 canonical `WidgetKind` variants** and **4 `LayoutKind` containers** in `src/lib/common/ui/widget_kind.spl`, backed by a multi-backend Pure-Simple 2D graphics HAL (`Engine2D` in `src/lib/gc_async_mut/gpu/engine2d/engine.spl`) and a native OS windowing SFFI facade (`GuiRenderer` in `src/lib/nogc_sync_mut/ui/gui_renderer.spl`). However, direct audit of the current `release/1.0.0` tree reveals six concrete gaps preventing Pure-Simple widget verification across CPU and GPU backends:

| # | Location in Tree | Concrete Gap Discovered | Wave 7 Resolution |
|---|---|---|---|
| **G7-1** | `examples/06_io/ui/widget_showcase_metal_gui.spl:41-293,349-410` | Hand-draws only ~20 ad-hoc shapes using a hardcoded dark palette (`BG = 0xFF14141Cu32`), legacy 1-bit `5x7` bitmap text (`b.draw_text(..., 6\|7)`, violating `gui_guide.md` §3), single static state, and contains a broken `build_frame(state)` / `ShowcaseState` call site in `run_wm_client()` while `build_frame()` takes zero parameters | Replace ad-hoc hand-drawing with theme-token-driven `DrawIrV3Scene` + SFNT AA (`Nunito` / `Noto Sans Mono`) widget painters across all 4 themes and all 4 `Engine2D` backends |
| **G7-2** | `examples/06_io/ui/widget_showcase_gui.spl:35` & `src/app/ui_showcase/showcase_core.spl:22-26,118-160` | `showcase_core.spl` exercises only **10 of 43** `WidgetKind` variants (`Panel`, `Menubar`, `Scroll`, `Label`, `Input`, `Dialog`, `Statusbar`, `Button`, `Checkbox`, `Progress`), leaving **33** `WidgetKind` variants unverified in Pure-Simple `Engine2D` | Deliver `W7-1` domain example apps (`16 + 14 + 13 = 43` kinds) and `W7-2` unified 43-widget checker app covering 100% of `widget_kind.spl` |
| **G7-3** | `examples/06_io/ui/theme_gallery/{render_gallery_pages.spl,gallery_*.ui.sdn.in}` | The 3 gallery `.ui.sdn.in` templates cover all 43 `WidgetKind` variants, **but** `render_gallery_pages.spl` exports HTML/CSS for Electron (`tools/electron-live-bitmap/theme_gallery_run.js`) rather than running natively in Pure Simple on `Engine2D` (`cpu`, `cpu_simd`, `vulkan`, `metal`) | Parse the canonical `.ui.sdn` trees and typed `UITree` builders directly in Pure Simple and render through `Engine2D` + `GuiRenderer` with zero Electron/Chromium runtime |
| **G7-4** | `tools/theme-four-config/showcase_shell.js` (`W6-2`) vs. Standalone Widget Apps | `W6-2` wraps Electron gallery pages inside `#wm-desktop` chrome (`.wm-top-menu-bar` + `#wm-taskbar`). If Pure-Simple widget apps embed desktop bars or docks, widget pixel-parity tests are polluted by desktop shell chrome and apps suffer double-menubar / nested-dock collisions when hosted inside Host WM windows | Enforce the **Strict Desktop-Chrome Exclusion Law (§2.1)**: Wave 7 widget apps render **zero** `#wm-taskbar` and **zero** `.wm-top-menu-bar` |
| **G7-5** | `src/lib/common/ui/studio_chrome_v2.spl:149` | Falls back to `"liquid_dark"` when `theme_id` is empty/default, contradicting `config/themes/theme.sdn:1` (`default_theme: liquid_light`) | Make **`liquid_light`** (*Crystal Daylight*) the unconditional default across all Wave 7 apps, CLI flags, and `studio_chrome_palette_v2("")` |
| **G7-6** | `src/lib/nogc_async_mut/ui/` vs. `src/lib/gc_async_mut/gpu/engine2d/backend.spl:25` | `nogc_async_mut/ui/` lacks a Pure-Simple GUI widget app runner, while `engine2d_readback_pixels_are_callers` only whitelists `"software"`, `"cpu"`, `"vulkan"`, `"directx"` (omitting `"metal"` and `"cpu_simd"` for frame-buffer quarantine release) | Establish `src/lib/nogc_async_mut/ui/` as the default app/session family and quarantine-verify `"metal"` + `"cpu_simd"` caller-owned readback release |

---

## 2. Architectural Laws for Pure-Simple Widget Example Apps

### 2.1 Strict Desktop-Chrome Exclusion Law (Zero `#wm-taskbar`, Zero `.wm-top-menu-bar`)

Every Wave 7 Pure-Simple widget example application is a **pure client-area widget application**, NOT a desktop shell:

1. **EXPLICITLY EXCLUDED (Forbidden in Wave 7 Apps):**
   - Desktop bottom taskbar / floating Studio Dock (`#wm-taskbar`, `.wm-taskbar-section`, `.wm-taskbar-item`, dock app launcher strips).
   - Desktop top system menu bar (`.wm-top-menu-bar`, `.wm-top-menu-left` brand tray, `.wm-top-menu-right` Wi-Fi / Battery / Control Center / Notifications / system clock tray).
   - Desktop wallpaper backdrop (`#wm-desktop` aurora/veil) and desktop background running widgets (`.wm-desktop-widgets` Tasks / Telemetry cards).
2. **EXPLICITLY INCLUDED (In-Window Application Widgets Only):**
   - All **43 `WidgetKind` variants** from `src/lib/common/ui/widget_kind.spl` and all **4 `LayoutKind` containers** (`Vbox`, `Hbox`, `Grid`, `Fixed`).
   - Application-local `WidgetKind.Menubar` (in-app command strip: `File | Edit | View | Help`), `WidgetKind.NavigationBar` (in-app view breadcrumb/back header), `WidgetKind.TabBar` (in-app section switcher), `WidgetKind.GlassTitleBar` (in-app workspace header component, suppressing outer window `─ □ ×` capsules whenever `WM_APP_MODE=client`), and `WidgetKind.Statusbar` (in-app footer: `Theme: liquid_light | Backend: metal | State: rest`).
3. **Clean Composition into Wave 8 Host WM:**
   - Because every Wave 7 app is free of desktop menubar and dock chrome, Wave 8's Pure-Simple macOS Host WM (`doc/05_design/ui/pure_simple_host_wm_macos_carbon_2026-12-27.md`) mounts any Wave 7 app directly as a managed client surface (`WmContentFrame` / `DrawIrV3Scene`) inside a movable, resizable Studio window without nested docks or duplicate system bars.

### 2.2 `nogc_async_mut` Default Family Priority & Pack Boundary Architecture

Wave 7 enforces **`nogc_async_mut`** (`src/lib/nogc_async_mut/ui/`, Carbon pack `simple_nogc_async_mut`) as the **default stdlib family** for widget application logic, async event/animation scheduling, and deterministic memory ownership:

```mermaid
flowchart TD
    Common["src/lib/common/ui/ (simple_common — Pure Value Models)\nWidgetKind (43), LayoutKind (4), UITree, UIState,\nDrawIrV3Scene, StudioChromePaletteV2, spring.spl"]
    NoGcAsync["src/lib/nogc_async_mut/ui/ (simple_nogc_async_mut — DEFAULT APP FAMILY)\nWidgetAppSession, AsyncSpringClock, StateMatrixController,\nWidgetProvenanceReceipt, FrameArenaOwner (0 GC heap growth)"]
    NoGcSync["src/lib/nogc_sync_mut/ui/ (simple_nogc_sync_mut — SFFI & Font/Icon Kit)\nGuiRenderer (libspl_winit), studio_icon_renderer,\nstudio_font_kit, studio_text_field, widget_draw_ir_font"]
    EngineHAL["src/lib/gc_async_mut/gpu/engine2d/ (simple_gc_async_mut — Leaf 2D/GPU HAL)\nEngine2D: cpu/software | cpu_simd | vulkan | metal"]
    Apps["examples/06_io/ui/pure_simple_examples/*.spl\nshared_runner.spl | shared_data_layout.spl |\nW7-1 widget_controls_app.spl & widget_data_layout_app.spl |\nW7-2 all_widgets_check_app.spl"]

    Apps --> NoGcAsync
    NoGcAsync --> Common
    NoGcAsync --> NoGcSync
    NoGcAsync -->|"Leaf Render-Pass & Caller-Owned [u32] Readback"| EngineHAL
    EngineHAL --> Common
```

- **Zero Per-Frame Allocation Leak Rule:** `WidgetAppSession` (`src/lib/nogc_async_mut/ui/widget_app_session.spl`) owns a pre-allocated raw staging buffer (`raw_alloc` / `rt_write_u32s_to_raw`) for `GuiRenderer` presentation and releases caller-owned `[u32]` readback frames via `heap_release_sole_u32_array` once `engine2d_readback_pixels_are_callers(resolved_backend)` is verified under `SIMPLE_ARRAY_FREE_QUARANTINE=1`.
- **Direct Env/Process Facade Compliance:** All CLI/env/file/time calls in `examples/06_io/ui/pure_simple_examples/**` and `src/lib/nogc_async_mut/ui/**` route through `std.nogc_async_mut.io.{env_ops,file_ops,dir_ops,time_ops}` and `std.cli.cli_util.{get_cli_args}` — never raw `rt_env_get` or `rt_process_run` (`sh scripts/audit/direct-env-runtime-guard.shs --working` = PASS).

### 2.3 Multi-Backend `Engine2D` Matrix & Backend Provenance Contract

Every Wave 7 app accepts `--backend=<name>` (or `SIMPLE_ENGINE2D_BACKEND=<name>`, defaulting to `"auto"` for interactive runs and explicitly pinned in `W7-3` matrix verification) across four required Pure-Simple `Engine2D` backends:

| Requested Key | `Engine2D` Backend Class | Execution Path | Strict Admission Requirement |
|---|---|---|---|
| `cpu` / `software` | `CpuBackend` / `SoftwareBackend` | Pure-Simple scalar / `TILE_SIZE` tiled rasterizer (`scalar_oracle.spl`) | Deterministic reference oracle (`readback_source = "cpu_framebuffer"` or `"software_tile_buffer"`) |
| `cpu_simd` | `SoftwareBackend` (SIMD lane) | Vectorized row kernels (`simd_kernels.spl` + `simd_native_rows.spl`: ARM64 NEON on macOS `aarch64`, AVX2 on `x86_64`) | `native_pixel_rows_enabled() == true` and `engine2d_simd_native_hits() > 0` (`readback_source = "cpu_simd_native_rows"`) |
| `vulkan` | `VulkanBackend` | SPIR-V compute/graphics pipelines (`backend_vulkan_*.spl`: RADV hardware on Linux, MoltenVK/KosmicKrisp on macOS, `llvmpipe` only when `SIMPLE_VULKAN_ALLOW_SOFTWARE=1`) | `vulkan_accepted_compute_submits() > 0`, `vulkan_submitted_device_identity() != 0`, non-empty `readback_source = "vulkan_device_readback"` |
| `metal` | `MetalBackend` | Apple Metal MSL shaders via `build/sffi/libspl_metal.dylib` (`backend_metal.spl` + `backend_metal_font.spl` on `aarch64-apple-darwin`) | `gpu_frame_complete == true` and `read_pixels_gpu_only().len() == w * h` (`readback_source = "metal_gpu_texture"`; **refuse** software mirror fallback) |

#### Mandatory Backend Provenance Receipt (`WidgetBackendProvenanceReceipt`)

Every headless capture (`--capture=<png>`) and `--self-test` run MUST emit a companion SDN receipt (`<capture>.provenance.sdn`) containing:

```sdn
widget_provenance_receipt:
    schema: "simple.ui.widget-provenance/v1"
    app_id: "all_widgets_checker"
    theme_id: "liquid_light"
    desktop_chrome_excluded: true
    has_wm_taskbar: false
    has_wm_top_menu_bar: false
    requested_backend: "metal"
    resolved_backend: "metal"
    readback_source: "metal_gpu_texture"
    device_identity: 4294969152
    device_name: "Apple M-Series GPU (libspl_metal.dylib)"
    gpu_frame_complete: true
    simd_native_row_hits: 0
    fallback_occurred: false
    logical_width: 1440
    logical_height: 960
    physical_width: 2880
    physical_height: 1920
    scale_factor_milli: 2000
    widget_kind_count: 43
    interactive_states_verified: 7
    pixel_count: 5529600
    frame_checksum: 1849204117
    frame_render_us: 5840
```

> **Fail-Closed Rule:** Under `--strict-backend` (mandatory in `W7-3` CI/Carbon gates), if `resolved_backend != canonical(requested_backend)`, `fallback_occurred == true`, `readback_source` indicates a host software mirror on a GPU lane, or `device_identity == 0` on `vulkan`/`metal`, the app exits non-zero (`exit 3`) and refuses to write a passing capture.

---

## 3. Four-Theme Material System, Golden Layering Law & WCAG AAA Contrast

### 3.1 Canonical Four-Theme Token Matrix (`liquid_light` Default)

All Wave 7 apps support all four executive themes (`--theme=liquid_light|liquid_dark|aqua_light|aqua_dark`, accepting `glass_light`/`glass_dark` as wire aliases for `aqua_light`/`aqua_dark`), defaulting unconditionally to **`liquid_light`**:

| Token / Optical Parameter | `liquid_light` (**Default**) | `liquid_dark` | `aqua_light` (`glass_light`) | `aqua_dark` (`glass_dark`) |
|---|---|---|---|---|
| **Family Archetype** | *Crystal Daylight* (`liquid`) | *Abyssal Prism* (`liquid`) | *Clearwater Studio Daylight* (`aqua`) | *Clearwater Pro Graphite* (`aqua`) |
| **Corner Radii (`lg / md / sm`)** | `22px / 14px / 10px` G2 (`n=4`) | `22px / 14px / 10px` G2 (`n=4`) | `12px / 10px / 6px` G2 satin | `12px / 10px / 6px` G2 satin |
| **Opaque `--app-content-well` (`0px` blur)** | `#FCFDFE` (`100%` opaque) | `#0D1322` (`100%` opaque) | `#FFFFFF` (`100%` opaque) | `#1E1E20` (`100%` opaque) |
| **`--app-content-well-secondary` (Cards/Strips)** | `#F3F6FA` | `#121A2D` | `#F5F5F7` | `#252528` |
| **`--color-text-primary` (`>= 7.0:1` AAA)** | `#0F172A` (`17.4:1` on well) | `#F1F5F9` (`16.8:1` on well) | `#1D1D1F` (`16.9:1` on well) | `#F5F5F7` (`14.8:1` on well) |
| **`--color-text-secondary` (`>= 4.5:1` AA+)** | `#475569` (`7.3:1` on well) | `#94A3B8` (`7.1:1` on well) | `#4A4A52` (`8.4:1` on well) | `#B8B8C2` (`7.8:1` on well) |
| **`--color-accent` (Primary CTA / Focus Ring)** | `#0071E3` (white ink `>= 4.7:1`) | `#38BDF8` / `#4F5BD5` CTA | `#007AFF` / `#005FB8` CTA | `#0A84FF` / `#0066B8` CTA |
| **`--color-accent-fg` (Inline Accent Text)** | `#005BB5` (`>= 7.1:1`) | `#7DD3FC` (`>= 8.9:1`) | `#0451A5` (`>= 7.6:1`) | `#4FC1FF` (`>= 8.2:1`) |
| **`--color-error` / `--color-error-fg`** | `#DC2626` / `#B91C1C` (`>= 5.9:1`) | `#F87171` / `#FCA5A5` (`>= 7.2:1`) | `#D42A36` / `#B4232C` (`>= 5.8:1`) | `#FF6B6B` / `#FFA8A8` (`>= 7.0:1`) |
| **Peripheral Chrome Blur & Meniscus** | `28px` 3-pass Gaussian, `185%` sat, `6–7px` outer Snell rim (`ior=1.48`) | `28px` 3-pass Gaussian, `190%` sat, `6–7px` outer Snell rim (`ior=1.48`) | `20px` micro-satin, `140%` sat, `0px` refraction (`ior=1.000`) | `22px` micro-satin, `145%` sat, `0px` refraction (`ior=1.000`) |
| **Switch Checked Knob / Track** | `#FFFFFF` knob on `#0071E3` track | `#FFFFFF` crisp white knob on `#0284C7`/`#38BDF8` track (`7b104ec79f8ce`) | `#FFFFFF` knob on `#005FB8` track | `#FFFFFF` knob on `#0A84FF` track |

### 3.2 Golden Material Layering Law Inside Widget Apps (`gui_guide.md` §2)

Even without desktop taskbar/top-menu chrome, every widget app strictly separates **Opaque Primary Content Wells** from **Single-Pass Peripheral/Overlay Glass**:

1. **Opaque Primary Reading & Editing Wells (`100%` Opaque `--app-content-well`, `0px` Blur):**
   - Root canvas workspace well, `Panel` body, `Card` body, `Table` data rows, `List` viewport, `Tree` / `Treenode` hierarchy well, `Input`, `Textfield`, `Textarea`, `Inspector` property grid, `Scroll` content viewport, and `EmptyState` canvas.
2. **Single-Pass Peripheral & Floating Overlay Chrome (`<= 1` Blur Pass per Pixel, `LiquidBlurCache` Backed):**
   - Peripheral app bars: `GlassTitleBar`, `NavigationBar`, `CommandBar`, `Sidebar`, `UtilityRail`, `TabBar`.
   - Transient floating overlays (rendered in a single overlay z-plane above the opaque well): `Dialog`, `SheetModal`, `CommandPalette`, `ContextMenu`, `Toast`, `Tooltip`.
   - **Hard Invariant:** Never blur a glass widget over another blurred glass widget (`max_blur_passes_per_pixel <= 1`), and run `liquid_solve_adaptive_scrim` under every translucent overlay so text contrast stays `>= 7.0:1` primary / `>= 4.5:1` secondary regardless of underlying content.

### 3.3 Typography, Studio Icons & Patent-Cleanliness

- **SFNT Anti-Aliased Fonts Only (`0` `5x7` Bitmap Fallback):** All widget labels, headings, inputs, tables, badges, and tooltips rasterize bundled SIL OFL fonts via `Engine2DFontOwner` / `studio_font_kit.spl` (`assets/fonts/google-fonts/ofl/nunito/Nunito-Medium.ttf` for UI hierarchy at `11/13/15/18/24px` and `assets/fonts/google-fonts/ofl/notosansmono/NotoSansMono-Regular.ttf` for code, `Table` numeric columns, `Progress` percentages, `StatusChip` counts, and `Inspector` coordinates with `tnum` alignment).
- **Integer-Snapped Studio Action Glyphs (`icon_guide.md` §2 & §5):** Search lenses (`search`), dropdown/tree chevrons, toolbar buttons (`play`, `plus`, `gear`, `reload`, `folder`, `file`, `code`, `check`, `shield`, `bookmark`), and `GlassTitleBar` geometric capsules (`─`, `□`, `×`, `8px` gap) use `draw_studio_action_icon` snapped to integer coordinates at `16/20/24px`. Zero red/yellow/green traffic lights, zero SF Symbols names, zero third-party OS/font trademarks.

---

## 4. Complete 43-Variant `WidgetKind` Specification Matrix

Every variant of `enum WidgetKind` in `src/lib/common/ui/widget_kind.spl` (43/43) is assigned a primary domain app (`W7-1a`, `W7-1b`, `W7-1c`), included in the unified checker (`W7-2`), classified by Golden Layering surface policy, and mapped to explicit interactive states:

| # | `WidgetKind` Variant | `.to_wire()` | Golden Layering Class | Primary `W7-1` App | States Exercised in `W7-1` / `W7-2` | Pure-Simple `Engine2D` Visual & Geometry Contract |
|---|---|---|---|---|---|---|
| 1 | `Panel` | `"panel"` | Opaque secondary well (`0px` blur) | `W7-1b` Data & Layout | `rest`, `focused` | Hairline outer keyline (`--radius-md`), optional header rule, `--app-content-well-secondary` fill |
| 2 | `Text` | `"text"` | Opaque well ink | `W7-1a` Controls & Forms | `rest`, `disabled` | `13px` SFNT AA `Nunito` prose run (`>= 7.0:1` AAA contrast), multi-line word wrap |
| 3 | `List` | `"list"` | Opaque well (`0px` blur) | `W7-1b` Data & Layout | `rest`, `hover`, `pressed`, `focused`, `checked` (selected), `disabled` | `32px` rows, `6px` rounded selection pill (`accent` tint + `1px` keyline), keyboard Up/Down focus ring |
| 4 | `Table` | `"table"` | Opaque well (`0px` blur) | `W7-1b` Data & Layout | `rest`, `hover`, `pressed` (sort header), `focused`, `checked` (row) | Sticky satin header (`11px` uppercase + sort chevron), `1px` row rules, `tnum` numeric columns |
| 5 | `Progress` | `"progress"` | Opaque track + accent fill | `W7-1b` Data & Layout | `rest` (`65%`), `checked` (`100%` complete), `disabled`, `error` | `8px` capsule track, smooth accent bar + `1px` top specular highlight, `tnum` percentage readout |
| 6 | `Menubar` | `"menubar"` | App-local peripheral strip (NO `.wm-top-menu-bar`) | `W7-1b` Data & Layout | `rest`, `hover`, `pressed`, `focused`, `disabled` | `28px` **in-window** menu strip (`File`, `Edit`, `View`, `Tools`, `Help`), dropdown trigger highlight |
| 7 | `Statusbar` | `"statusbar"` | App-local footer strip (`24px`) | `W7-1b` Data & Layout | `rest`, `error` | Top `1px` separator, left mode/status text + right `tnum` cursor/backend/theme telemetry |
| 8 | `Input` | `"input"` | Opaque input well (`0px` blur) | `W7-1a` Controls & Forms | `rest`, `hover`, `focused`, `disabled`, `error` | `32px` height, `--radius-sm`, inset `1px` border, `2px` accent focus ring or crimson error ring + caret |
| 9 | `Tabs` | `"tabs"` | Satin track + sliding active pill | `W7-1b` Data & Layout | `rest`, `hover`, `pressed`, `focused`, `checked` (active), `disabled` | Analytical DHO `liquid_morph` (`145ms`) sliding active pill + crisp bottom rule |
| 10 | `Button` | `"button"` | Neutral glass/satin (`primary` = solid accent) | `W7-1a` Controls & Forms | `rest`, `hover`, `pressed`, `focused`, `disabled`, `error` (destructive) | Neutral frosted standard button (`gui_guide.md` §1), distinct `.primary` accent CTA, `outline`, `text`, `85ms` press spring |
| 11 | `Checkbox` | `"checkbox"` | Control box (`18x18px`) | `W7-1a` Controls & Forms | `rest`, `hover`, `pressed`, `focused`, `checked`, `disabled`, `error` | `5px`/`4px` rounded box, accent fill when `checked` + integer-snapped `2px` white check polyline |
| 12 | `RadioButton` | `"radio"` | Circular control (`18x18px`) | `W7-1a` Controls & Forms | `rest`, `hover`, `pressed`, `focused`, `checked`, `disabled`, `error` | Anti-aliased outer ring + accent annulus & centered `#FFFFFF` `r=3.5px` inner disc when `checked` |
| 13 | `Dropdown` | `"dropdown"` | Opaque/satin trigger + floating menu | `W7-1a` Controls & Forms | `rest`, `hover`, `pressed` (open), `focused`, `checked`, `disabled`, `error` | `32px` capsule/rect trigger with integer chevron + single-pass glass popover list when open |
| 14 | `Textfield` | `"textfield"` | Labeled opaque input group | `W7-1a` Controls & Forms | `rest`, `hover`, `focused`, `disabled`, `error` | Stacked `12px` label + `34px` `StudioTextFieldState` well + helper/validation caption below |
| 15 | `Image` | `"image"` | Framed media surface (`0px` blur) | `W7-1b` Data & Layout | `rest`, `hover`, `focused`, `error` (fallback frame) | Procedural Pure-Simple Studio vector/checkerboard artwork clipped to G2 squircle + `1px` inner border |
| 16 | `Divider` | `"divider"` | `1px` hairline separator | `W7-1a` Controls & Forms | `rest` | `1px` integer-aligned horizontal or vertical rule (`--separator`, `>= 3.0:1` where boundary-bearing) |
| 17 | `Dialog` | `"dialog"` | Single-pass floating modal glass + opaque body well | `W7-1c` Workspace & Overlays | `rest`, `hover`, `focused` | Scrimmed backdrop + 2-layer achromatic umbra/penumbra + title header + neutral/primary action row |
| 18 | `Tooltip` | `"tooltip"` | Single-pass floating micro-glass pill | `W7-1c` Workspace & Overlays | `rest` (visible on target hover/focus) | `12px` SFNT AA label (`>= 7.0:1`), `1px` specular rim, `2-layer` tight shadow, `0px` neon glow |
| 19 | `Tree` | `"tree"` | Opaque hierarchy well (`0px` blur) | `W7-1b` Data & Layout | `rest`, `focused` | Indented guide rails (`16px` per depth), keyboard arrow expand/collapse navigation |
| 20 | `Treenode` | `"treenode"` | Row inside `Tree` (`28px`) | `W7-1b` Data & Layout | `rest`, `hover`, `pressed`, `focused`, `checked` (expanded/selected), `disabled` | Rotating disclosure chevron + `16x16` integer-snapped `folder`/`file`/`code` glyph + SFNT label |
| 21 | `Scroll` | `"scroll"` | Clipped opaque viewport + overlay thumb | `W7-1b` Data & Layout | `rest`, `hover` (thumb expand), `pressed` (thumb drag), `focused` | Scissor-clipped content box, subtle top/bottom scroll-fade indicators, `6px -> 8px` pill thumb |
| 22 | `Textarea` | `"textarea"` | Multi-line opaque editor well (`0px` blur) | `W7-1a` Controls & Forms | `rest`, `hover`, `focused`, `disabled`, `error` | Multi-row text buffer (`>= 3` rows), active line highlight, focus/error validation ring, inner scrollbar |
| 23 | `Heading` | `"heading"` | Typographic display (`18px` / `24px`) | `W7-1a` Controls & Forms | `rest` | Bold/ SemiBold SFNT AA `Nunito` (`24px` hero / `18px` section / `15px` card header, `>= 7.0:1`) |
| 24 | `Label` | `"label"` | Form / control caption (`12px` / `13px`) | `W7-1a` Controls & Forms | `rest`, `disabled`, `error` | Crisp SFNT AA caption bound to control ID, semantic crimson tint in `error` state |
| 25 | `NavigationBar` | `"navigation_bar"` | In-app top navigation header (`40px`) | `W7-1b` Data & Layout | `rest`, `hover`, `pressed`, `focused` | Back chevron button (`back` `20x20` glyph) + centered view title + trailing action button |
| 26 | `TabBar` | `"tab_bar"` | In-app icon+label section switcher (`48px`) | `W7-1b` Data & Layout | `rest`, `hover`, `pressed`, `focused`, `checked` (active), `disabled` | `20x20` integer-snapped action glyphs + `11px` labels + optional numeric notification badge pill |
| 27 | `Card` | `"card"` | Elevated opaque surface (`0px` blur) | `W7-1b` Data & Layout | `rest`, `hover`, `focused` | `--radius-md` (`14px` `liquid` / `10px` `aqua`), `--app-content-well-secondary`, `1px` keyline + soft penumbra |
| 28 | `Switch` | `"switch"` | Pill toggle (`40x22px`) | `W7-1a` Controls & Forms | `rest`, `hover`, `pressed`, `focused`, `checked`, `disabled` | Analytical `liquid_press` (`95ms`) sliding `#FFFFFF` thumb (`18px` disc + contact shadow) over track |
| 29 | `SegmentedControl` | `"segmented_control"` | Recessed capsule track + sliding pill | `W7-1a` Controls & Forms | `rest`, `hover`, `pressed`, `focused`, `checked`, `disabled` | `32px` track, `liquid_morph` (`150ms`) elevated active segment pill (`1px` keyline + catchlight) |
| 30 | `SearchBar` | `"search_bar"` | Pill input well (`34px`, `0px` blur) | `W7-1a` Controls & Forms | `rest`, `hover`, `focused`, `disabled`, `error` | Leading `16x16` integer `search` lens + placeholder/query text + trailing `×` clear button when non-empty |
| 31 | `GlassTitleBar` | `"glass_title_bar"` | Single-pass workspace header (`38–42px`) | `W7-1c` Workspace & Overlays | `rest`, `hover` (capsules), `focused`, `disabled` (unfocused mute) | Bottom radii `0` (no internal notch!), `24x24` app badge + title + optional geometric `─ □ ×` capsules |
| 32 | `Sidebar` | `"sidebar"` | Single-pass translucent navigation rail | `W7-1c` Workspace & Overlays | `rest`, `hover`, `pressed`, `focused`, `checked` (active item) | `180–220px` width, `1px` vertical separator against opaque well, `20x20` glyphs + active pill rows |
| 33 | `CommandBar` | `"command_bar"` | Single-pass unified action toolbar (`38px`) | `W7-1c` Workspace & Overlays | `rest`, `hover`, `pressed`, `focused`, `disabled` | Grouped icon+label action buttons (`play` Run, Stop, `reload`, `gear`), `1px` bottom hairline |
| 34 | `WorkspaceTabs` | `"workspace_tabs"` | Document/editor tab strip (`34px`) | `W7-1c` Workspace & Overlays | `rest`, `hover`, `pressed`, `focused`, `checked` (active tab) | Closeable document tabs (`16x16` `code`/`file` glyph + filename + hover `×` micro-button + dirty dot) |
| 35 | `CommandPalette` | `"command_palette"` | Single-pass floating spotlight modal | `W7-1c` Workspace & Overlays | `rest`, `hover`, `focused`, `checked` (highlighted command) | `460px` floating glass card, `search` query header, filtered command rows + right-aligned `Noto Sans Mono` shortcut pills (`⌘P`, `⌘S`) |
| 36 | `Toast` | `"toast"` | Single-pass floating status banner | `W7-1c` Workspace & Overlays | `rest` (`info`/`success`), `hover` (pause timer), `error` (`danger`) | Semantic `16x16` status icon (`check` / `shield` / `!`), message text (`>= 7.0:1`), `2px` progress timer bar |
| 37 | `SheetModal` | `"sheet_modal"` | Anchored bottom/top glass sheet | `W7-1c` Workspace & Overlays | `rest`, `hover`, `focused` | Top grabber pill (`36x4px`), sheet header + action buttons, single-pass peripheral blur over dimmed parent well |
| 38 | `ContextMenu` | `"context_menu"` | Single-pass floating menu card | `W7-1c` Workspace & Overlays | `rest`, `hover`, `pressed`, `focused`, `checked`, `disabled` | `6px` inset hover highlight row, `1px` group dividers, keyboard shortcut hints, submenu chevron |
| 39 | `Inspector` | `"inspector"` | Opaque trailing property pane (`0px` blur) | `W7-1c` Workspace & Overlays | `rest`, `hover`, `focused`, `error` | `240px` right property sheet, collapsible section headers, `2-col` label + `tnum` coordinate/token editors |
| 40 | `UtilityRail` | `"utility_rail"` | Narrow `44px` icon activity rail | `W7-1c` Workspace & Overlays | `rest`, `hover`, `pressed`, `focused`, `checked` (active tool), `disabled` | Centered `20x20` integer-snapped vector tool glyphs + `3px` left accent active indicator bar |
| 41 | `StatusChip` | `"status_chip"` | Compact semantic pill (`22px` height) | `W7-1a` Controls & Forms | `rest` (`neutral`/`success`/`warning`), `error` (`danger`), `disabled` | `6px` semantic dot + `11px` `600` weight SFNT label (`Online`, `Building`, `Failed`, `>= 7.0:1` ink) |
| 42 | `SelectionPill` | `"selection_pill"` | Multi-filter toggle chips (`28px`) | `W7-1a` Controls & Forms | `rest`, `hover`, `pressed`, `focused`, `checked`, `disabled` | Rounded `999px` (`liquid`) / `6px` (`aqua`) filter chips (`All`, `Mine`, `Flagged`) with `check` tick when `checked` |
| 43 | `EmptyState` | `"empty_state"` | Centered placeholder inside opaque well | `W7-1c` Workspace & Overlays | `rest`, `hover` (CTA action) | `48x48` subtle monochrome Studio vector emblem + `15px` title + `13px` secondary hint + optional CTA button |

**Layout Container Coverage (`enum LayoutKind` in `widget_kind.spl:141-163`):**
- `LayoutKind.Vbox` (`"vbox"`): Vertical flex stack with deterministic gap/padding (`controls_forms_app`, `data_collections_layout_app`, `workspace_overlays_app`, `all_widgets_checker_app`).
- `LayoutKind.Hbox` (`"hbox"`): Horizontal multi-column split & button/pill rows (all 4 apps).
- `LayoutKind.Grid` (`"grid"`): `N x M` uniform & weighted cell matrix (`W7-1a` 7-state control matrix, `W7-2` contact-sheet grid).
- `LayoutKind.Fixed` (`"fixed"`): Explicit `(x, y, w, h)` overlay positioning (`W7-1c` `Tooltip`, `ContextMenu`, `Toast`, `CommandPalette`, `Dialog`, `SheetModal` anchor placement).

---

## 5. Seven-State Interactive Visual & Physics Contract

Every interactive `WidgetKind` MUST implement deterministic state transitions and visual tokens across all **7 canonical widget states**:

| State | Trigger / Flag | Fill & Border Rule | Focus / Accent Ring | Motion & Contrast Invariant |
|---|---|---|---|---|
| **`rest`** | Default idle | Neutral satin/glass on buttons/pills; opaque `--app-content-well` on fields/tables; `1px` `--glass-border-outer` + `1px` top catchlight | None (`0px` outer glow) | Primary ink `>= 7.0:1`, secondary `>= 4.5:1`, control border `>= 3.0:1` |
| **`hover`** | Pointer inside hit rect (`widget_hit_test`) | `+5%` (`light`) / `+7%` (`dark`) surface luminance lift + brightened `1px` top specular catchlight | None | Analytical `liquid_crisp` (`95ms`, `zeta=0.94`, `0%` color overshoot) |
| **`pressed`** | Pointer button down (`widget_set_pressed`) | Recessed `-4%` luminance shift, top catchlight muted `50%`, subtle `scale(0.98)` on standalone buttons/pills | Preserved if focused | Analytical `liquid_press` (`85ms`, `<= 0.5%` spatial overshoot) |
| **`focused`** | Keyboard `Tab` / click focus (`UIState.focused_id`) | Active field background (`--app-content-well`) + `1.5px` accent border | Crisp `2px` `--color-accent` focus ring (`2px` offset on buttons, outer border on inputs); **`0px` wide neon blur** | Instantaneous / `<= 90ms` monotonic alpha fade (`0%` overshoot) |
| **`checked`** | `checked == true` / `selected_index` / `active_index` | Solid `--color-accent` fill (`Checkbox`, `RadioButton`, `Switch`, `SelectionPill`) or elevated active pill (`Tabs`, `SegmentedControl`, `List`, `Treenode`) | Combines cleanly with `focused` / `hover` | Foreground checkmark / knob `#FFFFFF` (`>= 4.7:1` fill contrast, `>= 7.0:1` text) |
| **`disabled`** | `disabled == true` | Desaturated neutral fill (`opacity: 0.52` effective palette blend, zero backdrop leak), shadow suppressed | Suppressed (never receives active focus action) | Pointer & click dispatch blocked in `widget_hit.spl`; `0px` spring lift |
| **`error`** | `error == true` / `status == "error"` | `1.5px` `--color-error` border + subtle `6%` crimson tint well + trailing `16x16` `!` vector indicator + `11px` error caption | `2px` `--color-error` ring when `error + focused` | Error border `>= 3.0:1`, error caption `>= 4.5:1` (`>= 5.8:1` measured) |

---

## 6. Wave 7 Application Suite & File Layout (`W7-1`, `W7-2`, `W7-3`)

### 6.1 Shared `nogc_async_mut`-Backed Runner & Pure-Simple Executable Example Apps

1. **Shared Runner & Data/Layout Primitives (`examples/06_io/ui/pure_simple_examples/` + `src/lib/nogc_async_mut/ui/`):**
   - `examples/06_io/ui/pure_simple_examples/shared_runner.spl` (backed by `std.nogc_async_mut.io.{env_ops,file_ops,dir_ops,time_ops}`, `common.animation.spring`, `studio_chrome_v2`, `studio_icon_renderer`, `studio_font_kit`, `studio_text_field`, and `GuiRenderer`): owns `ExampleConfig` (`DEFAULT_THEME_ID = "liquid_light"`, `--backend=cpu|software|cpu_simd|vulkan|metal|auto`, `--strict-backend`, `--headless --capture=<png>`, `--capture-all-themes=<dir>`), honest backend provenance (`requested_backend`, `resolved_backend`, `readback_source`, `device_identity`), and pure app-canvas lifecycle with **zero desktop `#wm-taskbar` and zero `.wm-top-menu-bar`**.
   - `examples/06_io/ui/pure_simple_examples/shared_data_layout.spl`: shared data, list, table, tree, navigation, workspace, and overlay painters obeying the Golden Layering Law (`--app-content-well` opaque `0px` blur, single-pass peripheral/overlay glass, SFNT AA `Nunito` + `Noto Sans Mono`, `studio_icon_renderer` integer-snapped glyphs).
2. **Domain Widget Example Apps (`W7-1` — `examples/06_io/ui/pure_simple_examples/`):**
   - `examples/06_io/ui/pure_simple_examples/widget_controls_app.spl` (`W7-1a` Controls & Forms): control, typography, selection, and form-input `WidgetKind`s across all 7 interactive states (`rest`, `hover`, `pressed`, `focused`, `checked`, `disabled`, `error`) and 4 themes (`liquid_light` default).
   - `examples/06_io/ui/pure_simple_examples/widget_data_layout_app.spl` (`W7-1b` Data, Layout, Workspace & Overlays): data collections (`Panel`, `Card`, `List`, `Table` sortable `tnum`, `Tree`/`Treenode` expandable, `Progress`, `Image`, `Scroll`), navigation (`Tabs`, `NavigationBar`, `TabBar`, `Statusbar`), and Studio workspace/overlay kinds (`GlassTitleBar`, `Sidebar`, `CommandBar`, `WorkspaceTabs`, `UtilityRail`, `Inspector`, `EmptyState`, `CommandPalette`, `Dialog`, `SheetModal`, `ContextMenu`, `Toast`, `Tooltip`) across `Vbox`/`Hbox`/`Grid`/`Fixed` — **zero** `#wm-taskbar`, **zero** `.wm-top-menu-bar`.
3. **Unified All-Widgets Checker App (`W7-2`):**
   - `examples/06_io/ui/pure_simple_examples/all_widgets_check_app.spl`:
     - Default theme: **`liquid_light`** (`1`=`liquid_light`, `2`=`liquid_dark`, `3`=`aqua_light`, `4`=`aqua_dark`, `T` cycles themes, `R` resets state).
     - Default chrome: **Pure application window** (`has_wm_taskbar = false`, `has_wm_top_menu_bar = false`; covers all 42 pure app-canvas `WidgetKind`s across 4 switchable tabs — `Controls`, `Data & Lists`, `Navigation & Panels`, `Overlays & States` — plus optional in-window `WidgetKind.Menubar` strip for 43/43 wire-kind completeness while strictly excluding the desktop `.wm-top-menu-bar`).
     - CLI modes: `--headless --capture=<png>`, `--capture-all-themes=<dir>`, `--backend=cpu|software|cpu_simd|vulkan|metal|auto`, `--strict-backend`, and `SIMPLE_GUI=1` live `GuiRenderer` interactive window.

---

## 7. Cross-Backend Pixel Parity (`W7-3`) & Carbon 30-Point Audit Gates

### 7.1 Cross-Backend Pixel-Parity Tolerance Matrix

`W7-3` renders the exact same `UITree` + `UIState` seed across `cpu` (`software`), `cpu_simd`, `vulkan`, and `metal` at identical physical dimensions (`1440x960` `@1x` and `2880x1920` `@2x`) and asserts:

| Comparison Pair | Max Per-Channel Delta (`ΔRGB` in `0..255`) | Min Matching Pixel Ratio (`<= 2/255` tol) | Structural & Provenance Invariants |
|---|---|---|---|
| `cpu` vs. `software` | `0` (bit-exact `frame_checksum` match) | `100.00%` | Identical layout rects & glyph baselines |
| `cpu` vs. `cpu_simd` | `<= 1` (`1 LSB` fixed-point rounding max) | `>= 99.95%` | `simd_native_row_hits > 0`, `0` clipped edges |
| `cpu` vs. `vulkan` | `<= 2` interior / `<= 6` AA curve boundary | `>= 99.20%` | `resolved_backend == "vulkan"`, `device_identity != 0`, `0` font baseline drift |
| `cpu` vs. `metal` *(macOS)* | `<= 2` interior / `<= 6` AA curve boundary | `>= 99.20%` | `resolved_backend == "metal"`, `gpu_frame_complete == true`, `readback_source == "metal_gpu_texture"` |

### 7.2 Mandatory Carbon (`Model: "pro"`) 20 + 10 = 30-Point Audit Gates

Every rendered PNG sheet from `W7-1`, `W7-2`, and `W7-3` across **`liquid_light` (default)**, `liquid_dark`, `aqua_light`, and `aqua_dark` MUST be opened directly via `read_file` (never judged from text logs alone) and graded against `doc/07_guide/ui/gui_guide.md` §7 (20 GUI items) and `doc/07_guide/ui/icon_guide.md` §7 (10 Icon items). **`VERDICT: PASS` requires all 30 items `>= 9.0/10` AND `>= macOS` (`0` P0/P1 defects):**

| Audit Dimension | Applicable Rubric Items | Wave 7 Hard Pass Criteria |
|---|---|---|
| **Desktop-Chrome Exclusion & Golden Layering** | GUI #1, #10 (N/A desktop bar -> verified in-app `NavigationBar`/`TabBar`/`GlassTitleBar` separation), #17 | `0` `#wm-taskbar` or `.wm-top-menu-bar` pixels in standalone widget apps; `100%` opaque `0px`-blur `--app-content-well` behind `Table`, `List`, `Tree`, `Input`, `Textfield`, `Textarea`, `Inspector`; `<= 1` blur pass on overlays |
| **Optical Geometry, Borders & Shadows** | GUI #2, #3, #4, #5, #9 | `22/14/10px` G2 squircles + confined `6–7px` Snell meniscus in `liquid_*`; `12/10/6px` `0px`-distortion micro-satin in `aqua_*`; `1px` keyline + `1px` top catchlight; 2-layer achromatic shadows (`0` neon halos) |
| **43-Widget & 7-State Hierarchy** | GUI #11, #16, #17 | All 43 `WidgetKind`s distinctly styled and non-overlapping; neutral frosted standard `Button` vs. solid accent `.primary` CTA; crisp `rest`/`hover`/`pressed`/`focused`/`checked`/`disabled`/`error` states; white `Switch` knob in `liquid_dark` |
| **SFNT Typography & WCAG AAA Contrast** | GUI #7, #8; Icon #6 | Bundled `Nunito` + `Noto Sans Mono` SFNT AA at `11/13/15/18/24px` (`0` `5x7` bitmap fallback); `tnum` alignment in `Table`/`Progress`/`StatusChip`; `>= 7.0:1` primary text, `>= 4.5:1` secondary/error, `>= 3.0:1` control boundaries |
| **Analytical Springs & Accessibility** | GUI #12, #13, #14, #15, #20 | Closed-form DHO `spring.spl` (`85–165ms`), `C^1` interruptible retargeting on `Tabs`/`SegmentedControl`/`Switch`, `0%` color/opacity overshoot, `<= 60ms` `reduced-motion` settle, `< 16ms` full frame / `< 4ms` dirty widget update |
| **Patent-Clean Controls & Studio Glyphs** | GUI #6, #18, #19; Icon #1–#5, #7–#10 | Geometric `─ □ ×` capsules (`8px` gap, `0` traffic lights); integer-snapped `16/20/24px` action glyphs (`>= 1px` clear gaps, `0` fractional blur); `24-bit` TrueColor TUI companion widget parity; `0` Finder/Safari/SF-Symbols trade dress |

### 7.3 Headless & Host Verification Commands (Zero Electron)

```sh
# 1. Static typecheck & env/pack guards
bin/simple check src/lib/common/ui src/lib/nogc_sync_mut/ui src/lib/nogc_async_mut examples/06_io/ui/pure_simple_examples
sh scripts/audit/direct-env-runtime-guard.shs --working
sh scripts/build/build-carbon-libs.shs --plan --base origin/release/1.0.0
sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0

# 2. Pure-Simple unit & cross-backend parity specs (headless, zero GUI window popups)
SIMPLE_LIB=src bin/simple test test/01_unit/app/ui/pure_simple_examples_spec.spl --mode=interpreter
SIMPLE_LIB=src bin/simple test test/02_integration/ui/pure_widget_backend_parity_spec.spl --mode=interpreter

# 3. Deterministic 4-theme x multi-backend PNG + provenance export (for Carbon read_file audit)
for backend in cpu cpu_simd vulkan metal; do
  bin/simple run examples/06_io/ui/pure_simple_examples/all_widgets_check_app.spl \
    --headless --strict-backend --backend="$backend" \
    --capture-all-themes="build/ui_audit/wave7_widgets/${backend}"
done
```
