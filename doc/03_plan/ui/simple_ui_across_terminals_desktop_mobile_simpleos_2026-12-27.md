# Simple UI across terminals, desktop, mobile and SimpleOS

**Design and implementation plan · 27 December 2026 KST**  
**Recommended design** — Reuse Simple’s layout engine and session. Make the local host own the outer window by default. Give the application one set of controls that can move between a title bar, toolbar, mobile navigation bar and terminal command row.

## 1. What an application author should have to do

**For a standard form, the target is zero mobile-specific UI code.** Provide an app identity and entry point once, select build targets and use the existing controls. A list and editor need a hint identifying the two panes. A custom canvas, desktop daemon or privileged tool needs explicit alternatives for the operations a phone or terminal cannot perform.

Consider a notes app with two open documents. On a Mac, its tabs, search field and New button sit beside the system controls when space permits. At phone width the active note stays open, a document switcher replaces the tabs, and Find opens the same editor field. In a terminal the current note, search and New remain reachable by keyboard. When running inside a desktop hosted in one native window, moving the note window exposes the app underneath without moving the outer window.

| Developer task | Minimum change after this plan | Work that remains explicit |
|---|---|---|
| Launch the same app in TUI or GUI | One entry and one action handler. The shell provides a mode command. | Provide text summaries or equivalent commands for graphics-only tasks. |
| Resize a GUI from desktop to phone width | None for standard controls in flexible containers. | Mark ambiguous pane roles, specify what Back means and give custom controls a minimum size. |
| Ship Android or iOS | Reuse that entry. Generate the mobile manifest from package metadata. | App identity, permissions, icons, file access, signing, OS lifecycle and device validation. |
| Add controls to a title bar | Mark existing widgets for placement once. | Optional priority, width and collapse behavior. No per-OS event handlers. |
| Switch or add themes | Choose System or an installed ID. Register a data package for a new design. | Supply semantic colors, accessible states, material and icon fallbacks. |
| Run inside the hosted WM or SimpleOS | Bind the same session to a managed surface. | A process-isolated client must speak the window protocol and honor close, resize and lifetime rules. |

This document distinguishes **source observations**, **proposed behavior** and **acceptance tests**. The inspection used [Simple release/1.0.0](https://github.com/ormastes/simple/commit/521d0bf07c30b416a800eeb147b10f949564e1c6) and [SimpleOS main](https://github.com/ormastes/simple-os/commit/f5ac8cdaf8f926104be648b890a01b76898e6a78). Section 8 reports standalone checks of the proposed rules. Application builds, signed packages, device tests, QEMU and performance measurements remain to be run.

**Contents** — [Source audit](#2-source-audit) · [App migration](#3-app-migration) · [Layout](#4-one-layout-decision) · [Mode switching](#5-switching-a-live-session) · [Title bars](#6-title-bars-and-toolbars) · [Themes](#7-switching-and-adding-themes) · [Worked checks](#8-worked-checks) · [WM](#9-one-window-manager-core) · [Performance](#10-performance-memory-and-storage) · [Delivery](#11-implementation-order) · [Verification](#12-acceptance-tests)

## 2. Source audit

### Reuse and repair

| Area | What is in the pinned source | Consequence |
|---|---|---|
| Layout | [`compute_layout_with_space`](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/layout.spl#L121-L215) accepts a `ConstraintSpace` for cells or pixels and implements horizontal, vertical, grid and fixed layout. [Profiles](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/profile.spl#L50-L123) use 600/840 width and 480/900 height for GUI. TUI uses 80/160 on **both** axes. | Keep the solver. Make units explicit, classify terminal rows separately and measure text in the target units. |
| Responsive declarations | [Builder](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/builder.spl#L700-L729) writes `responsive_*`, `responsive_cols_*` and `show_when_*`. The reviewed [layout path](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/layout.spl#L191-L223) reads effective layout and visibility without a profile parameter. [Existing specs](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/test/01_unit/app/ui/responsive_widget_spec.spl) test the properties. | Resolve declarations before measurement and test actual rectangles, focus and hits. Audit any pre-resolving caller first so each property is applied once. |
| Mobile navigation | [Scaffolds](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/adaptive_scaffold.spl#L45-L132) choose bottom, rail, sidebar and one or two panes. [Mobile A2UI](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/mobile_a2ui_host.spl#L94-L136) makes a second decision and [writes the result over the built root](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/mobile_a2ui_host.spl#L260-L282). | At 390 × 460 portrait with navigation items, A2UI says rail while the scaffold builds a bottom row. At 900 × 390 touch, the two-pane policies disagree. These are first regression cases. |
| Scale | [Android profile](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/android/insets.spl#L49-L93) uses permille. [Android host](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/gc_async_mut/ui/android_vulkan_host.spl#L189-L194) divides density by 160 into an integer and [uses it for layout](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/gc_async_mut/ui/android_vulkan_host.spl#L281-L296). | At 420 dpi, 1,200 physical pixels and zero insets, the profile sees 457 logical units. The host can lay out 600. The same window crosses a breakpoint by changing code path. |
| Session | [Resize dispatch](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/nogc_sync_mut/ui/session.spl#L435-L458) reapplies registered profile roots on rotation. [Backend setter](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/nogc_sync_mut/ui/session.spl#L539-L555) retains the old dimensions. [Widget storage](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/widget_store_ops.spl#L38-L65) uses global buckets keyed by node ID. | Reflow on size changes even when orientation stays the same. Do not interpret a terminal’s 80 × 24 as GUI pixels. Prevent two apps named `root` and `save` from sharing values. |
| Presentation | [`RenderBackend`](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/backend.spl) consumes UI state. [`ScreenHost`](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/screen_host.spl#L32-L46) consumes DrawIR and polls input. [Backend factory](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/ui/backend_factory.spl#L81-L141) includes TUI, Tauri, Android Vulkan and iOS Metal. Its `os` case constructs a BrowserBackend. | Keep both existing interfaces. A backend name alone cannot prove attachment to the OS compositor. |
| Native mobile drawing | The DrawIR v3 conversion in [Android](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/ui.android_vulkan/backend.spl#L71-L98) and [iOS](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/ui.ios_metal/backend.spl#L68-L95) emits the literal string `"text"` and maps other available geometry to rectangles. A [separate session route](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/ui.android_vulkan/backend.spl#L328-L338) calls the GUI host. | Fix or bypass the lossy conversion. Test both entry points with real glyph runs, images, clips and composition. Do not generalize this defect to every renderer. |
| Desktop frame | [CSD v1](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/doc/05_design/custom_titlebar_csd_v1.md#L10-L31) deliberately chose uniform Studio controls. [Default flag](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/runtime/spl_winit/src/lib.rs#L514-L524) and [window creation](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/runtime/spl_winit/src/lib.rs#L660-L689) hide macOS buttons or disable native decoration. The [live showcase](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/liquid_showcase/wm_desktop_live.spl#L2109-L2119) also disables decorations explicitly. | Changing a theme will not restore native behavior. Change window creation, opt-in callers and [legacy tests](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/test/03_system/ui/csd_hover_wm_browser_event_perf_spec.spl#L131-L162) together. |
| Title controls | [HTML helpers](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/html_window.spl#L31-L73) already emit a field and button. [Themed chrome](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/wm_theme_chrome_layout.spl#L189-L209) assumes a right-aligned control group. [Hosted hit testing](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/compositor/host_compositor_core.spl#L3887-L3897) recognizes a right close and three left controls. | Implement one set of actual window controls and one hit map. Preserve HTML as a projection of the same controls. |
| Hosted app | The [browser shared-WM branch](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/ui.browser/app.spl#L615-L654) returns into a title-and-size loop before validating the requested file. [Showcase WM](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/ui_showcase/hosts/host_wm.spl#L107-L135) returns success with export disabled and writes PPM for diagnostics when enabled. [Hello World](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/hosted_apps/hello_world_client.spl) and [File Manager](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/hosted_apps/file_manager_client.spl) clients are stubs in this checkout. | A running window loop or a frame file cannot prove the requested app is running. Verify action, model revision, resulting pixels and presentation together. |
| Hosted input | [Content targeting](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/compositor/host_compositor_core.spl#L1511-L1537) and [GUI dispatch](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/compositor/host_compositor_core.spl#L1605-L1661) assume offsets 4/32 and subtract 8/36 plus a browser adjustment. The latter recreates a session, sends resize and damages the entire window on each pointer event. | Replace duplicated constants and retain a session per live surface. Compare against [theme-dependent insets](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/window_scene.spl#L826-L845) at fractional DPI. |

### Ownership and compatibility

Use the boundaries in [Simple GUI completion](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/doc/04_architecture/simple_gui_completion.md#L11-L66), [mobile completion](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/doc/03_plan/platform/mobile/simple_gui_android_ios_completion_plan.md) and [WM rendering hardening](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/doc/03_plan/os/desktop/wm_window_render_api_hardening_plan.md). The [old OS tree is frozen](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/os/README.md). Keep portable geometry, widget semantics, theme types, gestures and frame validation in `ormastes/simple`. Keep OS and hosted-desktop integration in `ormastes/simple-os`. The SDK must be able to build an ordinary app without the OS checkout. Pin the shared UI package version in both builds and run their integration suite before advancing it.

This proposal changes the **default decoration policy** from CSD v1. Retain its optional native calls, dirty-region staging and explicit Studio mode. Continue the earlier Studio asset, x86 WM and SPM delivery plans through their existing tests and package formats. Use the existing mobile manifest and one shared WM implementation.

## 3. App migration

### What the current source accepts

The [UI command router](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/ui/main.spl#L54-L121) exposes separate launches. The [GUI detector](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/ui/detect.spl#L24-L50) can select a headless path, Tauri, Electron or the Simple browser. Specify and record the actual renderer for parity tests.

```sh
simple ui tui notes.ui.sdn
simple ui gui notes.ui.sdn
```

For an app with a Simple entry point, start with this `mobile.sdn` shape. The [manifest defaults](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/nogc_sync_mut/package/mobile/manifest.spl#L60-L99) already set native, auto GPU, adaptive layout and static AOT with JIT and subprocess fallback disabled. [Parsing](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/nogc_sync_mut/package/mobile/manifest.spl#L110-L124) starts with empty ID and entry. Set real name and version as well. For a declarative-only app, generate a tiny static entry that loads its bundled UI and binds the existing actions.

```sdn
application:
    id: org.example.notes
    name: Notes
    version: 1.0.0
    entry: src/main.spl
```

The following are **planning examples** for a project containing that entry. A successful dry run verifies neither native output nor display on a phone.

```sh
simple package --target android --gui native --gpu vulkan --manifest mobile.sdn --dry-run
simple package --target ios --gui native --gpu metal --manifest mobile.sdn --dry-run
spm app pack --target=android --renderer=tauri --format=apk --manifest=mobile.sdn --dry-run
```

The reviewed [SPM mobile parser](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/package/mobile_cli.spl#L112-L164) requires Tauri and dry-run. Keep the direct Simple packager and SPM on one planner. [Dependency discovery](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/nogc_sync_mut/package/mobile/planner.spl#L187-L233) skips unresolved imports and collects [backend paths](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/nogc_sync_mut/package/mobile/planner.spl#L341-L370) separately. Resolve them through the same module mechanism used by compilation. Check `mod.spl` assumptions against [Android](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/gc_async_mut/ui/android_vulkan_host.spl), [iOS](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/gc_async_mut/ui/ios_metal_host.spl), [Vulkan](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/nogc_sync_mut/gpu/vulkan_android/__init__.spl) and [Tauri](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/ui.tauri/__init__.spl) sources. Fail with the importer, target and missing dependency before claiming a complete package.

### A small change possible with the current builders

For a desktop list and editor, this illustrative fragment replaces a fixed horizontal split using existing Simple symbols. The caller supplies the current logical client size, platform hint, touch capability, unique surface prefix, list and editor. Keep the selection in the app model and set `detail_open` from navigation state. Connect the Back action to that state. Rebuild the affected subtree when its profile changes.

```simple
use common.ui.viewport.{new_viewport}
use common.ui.form_factor.{compute_form_factor}
use common.ui.adaptive_scaffold.{list_detail_scaffold}

val vp = new_viewport(client_w, client_h, "gui")
val ff = compute_form_factor(vp, platform, touch)
val body = list_detail_scaffold(surface_prefix, note_list, editor, ff, detail_open)
```

This is the existing width-based behavior. For now, pass the resulting body to the existing app shell and keep ordinary toolbar controls in client space. The new policy in section 4 will account for pane minima and short windows. An app that already uses the scaffold should inherit that fix directly.

### The proposed developer interface

The existing [builder](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/builder.spl#L74-L148) supplies ordinary widgets. Keep an app’s existing search and New actions. A minimal migration would look like the following **design pseudocode**. `with_app_header` and `adaptive_pair` are new helper proposals. Equivalent SDN loader fields should compile to the same typed description. No new language syntax is needed.

```simple
val docs = tabs("docs", ["Notes", "Draft"])
val find = text_field("find", state.query, "Find")
val add = button("new", "New", "note.new")

# Previously the app used row("workspace", [note_list, editor]).
val workspace = adaptive_pair("workspace", note_list, editor, state.open_note)
val root = with_app_header(workspace, docs, find, [add])
```

For an existing toolbar in a `.ui.sdn` tree the alternative is to annotate its child IDs. This **proposed optional block** belongs to the UI description. It can be omitted for ordinary forms. Do not also declare the same controls in a generated mobile tree.

```sdn
presentation:
    list: note_list
    detail: editor
    header:
        tabs: docs
        search: find
        actions: [new]
```

- The compiler resolves each reference once, rejects duplicate ownership and retains the original toolbar as the fallback location. Preserve its layout when annotations are absent. The adapter moves the view or exposes an action proxy. Only one live field owns the caret and input method.
- Bind document identity to immutable document IDs. The current [`tabs` builder](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/builder.spl#L326-L338) creates label nodes with positional IDs. Add a keyed variant that retains selection across insertion, reorder and close. Keep the old API for fixed labels.
- Add a targeted lint diagnostic for absolute layouts, minimum widths above a compact viewport, actions reachable only by hover, hotkey or drag, unlabeled icon controls, unbounded lists and host-only calls. Each finding includes the widget ID, source location, affected target and smallest fix. Never infer destructive actions or hide them silently.
- Keep domain code unchanged for portable operations. Bind file dialogs to scoped document pickers and streams, system sharing to a local service, and desktop subprocess features to a supported adapter or clearly labeled remote operation. Store the last route and draft atomically on suspension. Resume without duplicating a save or network command.

| Existing app pattern | Automatic behavior | Smallest manual addition |
|---|---|---|
| Settings, login, preferences | Wrap labels, stack fields, scroll to focused input, place primary action within reach. | Usually none. Identify validation and submit actions if currently implicit. |
| Files, Notes, mail | Single route on narrow screens and split view when both panes fit. | Mark list and detail, selection key, Back and unsaved-change handling. |
| Browser, IDE, Office, Caret | Move tabs to a switcher, secondary tools to overflow and inspectors to sheets. | Identify main editor, trusted address field, relevant commands and which panels can close. |
| CAD, game, chart, video | Preserve a canvas, its aspect behavior and app-defined coordinate transform. | Provide zoom, pan, keyboard and touch actions. Give terminals a meaningful data or command view. |
| OS control or local agent | Show scoped read-only status where authority is missing. | Define an authorized local or remote service, or declare the function unavailable on that platform. |

## 4. One layout decision

**Classify the available window or pane.** A narrow desktop window and a phone can both need one pane. They still have different input devices, system controls and safe areas. This follows [Android window classes](https://developer.android.com/develop/adaptive-apps/guides/use-window-size-classes), [Compose list-detail](https://developer.android.com/develop/ui/compose/layouts/adaptive/list-detail), [Flutter adaptive design](https://docs.flutter.dev/ui/adaptive-responsive) and [GNOME adaptive layouts](https://gnome.pages.gitlab.gnome.org/libadwaita/doc/1-latest/adaptive-layouts.html). Retain Simple’s three class names. Treat wider Android classes as extra capacity within Expanded until an application needs a third pane.

```mermaid
flowchart TD
    A["State, actions and widget roles"] --> D["Resolve presentation"]
    B["Window metrics and input capabilities"] --> D
    C["Theme metrics and host reservations"] --> D
    D --> E["Measure and arrange visible nodes"]
    E --> F["Committed layout and transform"]
    F --> G["Cell grid or DrawIR"]
    F --> H["Hit map, focus and accessibility"]
    F --> I["Window controls and drag regions"]
    H --> J["Route a single action"]
    J --> A
```

### Metric contract

1. The host supplies a surface ID, generation, physical bounds or cell grid, scale as a ratio, font scale, direction, pointer types, hover, keyboard, safe regions, system control rectangles, folds and keyboard occlusion. A touch laptop can also have a mouse. Keep device class as a hint.
2. Convert to window-local units once. Use density-independent units on Android, points on Apple platforms, desktop logical units or integral terminal cells. Preserve fractional precision until pixel projection. When calling the present solver with an already scaled space, do not apply a second device transform. Round shared edges together, use half-open rectangles and invert the same transform for input.
3. Calculate permanent safe regions from the **union** of overlapping exclusions. Avoid subtracting a native title bar when the API already supplies its client area. Split at a separating hinge. No button, field or caret spans an inaccessible region. Use [Android insets](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/android/insets.spl#L72-L93) and [iOS helpers](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/ios/insets.spl#L244-L284) as starting points.
4. Classify the stable safe window first. Reserve the chosen navigation, header and local padding before measuring children. The keyboard changes the usable editor viewport and scroll position. Keep the navigation class stable through transient keyboard animation unless the window itself changes. Use the actual keyboard rectangle for floating keyboards.
5. Resolve orientation and size overrides into a read-only view of the base tree. Apply visibility first, then container layout and column count, then style and measured minima. A hidden subtree has no input or accessibility targets. Check spans, wrapping, scrolling and minimum targets before accepting a candidate. If a layout fails, try the next less demanding candidate in a bounded order.
6. Publish one revision of geometry, clips, transforms, z-order, navigation kind, pane visibility, hit map and accessibility bounds together. Derive A2UI metadata from that result. The [widget drawing entry](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/widget_draw_ir.spl#L1049-L1086) should consume this resolved geometry instead of measuring a second time. A WebView or native toolbar may own final text measurement. Return actual bounds before enabling the corresponding hit regions.

### Default rules for the Notes pilot

Dimensions below are logical and measured after permanent host exclusions. Numbers other than the existing GUI and column thresholds are proposed starting values. Localized text, larger fonts and accessibility settings can require more space.

| Stable available space | Navigation | Content and action placement |
|---|---|---|
| GUI width below 600 | Bottom destinations on touch, menu on pointer desktop. On a short landscape touch window use a rail only if 72 + 320 fits. | One route. Back returns to the original selection. Open search expands in place or in a sheet. |
| GUI 600–839 | 72-unit rail, collapse to menu if measured minimum fails. | One primary pane with optional overlay. Keep the selected document when switching. |
| GUI 840+ and height at least 480 | Prefer 240-unit sidebar plus two panes, then rail plus two, then rail with one pane. | Example minima are 264 list + 16 separator + 440 editor. At width 840 a rail fits with two panes. A sidebar fits from 960. |
| GUI height below 480 | Use a rail when wide enough. Preserve the full editor height. | One primary pane in the pilot. A 900 × 390 phone shows the selected editor. |
| TUI width below 80, 80–159, 160+ columns | Command menu, compact command strip, then optional side list. | Compute rows independently. Start with below 24, 24–39 and 40+ rows. Require measured cell minima for each split. Hide decorations before commands. |

Measure grapheme clusters and display width for Hangul, combining characters and wide emoji. Reserve both cells for a wide glyph and clip only on a cluster boundary. A terminal with 80 columns cannot afford the GUI’s 72-unit rail. Use a compact command row or palette. Map focus by semantic ID and keep one shortcut registry. Honor terminal capabilities for color, mouse and pasted text.

## 5. Switching a live session

Separate **launch selection**, **live handoff** and **building for another OS**. Packaging an Android or iOS app reuses source and state contracts. Moving a running desktop process onto a phone or synchronizing documents between machines is outside this switch.

| Owner | State kept through a switch | State rebuilt for the target |
|---|---|---|
| App and `UISession` | Documents, drafts, undo, active tab, selection, routes, dirty flags, user theme choice, pending command IDs | Platform services bound to the new host |
| Surface | Focused semantic ID, caret and selection as grapheme offsets, scroll anchor ID and offset, dialog stack | Viewport, focus ring, cell or pixel bounds, accessible elements |
| Host | Stable app and surface identity | Native handle, IME context, captures, textures, font atlas, frame queues and input adapters |

**Proposed command** — Add `View → Switch presentation` to the GUI and `presentation.switch` to the terminal command palette. List available targets and reasons for unavailable ones. On mobile offer a terminal-style view inside the existing app if bundled. A physical terminal is optional. A compact GUI preview is available independently of a mobile package.

1. Probe the target’s capabilities before disturbing the current host. A GUI without a terminal can attach a supported terminal host or report `NoTerminal`. A TUI without a display stays usable. Respect explicit backend choices and report software fallback.
2. Retain one domain session. Stop input at an event-sequence boundary, complete or explicitly cancel preedit through the current IME, cancel captures and stage subsequent domain updates in order. Never replay a provisional IME string as committed text.
3. Attach the target with a fresh generation and actual dimensions. Resolve its theme, rebuild presentation from stable IDs, restore the nearest visible focus and scroll anchor and prepare the first complete frame. Keep the old view recoverable. If memory is tight retain state and rebuild the old view on failure.
4. Commit after the target acknowledges a first valid frame and can accept input. Route input to one generation only. Restore the terminal cursor, echo, screen and mouse modes on detach, exceptions and exit. Retire old GPU and native resources after completion.
5. On timeout or failure, discard the pending host, restore the old focus and repaint. Pending app commands complete at most once. For existing [process-based launchers](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/ui/backend_loader.spl#L79-L90), use an authenticated local session connection and a single command owner, or label the operation as restart with restore until handoff exists.

Scope the widget store by `(session, surface, local widget ID)`, with a generation on reusable handles. Intern IDs during tree construction. Use typed handles in the hot path. Release the scope on close. A window ID alone is insufficient when a replacement app reuses it.

## 6. Title bars and toolbars

**Default to local window behavior.** Keep application drawing in Pure Simple. A thin host adapter supplies real window mechanics and reserved rectangles. This design works with the current bridge and gives Pure Simple its own complete title-bar renderer. The native path has no dependency on HTML, Tauri or a browser.

### Three independent choices

| Proposed option | Values | Meaning |
|---|---|---|
| `frame` | `auto`, `native`, `integrated`, `client`, `none` | Who owns the outer frame. Auto is the default. Native leaves OS controls untouched. Integrated uses documented host extension areas. Client draws the frame. None is for intentional borderless surfaces. |
| `style` | `host`, `neutral`, `mac`, `windows`, `desktop`, `studio`, `mobile` | Layout conventions for **Simple-owned** controls. Host follows the local convention. Neutral uses a compact title, leading navigation and trailing actions. Desktop reads the platform’s button layout when available. |
| `theme` | `system` or canonical package ID | Colors, typography, spacing, contrast and effects. Choosing Aqua or dark does not change which side owns Close. |

Styles cannot move native traffic lights or caption buttons. A user who requests Mac-style controls on Windows can select a Simple-drawn frame or use that style for **inner** managed windows. Keep Windows behavior for the real outer window. Mobile style maps actions into app navigation and does not fabricate desktop system buttons. Offer a separate explicit desktop-in-a-window mode on tablets.

**Resolution order** — Respect mandatory platform reservations and accessibility first. For normal desktop windows, preserve a user’s explicit frame preference. With `auto` and no header controls, request standard decoration. With controls, prefer a qualified integrated area. If unavailable, keep native decoration plus a single Simple command row. On a compositor requiring client decorations, draw the local-style frame and controls once. A managed child always uses the shared WM renderer. A dialog, borderless tool or fullscreen surface has an explicit role and an accessible escape path.

Keep `SIMPLE_GUI_CSD=0` as a compatibility request for native decoration and `=1` for the existing Studio client frame when no per-window choice exists. Unset becomes `auto` after platform validation. Audit unconditional `set_decorations(false)` callers. Older runtimes without the capability query use the verified legacy configuration and expose the resolved mode. Never paint a second set of controls while waiting for an asynchronous decoration change.

### Host adapters and fallback

| Target | Integration to implement | Required fallback and checks |
|---|---|---|
| macOS | Keep AppKit’s real close, minimize and zoom/fullscreen controls. Use [NSToolbar](https://developer.apple.com/documentation/appkit/nstoolbar) items or [title-bar accessories](https://developer.apple.com/documentation/appkit/nstitlebaraccessoryviewcontroller) with a Simple-rendered view. Query real button frames and content layout on each configuration. | If a tab strip or field cannot fit, use an accessory row or client toolbar. Preserve OS double-click preference, fullscreen transitions, Option behavior and window menu. Test [native drag](https://developer.apple.com/documentation/appkit/nswindow/performdrag%28with%3A%29) only on background. |
| Windows | Choose one backend per window. With Windows App SDK, use [title bar insets and passthrough rectangles](https://learn.microsoft.com/en-us/windows/apps/develop/title-bar). With the current Win32 bridge, process [DWM-owned caption hits first](https://learn.microsoft.com/en-us/windows/win32/api/dwmapi/nf-dwmapi-dwmdefwindowproc), then return client, border or caption from the same map. | Native frame plus client toolbar if extension is unavailable. Test per-monitor DPI, system menu, Alt+Space, maximize hover and Snap, restore drag and all eight resize edges. |
| Wayland | Negotiate [xdg-decoration](https://wayland.app/protocols/xdg-decoration-unstable-v1) when present and obey the configured mode. Use client decoration when required. Request [move or resize](https://wayland.app/protocols/xdg-shell) with the initiating seat and valid input serial. | With server decorations put controls in client space. Never synthesize global coordinates to drag the outer window. Handle rejected requests, seat loss and configure changes. |
| X11 and BSD desktops | Follow detected window system and WM support. Preserve server frame or use an explicit Simple client frame with [EWMH move/resize](https://specifications.freedesktop.org/wm-spec/latest/ar01s04.html). [GTK HeaderBar](https://docs.gtk.org/gtk4/class.HeaderBar.html) and [WindowHandle](https://docs.gtk.org/gtk4/class.WindowHandle.html) provide a useful interaction reference. | No GTK dependency for the Pure Simple path. Keep native decorations where custom WM actions fail. Test X11 and Wayland separately by host. |
| iOS and iPadOS | Map Back, title, document picker, search and actions to navigation and [toolbars](https://developer.apple.com/design/human-interface-guidelines/toolbars). Use [safe areas](https://developer.apple.com/documentation/uikit/uiview/safearealayoutguide) and [keyboard geometry](https://developer.apple.com/documentation/uikit/adjusting-your-layout-with-keyboard-layout-guide). | Leave scene controls and system gestures to the OS. Recalculate around multitasking, external keyboards and resized scenes. Preserve Back swipe and unsaved edits. |
| Android | Use a top app bar plus optional bottom navigation. Respect system bars, cutouts, IME, predictive Back and [desktop windowing](https://developer.android.com/develop/adaptive-apps/guides/support-desktop-windowing). Where available use [caption insets and bounding rectangles](https://developer.android.com/reference/android/view/WindowInsets.Type) to avoid system buttons. | With unknown bounds reserve the whole caption region. Never draw a second minimize/maximize group. Check freeform, split screen, rotation and folds. |
| Tauri 2 or web | Bind the same roles to DOM controls. On desktop apply [Tauri drag regions](https://v2.tauri.app/learn/window-customization/) only to individually designated empty elements. Limit native calls to the trusted shell. | Ordinary browser tabs cannot accept app widgets in the browser’s own title bar. Use in-page controls. Mobile uses the app bar and [platform adapters](https://v2.tauri.app/develop/plugins/develop-mobile/). |
| Hosted WM and SimpleOS | The hosted **outer** window follows its host. Every managed inner window uses the shared Simple frame. SimpleOS uses the same frame with its own desktop settings. | Inner minimize, maximize, close and snap target the child. Closing the desktop triggers orderly close negotiation with its clients. |
| TUI | Use an application header, active document label, reachable tab list and command palette. | Keep the terminal emulator in charge of its frame. Sanitize optional terminal-title output. Restore terminal modes on exit. |

### Widget placement contract

Add a typed `HeaderSpec` to the existing window description. Describe each item by ID, role, label, binding or action, preferred and minimum size, priority, collapse option and accessibility label. Slots are **leading navigation**, **document tabs**, **title/status**, **flexible field**, **trailing actions** and **overflow**. Allow registered widgets with bounded measure, focus and accessibility contracts. System controls live in reserved host space. A plugin can contribute an action or widget using its namespace and permissions. It cannot seize system gestures or the window drag region.

| Widget | Wide desktop | Compact touch | Terminal |
|---|---|---|---|
| Document tabs | Keyed tabs with close, dirty indicator, reorder and optional detach | Current document and count open a switcher with Move and Close | Current label and numbered list, next/previous commands |
| Search or address | Editable field with selection, input method, suggestions and accessible label | Expandable field or dedicated sheet. Keep address identity visible in browser UI. | Prompt with edit, submit and cancel |
| New, Save, Share | Visible actions ordered by priority | Primary action stays reachable, others in overflow or bottom toolbar | Named commands and discoverable key hints |
| Breadcrumb, status, progress | Elide interior paths and expose full value to accessibility | One context label with details on activation | Status line, optional detail view |

**Placement algorithm.** Obtain left and right physical reservations from the host before mirroring logical items for RTL. Subtract safe exclusions, resize strips and system buttons. Pack into the remaining continuous intervals. Reserve a usable blank drag region on movable client frames. Collapse low-priority text to icons, shrink unfocused search to a button, collapse tabs to a picker, then group actions under More. If the minimum row fails, move the application controls below the native frame. A focused composing field gets an expanded row before any collapse. Never shrink touch hits to preserve decoration.

Use 44-point Apple touch and 48-dp Android touch minima as project defaults, consistent with [Simple policy](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/form_factor.spl#L129-L139), [Apple buttons](https://developer.apple.com/design/human-interface-guidelines/buttons) and [Android accessibility guidance](https://developer.android.com/guide/topics/ui/accessibility/apps). A 32-unit compact pointer action is a separate desktop choice. Preserve host-defined native system button metrics.

Return one immutable `ChromeLayout` containing the frame outline, clip, client box, paint bounds including shadows, native exclusions, caption buttons, widget placements, drag rectangles, resize regions, transform and geometry revision. Compute drag space as background minus the union of all interactive, disabled-but-visible, reserved and resize regions. Merge adjacent empty rectangles only when their union is still empty. An item with a tooltip, menu or selectable text is interactive.

Extend [`wm_theme_chrome_layout`](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/wm_theme_chrome_layout.spl#L97-L115) and [its painter](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/wm_theme_chrome_draw_ir.spl). Replace the [fallback renderer’s duplicate close and browser-specific toolbar](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/window_scene_draw_ir.spl#L1307-L1345) with the descriptor. Preserve browser identity indicators in the trusted browser shell. An untrusted page never supplies its own address bar. Add versioned optional operations for host capabilities, reserved rectangles, geometry publication and confirmed mode to [`GuiRenderer`](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/nogc_sync_mut/ui/gui_renderer.spl#L1376-L1421). Keep native calls behind that boundary.

**Keyboard and accessibility** — Provide a labeled window and toolbar, role and selected state for tabs, and a name and value for fields. Tab enters a group, arrow keys navigate tabs and Escape closes a popup before leaving the editor. Text fields keep caret keys. Give drag actions explicit Move left/right, Move to window and snap commands with a single-pointer alternative. Check the [WAI tabs](https://www.w3.org/WAI/ARIA/apg/patterns/tabs/) and [toolbar](https://www.w3.org/WAI/ARIA/apg/patterns/toolbar/) patterns for web, and map equivalent semantics to native accessibility APIs.

## 7. Switching and adding themes

### What to consolidate

[The registry](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/config/themes/theme.sdn#L1-L41) lists **nine variants in five families** — Aetheric Dark, Fluid Light/Dark, Liquid Light/Dark, Glass Light/Dark and Aqua Light/Dark. It defaults to `liquid_light`. The alias `light` resolves to `fluid_light`. [`UITree`](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/widget.spl#L117-L122) has a Glass Dark fallback, the [host cycle](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/compositor/host_wm_theme_bootstrap.spl#L31-L40) exposes four variants and [SimpleOS boot](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/compositor/simpleos_wm_theme_bootstrap.spl#L21-L45) uses generated Liquid Dark. These are different entry policies. Preserve documented boot and recovery defaults until settings and a valid snapshot are available.

Keep [`ThemeId.Custom`](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/theme_registry.spl#L36-L42), [package validation and caching](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/nogc_sync_mut/ui/theme_package.spl#L317-L419), [`ThemeChangedV1`](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/theme_notification_protocol.spl#L7-L35) and the current [SimpleOS ThemeService](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/services/theme/theme_service.spl#L248-L297). Its file loader extracts an ID and applies a known theme. Adding a new package requires separate discovery, validation and registration.

### User workflow and atomic switch

1. Expose **Settings → Appearance**, the application menu and a TUI palette command through the same operations. Offer System, installed families and variants, contrast, reduced motion and reduced transparency. Include preview, apply, revert and reset. Keep frame style as a separate choice.
2. Resolve required accessibility overrides first. Then consider temporary preview, explicit window or app preference, desktop preference, host appearance and finally the target fallback. A fixed theme ignores ordinary host color changes. System mode follows them within the chosen family. If a family lacks the requested variant, use an explicitly declared fallback and show its name.
3. Load and validate an immutable snapshot off the input path. Resolve colors, semantic roles, type, spacing, control states, icons, title metrics, focus rings, surface materials and terminal palette. Generate a target-specific installed index and compare generated snapshot identity with the selected package. Avoid separate lists in [ANSI styling](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/style.spl#L174-L189), browser or showcase code.
4. Stage a new revision. Color-only changes invalidate affected paints. Fonts, scale, spacing or header changes invalidate measurement, hit tests and accessibility together. Publish after the first valid local frame. For another process, send the existing theme ID, digests and revision, wait for a matching frame or show a neutral placeholder. Do not combine stale child geometry with a new hit map. On failure retain the prior revision and report the failing package. Late messages cannot revert a newer selection.
5. Persist the successful choice once. In preview, cancel without modifying durable settings. When removing an active package, switch to a verified fallback first and reclaim assets after all frame references retire. On freestanding media ship the selected generated snapshots and a recovery palette. Desktop discovery and offline boot use the same catalog generator.

The app-facing calls should stay small. Route the proposed `theme.list`, `theme.preview(id)`, `theme.apply(id_or_system, scope)`, `theme.cancel_preview` and `theme.reset(scope)` commands through the existing action dispatcher. Ordinary apps inherit the active choice without subscribing manually. The desktop settings service owns global changes. An app-scoped override must use a per-surface snapshot and must never mutate the process-wide WM palette. Until scoped snapshots are available, limit the override to client content.

### Adding an example theme

The following proposed `harbor_dark` variant reuses the existing [Liquid family](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/config/themes/families/liquid/theme.sdn). It follows the [current manifest shape](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/config/themes/liquid_light/theme.sdn). It illustrates the files an author would add.

```sdn
id: harbor_dark
display_name: Harbor Dark
family: liquid
base_css: config/themes/harbor_dark/base.css
widget_css_dir: config/themes/harbor_dark/widgets
source_raw_reference: config/themes/harbor_dark/DESIGN.md
metadata:
    color_mode: dark
    color_variant: harbor
    source: local
```

- Supply the referenced files. Start from an existing variant’s semantic variables. Preserve the family’s shape, icons and widget defaults. Override only changed roles. Include hover, pressed, focused, selected, disabled, warning, inactive-window and high-contrast states.
- In a source build, add `harbor_dark: config/themes/harbor_dark/theme.sdn` under `themes` in the registry. Run `validate_theme_package_id("harbor_dark")` and require no issues. Validate aliases, CSS references, required widgets, icon names, labels and size roles. Generate the snapshot and an index entry. Adding a family also requires its shape CSS, icon map and widget defaults.
- For user installation, add an SPM data package and a user catalog overlay. Stage into a private directory, validate a bounded file list, expanded size and paths, reject alias cycles, scripts and remote asset requests, then publish atomically. Keep system IDs protected. A corrupt or oversized package must leave the old theme usable. Mobile may limit selection to bundled or approved data.
- Project semantic roles into DrawIR, CSS custom properties, platform appearance hints and truecolor, 256-color, 16-color or monochrome TUI. Include glyph, emphasis and border cues when color is unreliable. Follow [Textual’s theme registration](https://textual.textualize.io/guide/design/) and [Flutter’s theme scoping](https://docs.flutter.dev/cookbook/design/themes) as implementation references. Check [WCAG 2.2](https://www.w3.org/TR/WCAG22/) contrast on final composited backgrounds, including glass. Target 4.5∶1 for regular text, 3∶1 for large text and relevant control boundaries. Provide an opaque fallback.

## 8. Worked checks

These are **reference calculations for the proposed rules**. A standalone arithmetic model exercised 40,020 layout inputs from widths 0–2,000, ten heights and two input preferences. It checked the pane minima and the cases below. A second sweep checked 18,009 header inputs over the same widths and three independent left and right reservation sizes (0, 80, 138). The model checked order, non-overlap, containment and a 64-unit drag strip for every packed row. These checks do not execute Simple.

| Stable window or case | Expected result | Test intention |
|---|---|---|
| 390 × 460, portrait touch | Bottom navigation and single detail | Root metadata, child positions and actual buttons agree. |
| 900 × 390, landscape touch | Rail and single detail | Expanded width alone cannot force a split. |
| 840 × 600 | 72-unit rail and 768 units for both panes | A 240-unit sidebar would leave only 600. |
| 960 × 600 | 240-unit sidebar and exactly 720 for two panes | Check 959 and 960 without an orientation change. |
| 1,200 physical pixels at 420 dpi | 1,200 ÷ 2.625 ≈ 457.14 logical units | Classify Compact and let the last pixel edge reach 1,200. The inverse hit transform uses the same ratio. |

**Header fixture.** Use a pointer desktop row with 8 units at each edge, 8 between items, zero left reservation and a synthetic 138-unit right reservation. The OS supplies the real values. The full row takes 240 for tabs, 224 for search, 32 for New, 64 for drag and three gaps. The minimum width is 738 including reservations. This fixture assumes no focus, no cutout and a title represented by the active tab.

| Width | Visible items in order | Reachability |
|---:|---|---|
| 738+ | Tabs, full search, New, drag | All direct |
| 546–737 | Tabs, Find button, New, drag | Find expands to an editor row |
| 338–545 | Document picker, Find, New, drag | Full tab operations via picker |
| 258–337 | More, drag | More lists documents, Find and New |
| Below 258 | Native frame with client actions below, or a minimal managed frame | Keep window controls and a keyboard-accessible menu. Enforce a minimum frame width if the host requires it. |

## 9. One window manager core

**Supported hosted scenario.** Open a single real desktop window. Launch Notes and a second app inside it as independently focusable, movable windows. Also allow a managed surface to contain a child tool, editor or dialog. An arbitrary unrelated native process can open separately. Embedding requires a cooperating Simple client, supported surface producer or explicit adapter.

```mermaid
flowchart TD
    A["Desktop input and native frame"] --> B["Hosted adapter"]
    C["SimpleOS devices and shell"] --> D["SimpleOS adapter"]
    B --> E["Shared scene, focus and gestures"]
    D --> E
    E --> F["Window action or client event"]
    F --> G["App session or WindowClient"]
    G --> H["Validated content frame"]
    H --> I["Composite visible damage"]
    E --> I
    I --> J["Host window presenter"]
    I --> K["SimpleOS display presenter"]
```

### Reuse by responsibility

| Shared responsibility | Implementation home | Host-specific work |
|---|---|---|
| Geometry, focus, z-order, modal stack, hit routing, move, resize, snap, restore and command generation | Extend [SharedWmScene](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/window_scene.spl#L1586-L1669), [gestures](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/wm_gesture.spl#L51-L131) and the pure transitions in [WM lifecycle](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/compositor/wm_action_lifecycle.spl). Move only portable transitions to common code. | Hosted owns the one native shell. [SimpleOS runtime](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/desktop/wm_runtime_bridge.spl) owns device, workspace and shell integration. No kernel imports in common UI. |
| Header and client layout, clipping, damage expansion, scene traversal and input transforms | Common layout revision and [scene painter](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/window_scene_draw_ir.spl). Keep [shared MDI framebuffer](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/compositor/shared_mdi_framebuffer_scene.spl) as an adapter. | Each host reports extents, display scaling, supported presentation and system reservations. |
| App connection, generation checks and acknowledgement | Extend [WindowClient](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/userlib/_Window/client_methods.spl#L91-L125), its hosted bridge and OS IPC variants. Keep [GUI frame validation](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/wm_gui_content_frame.spl#L23-L75). | Host handles, IPC ports, shared memory, GPU imports, completion fences, display present and recovery stay local. |

**Sharing criterion** — Both adapters call the same implementation for every policy above. In CI replay identical logical events, stable IDs, metrics and theme through both and compare the ordered action stream, focus, resolved geometry and damage. Only explicitly reported host capabilities may explain differences. Prohibit a second draggable-band constant, button ordering table or per-app content offset in either adapter.

### Open, run, render and close a real application

1. **Open.** Validate the requested app entry or file first. Create a managed surface and a session scoped to that instance. For in-process apps extend [`attach_window_gui_tree`](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/compositor/host_compositor_core.spl#L1570-L1587) to retain the session. For process clients use `WindowClient`, negotiate input, pixel or device-frame transport, and allocate an owner-bound surface handle. Never reparent arbitrary host windows.
2. **Configure.** Send client extent, transform, scale, theme revision and configuration generation. Commit a frame for that configuration before enabling new hit targets. During a resize, keep the old layout and inverse transform together until the replacement is ready. Bound outstanding frames and drop superseded visual work. Preserve discrete input.
3. **Dispatch.** Adapt [hosted entry](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/hosted/hosted_entry.spl#L1278-L1310) and OS input into one router. For in-process apps consume [GUI actions](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/compositor/host_compositor_core.spl#L1703-L1774) once, update the domain model, then render. A remote client gets the same ordered events and returns its content revision. Use a bounded action queue so multiple edits between paints survive.
4. **Submit.** Validate owner, parent, generation, dimensions, stride, bounds, content revision, theme identity, damage, format and completion. Use checked arithmetic. The existing CPU helper accepts nested frames. Its device-resident helper is for top-level content. Add an explicit child import contract with parent, offset, resource lifetime and synchronization before enabling nested GPU frames. Keep a CPU fallback with counters.
5. **Compose.** Clip every descendant to its ancestors and intersect damage with visible regions. Paint in scene order. Reposition a clean child by changing its transform, without repainting its app. Include both exposed and newly covered bounds plus shadows. During translucent movement sample the underlying layer again. Keep the cursor and popups in the correct layer.
6. **Confirm.** Separate app submission, compositor acceptance, GPU completion, presenter acknowledgement and observed output. Reuse the [host present acknowledgement path](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/hosted/hosted_entry.spl#L776-L814). Match IDs to an external capture when proving display. A frame counter, DOM markup, a cached screenshot or a PPM export alone is insufficient.
7. **Close and recover.** Ask the client to close. Honor unsaved-data veto. Cancel child grabs, detach IME and accessibility objects, wait for in-flight resources, then destroy in reverse ownership order. A slow or crashed client loses only its own surfaces. Discard stale replies after ID reuse. Keep the rest of the desktop responsive.

### A concrete nested hit test

Assume a 1.25× desktop and a host client origin at physical screen position (200, 100). A pointer at (550, 350) is at logical (280, 200) inside the hosted desktop. Subtract the managed frame origin (100, 60), then its resolved client inset (8, 40). This leaves (172, 100) in the app. A child editor starting at (120, 80) receives (52, 20) before its own scroll or zoom. A field occupying local x in [40, 160) and y in [12, 40) must win. Re-run with 2× scale, a different header height and a scrolled child. If the host already supplies client-relative input, skip the screen-origin subtraction.

### Input arbitration and dragging

For each event record sequence, monotonic time, seat, device, pointer, surface generation and coordinate revision. The OS handles its own reserved regions. Within Simple, enforce modal restrictions, route existing capture, then probe shell overlays and the topmost eligible window. Inspect its resize zones, caption controls, header widgets, blank drag space, then its deepest clipped client. A front window’s frame blocks the one behind it except for an explicitly admitted passthrough region. Apply inverse transforms in reverse nesting order exactly once. Convert the final position to the target’s units.

| Initial hit | Gesture owner and motion | Completion |
|---|---|---|
| Empty outer title area | Use native interactive move from the initiating event. Do not also move an inner window. | Host configure, release or cancellation ends native ownership. |
| Empty managed title area | Capture to the selected window. Store original frame and grab offset. Apply shared move and snap logic in parent coordinates. | Release outside still ends the grab. Cancel restores initial bounds. Double-click toggles maximize only on blank space when enabled. |
| Resize edge or corner | Capture to the frame and clamp to measured minimum, work area and available edge. | Reconfigure client only on extent change. Restore and snap preserve previous normal geometry. |
| Tab, close glyph or button | Arm the exact control. A tab crossing drag threshold enters reorder. Detach only by explicit policy. | Release inside activates once. Release elsewhere cancels a button. A tab reorder never moves the window. |
| Text field | Focus editor. Selection, double-click, IME and clipboard stay with the editor. | One committed input per composition. A drag from selected text never starts a window move. |
| Child canvas, split handle, list or scrollbar | Capture follows that widget. Send unconsumed scrolling to ancestors once. | Blur, modal takeover, device loss, removal or backend switch sends one cancellation. Clear capture before reusing IDs. |

Track capture separately per seat and pointer. Keep hover separate from keyboard focus. Recompute hover after movement even under a stationary pointer. Coalesce only consecutive compatible motion within one ownership and geometry epoch. Preserve samples needed for freehand drawing, threshold crossings, button edges, key events and IME commits. Follow the [pointer capture model](https://www.w3.org/TR/pointerevents3/) for web adapters. Offer a menu equivalent to every required drag operation.

## 10. Performance, memory and storage

Make each change measurable in the phase that introduces it. The risks below come from source inspection and tracking records. Reproduce each on the pinned build before assigning a regression or claiming a saving.

### Fixes paired with measurements

| Priority and source | Change | Proof required |
|---|---|---|
| P0 · [Host pointer movement](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/compositor/host_compositor_core.spl#L3956-L3992) round-trips window lists and restores fields with a nested scan. | Keep one window record, keyed by stable handle. Return a geometry delta from the shared lifecycle function. Preserve maximize, restoration and passthrough without scanning all pairs. | Count visited windows and allocations for 1, 10, 50 and 100 windows. An already captured move updates one target plus intersecting damage. No quadratic restoration. |
| P0 · GUI events currently rebuild sessions. [Android](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/ui.android_vulkan/backend.spl#L343-L353) and [iOS](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/ui.ios_metal/backend.spl#L380-L390) copy remaining events on dequeue. | Retain one session per surface. Use a bounded ring, reserve discrete-event capacity, apply backpressure and coalesce eligible motion. Compile widget IDs and layout keys once. | Zero session construction and zero synthetic resize on unchanged pointer motion. No lost discrete event under a 1,000 Hz input burst. Measure queue high-water and oldest-event age. |
| P0 · [Partial present](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/runtime/spl_winit/src/lib.rs#L1703-L1742) takes pending damage before acquiring the buffer and copies only the dirty area on the partial route. | Track [softbuffer buffer age](https://docs.rs/softbuffer/latest/softbuffer/struct.Buffer.html#method.age). For age N ≥ 1 repair current damage plus the previous N−1 successful damage sets. On unknown age, age zero, expired history, scale or size change, repair the entire buffer. Preserve or requeue damage on acquisition or present failure. | Fault-inject failed acquire and failed present. Compare alternating buffers and rolling non-overlapping changes against full redraw. No stale pixels or false success. |
| P1 · [Idle compositor](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/compositor/host_compositor_core.spl#L2969-L3054) can prepare taskbar inputs before checking damage. [Live showcase](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/app/liquid_showcase/wm_desktop_live.spl#L2302-L2372) retains pixel arrays and raw buffers. | Process mandatory acknowledgements first. Sleep until input, expose, timer or animation. Use typed dirty revisions, pooled storage and one canonical backing per layer with explicit staging and in-flight limits. Reuse glyphs and icons by content and scale. | Count active timers, copied bytes, rerasterized surfaces, GPU readbacks, atlas occupancy and peak transient bytes. Unchanged siblings stay cached. |
| P1 · [Session dispatch](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/nogc_sync_mut/ui/session.spl#L435-L449) can invoke persistence callbacks during input. | Keep required semantic state current in memory. Coalesce optional snapshot writes, retain ordered durable operations, redact sensitive values and bound history. Disable diagnostic frame export and trace writes by default. | Separate app saves from infrastructure writes. Idle, hover and move produce zero diagnostic files and zero per-motion durable snapshots. Check recovery after interruption. |
| P1 · Multiple renderers and theme source assets can inflate installations. | Build only selected backends, share immutable content by digest, subset optional fonts with tested fallback, and keep source design assets outside runtime packs after updating source validation. Keep required attribution. | Publish download, installed, generated cache, steady-state write bytes, peak update space and unique vs duplicate asset bytes per target. A TUI-only build must not pull in GPU or WebView libraries. |

**Memory accounting.** An unpadded 3,840 × 2,160 RGBA8 image costs 31.64 MiB. Three cost 94.92 MiB before tiles, font atlases, scene data, depth, alignment or staging. A 1,280 × 720 child costs 3.52 MiB at one copy. Size backing storage to visible client extent and device scale. Allocate lazily, discard occluded caches under pressure, recycle only after completion, and reduce backdrop resolution or disable blur before compromising correctness. Record CPU heap, resident memory, GPU allocations, shared mappings and guest heap separately. Avoid counting a shared allocation twice.

**Storage policy.** Proposed initial optional UI disk cache caps are 32 MiB mobile and 128 MiB desktop. TUI and freestanding boot start with no persistent render cache. Reconstructible thumbnails and shader artifacts use a versioned least-recently-used cache with an atomic index and reserved free-space check. Trim to 75% on overflow. Keep user files, drafts, credentials, installed packages and rollback state outside it. On low space disable cache writes first. Verify interrupted installation, clean uninstall and bounded growth after 100 theme changes.

**Existing issues to reproduce.** The [4K footprint tracker](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/doc/08_tracking/bug/db/simpleos_wm_4k_footprint_exceeds_heap_window_2026-07-14.sdn) remains open. The [later report](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/doc/08_tracking/bug/simpleos_wm_4k_footprint_exceeds_heap_window_2026-07-14.md#L199-L217) distinguishes earlier heap work from VFS/NVMe boot problems. Record boot, first frame and sustained movement separately. The [string allocation tracker](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/doc/08_tracking/bug/db/simpleos_x86_64_wm_rt_string_concat_heap_growth_2026-12-22.sdn#L6-L11) was reopened. Trace the object actually linked into the guest. Eliminate repeated render-time formatting without returning borrowed text where the compiler expects a fresh owned result.

### Targets and measurement method

| Workload | Target for implementation | Basis |
|---|---|---|
| Warm desktop client-frame hover and managed drag | p95 under 4 ms for incremental app/WM work. Report input-to-visible time separately. | CSD v1 target with a proposed percentile definition |
| Phone baseline app | 16.67 ms at 60 Hz, 8.33 ms at 120 Hz when requested, cold start ≤ 1,000 ms, baseline memory under 50 MB, no ordinary GPU readback, suspend after two clean frames | [Existing mobile constants](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/src/lib/common/ui/mobile_services.spl#L704-L791). Add startup and actual idle assertions outside the frame evaluator. Report native and WebView process totals separately. |
| SimpleOS retained CPU, 1080p / 4K | ≥55 / ≥29 distinct FPS, p95 interval ≤20 / ≤33.4 ms, p95 input-to-present ≤33.4 ms | Existing x86 WM plan, KVM reference host |
| SimpleOS host GPU and guest Vulkan | Each ≥58 distinct FPS at 1080p and 4K, p95 interval ≤16.7 ms, p95 input-to-present ≤33.4 ms | Existing x86 WM targets. Require separate device, submission and completion evidence. |
| Switch, close and idle | No lost action, leaked capture or unbounded retained resources. No frame submission while fully idle after settling. Repeated identical installs do not accumulate payloads. | Proposed functional gates |

Use a release build with fixed source revisions, compiler, assets, workload, output scale, hardware, driver, power mode and refresh rate. Take 20 cold starts and five paired warm runs of at least 60 seconds per interaction. Alternate old/new order. Record p50, p95, p99, worst, missed frames and per-run samples. Separate input-to-submit, submit-to-present and capture-confirmed latency. Count unique completed frames only. Keep software, GPU, emulated and physical results separate. Investigate repeatable regressions above 5% or changes beyond run noise before enabling a path. Preserve correctness even when a speed goal is missed.

## 11. Implementation order

| Work item | Owner and dependencies | Merge condition |
|---|---|---|
| UI-01 · Baseline and fixture | UI and OS maintainers, first | Pin both revisions, extend the [responsive showcase](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/examples/06_io/ui/responsive_showcase_gui.spl) with two editable notes, a nested dialog, tabs and Find. Record before traces and failing cases. |
| UI-02 · Layout and isolation | `common.ui`, session and mobile hosts after UI-01 | Scoped handles, fractional transforms, unified profile, row policy and visibility. Geometry and hit tests pass across both breakpoint directions. |
| UI-03 · Presentation switch | Session and app launcher after UI-02 | TUI ↔ desktop preserves edits, focus and undo. Target failure rolls back, terminal modes restore, old callbacks are rejected. |
| UI-04 · Title bars | Common chrome, `GuiRenderer` and host adapters after UI-02 | Pure Simple client row and native fallback first, then qualified macOS, Windows, Wayland and X11 integrations. Both legacy flag values and default policy tested. |
| UI-05 · Theme packages | Shared UI and SimpleOS settings after UI-01, integrate with UI-04 | All nine variants discoverable where installed. One new package added without source branching. Invalid and late updates leave the correct frame and focus. |
| UI-06 · Hosted and guest WM | SimpleOS compositor after UI-02 and UI-04 | Actual app opens, edits and repaints in two child windows. Both adapters share gesture and routing tests. Remove old offsets and quadratic movement. |
| UI-07 · Mobile | Native and Tauri packagers after UI-02, integrate UI-04/05 | Fix the text path, event queues, module resolution, lifecycle and permissions. Verify native Vulkan/Metal and Tauri separately on devices. |
| UI-08 · Rollout | Product owners after relevant rows pass | Qualify each app against its advertised modes, compare performance and storage, then change the default per proven host. Keep a per-host rollback switch. |

**Pilot progression** — Notes and Settings prove minimal configuration. File Manager proves document access and multi-window state. [Browser](https://github.com/ormastes/simple-browser/blob/0650ba1637cd98ea00c37b05f11e27f0553142dd/src/app/browser/gui_theme_v1.spl) proves trusted tabs, address editing and theme propagation. [Office](https://github.com/ormastes/simple-ide/blob/92d78d7338a9083712a79366d830f4b1f30478d3/src/office/theme.spl) and IDE prove document tabs and docking. [Caret Suite](https://github.com/ormastes/simple-caret-suite/blob/04772e475390f8b549b890a01b76898e6a78/doc/02_requirements/feature/llm_caret_gui_backends.md) proves terminal handoff and keeping background work alive. Keep product-specific code in its owning repository.

**Developer-effort gate** — For the standard form require zero app-owned platform branches and zero new UI files per target. For the Notes fixture require one entry, the same reducer, one pair declaration and one header declaration. Report authored lines and files separately from generated wrappers, signing and service adapters. Count an app as portable only after the same create, edit, save and reopen sequence succeeds.

## 12. Acceptance tests

Extend SSpec and the current system probes. Keep source checks, deterministic replay, software rendering, live display and signed-device evidence as different statuses. Use `pass`, `fail`, `blocked` and `unrun` per host and renderer. A fallback pass cannot satisfy a requested hardware path.

| ID | Exercise | Assertion and evidence |
|---|---|---|
| L01 | Widths 599/600, 839/840, 959/960. Heights 479/480, 899/900. Resize without rotation. Repeat with 125%, 150%, 200%, 262.5% and large text. | Compare measured rectangles, hit points just inside and outside, semantics and navigation kind. Extend [scaffold tests](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/test/01_unit/lib/common/ui/adaptive_scaffold_spec.spl). |
| L02 | Terminal 40 × 12, 79/80/159/160 columns and 23/24/39/40 rows. Hangul, emoji, RTL, mono and 16 colors. | No half glyphs, hidden focus or inaccessible commands. Switch to GUI and back while editing a selected note. |
| S01 | Two sessions use identical local IDs. Switch TUI → GUI → TUI 100 times. Inject missing display, keyboard composition, delayed save, closed surface and first-present failure. | Check draft, undo, active tab, scroll anchor, focus and action counts after every transition. Verify terminal cleanup and widget reclamation. |
| H01 | Test each header threshold at −1, exact and +1. Right and left captions, RTL, 50 tabs, localized labels, keyboard traversal, fullscreen and monitor changes. | One caption group. Zero intersections between drag and widget hits. Confirm native controls, menu, snap and fallback row from the actual host. |
| H02 | Select text in Find, compose `한글`, reorder a tab, drag away from Close, press a disabled button, open overflow then Escape. | Exactly one intended action, no outer or inner movement, correct caret, focus and selected tab. Add non-drag action equivalents. |
| W01 | Open the real Notes file twice inside one host with different content. Open a modal over a child. Overlap another app and scroll, click, edit, drag outside and release. | Only the top eligible target changes. Verify clipped pixels, local coordinates, focus, capture cancellation and actual document readback. Extend [GUI event tests](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/test/01_unit/os/compositor/wm_gui_os_event_fixes_spec.spl) and [capture probe](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/test/01_unit/os/compositor/probe_host_gui_pointer_capture.spl). |
| W02 | Drag a translucent child across two windows, resize every edge, minimize, snap, restore and close. Inject client crash and stale frame after ID reuse. | Compare exposed regions to an independent full redraw. No trails, wrong-window action or stale present. Extend [damage tests](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/test/01_unit/os/compositor/host_compositor_damage_tracking_spec.spl). |
| W03 | Replay W01 and W02 through a hosted desktop and a booted SimpleOS guest. Inject a real relative drag and key through QEMU. | Compare normalized event order and window geometry. Require separate [behavior evidence](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/test/03_system/os/wm/simpleos_wm_behavior_evidence_spec.spl), [QMP drag evidence](https://github.com/ormastes/simple-os/blob/f5ac8cdaf8f926104be648b890a01b76898e6a78/test/03_system/check/simpleos_wm_qmp_drag_delta_simple_bin_spec.spl), serial output and guest screen capture. |
| R01 | Compare full and incremental frames at buffer ages 0, 1, 2, 3 and unknown. Force a lost surface, failed present, clip change and backdrop invalidation. | Exact match for deterministic CPU pixels. Publish GPU tolerances and color space before testing. Any missing glyph, clipped control, wrong target or stale frame fails. |
| T01 | Cycle installed themes, add Harbor, preview, revert, upgrade and remove. Inject bad aliases, oversized files, unavailable fonts and stale child acknowledgements. | Matching ID and material revision for every active surface. No mixed metrics, lost edits, stuck preview, unreadable text or duplicate assets. |
| M01 | Android Vulkan, iOS Metal, Android Tauri and iOS Tauri. Rotate, split, show IME, change font, suspend, kill, restore and reopen offline. | Actual signed install and launch, visible correct multilingual text, touch and Back, saved data read independently. [Four-lane specs](https://github.com/ormastes/simple/blob/521d0bf07c30b416a800eeb147b10f949564e1c6/test/03_system/app/mobile_gui/feature/android_ios_4lane_parity_spec.spl#L245-L280) are a starting point. Record simulation separately. |
| P01 | 1,000 window cycles, 100 theme switches, repeated cold starts, 60 seconds of high-rate motion, 1-hour nightly and 24-hour release soak. | No lost discrete events or growing live resource count after quiescence. Report peak and settled memory, bytes copied, disk growth and every missed budget by backend. |

### What counts as a pass

Store one result for each combination of app, commit pair, platform, renderer, frame mode, theme, input device and test ID. Record actual backend and fallback reason, measured dimensions and scale, event and frame ranges, artifact links, baseline comparison and unresolved issue ID. Separate validation of the native OS frame from validation of the Simple-rendered content. Use a desktop or device capture that includes the system frame when evaluating window controls. A compositor-internal capture alone misses those pixels. Sanitize recordings and use fixture data.

### First end-to-end demonstration

Launch Notes in the hosted desktop using a real file. Type `서울` into Find, create a note, drag the tab and then drag blank title space. Only the second drag may move the managed window. Resize through 960, 840, 600 and 390, then switch theme. Switch to TUI, edit and save. Reattach the GUI and reopen the saved document from disk. Run the same domain actions on Android and iOS, and replay the window actions on SimpleOS.

For every meaningful action join **input sequence → target ID → action → model revision → layout and theme revisions → content frame → compositor frame → present acknowledgement**. Capture the relevant output independently and preserve the saved document for comparison. A negative run with a missing entry, stale generation or disabled presenter must fail at the correct step. This demonstration is the acceptance criterion for the shared design.
