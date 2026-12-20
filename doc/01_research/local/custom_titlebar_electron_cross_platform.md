# Local Research: Cross-Platform Electron-Style Custom Titlebar (CSD) across Windows, macOS, Linux, and \*BSD

**Date:** 2026-12-17  
**Scope:** Exact local codebase findings and cross-platform window-system behavior for replacing OS-drawn titlebars with Pure-Simple Studio Client-Side Decorations (CSD) in `spl_winit` + `GuiRenderer` (`Engine2D` / `softbuffer`).

---

## 1. Local Baseline Evidence Inspected

### 1.1 Electron Shell Baseline (`src/app/ui.electron/bridge.js`)
Inspecting `src/app/ui.electron/bridge.js` (`L824-L895`, `L121-L128`, `L589-L618`) reveals how Electron pairs OS-native window frame mechanics with custom titlebars:
- **macOS (`process.platform === 'darwin'`)**:
  - Uses `titleBarStyle: 'hiddenInset'` when `SIMPLE_ELECTRON_HIDE_TITLEBAR === '1'` (`L834`), along with `winOptions.vibrancy = 'sidebar'` (`L849`).
  - Native macOS traffic lights remain visible under `'hiddenInset'`, which conflicts with Simple's patent-clean Studio chrome rule (`doc/07_guide/ui/gui_guide.md` §5: zero red/yellow/green traffic lights). For Pure-Simple `spl_winit`, native macOS titlebar buttons must be hidden explicitly while retaining full-size content view and transparent titlebar.
- **Non-macOS (`win32`, `linux`, `*BSD`)**:
  - Uses `titleBarStyle: 'hidden'` + `titleBarOverlay: { color: '#0b0d10', symbolColor: '#ffffff', height: 28 }` (`L834-L837`), and `backgroundMaterial = 'mica'` on `win32` (`L852`).
- **Window Control IPC (`L121-L128`)**:
  - Maps `minimize`, `maximize` (`win.isMaximized() ? win.unmaximize() : win.maximize()`), and `close` directly to native window commands.
- **Inner MDI Window Controls (`L330-L626`)**:
  - Renders `.wm-titlebar` (`46px`), drag-moves via pointer capture (`beginDrag` / `moveDrag` / `finishDrag`), and focuses windows in z-order.

### 1.2 Tauri / `wry` Undecorated Resizing Patch (`tools/tauri-shell/src-tauri/patches/tauri-runtime-wry-2.10.1/src/undecorated_resizing.rs`)
Inspecting `undecorated_resizing.rs` (`L1-L628`) documents why undecorated windows lose border resize hit-testing on Windows and GTK/Linux and how Tauri restores it:
- **8-Edge Hit-Test Bitmask (`L14-L77`)**:
  - Uses a 4-bit edge mask (`LEFT = 0b0001`, `RIGHT = 0b0010`, `TOP = 0b0100`, `BOTTOM = 0b1000`) combining into `TOPLEFT`, `TOPRIGHT`, `BOTTOMLEFT`, `BOTTOMRIGHT` inside `hit_test(...)`.
- **Windows (`L79-L500`)**:
  - Why Tauri needed a child HWND (`TAURI_DRAG_RESIZE_BORDERS`, `WS_CHILD | WS_VISIBLE | WS_CLIPSIBLINGS`): embedded WebView2 swallows `WM_NCHITTEST` and mouse messages, so Tauri creates a border-only child window with a center cutout via `CreateRectRgn` + `CombineRgn(..., RGN_DIFF)` + `SetWindowRgn`.
  - When `has_undecorated_shadows` is enabled on Windows, DWM / `WS_THICKFRAME` still handles the left/right/bottom resize edges natively around the outer frame, while the top 1px border (`only_top = true`) needs explicit `HTTOP` hit-testing (`L295-L297`, `L426-L430`).
  - When maximized (`GetWindowPlacement` `showCmd == SW_MAXIMIZE`, `L478-L485`), the resize cutout is collapsed (`0, 0, 0, 0`) so edge resize does not trigger in maximized mode (`L214-L224`).
  - Drag-resize initiation sends `PostMessageW(parent, WM_NCLBUTTONDOWN, res.to_win32(), points)` (`L374-L379`) mapping to Win32 `HTLEFT`, `HTRIGHT`, `HTTOP`, `HTBOTTOM`, `HTTOPLEFT`, `HTTOPRIGHT`, `HTBOTTOMLEFT`, `HTBOTTOMRIGHT`.
- **Unix / X11 / Wayland (`L502-L628`)**:
  - On non-Windows GTK/X11/Wayland, `BORDERLESS_RESIZE_INSET = 5` scaled by `scale_factor()` runs `hit_test(0, 0, width, height, client_x, client_y, border, border)` and triggers `window.begin_resize_drag(edge, 1, root_x, root_y, time)` when `!window.is_decorated() && window.is_resizable() && !window.is_maximized()`.

### 1.3 `winit` 0.30.13 Backend Internals (`src/runtime/spl_winit` Locked Crate)
Inspecting `winit-0.30.13` directly in the workspace cargo cache confirms exact per-OS mechanisms:
- **Windows (`src/platform_impl/windows/`)**:
  - `WindowState::to_window_styles` (`window_state.rs:256-314`) builds with `WS_CAPTION | WS_BORDER | WS_CLIPSIBLINGS | WS_SYSMENU | WS_SIZEBOX (WS_THICKFRAME) | WS_MAXIMIZEBOX | WS_MINIMIZEBOX` so Aero Snap and OS minimize/maximize animations keep functioning even with `with_decorations(false)`.
  - `WM_NCCALCSIZE` (`event_loop.rs:1162-1199`) strips the Win32 non-client caption when `!MARKER_DECORATIONS`. When `MARKER_UNDECORATED_SHADOW` (`.with_undecorated_shadow(true)`) is set, winit extends the client rect while preserving the DWM shadow (`params.rgrc[0].top += 1; params.rgrc[0].bottom += 1;`) and clamps maximized bounds to `monitorInfo.rcWork` (taskbar-aware).
  - `Window::drag_window()` (`window.rs:523-529`) calls `ReleaseCapture()` + `PostMessageW(hwnd, WM_NCLBUTTONDOWN, HTCAPTION, points)` so native Aero Snap (top-edge maximize, left/right half-screen snap) works on CSD titlebar drags.
  - `Window::drag_resize_window(dir)` (`window.rs:532-547`) dispatches `WM_NCLBUTTONDOWN` with `HTLEFT`..`HTBOTTOMRIGHT`.
  - Unlike WebView2 in Tauri, `spl_winit` owns the `softbuffer` pixel surface directly (`Winit` receives `CursorMoved` / `MouseInput` across the entire client area), so no `WS_CHILD` cutout HWND is needed — Pure-Simple hit-testing at the edge border (`border = 6..8px`) invokes `drag_resize_window` directly.
- **macOS (`src/platform_impl/macos/window_delegate.rs`)**:
  - **Critical Ordering Constraint (`L535-L615`, `src/platform/macos.rs:273-279`)**: Calling `.with_decorations(false)` on macOS forces `NSWindowStyleMask::Borderless | Resizable | Miniaturizable` and **ignores** `with_fullsize_content_view`, `with_titlebar_transparent`, `with_title_hidden`, and `with_titlebar_buttons_hidden`. Furthermore, `drag_resize_window` returns `ExternalError::NotSupported` on macOS (`L1179-L1181`) because AppKit expects `NSWindowStyleMask::Titled | Resizable` for native edge resize cursors and rounded corner window shadows.
  - Therefore, on macOS CSD must keep `NSWindowStyleMask::Titled` via default `decorations` while enabling:
    - `with_fullsize_content_view(true)` (`NSWindowStyleMask::FullSizeContentView`),
    - `with_titlebar_transparent(true)` (`setTitlebarAppearsTransparent: true`),
    - `with_title_hidden(true)` (`setTitleVisibility: NSWindowTitleHidden`),
    - `with_titlebar_buttons_hidden(true)` (calls `standardWindowButton().setHidden(true)` on `NSWindowCloseButton`, `NSWindowMiniaturizeButton`, `NSWindowZoomButton`, `NSWindowFullScreenButton`),
    - `with_has_shadow(true)`.
  - This yields native macOS rounded corners, DWM-equivalent shadow, native 8-edge resize, and zero Apple traffic-light buttons so Studio `─ □ ×` is the sole chrome.
  - `Window::drag_window()` (`L1170-L1176`) calls `NSWindow::performWindowDragWithEvent` using `NSApplication.currentEvent()`.
- **Linux (`src/platform_impl/linux/{x11,wayland}/`)**:
  - **X11 (`x11/window.rs:1661-1720`)**: `drag_window()` sends `_NET_WM_MOVERESIZE` with `MOVERESIZE_MOVE` after `xcb_connection().ungrab_pointer(...)`. `drag_resize_window(dir)` sends `_NET_WM_MOVERESIZE` with `MOVERESIZE_TOP`/`BOTTOM`/`LEFT`/`RIGHT` and corner codes.
  - **Wayland (`wayland/window/state.rs:431-456`)**: `drag_window()` calls `xdg_toplevel._move(seat, latest_button_serial)` and `drag_resize_window(dir)` calls `xdg_toplevel.resize(seat, latest_button_serial, edge)`.
- **\*BSD (`freebsd`, `openbsd`, `netbsd`, `dragonfly`)**:
  - `winit-0.30.13/build.rs:16-21` defines `free_unix: { all(unix, not(apple), not(android_platform), not(target_os = "emscripten")) }` and enables `x11_platform` and `wayland_platform` on all four BSDs.
  - Existing `src/runtime/spl_winit/src/lib.rs:624` used `#[cfg(target_os = "linux")]` for `EventLoopBuilderExtX11::with_any_thread` and `EventLoopBuilderExtWayland::with_any_thread`, omitting `*BSD`. Updating the `#[cfg]` predicate to include `freebsd`, `openbsd`, `netbsd`, and `dragonfly` unifies Linux + \*BSD.
  - `scripts/build/build_spl_winit.shs:20-24` mapped only `linux)` -> `EXT="so"`, falling through to `*) EXT="dll"` on `*BSD`. Mapping `freebsd|openbsd|netbsd|dragonfly)` to `EXT="so"` fixes BSD shared-library staging.

---

## 2. Gaps Identified in Existing Pure-Simple Stack

1. **`spl_winit` lacked CSD creation defaults and runtime window-management exports**:
   - `drain_create()` hardcoded `.with_decorations(true)` and had no `SIMPLE_GUI_CSD` / Windows DWM shadow / macOS fullsize-content-view + hidden traffic lights configuration.
   - No exported C-ABI functions for `set_decorations`, `drag`, `drag_resize`, `set_minimized`, `set_maximized`, `is_maximized`, or native fast dirty-rect `stage_blit_rect`.
2. **SFFI Arity Constraint (`<= 8` args)**:
   - Both `src/compiler_rust/compiler/src/interpreter_extern/wsffi.rs:794` and `src/compiler_rust/runtime/src/value/wsffi_native.rs:558` enforce `nargs <= 8` on `spl_wffi_call_i64`. Direct SFFI rect blitting must fit within `<= 8` `i64` arguments (by packing `rect_xy` and `rect_wh` into 64-bit `(hi32, lo32)` pairs) while `spl_winit_stage_blit_rect` can also be exported at the C ABI.
3. **Pointer & Resize Desynchronization in `liquid_showcase/main.spl` and `wm_desktop_live.spl`**:
   - Raw `ev.x` / `ev.y` were truncated without scaling to the active surface buffer (`scale_pointer_to_surface`).
   - `wm_desktop_live.spl` lacked `GUI_EVT_RESIZED`, outer CSD drag/capsules, inner window re-rendering on maximize/restore, 10 distinct interactive Dock apps, inner edge drag-resize, and fast `< 4 ms` dirty-rect staging blits.
4. **Hover Styling Violations (`gui_guide.md`)**:
   - Both `main.spl` (`_render_hover_overlay`) and `wm_desktop_live.spl` drew cyan wireframe `_round_outline(..., pal.accent_fg, ...)` hover boxes and lacked Studio satin/glass hover treatments and Dock hover lift + frosted tooltip pills.
