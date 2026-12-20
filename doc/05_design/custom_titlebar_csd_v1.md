# Design: Cross-Platform Custom Titlebar (CSD v1) & Studio Hover Architecture

**Status:** Implementation Ready (v1)  
**Date:** 2026-12-17  
**Research Basis:** [custom_titlebar_electron_cross_platform.md](../../01_research/local/custom_titlebar_electron_cross_platform.md)  
**Visual Standards:** `doc/07_guide/ui/gui_guide.md`, `doc/07_guide/ui/icon_guide.md`

---

## 1. Design Goals

1. **Single-Chrome Pure-Simple Window (`SIMPLE_GUI_CSD=1` default)**: Render one crisp Studio titlebar/menubar (`─ □ ×` top-right capsules, zero OS double-titlebars, zero Apple traffic lights, zero neon cyan rings) across Windows, macOS, Linux (X11 & Wayland), and \*BSD (`freebsd`, `openbsd`, `netbsd`, `dragonfly`).
2. **Full Native OS Window Mechanics**: Preserve native window move (with Windows Aero Snap), 8-edge/corner resize (`N, S, E, W, NE, NW, SE, SW`), minimize, taskbar-aware maximize/restore, and DWM/AppKit shadows.
3. **Graceful SFFI Evolution**: Add new `spl_winit` exports using optional symbol resolution in `GuiRenderer` so older cached DLL/SO/dylib binaries do not crash on load.
4. **Sub-4ms Incremental Drag & Hover Compositing**: Keep incremental window dragging and hover feedback under `< 4.0 ms` via native Rust `stage_blit_rect` dirty-rectangle copying into `spl_winit`'s staging buffer.

---

## 2. Per-Platform Native CSD Strategy

| Platform | Window Creation Attributes | Drag Move | 8-Edge Resize | Native Shadow & Corners | Native Controls Hidden |
|----------|---------------------------|-----------|---------------|-------------------------|------------------------|
| **Windows** | `.with_decorations(false)` + `.with_undecorated_shadow(true)` (keeps `WS_THICKFRAME` / `WS_SIZEBOX` / `WS_MAXIMIZEBOX` via `WM_NCCALCSIZE`) | `window.drag_window()` (`ReleaseCapture` + `WM_NCLBUTTONDOWN HTCAPTION` -> Aero Snap) | `hit_test_resize_edge` (`border = 7px`) -> `window.drag_resize_window(dir)` (`HTLEFT..HTBOTTOMRIGHT`) | DWM drop shadow (`MARKER_UNDECORATED_SHADOW`) + Win11 rounded frame | Win32 caption suppressed via `WM_NCCALCSIZE` |
| **macOS** | Keep `Titled \| Resizable \| Miniaturizable \| Closable` + `with_fullsize_content_view(true)` + `with_titlebar_transparent(true)` + `with_title_hidden(true)` + `with_titlebar_buttons_hidden(true)` | `window.drag_window()` (`performWindowDragWithEvent`) | Native AppKit `Tiled \| Resizable` edge resize (since winit `drag_resize_window` is `NotSupported` on macOS) | Native AppKit rounded corners & window shadow (`with_has_shadow(true)`) | All `NSWindowStandardWindowButton` buttons hidden via `standardWindowButton().setHidden(true)` |
| **Linux (X11)** | `.with_decorations(false)` + `EventLoopBuilderExtX11::with_any_thread(true)` | `window.drag_window()` (`_NET_WM_MOVERESIZE` `MOVERESIZE_MOVE`) | `hit_test_resize_edge` -> `window.drag_resize_window(dir)` (`_NET_WM_MOVERESIZE`) | Compositor WM shadow / Studio inner rim | EWMH / Motif undecorated hints |
| **Linux (Wayland)** | `.with_decorations(false)` + `EventLoopBuilderExtWayland::with_any_thread(true)` | `window.drag_window()` (`xdg_toplevel._move` w/ `latest_button_serial`) | `hit_test_resize_edge` -> `window.drag_resize_window(dir)` (`xdg_toplevel.resize`) | Compositor shadow / Studio outer border | Client-side decorations only (`xdg_decoration` server-side disabled) |
| **\*BSD (`freebsd`, `openbsd`, `netbsd`, `dragonfly`)** | Same `free_unix` X11/Wayland path with `#[cfg(any(target_os = "linux", target_os = "freebsd", target_os = "openbsd", target_os = "netbsd", target_os = "dragonfly"))]` | Same X11/Wayland | Same X11/Wayland | Same X11/Wayland | `scripts/build/build_spl_winit.shs` stages `build/sffi/libspl_winit.so` |

### Environment Override
- `SIMPLE_GUI_CSD`: defaults to enabled (`true`) when unset or `"1"`/`"true"`. Setting `SIMPLE_GUI_CSD=0` or `"false"` restores standard OS window decorations at creation time.
- Runtime toggle remains available via `GuiRenderer.set_decorations(decorated: bool)`.

---

## 3. `spl_winit` C-ABI Exports & SFFI Bridge

### 3.1 Window Management & CSD Symbols
Exported as both `spl_winit_window_*` and `rt_winit_window_*` in `src/runtime/spl_winit/src/lib.rs`:

| Exported Symbol | Signature | Semantics |
|-----------------|-----------|-----------|
| `spl_winit_window_set_decorations` | `(window_id: i64, decorated: i64) -> i64` | Sets decorations on/off; on Windows preserves `set_undecorated_shadow(true)` when undecorated; on macOS toggles transparent fullsize titlebar & hides/shows `NSWindowButton` traffic lights. Returns `1` on success, `0` on invalid handle. |
| `spl_winit_window_drag` | `(window_id: i64) -> i64` | Calls `window.drag_window()`. Returns `1` on `Ok`, `0` on failure/unsupported. |
| `spl_winit_window_drag_resize` | `(window_id: i64, dir_code: i64) -> i64` | Maps `1=N, 2=S, 3=E, 4=W, 5=NE, 6=NW, 7=SE, 8=SW` to `ResizeDirection` and calls `window.drag_resize_window(dir)`. Returns `1` on `Ok`, `0` on invalid code/handle or `NotSupported`. |
| `spl_winit_window_set_minimized` | `(window_id: i64, minimized: i64) -> i64` | Calls `window.set_minimized(minimized != 0)`. Returns `1` on success. |
| `spl_winit_window_set_maximized` | `(window_id: i64, maximized: i64) -> i64` | Calls `window.set_maximized(maximized != 0)`. Returns `1` on success. |
| `spl_winit_window_is_maximized` | `(window_id: i64) -> i64` | Returns `1` if maximized, `0` otherwise. |

### 3.2 Fast Dirty-Rectangle Staging Blit (`spl_winit_stage_blit_rect`)
- **Direct C-ABI export (9 arguments)**:
  ```rust
  pub extern "C" fn spl_winit_stage_blit_rect(
      dst_x: i64, dst_y: i64, src_w: i64, src_h: i64,
      rect_x: i64, rect_y: i64, rect_w: i64, rect_h: i64,
      pixels_ptr: *const u32,
  ) -> i64
  ```
  Blits the clipped source sub-rectangle `[rect_x .. rect_x+rect_w, rect_y .. rect_y+rect_h]` from `pixels_ptr` (`src_w x src_h`) into the active window's `staging` buffer at `(dst_x, dst_y)` using per-row `copy_from_slice`.
- **SFFI-compatible 6-argument export (`spl_wffi_call_i64` `<= 8` args constraint)**:
  ```rust
  pub extern "C" fn spl_winit_window_stage_blit_rect(
      window_id: i64,
      dst_xy_packed: i64,
      src_wh_packed: i64,
      rect_xy_packed: i64,
      rect_wh_packed: i64,
      pixels_ptr: i64,
  ) -> i64
  ```
  Each `(x, y)` or `(w, h)` pair packs signed `i32` components as `((a & 0xFFFFFFFF) << 32) | (b & 0xFFFFFFFF)`, allowing `GuiRenderer.stage_blit_rect(...)` to invoke native Rust row-slice blitting in 1 WFFI call within the 8-argument runtime cap.

---

## 4. `GuiRenderer` Facade Extensions (`src/lib/nogc_sync_mut/ui/gui_renderer.spl`)

All new symbols are resolved optionally (non-fatal if absent in an older sibling DLL, returning `false` cleanly).
- `me set_decorations(decorated: bool) -> bool`
- `me drag_window() -> bool`
- `me drag_resize_window(direction: i64) -> bool`
- `me set_minimized(minimized: bool) -> bool`
- `me set_maximized(maximized: bool) -> bool`
- `fn is_maximized() -> bool`
- `fn scale_pointer_to_surface(ev_x: f64, ev_y: f64, surf_w: i64, surf_h: i64) -> [i64]`
  Scales physical window pointer coordinates `(ev_x, ev_y)` from `inner_size()` `[real_w, real_h]` into `[0..surf_w, 0..surf_h]`, gracefully falling back to 1:1 rounded coordinates in headless/test runs where `inner_size()` returns `[-1, -1]`.
- `fn hit_test_resize_edge(px: i64, py: i64, surf_w: i64, surf_h: i64, border: i64) -> i64`
  Returns `0` inside client area, `1=N, 2=S, 3=E, 4=W, 5=NE, 6=NW, 7=SE, 8=SW` on outer edges/corners (corners prioritized over edges).
- `me stage_blit_rect(dst_x: i64, dst_y: i64, src_w: i64, src_h: i64, rect_x: i64, rect_y: i64, rect_w: i64, rect_h: i64, pixels_ptr: i64) -> bool`
  Uses `spl_winit_window_stage_blit_rect` when available (`pixels_ptr != 0` and `win > 0`), with safe bounds validation.

---

## 5. Studio Hover & Window Capsule Visual Design

Compliant with `doc/07_guide/ui/gui_guide.md` and `doc/07_guide/ui/icon_guide.md`:
1. **Zero Cyan Wireframes**: All `_round_outline(..., pal.accent_fg, ...)` hover rectangles are eliminated.
2. **Surface Hover Treatment** (theme pills, sidebar nav items, segmented tabs, action buttons, input fields):
   - Subtle translucent elevated surface fill (`rgba(255,255,255,22)` dark / `rgba(15,23,42,14)` light),
   - `1px` top specular catchlight (`rgba(255,255,255,72)` dark / `rgba(255,255,255,220)` light),
   - Delicate `1px` hairline border (`rgba(255,255,255,34)` dark / `rgba(15,23,42,26)` light),
   - Sharp foreground text & glyph redraw above the fill preserving `>= 7.0:1` WCAG AAA contrast.
3. **Studio Window Capsules (`─ □ ×`)**:
   - Top-right aligned (`28x20`, `8px` gap), used on BOTH the outer CSD system bar and inner WM windows.
   - `─` and `□` hover: soft translucent slate capsule with `1px` top specular catchlight (never solid accent blue).
   - `×` hover: coral-crimson `#E5484D` (`rgb(229, 72, 77)`) capsule with `#FFFFFF` crisp `×` glyph.
   - Unfocused windows mute title text and render monochrome-neutral capsules.
4. **Dock Hover Treatment**:
   - `4px` upward icon lift, soft achromatic ambient glow under the lifted icon, active dot at base, and a floating frosted glass tooltip pill above the hovered icon (`1px` top specular edge, delicate `1px` hairline border, WCAG AAA `>= 7.0:1` app label).

---

## 6. Interactive Host WM Architecture (`wm_desktop_live.spl`)

- **10 Distinct Dock Apps (`0..9`)**: `ide`, `browser`, `terminal`, `files`, `system_monitor`, `settings`, `calculator`, `calendar`, `liquid_showcase`, `notes`. Windows `0..2` render at startup (`< 450 ms` target); `3..9` render lazily on first Dock click.
- **Maximize/Restore (`□` & titlebar double-click)**: Saves pre-max `(x, y, w, h)`, resizes window to `(12, 40, W - 24, H - 124)`, and re-renders its `Engine2D` buffer at the new dimensions; second click/double-click restores and re-renders.
- **Minimize (`─`) & Close (`×`)**: `─` minimizes (`win_min[wid] = true`) and shifts focus to the next top visible window; `×` closes (`win_open[wid] = false`); Dock click un-minimizes/reopens and focuses.
- **Dirty-Rect Drag & Edge Resize**: Dragging computes the union dirty rectangle `(old_rect U new_rect)` and composites via cached raw buffers + `GuiRenderer.stage_blit_rect` in `< 4 ms`; dragging any of the 8 inner window borders (`border = 7px`) resizes and re-renders the window.
- **Client-Area & Keyboard Input**: Routes mouse clicks, `GUI_EVT_TEXT_INPUT`, `Backspace`, and `Enter` directly into the focused window (IDE file/tab/Run, Browser history/reload/URL bar typing, Terminal command execution, Files selection, System Monitor tabs, Settings live theme switching, Calculator arithmetic, Calendar date selection, Showcase material tabs, Notes editing).
