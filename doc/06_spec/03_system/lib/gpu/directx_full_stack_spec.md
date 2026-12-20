# DirectX Full Stack — System Specification Manual

- **Executable Spec:** `test/03_system/lib/gpu/directx_full_stack_spec.spl`
- **Unit Spec:** `test/01_unit/lib/ui/directx_events_gui_spec.spl`
- **Feature:** `directx_full_stack`
- **Target Release:** `release/1.0.0`

## Scope
This manual documents the Stage 4 Win32/AppKit windowing, lazy `softbuffer`,
`GuiRenderer` DirectX HWND swapchain dirty-present, UTF-8 IME input (with
C0/DEL filtering and codepoint-boundary truncation), and cross-dispatcher
event consistency contracts alongside the `spl_directx.h` shared-device C ABI
surface.

## Scenarios

### 1. Behavioral input, UTF-8 IME, and dirty-rect contracts (`REQ-010`, `REQ-012`)
- `InputManager.clear_input_on_blur()` clears held keys, mouse buttons, and
  modifiers on focus loss (verified via `is_focused()` and `get_modifiers()`).
- `gui_renderer_filter_keyboard_text_bytes` drops C0 (`< 0x20`) and DEL
  (`0x7F`) bytes from keyboard-originated text while keeping ASCII and UTF-8.
- `gui_renderer_truncate_utf8_boundary` truncates at valid UTF-8 codepoint
  boundaries so multi-byte sequences are never split mid-character.
- `gui_renderer_clamp_dirty_rect` computes bounds in `i64` before narrowing
  to `i32` (preventing overflow wraps).
- `GuiRenderer.empty()` fails closed on detached swapchain calls and
  `present_directx_buffer_dirty_rects` short-circuits before allocating.
- `host_button_from_winit`, `host_mods_sanitize`, `host_wheel_delta_to_notches`,
  and `host_normalize_legacy_wheel_up` standardize button, modifier, and wheel
  semantics; `window_sffi` forwards SDL2 window events (`8`) and textinput (`9`).

### 2. Static ABI contracts (non-hardware; `REQ-002`, `REQ-003`, `REQ-008`, `REQ-010`)
- Verifies `src/runtime/spl_directx/spl_directx.h` declares batch, compute,
  DXGI HWND swapchain dirty-present (`spl_dx_present_buffer_dirty`), and 3D
  (`spl_dx3d_*`) symbols.
- Verifies `src/runtime/spl_winit/src/lib.rs` exports:
  - Native surface kinds `1` (Xlib), `2` (Wayland), `3` (Win32 `HWND`/`HINSTANCE`
    cast `as usize as i64`), `4` (AppKit `NSView`).
  - Non-blocking `pump_once(0)` on poll/present.
  - Lazy `softbuffer` (`ensure_softbuffer_surface` commits `Context` only after
    `Surface::new` succeeds; `rt_winit_window_has_softbuffer`).
  - Per-window modifier bitmask (`1=Shift, 2=Ctrl, 4=Alt, 8=Meta`) cleared only
    on the blurred window.
  - `EVENT_IME_PREEDIT = 12` and UTF-8 `Ime::Commit` preserving
    `origin_keycode` / `origin_pressed`.
  - Raw `+up` `raw_wheel_delta` parity with `winit_sffi_thread.rs` and frozen
    hosts (`host_gui.spl` flips once to canonical `+down`).
- `window_winit.spl` declares zero unbacked `extern fn rt_winit_*`; new
  optional accessors are resolved solely through `GuiRenderer`'s `DynLib` +
  `spl_wffi_call_i64` boundary.

## Post-Rebase Integration Notes
After rebasing Stage 4 onto merged PR 2 (`sffi_directx.spl` / 2D / Web) and
PR 3 (3D `spl_dx3d_*` / `model3d`), run the full multi-stage `/verify` pass
against live AMD Radeon 8065S hardware. Remaining REQ-011/REQ-012 items
(Windows WSAPoll/IOCP `rt_event_loop_poll`, `winit_sffi_thread.rs`
`with_any_thread(true)`, `hosted_win32` event ring, and frozen
`src/app/browser` / `src/os` bridges) are tracked separately.
