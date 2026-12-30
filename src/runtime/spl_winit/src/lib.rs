//! spl_winit — C-ABI winit/softbuffer window backend, loaded via SFFI dlopen.
//!
//! Exposes the rt_winit_* symbol family that the deployed self-hosted `simple`
//! binary does not register natively. The GuiRenderer facade
//! (src/lib/nogc_sync_mut/ui/gui_renderer.spl) resolves these symbols through
//! spl_dlopen/spl_dlsym and invokes them via spl_wffi_call_i64 / _f64.
//!
//! Boundary rules (dictated by the SFFI loader):
//!   * every argument and return crosses as int64 (or f64 for the mouse/wheel
//!     accessors, invoked via spl_wffi_call_f64);
//!   * the window title arrives as a C-string pointer (spl_str_ptr);
//!   * pixels are NOT passed inline — Simple copies its framebuffer into a
//!     cdylib-owned staging buffer (rt_winit_window_staging_ptr +
//!     rt_write_u32s_to_raw) and then calls rt_winit_window_present_staged.
//!
//! Tuple-returning seed accessors (keyboard/mouse) are decomposed into scalar
//! accessors here and re-tupled in the Simple facade.
//!
//! macOS: the interpreter must run on the process main thread (SIMPLE_GUI=1);
//! the event loop is created + pumped on that thread. NSApplication activation
//! is driven explicitly because winit 0.30 no longer auto-activates a
//! non-bundled process (the confirmed root cause of the "window not frontmost /
//! clicks fall through" gap).

use raw_window_handle::{HasDisplayHandle, HasWindowHandle, RawDisplayHandle, RawWindowHandle};
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet, VecDeque};
use std::ffi::CStr;
use std::num::NonZeroU32;
use std::os::raw::c_char;
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::Arc;
use std::time::Duration;

use softbuffer::{Context, Surface};
use winit::application::ApplicationHandler;
use winit::dpi::{PhysicalPosition, PhysicalSize};
use winit::event::{ElementState, Ime, MouseButton, MouseScrollDelta, WindowEvent};
use winit::event_loop::{ActiveEventLoop, EventLoop};
use winit::keyboard::{KeyCode, ModifiersState, PhysicalKey};
use winit::platform::pump_events::EventLoopExtPumpEvents;
use winit::window::{Fullscreen, ImePurpose, ResizeDirection, Window, WindowId};

// ---- Event type constants (must match the seed's winit_sffi/mod.rs) ---------
const EVENT_WINDOW_RESIZED: i64 = 1;
const EVENT_WINDOW_MOVED: i64 = 2;
const EVENT_WINDOW_CLOSE_REQUESTED: i64 = 3;
const EVENT_WINDOW_FOCUSED: i64 = 5;
const EVENT_WINDOW_UNFOCUSED: i64 = 6;
const EVENT_WINDOW_SCALE_FACTOR_CHANGED: i64 = 7;
const EVENT_REDRAW_REQUESTED: i64 = 8;
const EVENT_KEYBOARD_INPUT: i64 = 10;
const EVENT_TEXT_INPUT: i64 = 11;
const EVENT_IME_PREEDIT: i64 = 12;
const EVENT_MOUSE_BUTTON: i64 = 20;
const EVENT_MOUSE_MOVED: i64 = 21;
const EVENT_MOUSE_WHEEL: i64 = 22;
const EVENT_INPUT_OVERFLOW: i64 = 23;
const MAX_PENDING_EVENTS: usize = 1024;
const MAX_LEASED_EVENTS: usize = 4096;
const MAX_EVENT_TEXT_BYTES: usize = 4096;

// ---- Native surface kind constants -----------------------------------------
const SURFACE_KIND_XLIB: i64 = 1;
const SURFACE_KIND_WAYLAND: i64 = 2;
const SURFACE_KIND_WIN32: i64 = 3;
const SURFACE_KIND_APPKIT: i64 = 4;

// ---- Modifier bitmask (matches common.ui.host_input_event.HOST_MOD_*) ------
const MOD_SHIFT: i64 = 1;
const MOD_CTRL: i64 = 2;
const MOD_ALT: i64 = 4;
const MOD_META: i64 = 8;

fn keyboard_modifiers_allow_text(modifiers: i64) -> bool {
    // Meta and unambiguous Ctrl chords are shortcuts. Alt can select a
    // printable layout level, including Ctrl+Alt representations of AltGr.
    (modifiers & MOD_META) == 0 && ((modifiers & MOD_CTRL) == 0 || (modifiers & MOD_ALT) != 0)
}

fn modifiers_bitmask(state: ModifiersState) -> i64 {
    let mut mask: i64 = 0;
    if state.shift_key() {
        mask |= MOD_SHIFT;
    }
    if state.control_key() {
        mask |= MOD_CTRL;
    }
    if state.alt_key() {
        mask |= MOD_ALT;
    }
    if state.super_key() {
        mask |= MOD_META;
    }
    mask
}

/// Unit of a stored wheel delta, read by `rt_winit_event_wheel_unit`. Must match
/// HOST_WHEEL_UNIT_LINE / HOST_WHEEL_UNIT_PIXEL in `common.ui.host_input_event`,
/// which owns the single line->pixel conversion (`host_wheel_scroll_px`).
const WHEEL_UNIT_LINE: i64 = 0;
const WHEEL_UNIT_PIXEL: i64 = 1;

fn wheel_delta_unit(delta: &MouseScrollDelta) -> i64 {
    match delta {
        MouseScrollDelta::LineDelta(..) => WHEEL_UNIT_LINE,
        MouseScrollDelta::PixelDelta(_) => WHEEL_UNIT_PIXEL,
    }
}

/// Extract winit scroll deltas preserving winit's raw transport sign (`+up`).
/// Kept identical to `winit_sffi_thread.rs` so frozen hosts (`hosted_entry.spl`,
/// `browser/gui_window.spl`) and non-frozen hosts (`host_gui.spl`) do not
/// double-negate scroll events.
fn raw_wheel_delta(delta: MouseScrollDelta) -> (f64, f64) {
    let (raw_x, raw_y) = match delta {
        MouseScrollDelta::LineDelta(dx, dy) => (dx as f64, dy as f64),
        MouseScrollDelta::PixelDelta(p) => (p.x, p.y),
    };
    let x = if raw_x == 0.0 { 0.0 } else { raw_x };
    let y = if raw_y == 0.0 { 0.0 } else { raw_y };
    (x, y)
}

/// Normalize winit scroll deltas (`+up`) to canonical `+down` vertical sign.
#[cfg(test)]
fn normalize_wheel_delta(delta: MouseScrollDelta) -> (f64, f64) {
    let (x, y) = raw_wheel_delta(delta);
    (x, if y == 0.0 { 0.0 } else { -y })
}

#[derive(Clone)]
enum StoredEvent {
    Resized {
        window_id: i64,
        width: i64,
        height: i64,
    },
    Moved {
        window_id: i64,
        x: i64,
        y: i64,
    },
    Close {
        window_id: i64,
    },
    InputOverflow {
        window_id: i64,
    },
    Focused {
        window_id: i64,
        focused: bool,
    },
    ScaleFactor {
        window_id: i64,
        scale_factor: f64,
    },
    RedrawRequested {
        window_id: i64,
    },
    Keyboard {
        window_id: i64,
        scancode: i64,
        keycode: i64,
        pressed: bool,
        modifiers: i64,
    },
    Text {
        window_id: i64,
        text: String,
        origin_keycode: i64,
        origin_pressed: bool,
    },
    ImePreedit {
        window_id: i64,
        text: String,
        cursor_start: i64,
        cursor_end: i64,
    },
    MouseButton {
        window_id: i64,
        button: i64,
        pressed: bool,
        x: f64,
        y: f64,
        modifiers: i64,
    },
    MouseMoved {
        window_id: i64,
        x: f64,
        y: f64,
        modifiers: i64,
    },
    MouseWheel {
        window_id: i64,
        x: f64,
        y: f64,
        unit: i64,
        modifiers: i64,
    },
}

impl StoredEvent {
    fn type_code(&self) -> i64 {
        match self {
            StoredEvent::Resized { .. } => EVENT_WINDOW_RESIZED,
            StoredEvent::Moved { .. } => EVENT_WINDOW_MOVED,
            StoredEvent::Close { .. } => EVENT_WINDOW_CLOSE_REQUESTED,
            StoredEvent::InputOverflow { .. } => EVENT_INPUT_OVERFLOW,
            StoredEvent::Focused { focused: true, .. } => EVENT_WINDOW_FOCUSED,
            StoredEvent::Focused { focused: false, .. } => EVENT_WINDOW_UNFOCUSED,
            StoredEvent::ScaleFactor { .. } => EVENT_WINDOW_SCALE_FACTOR_CHANGED,
            StoredEvent::RedrawRequested { .. } => EVENT_REDRAW_REQUESTED,
            StoredEvent::Keyboard { .. } => EVENT_KEYBOARD_INPUT,
            StoredEvent::Text { .. } => EVENT_TEXT_INPUT,
            StoredEvent::ImePreedit { .. } => EVENT_IME_PREEDIT,
            StoredEvent::MouseButton { .. } => EVENT_MOUSE_BUTTON,
            StoredEvent::MouseMoved { .. } => EVENT_MOUSE_MOVED,
            StoredEvent::MouseWheel { .. } => EVENT_MOUSE_WHEEL,
        }
    }
    fn window_id(&self) -> i64 {
        match self {
            StoredEvent::Resized { window_id, .. }
            | StoredEvent::Moved { window_id, .. }
            | StoredEvent::Close { window_id }
            | StoredEvent::InputOverflow { window_id }
            | StoredEvent::Focused { window_id, .. }
            | StoredEvent::ScaleFactor { window_id, .. }
            | StoredEvent::RedrawRequested { window_id }
            | StoredEvent::Keyboard { window_id, .. }
            | StoredEvent::Text { window_id, .. }
            | StoredEvent::ImePreedit { window_id, .. }
            | StoredEvent::MouseButton { window_id, .. }
            | StoredEvent::MouseMoved { window_id, .. }
            | StoredEvent::MouseWheel { window_id, .. } => *window_id,
        }
    }
}

fn blit_committed_frame(
    dst: &mut [u32],
    dst_w: usize,
    dst_h: usize,
    src: &[u32],
    src_w: usize,
    src_h: usize,
) -> bool {
    if dst_w == 0 || dst_h == 0 || src_w == 0 || src_h == 0 {
        return false;
    }
    let Some(dst_len) = dst_w.checked_mul(dst_h) else {
        return false;
    };
    let Some(src_len) = src_w.checked_mul(src_h) else {
        return false;
    };
    if dst.len() != dst_len || src.len() != src_len {
        return false;
    }
    if src_w == dst_w && src_h == dst_h {
        dst.copy_from_slice(src);
        return true;
    }
    let x_step = ((src_w as u64) << 32) / (dst_w as u64);
    let y_step = ((src_h as u64) << 32) / (dst_h as u64);
    let mut y_fp: u64 = 0;
    for dy in 0..dst_h {
        let sy = ((y_fp >> 32) as usize).min(src_h - 1);
        y_fp += y_step;
        let src_row = &src[sy * src_w..(sy + 1) * src_w];
        let dst_slice = &mut dst[dy * dst_w..(dy + 1) * dst_w];
        let mut x_fp: u64 = 0;
        for dst_px in dst_slice.iter_mut() {
            let sx = ((x_fp >> 32) as usize).min(src_w - 1);
            x_fp += x_step;
            *dst_px = src_row[sx];
        }
    }
    true
}

fn commit_staged_rect(
    committed: &mut Vec<u32>,
    committed_w: &mut u32,
    committed_h: &mut u32,
    staging: &[u32],
    staging_w: u32,
    staging_h: u32,
    argb: bool,
    sx0: usize,
    sy0: usize,
    sx1: usize,
    sy1: usize,
) {
    if staging_w == 0 || staging_h == 0 {
        return;
    }
    let Some(want) = (staging_w as usize).checked_mul(staging_h as usize) else {
        return;
    };
    if staging.len() != want {
        return;
    }
    if committed.len() != want || *committed_w != staging_w || *committed_h != staging_h {
        committed.resize(want, 0);
        copy_staged_row(committed, staging, argb);
        *committed_w = staging_w;
        *committed_h = staging_h;
        return;
    }
    let stride = staging_w as usize;
    let x0 = sx0.min(stride);
    let x1 = sx1.min(stride);
    let y0 = sy0.min(staging_h as usize);
    let y1 = sy1.min(staging_h as usize);
    if x1 <= x0 || y1 <= y0 {
        return;
    }
    if x0 == 0 && y0 == 0 && x1 == stride && y1 == staging_h as usize {
        copy_staged_row(committed, staging, argb);
        return;
    }
    for row in y0..y1 {
        let off = row * stride;
        copy_staged_row(
            &mut committed[off + x0..off + x1],
            &staging[off + x0..off + x1],
            argb,
        );
    }
}

struct WindowSlot {
    #[cfg(target_os = "linux")]
    clipboard: Option<clipboard::Read>,
    window: Arc<Window>,
    /// Lazily initialized only when a CPU softbuffer present path is invoked,
    /// so DirectX HWND swapchain windows allocate zero redundant softbuffers.
    softbuf_context: Option<Context<Arc<Window>>>,
    surface: Option<Surface<Arc<Window>, Arc<Window>>>,
    surface_w: u32,
    surface_h: u32,
    /// Active modifier bitmask scoped to this window so losing focus on one
    /// window never clears held modifiers on another window.
    modifiers: i64,
    staging: Vec<u32>,
    staging_w: u32,
    staging_h: u32,
    dirty_rect: Option<(u32, u32, u32, u32)>,
    /// Bounded history of recent successfully presented damage rectangles (newest
    /// at back) used to repair aged softbuffer swapchain buffers (`Buffer::age()`).
    damage_history: VecDeque<(u32, u32, u32, u32)>,
    last_scale_factor_milli: i64,
    committed: Vec<u32>,
    committed_w: u32,
    committed_h: u32,
    frame_mode: FrameMode,
    chrome_hit_map: ChromeHitMap,
}

const MAX_DAMAGE_HISTORY: usize = 8;

/// Compute the required repair rectangle for a softbuffer back-buffer of age `buffer_age`.
///
/// Per softbuffer semantics:
/// - `age == 0` (fresh/unknown buffer) or `age - 1 > history.len()`: repair full surface.
/// - `age >= 1`: union `current_dirty` with the `age - 1` most recent successful damage rects.
fn compute_buffer_age_repair_rect(
    current_dirty: (u32, u32, u32, u32),
    buffer_age: u8,
    history: &VecDeque<(u32, u32, u32, u32)>,
    full_w: u32,
    full_h: u32,
) -> (u32, u32, u32, u32) {
    if full_w == 0 || full_h == 0 {
        return (0, 0, 0, 0);
    }
    if buffer_age == 0 {
        return (0, 0, full_w, full_h);
    }
    let prior_needed = (buffer_age as usize).saturating_sub(1);
    if prior_needed > history.len() {
        return (0, 0, full_w, full_h);
    }
    let (mut rx0, mut ry0, mut rx1, mut ry1) = current_dirty;
    for &(hx0, hy0, hx1, hy1) in history.iter().rev().take(prior_needed) {
        rx0 = rx0.min(hx0);
        ry0 = ry0.min(hy0);
        rx1 = rx1.max(hx1);
        ry1 = ry1.max(hy1);
    }
    (rx0.min(full_w), ry0.min(full_h), rx1.min(full_w), ry1.min(full_h))
}

fn csd_enabled_from_value(val: Option<&str>) -> bool {
    match val {
        Some(raw) => {
            let trimmed = raw.trim();
            trimmed == "1"
                || trimmed.eq_ignore_ascii_case("true")
                || trimmed.eq_ignore_ascii_case("on")
        }
        // Unset resolves to `auto` -> default native host frame ownership.
        None => false,
    }
}

// ============================================================================
// UI-04 Cross-Platform Frame Adapter, Capabilities & ChromeHitMap Contract
// ============================================================================

pub const FRAME_CAP_API_VERSION: u32 = 1;
pub const FRAME_CAP_FLAG_INTEGRATED_TITLEBAR: i32 = 1 << 0;
pub const FRAME_CAP_FLAG_NATIVE_DRAG: i32 = 1 << 1;
pub const FRAME_CAP_FLAG_NATIVE_RESIZE: i32 = 1 << 2;
pub const FRAME_CAP_FLAG_REQUIRES_CSD: i32 = 1 << 3;
pub const FRAME_CAP_FLAG_XDG_DECORATION: i32 = 1 << 4;
pub const FRAME_CAP_FLAG_EWMH_MOVERESIZE: i32 = 1 << 5;
const MAX_CHROME_HIT_RECTS: usize = 512;

/// Outer window frame ownership mode (Section 6 of Simple UI cross-platform plan).
#[repr(i64)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum FrameMode {
    #[default]
    Auto = 0,
    Native = 1,
    Integrated = 2,
    Client = 3,
    None = 4,
}

impl FrameMode {
    pub fn from_code(code: i64) -> Option<Self> {
        match code {
            0 => Some(Self::Auto),
            1 => Some(Self::Native),
            2 => Some(Self::Integrated),
            3 => Some(Self::Client),
            4 => Some(Self::None),
            _ => Option::None,
        }
    }

    pub fn to_code(self) -> i64 {
        self as i64
    }
}

/// Host-reported frame capabilities, mandatory exclusions, and confirmed frame mode.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HostFrameCapabilities {
    pub api_version: u32,
    pub surface_kind: i64,
    pub supports_integrated_titlebar: bool,
    pub supports_native_drag: bool,
    pub supports_native_resize: bool,
    pub supports_xdg_decoration: bool,
    pub supports_ewmh_moveresize: bool,
    pub requires_client_decorations: bool,
    pub confirmed_frame_mode: FrameMode,
    pub left_reserved_px: u32,
    pub right_reserved_px: u32,
    pub top_reserved_px: u32,
}

impl HostFrameCapabilities {
    pub fn flags_bitmask(&self) -> i32 {
        let mut flags = 0_i32;
        if self.supports_integrated_titlebar {
            flags |= FRAME_CAP_FLAG_INTEGRATED_TITLEBAR;
        }
        if self.supports_native_drag {
            flags |= FRAME_CAP_FLAG_NATIVE_DRAG;
        }
        if self.supports_native_resize {
            flags |= FRAME_CAP_FLAG_NATIVE_RESIZE;
        }
        if self.requires_client_decorations {
            flags |= FRAME_CAP_FLAG_REQUIRES_CSD;
        }
        if self.supports_xdg_decoration {
            flags |= FRAME_CAP_FLAG_XDG_DECORATION;
        }
        if self.supports_ewmh_moveresize {
            flags |= FRAME_CAP_FLAG_EWMH_MOVERESIZE;
        }
        flags
    }
}

/// Resolve outer window `FrameMode` deterministically:
/// - Explicit `Native`, `Client`, `None` are honored directly.
/// - Explicit `Integrated` falls back cleanly to `Native` when the host does not support
///   an integrated titlebar extension area.
/// - `Auto` honors legacy `SIMPLE_GUI_CSD=0` (`Native`) and `=1` (`Client`), else uses
///   `Client` only when a Wayland compositor requires client decorations, `Integrated`
///   when header controls exist on a qualified host (macOS/Win32), or `Native` by default.
pub fn resolve_frame_mode(
    requested: FrameMode,
    has_header_controls: bool,
    supports_integrated: bool,
    requires_client_decorations: bool,
    env_csd: Option<&str>,
) -> FrameMode {
    match requested {
        FrameMode::Native => FrameMode::Native,
        FrameMode::Client => FrameMode::Client,
        FrameMode::None => FrameMode::None,
        FrameMode::Integrated => {
            if supports_integrated {
                FrameMode::Integrated
            } else {
                FrameMode::Native
            }
        }
        FrameMode::Auto => {
            if let Some(raw) = env_csd {
                let norm = raw.trim();
                if norm == "0"
                    || norm.eq_ignore_ascii_case("false")
                    || norm.eq_ignore_ascii_case("off")
                {
                    return FrameMode::Native;
                }
                if norm == "1"
                    || norm.eq_ignore_ascii_case("true")
                    || norm.eq_ignore_ascii_case("on")
                {
                    return FrameMode::Client;
                }
            }
            if requires_client_decorations {
                FrameMode::Client
            } else if has_header_controls && supports_integrated {
                FrameMode::Integrated
            } else {
                FrameMode::Native
            }
        }
    }
}

/// Compute `HostFrameCapabilities` for a native surface kind and host state.
pub fn query_surface_frame_capabilities(
    surface_kind: i64,
    requested: FrameMode,
    has_header_controls: bool,
    wayland_xdg_decoration: bool,
    wayland_server_decorated: bool,
    env_csd: Option<&str>,
    scale_factor: f64,
    macos_traffic_light_px: Option<u32>,
) -> HostFrameCapabilities {
    let scale = if scale_factor.is_finite() && scale_factor > 0.0 {
        scale_factor
    } else {
        1.0
    };
    let is_macos = surface_kind == SURFACE_KIND_APPKIT;
    let is_win32 = surface_kind == SURFACE_KIND_WIN32;
    let is_wayland = surface_kind == SURFACE_KIND_WAYLAND;
    let is_x11 = surface_kind == SURFACE_KIND_XLIB;

    let supports_integrated = is_macos || is_win32;
    let supports_xdg_decoration = is_wayland && wayland_xdg_decoration;
    let supports_ewmh_moveresize = is_x11;
    let requires_csd = is_wayland && !wayland_server_decorated;
    let confirmed = resolve_frame_mode(
        requested,
        has_header_controls,
        supports_integrated,
        requires_csd,
        env_csd,
    );

    let host_owns_buttons = matches!(confirmed, FrameMode::Native | FrameMode::Integrated);
    let left_reserved_px = if is_macos && host_owns_buttons {
        macos_traffic_light_px.unwrap_or_else(|| (80.0 * scale).round() as u32)
    } else {
        0
    };
    let right_reserved_px = if is_win32 && host_owns_buttons {
        (138.0 * scale).round() as u32
    } else {
        0
    };

    HostFrameCapabilities {
        api_version: FRAME_CAP_API_VERSION,
        surface_kind,
        supports_integrated_titlebar: supports_integrated,
        supports_native_drag: is_macos || is_win32 || is_wayland || is_x11,
        supports_native_resize: is_macos || is_win32 || is_wayland || is_x11,
        supports_xdg_decoration,
        supports_ewmh_moveresize,
        requires_client_decorations: requires_csd,
        confirmed_frame_mode: confirmed,
        left_reserved_px,
        right_reserved_px,
        top_reserved_px: 0,
    }
}

/// Canonical hit-routing zones shared across Pure-Simple chrome, Win32 `WM_NCHITTEST`,
/// Wayland `xdg_toplevel` move/resize, X11 EWMH `_NET_WM_MOVERESIZE`, and macOS titlebars.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TitleBarHitZone {
    Client,
    Caption,
    Close,
    Minimize,
    Maximize,
    ResizeEdge(u8),
    InteractiveWidget,
}

impl TitleBarHitZone {
    pub fn from_wire_code(code: i32) -> Option<Self> {
        match code {
            0 => Some(Self::Client),
            1 => Some(Self::Caption),
            2 => Some(Self::Close),
            3 => Some(Self::Minimize),
            4 => Some(Self::Maximize),
            5 => Some(Self::InteractiveWidget),
            101..=108 => Some(Self::ResizeEdge((code - 100) as u8)),
            _ => Option::None,
        }
    }

    pub fn to_wire_code(self) -> i64 {
        match self {
            Self::Client => 0,
            Self::Caption => 1,
            Self::Close => 2,
            Self::Minimize => 3,
            Self::Maximize => 4,
            Self::InteractiveWidget => 5,
            Self::ResizeEdge(dir) => 100 + i64::from(dir),
        }
    }
}

/// Half-open `[x, x + width) x [y, y + height)` rectangle in window surface pixels.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChromeHitRect {
    pub x: i32,
    pub y: i32,
    pub width: i32,
    pub height: i32,
}

impl ChromeHitRect {
    pub const fn new(x: i32, y: i32, width: i32, height: i32) -> Self {
        Self { x, y, width, height }
    }

    pub fn is_empty(&self) -> bool {
        self.width <= 0 || self.height <= 0
    }

    pub fn right(&self) -> i64 {
        i64::from(self.x) + i64::from(self.width)
    }

    pub fn bottom(&self) -> i64 {
        i64::from(self.y) + i64::from(self.height)
    }

    pub fn contains(&self, px: i32, py: i32) -> bool {
        if self.is_empty() {
            return false;
        }
        let px64 = i64::from(px);
        let py64 = i64::from(py);
        px64 >= i64::from(self.x)
            && px64 < self.right()
            && py64 >= i64::from(self.y)
            && py64 < self.bottom()
    }

    pub fn intersects(&self, other: &Self) -> bool {
        if self.is_empty() || other.is_empty() {
            return false;
        }
        i64::from(self.x) < other.right()
            && i64::from(other.x) < self.right()
            && i64::from(self.y) < other.bottom()
            && i64::from(other.y) < self.bottom()
    }

    /// Exact 2D half-open subtraction `self \ blocker` producing up to 4 disjoint rects.
    pub fn subtract(&self, blocker: &Self) -> Vec<Self> {
        if self.is_empty() {
            return Vec::new();
        }
        if !self.intersects(blocker) {
            return vec![*self];
        }
        let ax0 = i64::from(self.x);
        let ay0 = i64::from(self.y);
        let ax1 = self.right();
        let ay1 = self.bottom();

        let ix0 = ax0.max(i64::from(blocker.x));
        let iy0 = ay0.max(i64::from(blocker.y));
        let ix1 = ax1.min(blocker.right());
        let iy1 = ay1.min(blocker.bottom());

        let mut pieces = Vec::with_capacity(4);
        // Top band above intersection
        if iy0 > ay0 {
            pieces.push(Self::new(
                ax0 as i32,
                ay0 as i32,
                (ax1 - ax0) as i32,
                (iy0 - ay0) as i32,
            ));
        }
        // Bottom band below intersection
        if iy1 < ay1 {
            pieces.push(Self::new(
                ax0 as i32,
                iy1 as i32,
                (ax1 - ax0) as i32,
                (ay1 - iy1) as i32,
            ));
        }
        // Middle-left band
        if ix0 > ax0 && iy1 > iy0 {
            pieces.push(Self::new(
                ax0 as i32,
                iy0 as i32,
                (ix0 - ax0) as i32,
                (iy1 - iy0) as i32,
            ));
        }
        // Middle-right band
        if ix1 < ax1 && iy1 > iy0 {
            pieces.push(Self::new(
                ix1 as i32,
                iy0 as i32,
                (ax1 - ix1) as i32,
                (iy1 - iy0) as i32,
            ));
        }
        pieces
    }
}

/// Authoritative title-bar & resize hit-map for a window frame revision.
///
/// Precedence order is strictly deterministic:
///   1. Reserved host / client caption buttons (`Close`, `Minimize`, `Maximize`)
///   2. Interactive (and disabled-but-visible) header widgets (`InteractiveWidget`)
///   3. Resize edges (`ResizeEdge(1..=8)`)
///   4. Sanitized blank drag caption rectangles (`Caption`)
///   5. Client content area (`Client`)
///
/// Construction carves every caption button, interactive widget, and resize edge
/// out of `drag_caption_rects` so interactive widgets and drag caption have ZERO overlap.
#[derive(Debug, Clone, Default)]
pub struct ChromeHitMap {
    pub revision: i64,
    pub frame_mode: FrameMode,
    pub caption_buttons: Vec<(TitleBarHitZone, ChromeHitRect)>,
    pub interactive_widgets: Vec<ChromeHitRect>,
    pub resize_edges: Vec<(u8, ChromeHitRect)>,
    pub drag_caption_rects: Vec<ChromeHitRect>,
}

impl ChromeHitMap {
    pub fn from_entries(
        revision: i64,
        frame_mode: FrameMode,
        entries: &[(TitleBarHitZone, ChromeHitRect)],
    ) -> Self {
        let mut caption_buttons = Vec::new();
        let mut interactive_widgets = Vec::new();
        let mut resize_edges = Vec::new();
        let mut raw_drag_rects = Vec::new();

        for &(zone, rect) in entries {
            if rect.is_empty() {
                continue;
            }
            match zone {
                TitleBarHitZone::Close
                | TitleBarHitZone::Minimize
                | TitleBarHitZone::Maximize => caption_buttons.push((zone, rect)),
                TitleBarHitZone::InteractiveWidget => interactive_widgets.push(rect),
                TitleBarHitZone::ResizeEdge(dir) if (1..=8).contains(&dir) => {
                    resize_edges.push((dir, rect));
                }
                TitleBarHitZone::Caption => raw_drag_rects.push(rect),
                TitleBarHitZone::Client | TitleBarHitZone::ResizeEdge(_) => {}
            }
        }

        // Subtract every non-drag blocker from drag_caption_rects so ZERO overlap can exist.
        let mut blockers = Vec::with_capacity(
            caption_buttons.len() + interactive_widgets.len() + resize_edges.len(),
        );
        for &(_, r) in &caption_buttons {
            blockers.push(r);
        }
        blockers.extend_from_slice(&interactive_widgets);
        for &(_, r) in &resize_edges {
            blockers.push(r);
        }

        let mut sanitized_drag = raw_drag_rects;
        for blocker in &blockers {
            let mut next = Vec::with_capacity(sanitized_drag.len());
            for drag_r in &sanitized_drag {
                next.extend(drag_r.subtract(blocker));
            }
            sanitized_drag = next;
        }

        Self {
            revision,
            frame_mode,
            caption_buttons,
            interactive_widgets,
            resize_edges,
            drag_caption_rects: sanitized_drag,
        }
    }

    pub fn hit_test(&self, px: i32, py: i32) -> TitleBarHitZone {
        for &(zone, rect) in &self.caption_buttons {
            if rect.contains(px, py) {
                return zone;
            }
        }
        for rect in &self.interactive_widgets {
            if rect.contains(px, py) {
                return TitleBarHitZone::InteractiveWidget;
            }
        }
        for &(dir, rect) in &self.resize_edges {
            if rect.contains(px, py) {
                return TitleBarHitZone::ResizeEdge(dir);
            }
        }
        for rect in &self.drag_caption_rects {
            if rect.contains(px, py) {
                return TitleBarHitZone::Caption;
            }
        }
        TitleBarHitZone::Client
    }

    /// Verify invariant: zero intersection between `drag_caption_rects` and any
    /// interactive widget, caption button, or resize edge.
    pub fn verify_zero_overlap(&self) -> bool {
        for drag in &self.drag_caption_rects {
            for (_, btn) in &self.caption_buttons {
                if drag.intersects(btn) {
                    return false;
                }
            }
            for widget in &self.interactive_widgets {
                if drag.intersects(widget) {
                    return false;
                }
            }
            for (_, edge) in &self.resize_edges {
                if drag.intersects(edge) {
                    return false;
                }
            }
        }
        true
    }
}

// ---- Win32 WM_NCHITTEST / DwmDefWindowProc hit-zone adapter -----------------
pub const WIN32_HTCLIENT: i32 = 1;
pub const WIN32_HTCAPTION: i32 = 2;
pub const WIN32_HTMINBUTTON: i32 = 8;
pub const WIN32_HTMAXBUTTON: i32 = 9;
pub const WIN32_HTLEFT: i32 = 10;
pub const WIN32_HTRIGHT: i32 = 11;
pub const WIN32_HTTOP: i32 = 12;
pub const WIN32_HTTOPLEFT: i32 = 13;
pub const WIN32_HTTOPRIGHT: i32 = 14;
pub const WIN32_HTBOTTOM: i32 = 15;
pub const WIN32_HTBOTTOMLEFT: i32 = 16;
pub const WIN32_HTBOTTOMRIGHT: i32 = 17;
pub const WIN32_HTCLOSE: i32 = 20;

pub fn win32_nchittest_from_zone(zone: TitleBarHitZone) -> i32 {
    match zone {
        TitleBarHitZone::Client | TitleBarHitZone::InteractiveWidget => WIN32_HTCLIENT,
        TitleBarHitZone::Caption => WIN32_HTCAPTION,
        TitleBarHitZone::Minimize => WIN32_HTMINBUTTON,
        TitleBarHitZone::Maximize => WIN32_HTMAXBUTTON,
        TitleBarHitZone::Close => WIN32_HTCLOSE,
        TitleBarHitZone::ResizeEdge(1) => WIN32_HTTOP,
        TitleBarHitZone::ResizeEdge(2) => WIN32_HTBOTTOM,
        TitleBarHitZone::ResizeEdge(3) => WIN32_HTRIGHT,
        TitleBarHitZone::ResizeEdge(4) => WIN32_HTLEFT,
        TitleBarHitZone::ResizeEdge(5) => WIN32_HTTOPRIGHT,
        TitleBarHitZone::ResizeEdge(6) => WIN32_HTTOPLEFT,
        TitleBarHitZone::ResizeEdge(7) => WIN32_HTBOTTOMRIGHT,
        TitleBarHitZone::ResizeEdge(8) => WIN32_HTBOTTOMLEFT,
        TitleBarHitZone::ResizeEdge(_) => WIN32_HTCLIENT,
    }
}

/// Resolve a Win32 `WM_NCHITTEST` query: `DwmDefWindowProc` hits (native caption
/// buttons / Snap layout hover) win first; remaining points consult `ChromeHitMap`
/// so interactive header widgets receive `HTCLIENT` rather than `HTCAPTION`.
pub fn resolve_win32_nchittest(
    dwm_def_window_proc_ht: Option<i32>,
    hit_map: &ChromeHitMap,
    local_x: i32,
    local_y: i32,
) -> i32 {
    if let Some(ht) = dwm_def_window_proc_ht {
        if ht != 0 {
            return ht;
        }
    }
    win32_nchittest_from_zone(hit_map.hit_test(local_x, local_y))
}

// ---- Wayland xdg-decoration & X11 EWMH move/resize adapter intents ---------
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WaylandDecorationIntent {
    ServerSide,
    ClientSide,
}

pub fn negotiate_wayland_decoration(
    requested: FrameMode,
    compositor_supports_ssd: bool,
    env_csd: Option<&str>,
) -> WaylandDecorationIntent {
    let resolved = resolve_frame_mode(
        requested,
        false,
        false,
        !compositor_supports_ssd,
        env_csd,
    );
    match resolved {
        FrameMode::Client | FrameMode::None => WaylandDecorationIntent::ClientSide,
        FrameMode::Native | FrameMode::Integrated | FrameMode::Auto => {
            if compositor_supports_ssd {
                WaylandDecorationIntent::ServerSide
            } else {
                WaylandDecorationIntent::ClientSide
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HostMoveResizeIntent {
    None,
    InteractiveMove,
    InteractiveResize(ResizeDirection),
}

pub fn host_move_resize_intent_for_zone(zone: TitleBarHitZone) -> HostMoveResizeIntent {
    match zone {
        TitleBarHitZone::Caption => HostMoveResizeIntent::InteractiveMove,
        TitleBarHitZone::ResizeEdge(code) => match resize_direction_from_code(i64::from(code)) {
            Some(dir) => HostMoveResizeIntent::InteractiveResize(dir),
            Option::None => HostMoveResizeIntent::None,
        },
        _ => HostMoveResizeIntent::None,
    }
}

/// X11 EWMH `_NET_WM_MOVERESIZE` direction constants (freedesktop wm-spec 1.5).
pub const X11_EWMH_MOVERESIZE_SIZE_TOPLEFT: u32 = 0;
pub const X11_EWMH_MOVERESIZE_SIZE_TOP: u32 = 1;
pub const X11_EWMH_MOVERESIZE_SIZE_TOPRIGHT: u32 = 2;
pub const X11_EWMH_MOVERESIZE_SIZE_RIGHT: u32 = 3;
pub const X11_EWMH_MOVERESIZE_SIZE_BOTTOMRIGHT: u32 = 4;
pub const X11_EWMH_MOVERESIZE_SIZE_BOTTOM: u32 = 5;
pub const X11_EWMH_MOVERESIZE_SIZE_BOTTOMLEFT: u32 = 6;
pub const X11_EWMH_MOVERESIZE_SIZE_LEFT: u32 = 7;
pub const X11_EWMH_MOVERESIZE_MOVE: u32 = 8;

pub fn x11_ewmh_moveresize_direction(zone: TitleBarHitZone) -> Option<u32> {
    match zone {
        TitleBarHitZone::Caption => Some(X11_EWMH_MOVERESIZE_MOVE),
        TitleBarHitZone::ResizeEdge(1) => Some(X11_EWMH_MOVERESIZE_SIZE_TOP),
        TitleBarHitZone::ResizeEdge(2) => Some(X11_EWMH_MOVERESIZE_SIZE_BOTTOM),
        TitleBarHitZone::ResizeEdge(3) => Some(X11_EWMH_MOVERESIZE_SIZE_RIGHT),
        TitleBarHitZone::ResizeEdge(4) => Some(X11_EWMH_MOVERESIZE_SIZE_LEFT),
        TitleBarHitZone::ResizeEdge(5) => Some(X11_EWMH_MOVERESIZE_SIZE_TOPRIGHT),
        TitleBarHitZone::ResizeEdge(6) => Some(X11_EWMH_MOVERESIZE_SIZE_TOPLEFT),
        TitleBarHitZone::ResizeEdge(7) => Some(X11_EWMH_MOVERESIZE_SIZE_BOTTOMRIGHT),
        TitleBarHitZone::ResizeEdge(8) => Some(X11_EWMH_MOVERESIZE_SIZE_BOTTOMLEFT),
        _ => Option::None,
    }
}

impl WindowSlot {
    fn mark_dirty(&mut self, x0: u32, y0: u32, x1: u32, y1: u32) {
        if x1 <= x0 || y1 <= y0 {
            return;
        }
        self.dirty_rect = Some(match self.dirty_rect {
            Some((ax0, ay0, ax1, ay1)) => (ax0.min(x0), ay0.min(y0), ax1.max(x1), ay1.max(y1)),
            None => (x0, y0, x1, y1),
        });
    }

    fn record_committed_rect(&mut self, argb: bool, sx0: usize, sy0: usize, sx1: usize, sy1: usize) {
        commit_staged_rect(
            &mut self.committed,
            &mut self.committed_w,
            &mut self.committed_h,
            &self.staging,
            self.staging_w,
            self.staging_h,
            argb,
            sx0,
            sy0,
            sx1,
            sy1,
        );
    }

    /// Re-present the last committed pixel frame onto the native surface when
    /// X11 / the window manager delivers an expose (`RedrawRequested`). Never
    /// presents uncommitted staging scratch or fabricates a blank buffer before
    /// the first successful commit.
    fn re_present_committed(&mut self) -> bool {
        if self.committed.is_empty() || self.committed_w == 0 || self.committed_h == 0 {
            return false;
        }
        let Some(expected) = (self.committed_w as usize).checked_mul(self.committed_h as usize)
        else {
            return false;
        };
        if self.committed.len() != expected {
            return false;
        }
        let size = self.window.inner_size();
        let surf_w = size.width.max(1);
        let surf_h = size.height.max(1);
        let Some(surface) = ensure_softbuffer_surface(
            &self.window,
            &mut self.softbuf_context,
            &mut self.surface,
        ) else {
            return false;
        };
        if self.surface_w != surf_w || self.surface_h != surf_h {
            let Some(nz_w) = NonZeroU32::new(surf_w) else {
                return false;
            };
            let Some(nz_h) = NonZeroU32::new(surf_h) else {
                return false;
            };
            if surface.resize(nz_w, nz_h).is_err() {
                return false;
            }
            self.surface_w = surf_w;
            self.surface_h = surf_h;
        }
        let mut buffer = match surface.buffer_mut() {
            Ok(b) => b,
            Err(_) => return false,
        };
        if !blit_committed_frame(
            &mut buffer,
            surf_w as usize,
            surf_h as usize,
            &self.committed,
            self.committed_w as usize,
            self.committed_h as usize,
        ) {
            return false;
        }
        buffer.present().is_ok()
    }
}

fn ensure_softbuffer_surface<'a>(
    window: &Arc<Window>,
    softbuf_context: &mut Option<Context<Arc<Window>>>,
    surface: &'a mut Option<Surface<Arc<Window>, Arc<Window>>>,
) -> Option<&'a mut Surface<Arc<Window>, Arc<Window>>> {
    if surface.is_none() {
        if let Some(ctx) = softbuf_context.as_ref() {
            let created = Surface::new(ctx, window.clone()).ok()?;
            *surface = Some(created);
        } else {
            // Only commit softbuf_context after Surface::new succeeds so a
            // partial failure never leaves a dangling context.
            let ctx = Context::new(window.clone()).ok()?;
            let created = Surface::new(&ctx, window.clone()).ok()?;
            *softbuf_context = Some(ctx);
            *surface = Some(created);
        }
    }
    surface.as_mut()
}

/// Pending window-creation request, fulfilled inside the pump callback where an
/// ActiveEventLoop is available.
struct CreateReq {
    req_id: i64,
    width: u32,
    height: u32,
    title: String,
}

#[derive(Default)]
struct WindowInputState {
    last_cursor: (f64, f64),
    pressed_buttons: HashSet<i64>,
    hover_continues: bool,
}

#[derive(Default)]
struct Inner {
    windows: HashMap<i64, WindowSlot>,
    id_map: HashMap<WindowId, i64>,
    pending_events: VecDeque<StoredEvent>,
    window_input: HashMap<i64, WindowInputState>,
    overflow_pending: HashSet<i64>,
    close_pending: HashSet<i64>,
    stored_events: HashMap<i64, StoredEvent>,
    next_event_id: i64,
    create_requests: Vec<CreateReq>,
    create_results: HashMap<i64, i64>,
    activated: bool,
}

struct PumpState {
    loop_id: i64,
    event_loop: EventLoop<()>,
    inner: Inner,
}

static NEXT_NATIVE_ID: AtomicI64 = AtomicI64::new(1);

fn next_native_id() -> i64 {
    NEXT_NATIVE_ID
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
        .unwrap_or(0)
}

fn loop_matches(el: i64) -> bool {
    el > 0 && PUMP.with(|cell| cell.borrow().as_ref().is_some_and(|ps| ps.loop_id == el))
}

thread_local! {
    static PUMP: RefCell<Option<PumpState>> = const { RefCell::new(None) };
    static LAST_STAGING_WIN: Cell<i64> = const { Cell::new(0) };
}

fn csd_enabled_from_env() -> bool {
    match std::env::var("SIMPLE_GUI_CSD") {
        Ok(val) => csd_enabled_from_value(Some(val.as_str())),
        Err(_) => csd_enabled_from_value(None),
    }
}

fn resize_direction_from_code(dir_code: i64) -> Option<ResizeDirection> {
    match dir_code {
        1 => Some(ResizeDirection::North),
        2 => Some(ResizeDirection::South),
        3 => Some(ResizeDirection::East),
        4 => Some(ResizeDirection::West),
        5 => Some(ResizeDirection::NorthEast),
        6 => Some(ResizeDirection::NorthWest),
        7 => Some(ResizeDirection::SouthEast),
        8 => Some(ResizeDirection::SouthWest),
        _ => None,
    }
}

fn ime_purpose_from_code(purpose: i64) -> Option<ImePurpose> {
    match purpose {
        0 => Some(ImePurpose::Normal),
        1 => Some(ImePurpose::Password),
        2 => Some(ImePurpose::Terminal),
        _ => None,
    }
}

fn unpack_i32_pair(packed: i64) -> (i64, i64) {
    let hi = ((packed >> 32) as i32) as i64;
    let lo = ((packed & 0xFFFF_FFFF) as i32) as i64;
    (hi, lo)
}

impl Inner {
    fn store_event(&mut self, ev: StoredEvent) {
        self.push_event(ev, false);
    }

    // Only change adjacent absolute observations. The queue owns these values
    // until a reader polls them, so replacement cannot mutate a leased event.
    fn push_event(&mut self, ev: StoredEvent, merge_hover: bool) {
        let window_id = ev.window_id();
        // Keep at most one close and one refusal notice per live window, even
        // when the ordinary lane is full. Accepted entries stay in order.
        if matches!(&ev, StoredEvent::Close { .. }) {
            if self.close_pending.insert(window_id) {
                self.pending_events.push_back(ev);
            }
            return;
        }
        if self.overflow_pending.contains(&window_id) || self.close_pending.contains(&window_id) {
            return;
        }
        if let Some(tail) = self.pending_events.back_mut() {
            let interchangeable = match (&*tail, &ev) {
                (StoredEvent::Resized { .. }, StoredEvent::Resized { .. })
                | (StoredEvent::Moved { .. }, StoredEvent::Moved { .. }) => true,
                (StoredEvent::MouseMoved { .. }, StoredEvent::MouseMoved { .. }) => merge_hover,
                _ => false,
            };
            if interchangeable && tail.window_id() == ev.window_id() {
                *tail = ev;
                return;
            }
        }
        let oversized = matches!(&ev,
            StoredEvent::Text { text, .. } | StoredEvent::ImePreedit { text, .. }
                if text.len() > MAX_EVENT_TEXT_BYTES);
        if self.pending_events.len() >= MAX_PENDING_EVENTS || oversized {
            self.overflow_pending.insert(window_id);
            self.pending_events.push_back(StoredEvent::InputOverflow { window_id });
            return;
        }
        self.pending_events.push_back(ev);
    }

    fn lease_next_event(&mut self, window: Option<i64>) -> i64 {
        if self.stored_events.len() >= MAX_LEASED_EVENTS {
            return -1;
        }
        let event = match window {
            Some(id) => self.pending_events.iter().position(|event| event.window_id() == id)
                .and_then(|position| self.pending_events.remove(position)),
            None => self.pending_events.pop_front(),
        };
        self.publish_event(event)
    }

    fn publish_event(&mut self, event: Option<StoredEvent>) -> i64 {
        let Some(event) = event else { return 0 };
        let id = next_native_id();
        if id == 0 {
            return -1;
        }
        match &event {
            StoredEvent::InputOverflow { window_id } => { self.overflow_pending.remove(window_id); }
            StoredEvent::Close { window_id } => { self.close_pending.remove(window_id); }
            _ => {}
        }
        self.stored_events.insert(id, event);
        id
    }

    fn pointer_moved(&mut self, window_id: i64, x: f64, y: f64) {
        let pointer = self.window_input.entry(window_id).or_default();
        pointer.last_cursor = (x, y);
        let hover = pointer.pressed_buttons.is_empty();
        let merge_hover = hover && pointer.hover_continues;
        pointer.hover_continues = hover;
        let modifiers = self.windows.get(&window_id).map_or(0, |slot| slot.modifiers);
        self.push_event(StoredEvent::MouseMoved { window_id, x, y, modifiers }, merge_hover);
    }

    fn pointer_button(&mut self, window_id: i64, button: i64, pressed: bool) -> StoredEvent {
        let pointer = self.window_input.entry(window_id).or_default();
        pointer.hover_continues = false;
        if pressed {
            pointer.pressed_buttons.insert(button);
        } else {
            pointer.pressed_buttons.remove(&button);
        }
        let (x, y) = pointer.last_cursor;
        let modifiers = self.windows.get(&window_id).map_or(0, |slot| slot.modifiers);
        StoredEvent::MouseButton { window_id, button, pressed, x, y, modifiers }
    }

    /// Create any queued windows using the active event loop, then activate.
    fn drain_create(&mut self, target: &ActiveEventLoop) {
        if self.create_requests.is_empty() {
            return;
        }
        let reqs: Vec<CreateReq> = self.create_requests.drain(..).collect();
        for req in reqs {
            // The request is in PHYSICAL pixels. Never ask for more than the
            // monitor has: a 3840x2160 request on a 1x 1920x1080 screen would
            // otherwise open a window larger than the display. The OS still
            // trims the result to the visible frame (menu bar, title bar);
            // callers read the real extent back via
            // rt_winit_window_inner_width/height.
            let (mut req_w, mut req_h) = (req.width.max(1), req.height.max(1));
            if let Some(monitor) = target.primary_monitor().or_else(|| target.available_monitors().next()) {
                let size = monitor.size();
                if size.width > 0 && size.height > 0 {
                    req_w = req_w.min(size.width);
                    req_h = req_h.min(size.height);
                }
            }
            let csd = csd_enabled_from_env();
            let mut attrs = Window::default_attributes()
                .with_title(req.title.clone())
                .with_inner_size(PhysicalSize::new(req_w, req_h))
                .with_resizable(true)
                .with_visible(true);
            #[cfg(target_os = "macos")]
            {
                if csd {
                    use winit::platform::macos::WindowAttributesExtMacOS;
                    attrs = attrs
                        .with_fullsize_content_view(true)
                        .with_titlebar_transparent(true)
                        .with_title_hidden(true)
                        .with_titlebar_buttons_hidden(true)
                        .with_has_shadow(true);
                } else {
                    attrs = attrs.with_decorations(true);
                }
            }
            #[cfg(not(target_os = "macos"))]
            {
                attrs = attrs.with_decorations(!csd);
            }
            #[cfg(target_os = "windows")]
            {
                if csd {
                    use winit::platform::windows::WindowAttributesExtWindows;
                    attrs = attrs.with_undecorated_shadow(true);
                }
            }
            let window = match target.create_window(attrs) {
                Ok(w) => Arc::new(w),
                Err(_) => {
                    self.create_results.insert(req.req_id, 0);
                    continue;
                }
            };
            #[cfg(target_os = "macos")]
            if csd {
                apply_macos_csd(&window, true);
            }
            window.set_visible(true);
            window.set_ime_allowed(false);
            window.focus_window();

            // Defer softbuffer::Context / Surface creation until present_rgba /
            // rt_winit_window_present_staged is actually called, avoiding a
            // redundant CPU backbuffer on DirectX HWND swapchain windows.
            let wid = next_native_id();
            if wid == 0 {
                self.create_results.insert(req.req_id, 0);
                continue;
            }
            self.id_map.insert(window.id(), wid);
            self.windows.insert(
                wid,
                WindowSlot {
                    #[cfg(target_os = "linux")]
                    clipboard: None,
                    window: window.clone(),
                    softbuf_context: None,
                    surface: None,
                    surface_w: 0,
                    surface_h: 0,
                    modifiers: 0,
                    staging: Vec::new(),
                    staging_w: 0,
                    staging_h: 0,
                    dirty_rect: None,
                    damage_history: VecDeque::with_capacity(MAX_DAMAGE_HISTORY),
                    last_scale_factor_milli: (window.scale_factor() * 1000.0).round() as i64,
                    committed: Vec::new(),
                    committed_w: 0,
                    committed_h: 0,
                    frame_mode: if csd { FrameMode::Client } else { FrameMode::Native },
                    chrome_hit_map: ChromeHitMap::default(),
                },
            );
            self.create_results.insert(req.req_id, wid);
            LAST_STAGING_WIN.with(|c| c.set(wid));

            // Explicit macOS activation so the CLI-spawned process becomes a
            // regular, frontmost app whose window accepts input.
            activate_frontmost(&window, &mut self.activated);
        }
    }

    fn handle_window_event(&mut self, wid_native: WindowId, event: WindowEvent) {
        let Some(&wid) = self.id_map.get(&wid_native) else {
            return;
        };
        let stored = match event {
            WindowEvent::RedrawRequested => {
                if let Some(slot) = self.windows.get_mut(&wid) {
                    let _ = slot.re_present_committed();
                }
                Some(StoredEvent::RedrawRequested { window_id: wid })
            }
            WindowEvent::CloseRequested => Some(StoredEvent::Close { window_id: wid }),
            WindowEvent::Resized(size) => Some(StoredEvent::Resized {
                window_id: wid,
                width: size.width as i64,
                height: size.height as i64,
            }),
            WindowEvent::Moved(pos) => Some(StoredEvent::Moved {
                window_id: wid,
                x: pos.x as i64,
                y: pos.y as i64,
            }),
            WindowEvent::Focused(focused) => {
                let input = self.window_input.entry(wid).or_default();
                input.hover_continues = false;
                if !focused {
                    if let Some(slot) = self.windows.get_mut(&wid) {
                        slot.modifiers = 0;
                    }
                    input.pressed_buttons.clear();
                }
                Some(StoredEvent::Focused { window_id: wid, focused })
            }
            WindowEvent::ScaleFactorChanged { scale_factor, .. } => {
                Some(StoredEvent::ScaleFactor {
                    window_id: wid,
                    scale_factor,
                })
            }
            WindowEvent::ModifiersChanged(modifiers) => {
                let input = self.window_input.entry(wid).or_default();
                input.hover_continues = false;
                if let Some(slot) = self.windows.get_mut(&wid) {
                    slot.modifiers = modifiers_bitmask(modifiers.state());
                }
                None
            }
            WindowEvent::KeyboardInput { event, .. } => {
                let origin_keycode = match event.physical_key {
                    PhysicalKey::Code(code) => keycode_to_simple(code).unwrap_or(0),
                    _ => 0,
                };
                let origin_pressed = event.state == ElementState::Pressed;
                let mods = self.windows.get(&wid).map(|s| s.modifiers).unwrap_or(0);
                if origin_keycode != 0 {
                    self.store_event(StoredEvent::Keyboard {
                        window_id: wid,
                        scancode: origin_keycode,
                        keycode: origin_keycode,
                        pressed: origin_pressed,
                        modifiers: mods,
                    });
                }
                if origin_pressed && keyboard_modifiers_allow_text(mods) {
                    if let Some(text) = event.text {
                        if !text.is_empty() {
                            self.store_event(StoredEvent::Text {
                                window_id: wid,
                                text: text.to_string(),
                                origin_keycode,
                                origin_pressed,
                            });
                        }
                    }
                }
                None
            }
            WindowEvent::Ime(Ime::Preedit(text, cursor)) => {
                let (cursor_start, cursor_end) = match cursor {
                    Some((start, end)) => (start as i64, end as i64),
                    None => (-1, -1),
                };
                Some(StoredEvent::ImePreedit {
                    window_id: wid,
                    text,
                    cursor_start,
                    cursor_end,
                })
            }
            WindowEvent::Ime(Ime::Enabled) | WindowEvent::Ime(Ime::Disabled) => {
                Some(StoredEvent::ImePreedit {
                    window_id: wid,
                    text: String::new(),
                    cursor_start: -1,
                    cursor_end: -1,
                })
            }
            WindowEvent::Ime(Ime::Commit(text)) if !text.is_empty() => Some(StoredEvent::Text {
                window_id: wid,
                text,
                origin_keycode: 0,
                origin_pressed: false,
            }),
            WindowEvent::CursorEntered { .. } | WindowEvent::CursorLeft { .. } => {
                self.window_input.entry(wid).or_default().hover_continues = false;
                None
            }
            WindowEvent::CursorMoved { position, .. } => {
                self.pointer_moved(wid, position.x, position.y);
                None
            }
            WindowEvent::MouseInput { state, button, .. } => Some(self.pointer_button(
                wid, mouse_button_to_simple(button), state == ElementState::Pressed,
            )),
            WindowEvent::MouseWheel { delta, .. } => {
                let unit = wheel_delta_unit(&delta);
                let (x, y) = raw_wheel_delta(delta);
                let mods = self.windows.get(&wid).map(|s| s.modifiers).unwrap_or(0);
                Some(StoredEvent::MouseWheel {
                    window_id: wid,
                    x,
                    y,
                    unit,
                    modifiers: mods,
                })
            }
            _ => None,
        };
        if let Some(ev) = stored {
            self.store_event(ev);
        }
    }
}

/// ApplicationHandler shim: pump_events drives this; we forward to Inner.
struct Handler<'a> {
    inner: &'a mut Inner,
}

impl<'a> ApplicationHandler for Handler<'a> {
    fn resumed(&mut self, event_loop: &ActiveEventLoop) {
        self.inner.drain_create(event_loop);
    }
    fn about_to_wait(&mut self, event_loop: &ActiveEventLoop) {
        self.inner.drain_create(event_loop);
    }
    fn window_event(
        &mut self,
        _event_loop: &ActiveEventLoop,
        window_id: WindowId,
        event: WindowEvent,
    ) {
        self.inner.handle_window_event(window_id, event);
    }
}

/// Pump the event loop once (non-blocking, short timeout), servicing pending
/// create requests and collecting window events.
fn pump_once(timeout_ms: u64) -> bool {
    PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        let Some(ps) = borrow.as_mut() else {
            return false;
        };
        let inner = &mut ps.inner;
        let mut handler = Handler { inner };
        let _ = ps
            .event_loop
            .pump_app_events(Some(Duration::from_millis(timeout_ms)), &mut handler);
        true
    })
}

// ---- macOS activation & frame-mode adapter ----------------------------------
#[cfg(target_os = "macos")]
fn apply_macos_frame_mode(window: &Window, mode: FrameMode) {
    use objc2::msg_send;
    use objc2::runtime::{AnyObject, Bool};
    use objc2_app_kit::{NSWindowButton, NSWindowStyleMask, NSWindowTitleVisibility};
    use raw_window_handle::{HasWindowHandle, RawWindowHandle};

    if matches!(mode, FrameMode::None) {
        window.set_decorations(false);
        return;
    }
    window.set_decorations(true);
    let fullsize_content = matches!(mode, FrameMode::Client | FrameMode::Integrated);
    let hide_traffic_lights = matches!(mode, FrameMode::Client);

    if let Ok(handle) = window.window_handle() {
        if let RawWindowHandle::AppKit(h) = handle.as_raw() {
            let ns_view: *mut AnyObject = h.ns_view.as_ptr().cast();
            unsafe {
                let ns_window: *mut AnyObject = msg_send![ns_view, window];
                if !ns_window.is_null() {
                    let cur_mask: usize = msg_send![ns_window, styleMask];
                    let full_size_bit = NSWindowStyleMask::FullSizeContentView.bits();
                    let titled_bit = NSWindowStyleMask::Titled.bits();
                    let next_mask = if fullsize_content {
                        cur_mask | titled_bit | full_size_bit
                    } else {
                        (cur_mask | titled_bit) & !full_size_bit
                    };
                    let _: () = msg_send![ns_window, setStyleMask: next_mask];
                    let _: () = msg_send![
                        ns_window,
                        setTitlebarAppearsTransparent: Bool::new(fullsize_content)
                    ];
                    let vis = if fullsize_content {
                        NSWindowTitleVisibility::NSWindowTitleHidden
                    } else {
                        NSWindowTitleVisibility::NSWindowTitleVisible
                    };
                    let _: () = msg_send![ns_window, setTitleVisibility: vis];
                    for btn in [
                        NSWindowButton::NSWindowCloseButton,
                        NSWindowButton::NSWindowMiniaturizeButton,
                        NSWindowButton::NSWindowZoomButton,
                    ] {
                        let b: *mut AnyObject = msg_send![ns_window, standardWindowButton: btn];
                        if !b.is_null() {
                            let _: () = msg_send![b, setHidden: Bool::new(hide_traffic_lights)];
                        }
                    }
                    let fs_btn: *mut AnyObject = msg_send![ns_window, standardWindowButton: 7usize];
                    if !fs_btn.is_null() {
                        let _: () = msg_send![fs_btn, setHidden: Bool::new(hide_traffic_lights)];
                    }
                    let _: () = msg_send![ns_window, setHasShadow: Bool::new(true)];
                }
            }
        }
    }
}

#[cfg(target_os = "macos")]
fn apply_macos_csd(window: &Window, csd: bool) {
    apply_macos_frame_mode(
        window,
        if csd {
            FrameMode::Client
        } else {
            FrameMode::Native
        },
    );
}

#[cfg(target_os = "macos")]
fn query_macos_traffic_light_left_px(window: &Window) -> Option<u32> {
    use objc2::msg_send;
    use objc2::runtime::AnyObject;
    use objc2_app_kit::NSWindowButton;
    use objc2_foundation::NSRect;
    use raw_window_handle::{HasWindowHandle, RawWindowHandle};

    let Ok(handle) = window.window_handle() else {
        return Option::None;
    };
    let RawWindowHandle::AppKit(h) = handle.as_raw() else {
        return Option::None;
    };
    let ns_view: *mut AnyObject = h.ns_view.as_ptr().cast();
    unsafe {
        let ns_window: *mut AnyObject = msg_send![ns_view, window];
        if ns_window.is_null() {
            return Option::None;
        }
        let zoom_btn: *mut AnyObject =
            msg_send![ns_window, standardWindowButton: NSWindowButton::NSWindowZoomButton];
        if zoom_btn.is_null() {
            return Option::None;
        }
        let frame: NSRect = msg_send![zoom_btn, frame];
        let max_x_pt = frame.origin.x + frame.size.width + 8.0;
        if max_x_pt > 0.0 && max_x_pt.is_finite() {
            let px = (max_x_pt * window.scale_factor()).round() as u32;
            Some(px)
        } else {
            Option::None
        }
    }
}

#[cfg(not(target_os = "macos"))]
fn query_macos_traffic_light_left_px(_window: &Window) -> Option<u32> {
    Option::None
}

#[cfg(target_os = "macos")]
fn activate_frontmost(window: &Window, activated: &mut bool) {
    use objc2::msg_send;
    use objc2::runtime::AnyObject;
    use objc2_app_kit::{NSApplication, NSApplicationActivationPolicy};
    use objc2_foundation::MainThreadMarker;
    use raw_window_handle::{HasWindowHandle, RawWindowHandle};

    let Some(mtm) = MainThreadMarker::new() else {
        return;
    };
    let app = NSApplication::sharedApplication(mtm);
    if !*activated {
        app.setActivationPolicy(NSApplicationActivationPolicy::Regular);
        *activated = true;
    }
    #[allow(deprecated)]
    app.activateIgnoringOtherApps(true);

    if let Ok(handle) = window.window_handle() {
        if let RawWindowHandle::AppKit(h) = handle.as_raw() {
            let ns_view: *mut AnyObject = h.ns_view.as_ptr().cast();
            unsafe {
                let ns_window: *mut AnyObject = msg_send![ns_view, window];
                if !ns_window.is_null() {
                    let nil: *const AnyObject = std::ptr::null();
                    let _: () = msg_send![ns_window, makeKeyAndOrderFront: nil];
                    let _: () = msg_send![ns_window, orderFrontRegardless];
                }
            }
        }
    }
}

#[cfg(not(target_os = "macos"))]
fn activate_frontmost(window: &Window, activated: &mut bool) {
    let _ = activated;
    window.focus_window();
}

// ---- Input mappings (must match the seed's winit_sffi_input.rs) -------------
fn keycode_to_simple(code: KeyCode) -> Option<i64> {
    Some(match code {
        KeyCode::KeyA => 65,
        KeyCode::KeyB => 66,
        KeyCode::KeyC => 67,
        KeyCode::KeyD => 68,
        KeyCode::KeyE => 69,
        KeyCode::KeyF => 70,
        KeyCode::KeyG => 71,
        KeyCode::KeyH => 72,
        KeyCode::KeyI => 73,
        KeyCode::KeyJ => 74,
        KeyCode::KeyK => 75,
        KeyCode::KeyL => 76,
        KeyCode::KeyM => 77,
        KeyCode::KeyN => 78,
        KeyCode::KeyO => 79,
        KeyCode::KeyP => 80,
        KeyCode::KeyQ => 81,
        KeyCode::KeyR => 82,
        KeyCode::KeyS => 83,
        KeyCode::KeyT => 84,
        KeyCode::KeyU => 85,
        KeyCode::KeyV => 86,
        KeyCode::KeyW => 87,
        KeyCode::KeyX => 88,
        KeyCode::KeyY => 89,
        KeyCode::KeyZ => 90,
        KeyCode::Digit0 => 48,
        KeyCode::Digit1 => 49,
        KeyCode::Digit2 => 50,
        KeyCode::Digit3 => 51,
        KeyCode::Digit4 => 52,
        KeyCode::Digit5 => 53,
        KeyCode::Digit6 => 54,
        KeyCode::Digit7 => 55,
        KeyCode::Digit8 => 56,
        KeyCode::Digit9 => 57,
        KeyCode::ArrowLeft => 37,
        KeyCode::ArrowUp => 38,
        KeyCode::ArrowRight => 39,
        KeyCode::ArrowDown => 40,
        KeyCode::Tab => 9,
        KeyCode::Backspace => 8,
        KeyCode::Delete => 127,
        KeyCode::Home => 36,
        KeyCode::End => 35,
        KeyCode::PageUp => 33,
        KeyCode::PageDown => 34,
        KeyCode::Space => 32,
        KeyCode::Escape => 27,
        KeyCode::Enter => 13,
        // Preserve side identity for modifiers.  These values deliberately
        // live outside the legacy ASCII/DOM-key range used above; consumers
        // must not collapse left/right Ctrl or Alt into a boolean modifier.
        KeyCode::ControlLeft => 1001,
        KeyCode::ControlRight => 1002,
        KeyCode::AltLeft => 1003,
        KeyCode::AltRight => 1004,
        KeyCode::F1 => 112,
        KeyCode::F2 => 113,
        KeyCode::F3 => 114,
        KeyCode::F4 => 115,
        KeyCode::F5 => 116,
        KeyCode::F6 => 117,
        KeyCode::F7 => 118,
        KeyCode::F8 => 119,
        KeyCode::F9 => 120,
        KeyCode::F10 => 121,
        KeyCode::F11 => 122,
        KeyCode::F12 => 123,
        KeyCode::Minus => 189,
        KeyCode::Equal => 187,
        KeyCode::BracketLeft => 219,
        KeyCode::BracketRight => 221,
        KeyCode::Backslash => 220,
        KeyCode::Semicolon => 186,
        KeyCode::Quote => 222,
        KeyCode::Comma => 188,
        KeyCode::Period => 190,
        KeyCode::Slash => 191,
        KeyCode::Backquote => 192,
        _ => return None,
    })
}

fn mouse_button_to_simple(button: MouseButton) -> i64 {
    match button {
        MouseButton::Left => 0,
        MouseButton::Right => 1,
        MouseButton::Middle => 2,
        MouseButton::Back => 3,
        MouseButton::Forward => 4,
        MouseButton::Other(v) => v as i64 + 5,
    }
}

#[cfg(test)]
mod sided_modifier_tests {
    use super::{keycode_to_simple, KeyCode};

    #[test]
    fn preserves_left_and_right_control_and_alt_identity() {
        assert_eq!(keycode_to_simple(KeyCode::ControlLeft), Some(1001));
        assert_eq!(keycode_to_simple(KeyCode::ControlRight), Some(1002));
        assert_eq!(keycode_to_simple(KeyCode::AltLeft), Some(1003));
        assert_eq!(keycode_to_simple(KeyCode::AltRight), Some(1004));
    }
}

// ============================================================================
// C-ABI exports (rt_winit_* family)
// ============================================================================

/// Create the shared event loop. Returns 1 on success, 0 on failure — NEVER
/// aborts the process even when construction is impossible (headless host,
/// wrong thread): this is an `extern "C" fn`, and a panic that unwinds past
/// a plain extern boundary is UB, which the Rust runtime turns into an
/// immediate process abort instead of a catchable failure. `rt_winit_buffer_*`
/// callers rely on 0 being a normal, structured failure path, so both the
/// known non-recoverable case (winit's own X11/Wayland main-thread panic —
/// this router is called from whatever thread the interpreter runs
/// extern calls on, not necessarily "main") and any other unexpected panic
/// are caught here rather than allowed to escape.
/// One event loop per provider thread. Its opaque handle is never reused.
#[no_mangle]
pub extern "C" fn rt_winit_event_loop_new() -> i64 {
    let existing = PUMP.with(|cell| {
        let mut pump = cell.borrow_mut();
        let state = pump.as_mut()?;
        if state.loop_id == 0 {
            state.loop_id = next_native_id();
        }
        Some(state.loop_id)
    });
    if let Some(loop_id) = existing {
        return loop_id;
    }
    let loop_id = next_native_id();
    if loop_id == 0 {
        return 0;
    }
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut builder = EventLoop::builder();
        #[cfg(target_os = "macos")]
        {
            use winit::platform::macos::{ActivationPolicy, EventLoopBuilderExtMacOS};
            builder.with_activation_policy(ActivationPolicy::Regular);
            #[allow(deprecated)]
            builder.with_activate_ignoring_other_apps(true);
        }
        // Off-main-thread construction is a hard panic (not an Err) in
        // winit's X11/Wayland backends unless explicitly opted into via
        // `any_thread` — this interpreter's extern-call thread is not
        // guaranteed to be the process main thread. macOS has no such
        // escape hatch (Cocoa genuinely requires the main thread), so it
        // relies on the catch_unwind above instead.
        #[cfg(any(
            target_os = "linux",
            target_os = "freebsd",
            target_os = "openbsd",
            target_os = "netbsd",
            target_os = "dragonfly"
        ))]
        {
            use winit::platform::wayland::EventLoopBuilderExtWayland;
            use winit::platform::x11::EventLoopBuilderExtX11;
            EventLoopBuilderExtX11::with_any_thread(&mut builder, true);
            EventLoopBuilderExtWayland::with_any_thread(&mut builder, true);
        }
        #[cfg(target_os = "windows")]
        {
            use winit::platform::windows::EventLoopBuilderExtWindows;
            builder.with_any_thread(true);
        }
        builder.build()
    }));
    match built {
        Ok(Ok(event_loop)) => {
            #[cfg(target_os = "macos")]
            open_files::install();
            PUMP.with(|cell| {
                *cell.borrow_mut() = Some(PumpState {
                    loop_id,
                    event_loop,
                    inner: Inner {
                        next_event_id: 0,
                        ..Default::default()
                    },
                });
            });
            loop_id
        }
        Ok(Err(_)) => 0,
        Err(_) => 0,
    }
}

#[no_mangle]
pub extern "C" fn rt_winit_event_loop_poll_events(el: i64, max: i64) -> i64 {
    if !loop_matches(el) || max <= 0 || !pump_once(0) {
        return -1;
    }
    PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        if let Some(ps) = borrow.as_mut() {
            ps.inner.lease_next_event(None)
        } else {
            -1
        }
    })
}

/// Poll this window only. Events for sibling windows stay queued for their owners.
#[no_mangle]
pub extern "C" fn rt_winit_window_poll_event(win: i64, max: i64) -> i64 {
    if win <= 0 || max <= 0 {
        return -1;
    }
    let (known, already_queued) = PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(ps) = borrow.as_ref() else {
            return (false, false);
        };
        if !ps.inner.windows.contains_key(&win) {
            return (false, false);
        }
        let has_ev = ps.inner.pending_events.iter().any(|event| event.window_id() == win);
        (true, has_ev)
    });
    if !known {
        return -1;
    }
    if !already_queued && !pump_once(0) {
        return -1;
    }
    PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        let Some(ps) = borrow.as_mut() else { return -1; };
        ps.inner.lease_next_event(Some(win))
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_loop_wait_events(el: i64, timeout_ms: i64) -> i64 {
    if !loop_matches(el) || timeout_ms < 0 || !pump_once(timeout_ms as u64) {
        return -1;
    }
    PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        if let Some(ps) = borrow.as_mut() {
            ps.inner.lease_next_event(None)
        } else {
            -1
        }
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_loop_window_count(el: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        match borrow.as_ref() {
            Some(ps) if el > 0 && ps.loop_id == el => ps.inner.windows.len() as i64,
            _ => -1,
        }
    })
}

/// The caller must keep one mapping open for the process once it starts Winit.
#[no_mangle]
pub extern "C" fn rt_winit_event_loop_retains_pump() -> i64 {
    1
}

#[no_mangle]
pub extern "C" fn rt_winit_event_loop_free(el: i64) -> bool {
    PUMP.with(|cell| {
        let mut state = cell.borrow_mut();
        let Some(pump) = state.as_mut() else { return false; };
        if el <= 0 || pump.loop_id != el || !pump.inner.windows.is_empty()
            || !pump.inner.create_requests.is_empty() {
            return false;
        }
        // Winit permits one physical loop per process. Drop the retired
        // window/event state and invalidate its ABI handle, not the idle loop.
        pump.loop_id = 0;
        pump.inner = Inner::default();
        LAST_STAGING_WIN.with(|last| last.set(0));
        true
    })
}

/// Create a window. `title_ptr` is a C-string pointer (from spl_str_ptr).
/// Returns a window handle (>0) or 0 on failure.
#[no_mangle]
pub extern "C" fn rt_winit_window_new(el: i64, w: i64, h: i64, title_ptr: i64) -> i64 {
    if !loop_matches(el) {
        return 0;
    }
    let title = if title_ptr == 0 {
        String::from("Simple")
    } else {
        unsafe { CStr::from_ptr(title_ptr as usize as *const c_char) }
            .to_string_lossy()
            .into_owned()
    };
    let req_id = PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        let Some(ps) = borrow.as_mut() else {
            return -1;
        };
        let req_id = ps.inner.next_event_id + 1_000_000; // separate id space
        ps.inner.next_event_id += 1;
        ps.inner.create_requests.push(CreateReq {
            req_id,
            width: w.max(1) as u32,
            height: h.max(1) as u32,
            title,
        });
        req_id
    });
    if req_id < 0 {
        return 0;
    }
    // Pump until the create request is fulfilled (mirrors the seed's retry loop).
    for _ in 0..600 {
        pump_once(3);
        let done = PUMP.with(|cell| {
            let mut borrow = cell.borrow_mut();
            if let Some(ps) = borrow.as_mut() {
                ps.inner.create_results.remove(&req_id)
            } else {
                None
            }
        });
        if let Some(wid) = done {
            return wid;
        }
    }
    0
}

/// Return a pointer to a w*h u32 staging buffer owned by the window. Simple
/// fills it via rt_write_u32s_to_raw, then calls present_staged.
#[no_mangle]
pub extern "C" fn rt_winit_window_staging_ptr(win: i64, w: i64, h: i64) -> i64 {
    PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        let Some(ps) = borrow.as_mut() else {
            return 0;
        };
        let Some(slot) = ps.inner.windows.get_mut(&win) else {
            return 0;
        };
        let (Ok(staging_w), Ok(staging_h)) = (u32::try_from(w), u32::try_from(h)) else {
            return 0;
        };
        if staging_w == 0 || staging_h == 0 {
            return 0;
        }
        let Some(want) = (staging_w as usize).checked_mul(staging_h as usize) else {
            return 0;
        };
        if want > isize::MAX as usize / std::mem::size_of::<u32>() {
            return 0;
        }
        if slot.staging.len() != want {
            slot.staging = vec![0u32; want];
        }
        slot.staging_w = staging_w;
        slot.staging_h = staging_h;
        slot.dirty_rect = Some((0, 0, staging_w, staging_h));
        LAST_STAGING_WIN.with(|c| c.set(win));
        slot.staging.as_mut_ptr() as usize as i64
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_stage_clear(win: i64, w: i64, h: i64, color: i64) -> i64 {
    PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        let Some(ps) = borrow.as_mut() else {
            return 0;
        };
        let Some(slot) = ps.inner.windows.get_mut(&win) else {
            return 0;
        };
        let (Ok(want_w), Ok(want_h)) = (u32::try_from(w), u32::try_from(h)) else {
            return 0;
        };
        if want_w == 0 || want_h == 0 {
            return 0;
        }
        let Some(want) = (want_w as usize).checked_mul(want_h as usize) else {
            return 0;
        };
        if want > isize::MAX as usize / std::mem::size_of::<u32>() {
            return 0;
        }
        if slot.staging.len() != want {
            slot.staging = vec![0u32; want];
        }
        slot.staging_w = want_w;
        slot.staging_h = want_h;
        slot.staging.fill(color as u32);
        slot.dirty_rect = Some((0, 0, want_w, want_h));
        LAST_STAGING_WIN.with(|c| c.set(win));
        1
    })
}

fn stage_blit_rect_impl(
    win: i64,
    dst_x: i64,
    dst_y: i64,
    src_w: i64,
    src_h: i64,
    rect_x: i64,
    rect_y: i64,
    rect_w: i64,
    rect_h: i64,
    pixels_ptr: *const u32,
) -> i64 {
    if pixels_ptr.is_null() || src_w <= 0 || src_h <= 0 || rect_w <= 0 || rect_h <= 0 {
        return 0;
    }
    let Some(src_len) = (src_w as usize).checked_mul(src_h as usize) else {
        return 0;
    };
    if src_len > isize::MAX as usize / std::mem::size_of::<u32>() {
        return 0;
    }
    let src: &[u32] = unsafe { std::slice::from_raw_parts(pixels_ptr, src_len) };
    PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        let Some(ps) = borrow.as_mut() else {
            return 0;
        };
        let Some(slot) = ps.inner.windows.get_mut(&win) else {
            return 0;
        };
        if slot.staging.is_empty() || slot.staging_w == 0 || slot.staging_h == 0 {
            let size = slot.window.inner_size();
            let sw = size.width.max(1);
            let sh = size.height.max(1);
            let Some(want) = (sw as usize).checked_mul(sh as usize) else {
                return 0;
            };
            slot.staging.resize(want, 0u32);
            slot.staging_w = sw;
            slot.staging_h = sh;
        }
        let dst_w = slot.staging_w as i64;
        let dst_h = slot.staging_h as i64;
        if slot.staging.len() != (dst_w as usize) * (dst_h as usize) {
            return 0;
        }

        let mut rx0 = rect_x;
        let mut ry0 = rect_y;
        let mut rw = rect_w;
        let mut rh = rect_h;
        let mut dx0 = dst_x;
        let mut dy0 = dst_y;

        if rx0 < 0 {
            let shift = -rx0;
            rx0 = 0;
            dx0 += shift;
            rw -= shift;
        }
        if ry0 < 0 {
            let shift = -ry0;
            ry0 = 0;
            dy0 += shift;
            rh -= shift;
        }
        if dx0 < 0 {
            let shift = -dx0;
            dx0 = 0;
            rx0 += shift;
            rw -= shift;
        }
        if dy0 < 0 {
            let shift = -dy0;
            dy0 = 0;
            ry0 += shift;
            rh -= shift;
        }
        if rx0 + rw > src_w {
            rw = src_w - rx0;
        }
        if ry0 + rh > src_h {
            rh = src_h - ry0;
        }
        if dx0 + rw > dst_w {
            rw = dst_w - dx0;
        }
        if dy0 + rh > dst_h {
            rh = dst_h - dy0;
        }
        if rw <= 0 || rh <= 0 {
            return 1;
        }

        let rw_u = rw as usize;
        let rh_u = rh as usize;
        let src_stride = src_w as usize;
        let dst_stride = dst_w as usize;
        let sx = rx0 as usize;
        let sy = ry0 as usize;
        let dx = dx0 as usize;
        let dy = dy0 as usize;

        for row in 0..rh_u {
            let s_off = (sy + row) * src_stride + sx;
            let d_off = (dy + row) * dst_stride + dx;
            slot.staging[d_off..d_off + rw_u].copy_from_slice(&src[s_off..s_off + rw_u]);
        }
        slot.mark_dirty(dx0 as u32, dy0 as u32, (dx0 + rw) as u32, (dy0 + rh) as u32);
        LAST_STAGING_WIN.with(|c| c.set(win));
        1
    })
}

#[no_mangle]
pub extern "C" fn spl_winit_stage_blit_rect(
    dst_x: i64,
    dst_y: i64,
    src_w: i64,
    src_h: i64,
    rect_x: i64,
    rect_y: i64,
    rect_w: i64,
    rect_h: i64,
    pixels_ptr: *const u32,
) -> i64 {
    let win = LAST_STAGING_WIN.with(|c| c.get());
    if win <= 0 {
        return 0;
    }
    stage_blit_rect_impl(
        win,
        dst_x,
        dst_y,
        src_w,
        src_h,
        rect_x,
        rect_y,
        rect_w,
        rect_h,
        pixels_ptr,
    )
}

#[no_mangle]
pub extern "C" fn spl_winit_window_stage_blit_rect(
    window_id: i64,
    dst_xy_packed: i64,
    src_wh_packed: i64,
    rect_xy_packed: i64,
    rect_wh_packed: i64,
    pixels_ptr: i64,
) -> i64 {
    let (dst_x, dst_y) = unpack_i32_pair(dst_xy_packed);
    let (src_w, src_h) = unpack_i32_pair(src_wh_packed);
    let (rect_x, rect_y) = unpack_i32_pair(rect_xy_packed);
    let (rect_w, rect_h) = unpack_i32_pair(rect_wh_packed);
    stage_blit_rect_impl(
        window_id,
        dst_x,
        dst_y,
        src_w,
        src_h,
        rect_x,
        rect_y,
        rect_w,
        rect_h,
        pixels_ptr as usize as *const u32,
    )
}

#[no_mangle]
pub extern "C" fn rt_winit_window_stage_blit_rect(
    window_id: i64,
    dst_xy_packed: i64,
    src_wh_packed: i64,
    rect_xy_packed: i64,
    rect_wh_packed: i64,
    pixels_ptr: i64,
) -> i64 {
    spl_winit_window_stage_blit_rect(
        window_id,
        dst_xy_packed,
        src_wh_packed,
        rect_xy_packed,
        rect_wh_packed,
        pixels_ptr,
    )
}

#[no_mangle]
pub extern "C" fn rt_winit_window_stage_fill_rect(
    win: i64,
    x: i64,
    y: i64,
    w: i64,
    h: i64,
    color: i64,
) -> i64 {
    PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        let Some(ps) = borrow.as_mut() else {
            return 0;
        };
        let Some(slot) = ps.inner.windows.get_mut(&win) else {
            return 0;
        };
        if slot.staging.is_empty() || slot.staging_w == 0 || slot.staging_h == 0 {
            return 0;
        }
        let sw = slot.staging_w as i64;
        let sh = slot.staging_h as i64;
        let x0 = x.max(0).min(sw);
        let y0 = y.max(0).min(sh);
        let x1 = (x + w).max(0).min(sw);
        let y1 = (y + h).max(0).min(sh);
        if x1 <= x0 || y1 <= y0 {
            return 1;
        }
        let c = color as u32;
        for yy in y0 as usize..y1 as usize {
            let start = yy * slot.staging_w as usize + x0 as usize;
            let end = yy * slot.staging_w as usize + x1 as usize;
            slot.staging[start..end].fill(c);
        }
        slot.mark_dirty(x0 as u32, y0 as u32, x1 as u32, y1 as u32);
        1
    })
}

/// Blit the staging buffer (staging_w x staging_h) into the window surface,
/// nearest-neighbour upscaling to the current window size, and present.
#[no_mangle]
pub extern "C" fn rt_winit_window_present_staged(win: i64, w: i64, h: i64) -> i64 {
    present_staged(win, w, h, false)
}

/// Present packed ARGB; softbuffer owns opaque XRGB and ignores source alpha.
#[no_mangle]
pub extern "C" fn rt_winit_window_present_argb_staged(win: i64, w: i64, h: i64) -> i64 {
    present_staged(win, w, h, true)
}

fn copy_staged_row(dst: &mut [u32], src: &[u32], argb: bool) {
    if argb {
        for (dst, src) in dst.iter_mut().zip(src) {
            *dst = *src & 0x00FF_FFFF;
        }
    } else {
        dst.copy_from_slice(src);
    }
}

fn present_staged(win: i64, w: i64, h: i64, argb: bool) -> i64 {
    let ok = PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        let Some(ps) = borrow.as_mut() else {
            return false;
        };
        let Some(slot) = ps.inner.windows.get_mut(&win) else {
            return false;
        };
        if i64::from(slot.staging_w) != w || i64::from(slot.staging_h) != h {
            return false;
        }
        let size = slot.window.inner_size();
        let surf_w = size.width.max(1);
        let surf_h = size.height.max(1);
        let Some(surface) = ensure_softbuffer_surface(
            &slot.window,
            &mut slot.softbuf_context,
            &mut slot.surface,
        ) else {
            return false;
        };
        let scale_milli = (slot.window.scale_factor() * 1000.0).round() as i64;
        if slot.surface_w != surf_w || slot.surface_h != surf_h || slot.last_scale_factor_milli != scale_milli {
            if slot.surface_w != surf_w || slot.surface_h != surf_h {
                let nz_w = NonZeroU32::new(surf_w).unwrap();
                let nz_h = NonZeroU32::new(surf_h).unwrap();
                if surface.resize(nz_w, nz_h).is_err() {
                    return false;
                }
                slot.surface_w = surf_w;
                slot.surface_h = surf_h;
            }
            slot.last_scale_factor_milli = scale_milli;
            slot.damage_history.clear();
            slot.dirty_rect = Some((0, 0, slot.staging_w, slot.staging_h));
        }
        // Keep `dirty_rect` intact until AFTER both buffer acquisition AND present succeed
        // so failed acquire or failed present never loses pending damage.
        let Some(current_dirty) = slot.dirty_rect else {
            return true;
        };
        if current_dirty.2 <= current_dirty.0 || current_dirty.3 <= current_dirty.1 {
            slot.dirty_rect = None;
            return true;
        }
        let mut buffer = match surface.buffer_mut() {
            Ok(b) => b,
            Err(_) => return false,
        };
        let buffer_age = buffer.age();
        let (sx0_u, sy0_u, sx1_u, sy1_u) = compute_buffer_age_repair_rect(
            current_dirty,
            buffer_age,
            &slot.damage_history,
            slot.staging_w,
            slot.staging_h,
        );
        let src_w = slot.staging_w.max(1) as usize;
        let src_h = slot.staging_h.max(1) as usize;
        let dst_w = surf_w as usize;
        let dst_h = surf_h as usize;
        let sx0 = (sx0_u as usize).min(src_w);
        let sy0 = (sy0_u as usize).min(src_h);
        let sx1 = (sx1_u as usize).min(src_w);
        let sy1 = (sy1_u as usize).min(src_h);
        let presented = if src_w == dst_w && src_h == dst_h && slot.staging.len() == dst_w * dst_h {
            if sx0 == 0 && sy0 == 0 && sx1 == dst_w && sy1 == dst_h {
                copy_staged_row(&mut buffer, &slot.staging, argb);
                buffer.present().is_ok()
            } else {
                for row in sy0..sy1 {
                    let off = row * dst_w;
                    copy_staged_row(
                        &mut buffer[off + sx0..off + sx1],
                        &slot.staging[off + sx0..off + sx1],
                        argb,
                    );
                }
                let dmg = softbuffer::Rect {
                    x: sx0 as u32,
                    y: sy0 as u32,
                    width: NonZeroU32::new((sx1 - sx0) as u32).unwrap(),
                    height: NonZeroU32::new((sy1 - sy0) as u32).unwrap(),
                };
                buffer.present_with_damage(&[dmg]).is_ok()
            }
        } else if slot.staging.len() == src_w * src_h && src_w > 0 && src_h > 0 {
            let dx0 = (sx0 * dst_w / src_w).min(dst_w);
            let dy0 = (sy0 * dst_h / src_h).min(dst_h);
            let dx1 = ((sx1 * dst_w + src_w - 1) / src_w).min(dst_w);
            let dy1 = ((sy1 * dst_h + src_h - 1) / src_h).min(dst_h);
            if dx1 <= dx0 || dy1 <= dy0 {
                drop(buffer);
                slot.dirty_rect = None;
                slot.record_committed_rect(argb, sx0, sy0, sx1, sy1);
                return true;
            }
            let x_step = ((src_w as u64) << 32) / (dst_w as u64);
            let y_step = ((src_h as u64) << 32) / (dst_h as u64);
            let mut y_fp: u64 = (dy0 as u64) * y_step;
            let x_fp_start: u64 = (dx0 as u64) * x_step;
            for dy in dy0..dy1 {
                let sy = ((y_fp >> 32) as usize).min(src_h - 1);
                y_fp += y_step;
                let src_row = &slot.staging[sy * src_w..(sy + 1) * src_w];
                let dst_slice = &mut buffer[dy * dst_w + dx0..dy * dst_w + dx1];
                let mut x_fp: u64 = x_fp_start;
                for dst_px in dst_slice.iter_mut() {
                    let sx = ((x_fp >> 32) as usize).min(src_w - 1);
                    x_fp += x_step;
                    let pixel = unsafe { *src_row.get_unchecked(sx) };
                    *dst_px = if argb { pixel & 0x00FF_FFFF } else { pixel };
                }
            }
            if dx0 == 0 && dy0 == 0 && dx1 == dst_w && dy1 == dst_h {
                buffer.present().is_ok()
            } else {
                let dmg = softbuffer::Rect {
                    x: dx0 as u32,
                    y: dy0 as u32,
                    width: NonZeroU32::new((dx1 - dx0) as u32).unwrap(),
                    height: NonZeroU32::new((dy1 - dy0) as u32).unwrap(),
                };
                buffer.present_with_damage(&[dmg]).is_ok()
            }
        } else {
            buffer.present().is_ok()
        };
        if presented {
            slot.dirty_rect = None;
            if slot.damage_history.len() >= MAX_DAMAGE_HISTORY {
                slot.damage_history.pop_front();
            }
            slot.damage_history.push_back(current_dirty);
            slot.record_committed_rect(argb, sx0, sy0, sx1, sy1);
        }
        presented
    });
    // Non-blocking drain (0ms) so present never sleeps on OS timer ticks during drags.
    pump_once(0);
    if ok {
        1
    } else {
        0
    }
}

/// Report whether the lazy CPU softbuffer surface has been allocated for `win`.
/// Returns 1 if allocated, 0 if still deferred, or -1 for an invalid handle.
#[no_mangle]
pub extern "C" fn rt_winit_window_has_softbuffer(win: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        borrow
            .as_ref()
            .and_then(|ps| ps.inner.windows.get(&win))
            .map(|slot| i64::from(slot.surface.is_some()))
            .unwrap_or(-1)
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_free(win: i64) -> bool {
    PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        if let Some(ps) = borrow.as_mut() {
            if let Some(slot) = ps.inner.windows.remove(&win) {
                ps.inner.id_map.remove(&slot.window.id());
                ps.inner.window_input.remove(&win);
                ps.inner.overflow_pending.remove(&win);
                ps.inner.close_pending.remove(&win);
                ps.inner.pending_events.retain(|event| event.window_id() != win);
                ps.inner.stored_events.retain(|_, event| event.window_id() != win);
                return true;
            }
        }
        false
    })
}

// Outer-position transport only. Display-mode policy and the decision about
// which coordinates to restore remain in the Simple host adapter.
#[no_mangle]
pub extern "C" fn rt_winit_window_position_x(win: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        borrow
            .as_ref()
            .and_then(|ps| ps.inner.windows.get(&win))
            .and_then(|slot| slot.window.outer_position().ok())
            .map(|pos| pos.x as i64)
            .unwrap_or(i64::MIN)
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_position_y(win: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        borrow
            .as_ref()
            .and_then(|ps| ps.inner.windows.get(&win))
            .and_then(|slot| slot.window.outer_position().ok())
            .map(|pos| pos.y as i64)
            .unwrap_or(i64::MIN)
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_set_position(win: i64, x: i64, y: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(ps) = borrow.as_ref() else {
            return 0;
        };
        let Some(slot) = ps.inner.windows.get(&win) else {
            return 0;
        };
        slot.window
            .set_outer_position(PhysicalPosition::new(x as i32, y as i32));
        1
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_set_fullscreen(win: i64, enabled: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(ps) = borrow.as_ref() else {
            return 0;
        };
        let Some(slot) = ps.inner.windows.get(&win) else {
            return 0;
        };
        let mode = if enabled != 0 {
            Some(Fullscreen::Borderless(None))
        } else {
            None
        };
        slot.window.set_fullscreen(mode);
        1
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_is_fullscreen(win: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        borrow
            .as_ref()
            .and_then(|ps| ps.inner.windows.get(&win))
            .map(|slot| slot.window.fullscreen().is_some() as i64)
            .unwrap_or(0)
    })
}

/// Enable or disable OS IME composition for `win`. Returns 1 on success, 0 if invalid.
#[no_mangle]
pub extern "C" fn rt_winit_window_set_ime_allowed(win: i64, allowed: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(slot) = borrow.as_ref().and_then(|ps| ps.inner.windows.get(&win)) else {
            return 0;
        };
        slot.window.set_ime_allowed(allowed != 0);
        1
    })
}

/// Set OS IME cursor anchor area in physical pixels.
/// `xy_packed` = `(x << 32) | (y & 0xFFFFFFFF)`, `wh_packed` = `(w << 32) | (h & 0xFFFFFFFF)`.
/// Returns 1 on success, 0 on invalid window or negative dimensions.
#[no_mangle]
pub extern "C" fn rt_winit_window_set_ime_cursor_area(
    win: i64,
    xy_packed: i64,
    wh_packed: i64,
) -> i64 {
    let (x, y) = unpack_i32_pair(xy_packed);
    let (w, h) = unpack_i32_pair(wh_packed);
    if w < 0 || h < 0 {
        return 0;
    }
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(slot) = borrow.as_ref().and_then(|ps| ps.inner.windows.get(&win)) else {
            return 0;
        };
        slot.window.set_ime_cursor_area(
            PhysicalPosition::new(x as i32, y as i32),
            PhysicalSize::new(w as u32, h as u32),
        );
        1
    })
}

/// Set OS IME input purpose hint (`0=Normal`, `1=Password`, `2=Terminal`).
/// Returns 1 on success, 0 on invalid window or unknown purpose code.
#[no_mangle]
pub extern "C" fn rt_winit_window_set_ime_purpose(win: i64, purpose: i64) -> i64 {
    let Some(ime_purpose) = ime_purpose_from_code(purpose) else {
        return 0;
    };
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(slot) = borrow.as_ref().and_then(|ps| ps.inner.windows.get(&win)) else {
            return 0;
        };
        slot.window.set_ime_purpose(ime_purpose);
        1
    })
}

#[no_mangle]
pub extern "C" fn spl_winit_window_set_decorations(window_id: i64, decorated: i64) -> i64 {
    let on = decorated != 0;
    let ok = PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        let Some(slot) = borrow.as_mut().and_then(|ps| ps.inner.windows.get_mut(&window_id)) else {
            return 0;
        };
        slot.frame_mode = if on {
            FrameMode::Native
        } else {
            FrameMode::Client
        };
        #[cfg(target_os = "macos")]
        {
            apply_macos_csd(&slot.window, !on);
        }
        #[cfg(not(target_os = "macos"))]
        {
            slot.window.set_decorations(on);
            #[cfg(target_os = "windows")]
            if !on {
                use winit::platform::windows::WindowExtWindows;
                slot.window.set_undecorated_shadow(true);
            }
        }
        1
    });
    if ok == 1 {
        pump_once(2);
    }
    ok
}

#[no_mangle]
pub extern "C" fn rt_winit_window_set_decorations(window_id: i64, decorated: i64) -> i64 {
    spl_winit_window_set_decorations(window_id, decorated)
}

fn detect_window_surface_kind(window: &Window) -> i64 {
    match (window.display_handle(), window.window_handle()) {
        (Ok(display), Ok(win))
            if matches!(display.as_raw(), RawDisplayHandle::Xlib(_))
                && matches!(win.as_raw(), RawWindowHandle::Xlib(_)) =>
        {
            SURFACE_KIND_XLIB
        }
        (Ok(display), Ok(win))
            if matches!(display.as_raw(), RawDisplayHandle::Wayland(_))
                && matches!(win.as_raw(), RawWindowHandle::Wayland(_)) =>
        {
            SURFACE_KIND_WAYLAND
        }
        (_, Ok(win)) if matches!(win.as_raw(), RawWindowHandle::Win32(_)) => SURFACE_KIND_WIN32,
        (_, Ok(win)) if matches!(win.as_raw(), RawWindowHandle::AppKit(_)) => SURFACE_KIND_APPKIT,
        _ => 0,
    }
}

fn apply_frame_mode_to_slot(slot: &mut WindowSlot, confirmed: FrameMode) {
    slot.frame_mode = confirmed;
    #[cfg(target_os = "macos")]
    {
        apply_macos_frame_mode(&slot.window, confirmed);
    }
    #[cfg(not(target_os = "macos"))]
    {
        let native_decorated = matches!(confirmed, FrameMode::Native | FrameMode::Integrated);
        slot.window.set_decorations(native_decorated);
        #[cfg(target_os = "windows")]
        {
            use winit::platform::windows::WindowExtWindows;
            slot.window
                .set_undecorated_shadow(matches!(confirmed, FrameMode::Client));
        }
    }
}

/// Query versioned `HostFrameCapabilities` for a live window handle.
/// Writes 8 `i32` slots to `out_ptr` (`out_cap_i32 >= 8`):
///   `[0]` = `api_version` (1)
///   `[1]` = `flags` bitmask (`FRAME_CAP_FLAG_*`)
///   `[2]` = `confirmed_frame_mode` (`FrameMode::to_code()`)
///   `[3]` = `left_reserved_px`
///   `[4]` = `right_reserved_px`
///   `[5]` = `top_reserved_px`
///   `[6]` = `surface_kind`
///   `[7]` = `0` (reserved)
/// Returns `1` on success, `0` on invalid window, unknown mode code, null pointer, or small buffer.
#[no_mangle]
pub extern "C" fn spl_winit_query_frame_capabilities(
    window_id: i64,
    requested_mode: i64,
    has_header_controls: i64,
    out_ptr: i64,
    out_cap_i32: i64,
) -> i64 {
    if window_id <= 0 || out_ptr == 0 || out_cap_i32 < 8 {
        return 0;
    }
    let Some(req_mode) = FrameMode::from_code(requested_mode) else {
        return 0;
    };
    let env_csd = std::env::var("SIMPLE_GUI_CSD").ok();
    let caps = PUMP.with(|cell| {
        let borrow = cell.borrow();
        let slot = borrow.as_ref()?.inner.windows.get(&window_id)?;
        let surf_kind = detect_window_surface_kind(&slot.window);
        let scale = slot.window.scale_factor();
        let wayland_ssd = slot.window.is_decorated();
        let mac_tl = query_macos_traffic_light_left_px(&slot.window);
        Some(query_surface_frame_capabilities(
            surf_kind,
            req_mode,
            has_header_controls != 0,
            surf_kind == SURFACE_KIND_WAYLAND,
            wayland_ssd,
            env_csd.as_deref(),
            scale,
            mac_tl,
        ))
    });
    let Some(caps) = caps else {
        return 0;
    };
    let out_slice =
        unsafe { std::slice::from_raw_parts_mut(out_ptr as usize as *mut i32, 8usize) };
    out_slice[0] = caps.api_version as i32;
    out_slice[1] = caps.flags_bitmask();
    out_slice[2] = caps.confirmed_frame_mode.to_code() as i32;
    out_slice[3] = caps.left_reserved_px as i32;
    out_slice[4] = caps.right_reserved_px as i32;
    out_slice[5] = caps.top_reserved_px as i32;
    out_slice[6] = caps.surface_kind as i32;
    out_slice[7] = 0;
    1
}

#[no_mangle]
pub extern "C" fn rt_winit_query_frame_capabilities(
    window_id: i64,
    requested_mode: i64,
    has_header_controls: i64,
    out_ptr: i64,
    out_cap_i32: i64,
) -> i64 {
    spl_winit_query_frame_capabilities(
        window_id,
        requested_mode,
        has_header_controls,
        out_ptr,
        out_cap_i32,
    )
}

/// Resolve and apply a requested `FrameMode` onto a live window handle.
/// Returns the confirmed `FrameMode` code (`1..=4`), or `0` on invalid window/mode.
#[no_mangle]
pub extern "C" fn spl_winit_apply_frame_mode(
    window_id: i64,
    requested_mode: i64,
    has_header_controls: i64,
) -> i64 {
    if window_id <= 0 {
        return 0;
    }
    let Some(req_mode) = FrameMode::from_code(requested_mode) else {
        return 0;
    };
    let env_csd = std::env::var("SIMPLE_GUI_CSD").ok();
    let confirmed = PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        let slot = borrow.as_mut()?.inner.windows.get_mut(&window_id)?;
        let surf_kind = detect_window_surface_kind(&slot.window);
        let wayland_ssd = slot.window.is_decorated();
        let caps = query_surface_frame_capabilities(
            surf_kind,
            req_mode,
            has_header_controls != 0,
            surf_kind == SURFACE_KIND_WAYLAND,
            wayland_ssd,
            env_csd.as_deref(),
            slot.window.scale_factor(),
            Option::None,
        );
        apply_frame_mode_to_slot(slot, caps.confirmed_frame_mode);
        Some(caps.confirmed_frame_mode)
    });
    match confirmed {
        Some(mode) => {
            pump_once(2);
            mode.to_code()
        }
        Option::None => 0,
    }
}

#[no_mangle]
pub extern "C" fn rt_winit_apply_frame_mode(
    window_id: i64,
    requested_mode: i64,
    has_header_controls: i64,
) -> i64 {
    spl_winit_apply_frame_mode(window_id, requested_mode, has_header_controls)
}

/// Publish a revisioned `ChromeHitMap` for `window_id` from a flat `i32` array of
/// 5-tuple records `[zone_code, x, y, width, height]` (`rect_count * 5` `i32`s).
/// Rejects negative/excessive `rect_count`, invalid zone codes, null pointers when
/// `rect_count > 0`, and stale revisions (`revision < current`).
/// Returns `1` on success, `0` on failure.
#[no_mangle]
pub extern "C" fn spl_winit_set_chrome_hit_rects(
    window_id: i64,
    revision: i64,
    frame_mode: i64,
    rects_ptr: i64,
    rect_count: i64,
) -> i64 {
    if window_id <= 0 || revision < 0 || rect_count < 0 || rect_count as usize > MAX_CHROME_HIT_RECTS
    {
        return 0;
    }
    if rect_count > 0 && rects_ptr == 0 {
        return 0;
    }
    let Some(mode) = FrameMode::from_code(frame_mode) else {
        return 0;
    };
    let count = rect_count as usize;
    let mut entries = Vec::with_capacity(count);
    if count > 0 {
        let raw =
            unsafe { std::slice::from_raw_parts(rects_ptr as usize as *const i32, count * 5) };
        for chunk in raw.chunks_exact(5) {
            let Some(zone) = TitleBarHitZone::from_wire_code(chunk[0]) else {
                return 0;
            };
            entries.push((
                zone,
                ChromeHitRect::new(chunk[1], chunk[2], chunk[3], chunk[4]),
            ));
        }
    }
    let hit_map = ChromeHitMap::from_entries(revision, mode, &entries);
    let updated = PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        let Some(slot) = borrow
            .as_mut()
            .and_then(|ps| ps.inner.windows.get_mut(&window_id))
        else {
            return false;
        };
        if revision < slot.chrome_hit_map.revision {
            return false;
        }
        slot.chrome_hit_map = hit_map;
        if mode != FrameMode::Auto && mode != slot.frame_mode {
            apply_frame_mode_to_slot(slot, mode);
        }
        true
    });
    if updated {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn rt_winit_set_chrome_hit_rects(
    window_id: i64,
    revision: i64,
    frame_mode: i64,
    rects_ptr: i64,
    rect_count: i64,
) -> i64 {
    spl_winit_set_chrome_hit_rects(window_id, revision, frame_mode, rects_ptr, rect_count)
}

/// Hit-test `(x, y)` against the window's active `ChromeHitMap`.
/// Returns `TitleBarHitZone::to_wire_code()` (`>= 0`), or `-1` on invalid window.
#[no_mangle]
pub extern "C" fn spl_winit_hit_test_chrome(window_id: i64, x: i64, y: i64) -> i64 {
    if window_id <= 0 {
        return -1;
    }
    let Ok(px) = i32::try_from(x) else {
        return -1;
    };
    let Ok(py) = i32::try_from(y) else {
        return -1;
    };
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(slot) = borrow
            .as_ref()
            .and_then(|ps| ps.inner.windows.get(&window_id))
        else {
            return -1;
        };
        slot.chrome_hit_map.hit_test(px, py).to_wire_code()
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_hit_test_chrome(window_id: i64, x: i64, y: i64) -> i64 {
    spl_winit_hit_test_chrome(window_id, x, y)
}

#[no_mangle]
pub extern "C" fn spl_winit_window_drag(window_id: i64) -> i64 {
    let ok = PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(slot) = borrow.as_ref().and_then(|ps| ps.inner.windows.get(&window_id)) else {
            return 0;
        };
        i64::from(slot.window.drag_window().is_ok())
    });
    if ok == 1 {
        pump_once(1);
    }
    ok
}

#[no_mangle]
pub extern "C" fn rt_winit_window_drag(window_id: i64) -> i64 {
    spl_winit_window_drag(window_id)
}

#[no_mangle]
pub extern "C" fn spl_winit_window_drag_resize(window_id: i64, dir_code: i64) -> i64 {
    let Some(dir) = resize_direction_from_code(dir_code) else {
        return 0;
    };
    let ok = PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(slot) = borrow.as_ref().and_then(|ps| ps.inner.windows.get(&window_id)) else {
            return 0;
        };
        i64::from(slot.window.drag_resize_window(dir).is_ok())
    });
    if ok == 1 {
        pump_once(1);
    }
    ok
}

#[no_mangle]
pub extern "C" fn rt_winit_window_drag_resize(window_id: i64, dir_code: i64) -> i64 {
    spl_winit_window_drag_resize(window_id, dir_code)
}

#[no_mangle]
pub extern "C" fn spl_winit_window_set_minimized(window_id: i64, minimized: i64) -> i64 {
    let ok = PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(slot) = borrow.as_ref().and_then(|ps| ps.inner.windows.get(&window_id)) else {
            return 0;
        };
        slot.window.set_minimized(minimized != 0);
        1
    });
    if ok == 1 {
        pump_once(2);
    }
    ok
}

#[no_mangle]
pub extern "C" fn rt_winit_window_set_minimized(window_id: i64, minimized: i64) -> i64 {
    spl_winit_window_set_minimized(window_id, minimized)
}

#[no_mangle]
pub extern "C" fn spl_winit_window_set_maximized(window_id: i64, maximized: i64) -> i64 {
    let ok = PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(slot) = borrow.as_ref().and_then(|ps| ps.inner.windows.get(&window_id)) else {
            return 0;
        };
        slot.window.set_maximized(maximized != 0);
        1
    });
    if ok == 1 {
        pump_once(2);
    }
    ok
}

#[no_mangle]
pub extern "C" fn rt_winit_window_set_maximized(window_id: i64, maximized: i64) -> i64 {
    spl_winit_window_set_maximized(window_id, maximized)
}

#[no_mangle]
pub extern "C" fn spl_winit_window_is_maximized(window_id: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(slot) = borrow.as_ref().and_then(|ps| ps.inner.windows.get(&window_id)) else {
            return 0;
        };
        i64::from(slot.window.is_maximized())
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_is_maximized(window_id: i64) -> i64 {
    spl_winit_window_is_maximized(window_id)
}

#[no_mangle]
pub extern "C" fn rt_winit_window_inner_width(win: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        borrow
            .as_ref()
            .and_then(|ps| ps.inner.windows.get(&win))
            .map(|slot| slot.window.inner_size().width as i64)
            .unwrap_or(-1)
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_inner_height(win: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        borrow
            .as_ref()
            .and_then(|ps| ps.inner.windows.get(&win))
            .map(|slot| slot.window.inner_size().height as i64)
            .unwrap_or(-1)
    })
}

/// Platform descriptor for native GPU/swapchain adoption.
/// 1 = Linux Xlib, 2 = Linux Wayland, 3 = Windows Win32 (HWND), 4 = macOS AppKit (NSView).
/// Unsupported window systems return zero and must retain the buffer presenter.
#[no_mangle]
pub extern "C" fn rt_winit_window_surface_kind(win: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(slot) = borrow.as_ref().and_then(|ps| ps.inner.windows.get(&win)) else {
            return 0;
        };
        match (slot.window.display_handle(), slot.window.window_handle()) {
            (Ok(display), Ok(window))
                if matches!(display.as_raw(), RawDisplayHandle::Xlib(_))
                    && matches!(window.as_raw(), RawWindowHandle::Xlib(_)) =>
            {
                SURFACE_KIND_XLIB
            }
            (Ok(display), Ok(window))
                if matches!(display.as_raw(), RawDisplayHandle::Wayland(_))
                    && matches!(window.as_raw(), RawWindowHandle::Wayland(_)) =>
            {
                SURFACE_KIND_WAYLAND
            }
            (_, Ok(window)) if matches!(window.as_raw(), RawWindowHandle::Win32(_)) => {
                SURFACE_KIND_WIN32
            }
            (_, Ok(window)) if matches!(window.as_raw(), RawWindowHandle::AppKit(_)) => {
                SURFACE_KIND_APPKIT
            }
            _ => 0,
        }
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_surface_display(win: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(slot) = borrow.as_ref().and_then(|ps| ps.inner.windows.get(&win)) else {
            return 0;
        };
        if let Ok(window) = slot.window.window_handle() {
            if let RawWindowHandle::Win32(handle) = window.as_raw() {
                return handle.hinstance.map(|p| p.get() as usize as i64).unwrap_or(0);
            }
            if matches!(window.as_raw(), RawWindowHandle::AppKit(_)) {
                return 0;
            }
        }
        match slot.window.display_handle().map(|h| h.as_raw()) {
            Ok(RawDisplayHandle::Xlib(handle)) => {
                handle.display.map(|p| p.as_ptr() as i64).unwrap_or(0)
            }
            Ok(RawDisplayHandle::Wayland(handle)) => handle.display.as_ptr() as i64,
            _ => 0,
        }
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_surface_window(win: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        let Some(slot) = borrow.as_ref().and_then(|ps| ps.inner.windows.get(&win)) else {
            return 0;
        };
        match slot.window.window_handle().map(|h| h.as_raw()) {
            Ok(RawWindowHandle::Xlib(handle)) => handle.window as i64,
            Ok(RawWindowHandle::Wayland(handle)) => handle.surface.as_ptr() as i64,
            Ok(RawWindowHandle::Win32(handle)) => handle.hwnd.get() as usize as i64,
            Ok(RawWindowHandle::AppKit(handle)) => handle.ns_view.as_ptr() as i64,
            _ => 0,
        }
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_scale_factor_milli(win: i64) -> i64 {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        borrow
            .as_ref()
            .and_then(|ps| ps.inner.windows.get(&win))
            .map(|slot| (slot.window.scale_factor() * 1000.0).round() as i64)
            .unwrap_or(-1)
    })
}

// ---- Event accessors --------------------------------------------------------
#[no_mangle]
pub extern "C" fn rt_winit_event_get_type(ev: i64) -> i64 {
    with_event(ev, |e| e.type_code()).unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_get_window_id(ev: i64) -> i64 {
    with_event(ev, |e| e.window_id()).unwrap_or(0)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_window_x(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::Moved { x, .. } => *x,
        _ => i64::MIN,
    })
    .unwrap_or(i64::MIN)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_window_y(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::Moved { y, .. } => *y,
        _ => i64::MIN,
    })
    .unwrap_or(i64::MIN)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_key_scancode(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::Keyboard { scancode, .. } => *scancode,
        _ => -1,
    })
    .unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_key_keycode(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::Keyboard { keycode, .. } => *keycode,
        StoredEvent::Text { origin_keycode, .. } => *origin_keycode,
        _ => -1,
    })
    .unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_key_pressed(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::Keyboard { pressed, .. } => *pressed as i64,
        StoredEvent::Text { origin_pressed, .. } => *origin_pressed as i64,
        _ => -1,
    })
    .unwrap_or(-1)
}

/// One-call keyboard snapshot for hot consumers. Bit 0 is pressed and the
/// remaining bits are the non-negative Simple keycode; -1 is invalid.
#[no_mangle]
pub extern "C" fn rt_winit_event_key_packed(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::Keyboard {
            keycode, pressed, ..
        } if *keycode >= 0 && *keycode <= (i64::MAX >> 1) => (*keycode << 1) | i64::from(*pressed),
        _ => -1,
    })
    .unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_window_width(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::Resized { width, .. } => *width,
        _ => -1,
    })
    .unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_window_height(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::Resized { height, .. } => *height,
        _ => -1,
    })
    .unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_scale_factor_milli(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::ScaleFactor { scale_factor, .. } => (*scale_factor * 1000.0).round() as i64,
        _ => -1,
    })
    .unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_key_shifted(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::Keyboard { modifiers, .. } => i64::from((*modifiers & MOD_SHIFT) != 0),
        _ => 0,
    })
    .unwrap_or(0)
}

/// Full modifier bitmask (1=Shift, 2=Ctrl, 4=Alt, 8=Meta) for keyboard,
/// mouse-button, mouse-moved, and mouse-wheel events; -1 for stale/other.
#[no_mangle]
pub extern "C" fn rt_winit_event_modifiers(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::Keyboard { modifiers, .. }
        | StoredEvent::MouseButton { modifiers, .. }
        | StoredEvent::MouseMoved { modifiers, .. }
        | StoredEvent::MouseWheel { modifiers, .. } => *modifiers,
        _ => -1,
    })
    .unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_key_mods(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::Keyboard { modifiers, .. } => *modifiers,
        _ => -1,
    })
    .unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_text_len(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::Text { text, .. } | StoredEvent::ImePreedit { text, .. } => text.len() as i64,
        _ => -1,
    })
    .unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_text_byte(ev: i64, index: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::Text { text, .. } | StoredEvent::ImePreedit { text, .. } if index >= 0 => text
            .as_bytes()
            .get(index as usize)
            .map_or(-1, |byte| *byte as i64),
        _ => -1,
    })
    .unwrap_or(-1)
}

fn copy_stored_event_text(ev: &StoredEvent, dst: *mut u8, cap: i64) -> i64 {
    if cap < 0 || (cap > 0 && dst.is_null()) {
        return -1;
    }
    match ev {
        StoredEvent::Text { text, .. } | StoredEvent::ImePreedit { text, .. } => {
            let bytes = text.as_bytes();
            let n = bytes.len().min(cap as usize);
            if n > 0 {
                unsafe {
                    std::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, n);
                }
            }
            n as i64
        }
        _ => -1,
    }
}

/// Bulk-copy UTF-8 bytes of a `Text` or `ImePreedit` event into `dst` (up to `cap`)
/// in a single FFI call. Returns bytes copied (`>= 0`), or `-1` on error.
///
/// # Safety
/// When `cap > 0`, `dst` must point to `cap` writable bytes for the duration of the call.
#[no_mangle]
pub unsafe extern "C" fn rt_winit_event_text_copy(ev: i64, dst: *mut u8, cap: i64) -> i64 {
    if cap < 0 || (cap > 0 && dst.is_null()) {
        return -1;
    }
    with_event(ev, |e| copy_stored_event_text(e, dst, cap)).unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_ime_cursor_start(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::ImePreedit { cursor_start, .. } => *cursor_start,
        _ => -1,
    })
    .unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_ime_cursor_end(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::ImePreedit { cursor_end, .. } => *cursor_end,
        _ => -1,
    })
    .unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_mouse_button(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::MouseButton { button, .. } => *button,
        _ => -1,
    })
    .unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_mouse_pressed(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::MouseButton { pressed, .. } => *pressed as i64,
        _ => -1,
    })
    .unwrap_or(-1)
}

// Integer milli-unit accessors: spl_wffi_call_i64 is the only argument-passing
// path with an int64 ABI (spl_wffi_call_f64 transmutes to an all-f64 signature,
// which would mismatch these i64-taking accessors), so fractional coordinates
// cross the boundary as round(value * 1000).
#[no_mangle]
pub extern "C" fn rt_winit_event_mouse_x_milli(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::MouseMoved { x, .. } => (*x * 1000.0).round() as i64,
        StoredEvent::MouseButton { x, .. } => (*x * 1000.0).round() as i64,
        _ => i64::MIN,
    })
    .unwrap_or(i64::MIN)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_mouse_y_milli(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::MouseMoved { y, .. } => (*y * 1000.0).round() as i64,
        StoredEvent::MouseButton { y, .. } => (*y * 1000.0).round() as i64,
        _ => i64::MIN,
    })
    .unwrap_or(i64::MIN)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_wheel_x_milli(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::MouseWheel { x, .. } => (*x * 1000.0).round() as i64,
        _ => i64::MIN,
    })
    .unwrap_or(i64::MIN)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_wheel_y_milli(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::MouseWheel { y, .. } => (*y * 1000.0).round() as i64,
        _ => i64::MIN,
    })
    .unwrap_or(i64::MIN)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_wheel_unit(ev: i64) -> i64 {
    with_event(ev, |e| match e {
        StoredEvent::MouseWheel { unit, .. } => *unit,
        _ => -1,
    })
    .unwrap_or(-1)
}

#[no_mangle]
pub extern "C" fn rt_winit_event_free(ev: i64) -> bool {
    PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        if let Some(ps) = borrow.as_mut() {
            return ps.inner.stored_events.remove(&ev).is_some();
        }
        false
    })
}

fn with_event<T>(ev: i64, f: impl FnOnce(&StoredEvent) -> T) -> Option<T> {
    PUMP.with(|cell| {
        let borrow = cell.borrow();
        let ps = borrow.as_ref()?;
        let e = ps.inner.stored_events.get(&ev)?;
        Some(f(e))
    })
}

// ============================================================================
// Software framebuffer (rt_winit_buffer_* family, 13 exports)
//
// A pixel buffer is independent of any window (fill/blit/draw/blend/blur/
// gradient/read/get/free/save-to-file are pure array operations on
// caller-owned memory), but two operations are load-bearing for honesty:
//
//   * rt_winit_buffer_create requires a LIVE winit event loop (the same
//     shared PUMP this file already drives for real windows). On a headless
//     host (no DISPLAY/WAYLAND_DISPLAY) that creation genuinely fails, so
//     buffer creation fails too instead of returning a plausible-looking id
//     backed by nothing.
//   * rt_winit_buffer_present requires a REAL WindowSlot (from `windows`
//     above, populated only by a successful rt_winit_window_new) and blits
//     into its actual softbuffer surface via buffer_mut()/present() — the
//     same real presentation path rt_winit_window_present_staged uses. It
//     can never report success without touching a real surface.
//
// C ABI convention (internal to this file + its sole consumer,
// winit_sffi_buffer.rs's dlopen router — no other caller crosses this
// boundary, so it is free-form): every export takes exactly 7 `i64`
// arguments and returns `i64`; unused trailing arguments are ignored. Arrays
// and C strings cross as a raw pointer + (for arrays) a length, valid
// in-process because the router dlopen's this cdylib into the SAME address
// space (never across processes).
// ============================================================================

struct PixelBuf {
    width: u32,
    height: u32,
    pixels: Vec<u32>,
}

thread_local! {
    static BUFFERS: RefCell<HashMap<i64, PixelBuf>> = RefCell::new(HashMap::new());
    static NEXT_BUFFER_ID: RefCell<i64> = const { RefCell::new(0) };
}

fn with_buffers<T>(f: impl FnOnce(&mut HashMap<i64, PixelBuf>) -> T) -> T {
    BUFFERS.with(|b| f(&mut b.borrow_mut()))
}

fn next_buffer_id() -> i64 {
    NEXT_BUFFER_ID.with(|c| {
        let mut v = c.borrow_mut();
        *v += 1;
        *v
    })
}

fn encode_bmp(width: u32, height: u32, pixels: &[u32]) -> Vec<u8> {
    let row_size = ((width * 3 + 3) / 4) * 4;
    let pixel_data_size = row_size * height;
    let file_size = 54 + pixel_data_size;
    let mut data = Vec::with_capacity(file_size as usize);
    data.extend_from_slice(b"BM");
    data.extend_from_slice(&file_size.to_le_bytes());
    data.extend_from_slice(&[0u8; 4]);
    data.extend_from_slice(&54u32.to_le_bytes());
    data.extend_from_slice(&40u32.to_le_bytes());
    data.extend_from_slice(&width.to_le_bytes());
    data.extend_from_slice(&height.to_le_bytes());
    data.extend_from_slice(&1u16.to_le_bytes());
    data.extend_from_slice(&24u16.to_le_bytes());
    data.extend_from_slice(&0u32.to_le_bytes());
    data.extend_from_slice(&pixel_data_size.to_le_bytes());
    data.extend_from_slice(&2835u32.to_le_bytes());
    data.extend_from_slice(&2835u32.to_le_bytes());
    data.extend_from_slice(&0u32.to_le_bytes());
    data.extend_from_slice(&0u32.to_le_bytes());
    let pad_bytes = (row_size - width * 3) as usize;
    for y in (0..height).rev() {
        for x in 0..width {
            let idx = (y * width + x) as usize;
            let argb = if idx < pixels.len() { pixels[idx] } else { 0 };
            data.push((argb & 0xFF) as u8);
            data.push(((argb >> 8) & 0xFF) as u8);
            data.push(((argb >> 16) & 0xFF) as u8);
        }
        for _ in 0..pad_bytes {
            data.push(0);
        }
    }
    data
}

fn draw_text_into_buffer(buf: &mut PixelBuf, x: i64, y: i64, text: &str, fg: u32, bg: u32) {
    let sw = buf.width as i64;
    let sh = buf.height as i64;
    let stride = sw as usize;
    let mut cx = x;
    for ch in text.chars() {
        if cx < sw && cx + 8 > 0 && y < sh && y + 16 > 0 {
            let glyph = glyph_8x16(ch as i32);
            for (row, bits) in glyph.iter().enumerate() {
                let py = y + row as i64;
                if py < 0 || py >= sh {
                    continue;
                }
                for col in 0..8 {
                    let px = cx + col;
                    if px < 0 || px >= sw {
                        continue;
                    }
                    let mask = 0x80u8 >> col;
                    let color = if (bits & mask) != 0 { fg } else { bg };
                    buf.pixels[(py as usize) * stride + (px as usize)] = color;
                }
            }
        }
        cx = cx.saturating_add(8);
    }
}

// Minimal embedded 5x7 font expanded to 8x16, mirroring the seed
// interpreter's conversion::glyph_8x16 (kept as an independent copy since
// this cdylib is a separate crate and must not depend on simple-compiler).
fn glyph_8x16(codepoint: i32) -> [u8; 16] {
    if codepoint <= 0 || codepoint == 32 {
        return [0; 16];
    }
    let ch = if (0x20..=0x7e).contains(&codepoint) {
        (codepoint as u8).to_ascii_uppercase()
    } else {
        b'?'
    };
    let pattern = glyph_5x7_ascii(ch);
    let mut rows = [0u8; 16];
    for (src_row, bits) in pattern.iter().enumerate() {
        let mut expanded = 0u8;
        for col in 0..5 {
            if bits & (0b10000 >> col) != 0 {
                expanded |= 0x40 >> col;
            }
        }
        let row = 1 + src_row * 2;
        rows[row] = expanded;
        rows[row + 1] = expanded;
    }
    rows
}

fn glyph_5x7_ascii(ch: u8) -> [u8; 7] {
    match ch {
        b'A' => [
            0b01110, 0b10001, 0b10001, 0b11111, 0b10001, 0b10001, 0b10001,
        ],
        b'B' => [
            0b11110, 0b10001, 0b10001, 0b11110, 0b10001, 0b10001, 0b11110,
        ],
        b'C' => [
            0b01111, 0b10000, 0b10000, 0b10000, 0b10000, 0b10000, 0b01111,
        ],
        b'D' => [
            0b11110, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b11110,
        ],
        b'E' => [
            0b11111, 0b10000, 0b10000, 0b11110, 0b10000, 0b10000, 0b11111,
        ],
        b'F' => [
            0b11111, 0b10000, 0b10000, 0b11110, 0b10000, 0b10000, 0b10000,
        ],
        b'G' => [
            0b01111, 0b10000, 0b10000, 0b10111, 0b10001, 0b10001, 0b01111,
        ],
        b'H' => [
            0b10001, 0b10001, 0b10001, 0b11111, 0b10001, 0b10001, 0b10001,
        ],
        b'I' => [
            0b11111, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b11111,
        ],
        b'J' => [
            0b00001, 0b00001, 0b00001, 0b00001, 0b10001, 0b10001, 0b01110,
        ],
        b'K' => [
            0b10001, 0b10010, 0b10100, 0b11000, 0b10100, 0b10010, 0b10001,
        ],
        b'L' => [
            0b10000, 0b10000, 0b10000, 0b10000, 0b10000, 0b10000, 0b11111,
        ],
        b'M' => [
            0b10001, 0b11011, 0b10101, 0b10101, 0b10001, 0b10001, 0b10001,
        ],
        b'N' => [
            0b10001, 0b11001, 0b10101, 0b10011, 0b10001, 0b10001, 0b10001,
        ],
        b'O' => [
            0b01110, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01110,
        ],
        b'P' => [
            0b11110, 0b10001, 0b10001, 0b11110, 0b10000, 0b10000, 0b10000,
        ],
        b'Q' => [
            0b01110, 0b10001, 0b10001, 0b10001, 0b10101, 0b10010, 0b01101,
        ],
        b'R' => [
            0b11110, 0b10001, 0b10001, 0b11110, 0b10100, 0b10010, 0b10001,
        ],
        b'S' => [
            0b01111, 0b10000, 0b10000, 0b01110, 0b00001, 0b00001, 0b11110,
        ],
        b'T' => [
            0b11111, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100,
        ],
        b'U' => [
            0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01110,
        ],
        b'V' => [
            0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01010, 0b00100,
        ],
        b'W' => [
            0b10001, 0b10001, 0b10001, 0b10101, 0b10101, 0b10101, 0b01010,
        ],
        b'X' => [
            0b10001, 0b10001, 0b01010, 0b00100, 0b01010, 0b10001, 0b10001,
        ],
        b'Y' => [
            0b10001, 0b10001, 0b01010, 0b00100, 0b00100, 0b00100, 0b00100,
        ],
        b'Z' => [
            0b11111, 0b00001, 0b00010, 0b00100, 0b01000, 0b10000, 0b11111,
        ],
        b'0' => [
            0b01110, 0b10001, 0b10011, 0b10101, 0b11001, 0b10001, 0b01110,
        ],
        b'1' => [
            0b00100, 0b01100, 0b00100, 0b00100, 0b00100, 0b00100, 0b01110,
        ],
        b'2' => [
            0b01110, 0b10001, 0b00001, 0b00010, 0b00100, 0b01000, 0b11111,
        ],
        b'3' => [
            0b11110, 0b00001, 0b00001, 0b01110, 0b00001, 0b00001, 0b11110,
        ],
        b'4' => [
            0b00010, 0b00110, 0b01010, 0b10010, 0b11111, 0b00010, 0b00010,
        ],
        b'5' => [
            0b11111, 0b10000, 0b10000, 0b11110, 0b00001, 0b00001, 0b11110,
        ],
        b'6' => [
            0b01110, 0b10000, 0b10000, 0b11110, 0b10001, 0b10001, 0b01110,
        ],
        b'7' => [
            0b11111, 0b00001, 0b00010, 0b00100, 0b01000, 0b01000, 0b01000,
        ],
        b'8' => [
            0b01110, 0b10001, 0b10001, 0b01110, 0b10001, 0b10001, 0b01110,
        ],
        b'9' => [
            0b01110, 0b10001, 0b10001, 0b01111, 0b00001, 0b00001, 0b01110,
        ],
        b':' => [
            0b00000, 0b00100, 0b00100, 0b00000, 0b00100, 0b00100, 0b00000,
        ],
        b'.' => [
            0b00000, 0b00000, 0b00000, 0b00000, 0b00000, 0b01100, 0b01100,
        ],
        b'/' => [
            0b00001, 0b00010, 0b00010, 0b00100, 0b01000, 0b01000, 0b10000,
        ],
        b'-' => [
            0b00000, 0b00000, 0b00000, 0b11111, 0b00000, 0b00000, 0b00000,
        ],
        b'_' => [
            0b00000, 0b00000, 0b00000, 0b00000, 0b00000, 0b00000, 0b11111,
        ],
        b'$' => [
            0b00100, 0b01111, 0b10100, 0b01110, 0b00101, 0b11110, 0b00100,
        ],
        b'>' => [
            0b10000, 0b01000, 0b00100, 0b00010, 0b00100, 0b01000, 0b10000,
        ],
        b'<' => [
            0b00001, 0b00010, 0b00100, 0b01000, 0b00100, 0b00010, 0b00001,
        ],
        b'=' => [
            0b00000, 0b00000, 0b11111, 0b00000, 0b11111, 0b00000, 0b00000,
        ],
        b'?' => [
            0b01110, 0b10001, 0b00001, 0b00010, 0b00100, 0b00000, 0b00100,
        ],
        _ => [
            0b11111, 0b00001, 0b00010, 0b00100, 0b00100, 0b00000, 0b00100,
        ],
    }
}

/// Allocate a pixel buffer. Requires a live winit event loop (see module
/// doc above) — returns 0 on a headless host, never a fake id.
#[no_mangle]
pub extern "C" fn rt_winit_buffer_create(
    width: i64,
    height: i64,
    fill_color: i64,
    _d: i64,
    _e: i64,
    _f: i64,
    _g: i64,
) -> i64 {
    if rt_winit_event_loop_new() == 0 {
        return 0;
    }
    let w = width.max(1) as u32;
    let h = height.max(1) as u32;
    let id = next_buffer_id();
    with_buffers(|bufs| {
        bufs.insert(
            id,
            PixelBuf {
                width: w,
                height: h,
                pixels: vec![fill_color as u32; (w as usize) * (h as usize)],
            },
        );
    });
    id
}

#[no_mangle]
pub extern "C" fn rt_winit_buffer_fill_rect(
    buf_id: i64,
    x: i64,
    y: i64,
    w: i64,
    h: i64,
    color: i64,
    _g: i64,
) -> i64 {
    with_buffers(|bufs| {
        let Some(buf) = bufs.get_mut(&buf_id) else {
            return 0;
        };
        let sw = buf.width as i64;
        let sh = buf.height as i64;
        for row in 0..h {
            let py = y + row;
            if py < 0 || py >= sh {
                continue;
            }
            for col in 0..w {
                let px = x + col;
                if px < 0 || px >= sw {
                    continue;
                }
                buf.pixels[(py as usize) * (sw as usize) + (px as usize)] = color as u32;
            }
        }
        1
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_buffer_blit_pixels(
    buf_id: i64,
    x: i64,
    y: i64,
    w: i64,
    h: i64,
    pixels_ptr: i64,
    pixels_len: i64,
) -> i64 {
    if pixels_ptr == 0 || pixels_len <= 0 {
        return 0;
    }
    let src: &[u32] = unsafe {
        std::slice::from_raw_parts(pixels_ptr as usize as *const u32, pixels_len as usize)
    };
    with_buffers(|bufs| {
        let Some(buf) = bufs.get_mut(&buf_id) else {
            return 0;
        };
        let sw = buf.width as i64;
        let sh = buf.height as i64;
        let src_w = w.max(0) as usize;
        if src_w == 0 {
            return 1;
        }
        let src_h = (h.max(0) as usize).min(src.len().saturating_div(src_w.max(1)));
        for row in 0..src_h {
            let py = y + row as i64;
            if py < 0 || py >= sh {
                continue;
            }
            for col in 0..src_w {
                let px = x + col as i64;
                if px < 0 || px >= sw {
                    continue;
                }
                let src_idx = row * src_w + col;
                buf.pixels[(py as usize) * (sw as usize) + (px as usize)] = src[src_idx];
            }
        }
        1
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_buffer_draw_text(
    buf_id: i64,
    x: i64,
    y: i64,
    text_ptr: i64,
    fg: i64,
    bg: i64,
    _g: i64,
) -> i64 {
    if text_ptr == 0 {
        return 0;
    }
    let text = unsafe { CStr::from_ptr(text_ptr as usize as *const c_char) }
        .to_string_lossy()
        .into_owned();
    with_buffers(|bufs| {
        let Some(buf) = bufs.get_mut(&buf_id) else {
            return 0;
        };
        draw_text_into_buffer(buf, x, y, &text, fg as u32, bg as u32);
        1
    })
}

/// Blit a buffer's pixels into a REAL window surface and present it. Fails
/// (0) unless `window_id` names a live WindowSlot AND `buf_id` names a live
/// buffer — never reports success without touching a real surface.
#[no_mangle]
pub extern "C" fn rt_winit_buffer_present(
    window_id: i64,
    buf_id: i64,
    _c: i64,
    _d: i64,
    _e: i64,
    _f: i64,
    _g: i64,
) -> i64 {
    let src = with_buffers(|bufs| {
        bufs.get(&buf_id)
            .map(|b| (b.width, b.height, b.pixels.clone()))
    });
    let Some((bw, bh, pixels)) = src else {
        return 0;
    };
    let ok = PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        let Some(ps) = borrow.as_mut() else {
            return false;
        };
        let Some(slot) = ps.inner.windows.get_mut(&window_id) else {
            return false;
        };
        let size = slot.window.inner_size();
        let surf_w = size.width.max(1);
        let surf_h = size.height.max(1);
        let nz_w = NonZeroU32::new(surf_w).unwrap();
        let nz_h = NonZeroU32::new(surf_h).unwrap();
        let Some(surface) = ensure_softbuffer_surface(
            &slot.window,
            &mut slot.softbuf_context,
            &mut slot.surface,
        ) else {
            return false;
        };
        if surface.resize(nz_w, nz_h).is_err() {
            return false;
        }
        slot.surface_w = surf_w;
        slot.surface_h = surf_h;
        let mut buffer = match surface.buffer_mut() {
            Ok(b) => b,
            Err(_) => return false,
        };
        let dst_w = surf_w as usize;
        let dst_h = surf_h as usize;
        let src_w = bw.max(1) as usize;
        let src_h = bh.max(1) as usize;
        if pixels.len() == dst_w * dst_h {
            for (dst, src) in buffer.iter_mut().zip(pixels.iter()) {
                *dst = *src;
            }
        } else if pixels.len() == src_w * src_h && src_w > 0 && src_h > 0 {
            for dy in 0..dst_h {
                let sy = dy * src_h / dst_h;
                for dx in 0..dst_w {
                    let sx = dx * src_w / dst_w;
                    buffer[dy * dst_w + dx] = pixels[sy * src_w + sx];
                }
            }
        }
        let presented = buffer.present().is_ok();
        if presented {
            slot.committed = pixels;
            slot.committed_w = bw;
            slot.committed_h = bh;
        }
        presented
    });
    pump_once(0);
    if ok {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn rt_winit_buffer_save_bmp(
    buf_id: i64,
    path_ptr: i64,
    _c: i64,
    _d: i64,
    _e: i64,
    _f: i64,
    _g: i64,
) -> i64 {
    if path_ptr == 0 {
        return 0;
    }
    let path = unsafe { CStr::from_ptr(path_ptr as usize as *const c_char) }
        .to_string_lossy()
        .into_owned();
    let data = with_buffers(|bufs| {
        bufs.get(&buf_id)
            .map(|buf| encode_bmp(buf.width, buf.height, &buf.pixels))
    });
    match data {
        Some(bytes) => match std::fs::write(&path, &bytes) {
            Ok(()) => 1,
            Err(_) => 0,
        },
        None => 0,
    }
}

#[no_mangle]
pub extern "C" fn rt_winit_buffer_read_pixel(
    buf_id: i64,
    x: i64,
    y: i64,
    _d: i64,
    _e: i64,
    _f: i64,
    _g: i64,
) -> i64 {
    with_buffers(|bufs| {
        let Some(buf) = bufs.get(&buf_id) else {
            return 0;
        };
        let sw = buf.width as i64;
        let sh = buf.height as i64;
        if x >= 0 && x < sw && y >= 0 && y < sh {
            let idx = (y as usize) * (sw as usize) + (x as usize);
            buf.pixels[idx] as i64
        } else {
            0
        }
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_buffer_blend_rect(
    buf_id: i64,
    x: i64,
    y: i64,
    w: i64,
    h: i64,
    color: i64,
    alpha: i64,
) -> i64 {
    with_buffers(|bufs| {
        let Some(buf) = bufs.get_mut(&buf_id) else {
            return 0;
        };
        let sw = buf.width as i64;
        let sh = buf.height as i64;
        let color = color as u32;
        let alpha = alpha.clamp(0, 255) as u32;
        let sr = (color >> 16) & 0xFF;
        let sg = (color >> 8) & 0xFF;
        let sb = color & 0xFF;
        let inv_alpha = 255 - alpha;
        for row in 0..h {
            let py = y + row;
            if py < 0 || py >= sh {
                continue;
            }
            for col in 0..w {
                let px = x + col;
                if px < 0 || px >= sw {
                    continue;
                }
                let idx = (py as usize) * (sw as usize) + (px as usize);
                let dst = buf.pixels[idx];
                let dr = (dst >> 16) & 0xFF;
                let dg = (dst >> 8) & 0xFF;
                let db = dst & 0xFF;
                let r = (sr * alpha + dr * inv_alpha) / 255;
                let g = (sg * alpha + dg * inv_alpha) / 255;
                let b = (sb * alpha + db * inv_alpha) / 255;
                buf.pixels[idx] = 0xFF000000 | (r << 16) | (g << 8) | b;
            }
        }
        1
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_buffer_blur(
    buf_id: i64,
    bx: i64,
    by: i64,
    bw: i64,
    bh: i64,
    radius: i64,
    _g: i64,
) -> i64 {
    let radius = radius.clamp(1, 50) as usize;
    with_buffers(|bufs| {
        let Some(buf) = bufs.get_mut(&buf_id) else {
            return 0;
        };
        let sw = buf.width as i64;
        let sh = buf.height as i64;
        let x0 = bx.max(0) as usize;
        let y0 = by.max(0) as usize;
        let x1 = (bx + bw).min(sw) as usize;
        let y1 = (by + bh).min(sh) as usize;
        let rw = x1.saturating_sub(x0);
        let rh = y1.saturating_sub(y0);
        if rw == 0 || rh == 0 {
            return 1;
        }
        let stride = sw as usize;
        for _ in 0..3 {
            let mut temp = vec![0u32; rw * rh];
            for row in 0..rh {
                for col in 0..rw {
                    let mut r_sum: u64 = 0;
                    let mut g_sum: u64 = 0;
                    let mut b_sum: u64 = 0;
                    let mut count: u64 = 0;
                    let c_min = if col >= radius { col - radius } else { 0 };
                    let c_max = (col + radius + 1).min(rw);
                    for kc in c_min..c_max {
                        let px = buf.pixels[(y0 + row) * stride + (x0 + kc)];
                        r_sum += ((px >> 16) & 0xFF) as u64;
                        g_sum += ((px >> 8) & 0xFF) as u64;
                        b_sum += (px & 0xFF) as u64;
                        count += 1;
                    }
                    if count == 0 {
                        count = 1;
                    }
                    let r = (r_sum / count) as u32;
                    let g = (g_sum / count) as u32;
                    let b = (b_sum / count) as u32;
                    temp[row * rw + col] = 0xFF000000 | (r << 16) | (g << 8) | b;
                }
            }
            for row in 0..rh {
                for col in 0..rw {
                    buf.pixels[(y0 + row) * stride + (x0 + col)] = temp[row * rw + col];
                }
            }
            let mut temp = vec![0u32; rw * rh];
            for col in 0..rw {
                for row in 0..rh {
                    let mut r_sum: u64 = 0;
                    let mut g_sum: u64 = 0;
                    let mut b_sum: u64 = 0;
                    let mut count: u64 = 0;
                    let r_min = if row >= radius { row - radius } else { 0 };
                    let r_max = (row + radius + 1).min(rh);
                    for kr in r_min..r_max {
                        let px = buf.pixels[(y0 + kr) * stride + (x0 + col)];
                        r_sum += ((px >> 16) & 0xFF) as u64;
                        g_sum += ((px >> 8) & 0xFF) as u64;
                        b_sum += (px & 0xFF) as u64;
                        count += 1;
                    }
                    if count == 0 {
                        count = 1;
                    }
                    let r = (r_sum / count) as u32;
                    let g = (g_sum / count) as u32;
                    let b = (b_sum / count) as u32;
                    temp[row * rw + col] = 0xFF000000 | (r << 16) | (g << 8) | b;
                }
            }
            for row in 0..rh {
                for col in 0..rw {
                    buf.pixels[(y0 + row) * stride + (x0 + col)] = temp[row * rw + col];
                }
            }
        }
        1
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_buffer_gradient_v(
    buf_id: i64,
    gx: i64,
    gy: i64,
    gw: i64,
    gh: i64,
    c1: i64,
    c2: i64,
) -> i64 {
    with_buffers(|bufs| {
        let Some(buf) = bufs.get_mut(&buf_id) else {
            return 0;
        };
        let sw = buf.width as i64;
        let sh = buf.height as i64;
        let c1 = c1 as u32;
        let c2 = c2 as u32;
        let r1 = ((c1 >> 16) & 0xFF) as i64;
        let g1 = ((c1 >> 8) & 0xFF) as i64;
        let b1 = (c1 & 0xFF) as i64;
        let r2 = ((c2 >> 16) & 0xFF) as i64;
        let g2 = ((c2 >> 8) & 0xFF) as i64;
        let b2 = (c2 & 0xFF) as i64;
        for row in 0..gh {
            let py = gy + row;
            if py < 0 || py >= sh {
                continue;
            }
            let t = if gh > 1 {
                row as f64 / (gh - 1) as f64
            } else {
                0.0
            };
            let r = (r1 as f64 + (r2 - r1) as f64 * t) as u32;
            let g = (g1 as f64 + (g2 - g1) as f64 * t) as u32;
            let b = (b1 as f64 + (b2 - b1) as f64 * t) as u32;
            let color = 0xFF000000 | (r << 16) | (g << 8) | b;
            for col in 0..gw {
                let px = gx + col;
                if px < 0 || px >= sw {
                    continue;
                }
                buf.pixels[(py as usize) * (sw as usize) + (px as usize)] = color;
            }
        }
        1
    })
}

/// Two-call protocol: call with `out_ptr == 0` to get the pixel count back
/// (or -1 for an invalid handle); call again with a caller-allocated buffer
/// of at least that many u32s to fill it.
#[no_mangle]
pub extern "C" fn rt_winit_buffer_get_pixels(
    buf_id: i64,
    out_ptr: i64,
    out_cap: i64,
    _d: i64,
    _e: i64,
    _f: i64,
    _g: i64,
) -> i64 {
    with_buffers(|bufs| {
        let Some(buf) = bufs.get(&buf_id) else {
            return -1;
        };
        let count = buf.pixels.len() as i64;
        if out_ptr != 0 {
            if out_cap < count {
                return -1;
            }
            let dst = unsafe {
                std::slice::from_raw_parts_mut(out_ptr as usize as *mut u32, count as usize)
            };
            dst.copy_from_slice(&buf.pixels);
        }
        count
    })
}

#[no_mangle]
pub extern "C" fn rt_winit_buffer_free(
    buf_id: i64,
    _b: i64,
    _c: i64,
    _d: i64,
    _e: i64,
    _f: i64,
    _g: i64,
) -> i64 {
    with_buffers(|bufs| i64::from(bufs.remove(&buf_id).is_some()))
}

#[no_mangle]
pub extern "C" fn rt_winit_save_pixels_bmp(
    path_ptr: i64,
    width: i64,
    height: i64,
    pixels_ptr: i64,
    pixels_len: i64,
    _f: i64,
    _g: i64,
) -> i64 {
    if path_ptr == 0 || pixels_ptr == 0 {
        return 0;
    }
    let (Ok(w), Ok(h), Ok(actual_len)) = (
        u32::try_from(width),
        u32::try_from(height),
        usize::try_from(pixels_len),
    ) else {
        return 0;
    };
    if w == 0 || h == 0 {
        return 0;
    }
    let Some(expected_len) = (w as usize).checked_mul(h as usize) else {
        return 0;
    };
    if expected_len > isize::MAX as usize / std::mem::size_of::<u32>() || actual_len != expected_len
    {
        return 0;
    }
    let path = unsafe { CStr::from_ptr(path_ptr as usize as *const c_char) }
        .to_string_lossy()
        .into_owned();
    let pixels: &[u32] =
        unsafe { std::slice::from_raw_parts(pixels_ptr as usize as *const u32, actual_len) };
    let data = encode_bmp(w, h, pixels);
    match std::fs::write(&path, &data) {
        Ok(()) => 1,
        Err(_) => 0,
    }
}

#[cfg(test)]
mod sffi_contract_tests {
    use super::*;

    #[test]
    fn hover_flood_keeps_latest_position_and_stops_at_ordered_edges() {
        let mut inner = Inner::default();
        for x in 0..10_000 {
            inner.pointer_moved(1, f64::from(x), 3.0);
        }
        assert_eq!(inner.pending_events.len(), 1);
        assert!(matches!(inner.pending_events.front(), Some(StoredEvent::MouseMoved { x: 9999.0, .. })));
        let press = inner.pointer_button(1, 0, true);
        inner.store_event(press);
        inner.pointer_moved(1, 10.0, 4.0);
        inner.pointer_moved(1, 11.0, 5.0);
        let release = inner.pointer_button(1, 0, false);
        inner.store_event(release);
        inner.pointer_moved(1, 12.0, 6.0);
        inner.pointer_moved(1, 13.0, 7.0);
        assert_eq!(inner.pending_events.len(), 6);
        assert!(matches!(inner.pending_events.get(1), Some(StoredEvent::MouseButton { pressed: true, x: 9999.0, .. })));
        assert!(matches!(inner.pending_events.get(2), Some(StoredEvent::MouseMoved { x: 10.0, .. })));
        assert!(matches!(inner.pending_events.get(3), Some(StoredEvent::MouseMoved { x: 11.0, .. })));
        assert!(matches!(inner.pending_events.get(4), Some(StoredEvent::MouseButton { pressed: false, x: 11.0, .. })));
        assert!(matches!(inner.pending_events.get(5), Some(StoredEvent::MouseMoved { x: 13.0, .. })));
    }

    #[test]
    fn windows_keep_pointer_positions_and_queue_order_separate() {
        let mut inner = Inner::default();
        inner.pointer_moved(1, 11.0, 12.0);
        inner.pointer_moved(2, 21.0, 22.0);
        inner.pointer_moved(1, 13.0, 14.0);
        assert_eq!(inner.pending_events.len(), 3);
        let click = inner.pointer_button(2, 0, true);
        assert!(matches!(click, StoredEvent::MouseButton { window_id: 2, x: 21.0, y: 22.0, .. }));
    }

    #[test]
    fn leased_event_remains_unchanged_when_a_new_observation_arrives() {
        let mut inner = Inner::default();
        inner.pointer_moved(1, 1.0, 2.0);
        assert!(inner.stored_events.is_empty());
        let event = inner.pending_events.pop_front();
        let lease = inner.publish_event(event);
        assert!(lease > 0);
        inner.pointer_moved(1, 3.0, 4.0);
        inner.pointer_moved(1, 5.0, 6.0);
        assert!(matches!(inner.stored_events.get(&lease), Some(StoredEvent::MouseMoved { x: 1.0, y: 2.0, .. })));
        assert!(matches!(inner.pending_events.front(), Some(StoredEvent::MouseMoved { x: 5.0, y: 6.0, .. })));
        assert_eq!(inner.pending_events.len(), 1);
    }

    #[test]
    fn pressure_delivers_accepted_edges_before_one_refusal_and_close() {
        let mut inner = Inner::default();
        for keycode in 0..MAX_PENDING_EVENTS {
            inner.store_event(StoredEvent::Keyboard {
                window_id: 1, scancode: 0, keycode: keycode as i64, pressed: true, modifiers: 0,
            });
        }
        for _ in 0..10_000 {
            inner.store_event(StoredEvent::Text {
                window_id: 1, text: "refused".into(), origin_keycode: 0, origin_pressed: false,
            });
            inner.store_event(StoredEvent::Close { window_id: 1 });
        }
        assert_eq!(inner.pending_events.len(), MAX_PENDING_EVENTS + 2);
        for keycode in 0..MAX_PENDING_EVENTS {
            let id = inner.lease_next_event(Some(1));
            assert!(matches!(inner.stored_events.remove(&id),
                             Some(StoredEvent::Keyboard { keycode: k, .. }) if k == keycode as i64));
        }
        let overflow = inner.lease_next_event(Some(1));
        assert!(matches!(inner.stored_events.remove(&overflow), Some(StoredEvent::InputOverflow { window_id: 1 })));
        let close = inner.lease_next_event(Some(1));
        assert!(matches!(inner.stored_events.remove(&close), Some(StoredEvent::Close { window_id: 1 })));
        assert_eq!(inner.lease_next_event(Some(1)), 0);
    }

    #[test]
    fn queued_text_is_bounded_and_resumes_after_an_owner_reads_its_notice() {
        let mut inner = Inner::default();
        for length in [MAX_EVENT_TEXT_BYTES, MAX_EVENT_TEXT_BYTES + 1, 1] {
            inner.store_event(StoredEvent::Text {
                window_id: 1, text: "a".repeat(length), origin_keycode: 0, origin_pressed: false,
            });
        }
        inner.pointer_moved(2, 1.0, 2.0);
        assert_eq!(inner.pending_events.len(), 3);
        let first = inner.lease_next_event(Some(1));
        assert!(matches!(inner.stored_events.remove(&first),
                         Some(StoredEvent::Text { text, .. }) if text.len() == MAX_EVENT_TEXT_BYTES));
        let overflow = inner.lease_next_event(Some(1));
        assert!(matches!(inner.stored_events.remove(&overflow), Some(StoredEvent::InputOverflow { .. })));
        inner.pointer_moved(1, 3.0, 4.0);
        assert_eq!(inner.pending_events.len(), 2);
    }

    #[test]
    fn lease_pressure_does_not_remove_a_pending_event() {
        let mut inner = Inner::default();
        for _ in 0..MAX_LEASED_EVENTS {
            inner.store_event(StoredEvent::Moved { window_id: 1, x: 0, y: 0 });
            assert!(inner.lease_next_event(None) > 0);
        }
        inner.store_event(StoredEvent::Close { window_id: 1 });
        assert_eq!(inner.lease_next_event(None), -1);
        assert_eq!(inner.pending_events.len(), 1);
        let first = *inner.stored_events.keys().next().unwrap();
        inner.stored_events.remove(&first);
        let close = inner.lease_next_event(None);
        assert!(matches!(inner.stored_events.get(&close), Some(StoredEvent::Close { window_id: 1 })));
    }

    #[test]
    fn invalid_window_reads_use_disjoint_sentinels() {
        assert_eq!(rt_winit_window_inner_width(i64::MAX), -1);
        assert_eq!(rt_winit_window_inner_height(i64::MAX), -1);
        assert_eq!(rt_winit_window_scale_factor_milli(i64::MAX), -1);
        assert_eq!(rt_winit_window_position_x(i64::MAX), i64::MIN);
        assert_eq!(rt_winit_window_position_y(i64::MAX), i64::MIN);
    }

    #[test]
    fn stale_lifecycle_handles_report_failure() {
        assert!(!rt_winit_event_free(i64::MAX));
        assert!(!rt_winit_window_free(i64::MAX));
        assert!(!rt_winit_event_loop_free(i64::MAX));
        assert_eq!(rt_winit_event_loop_poll_events(i64::MAX, 1), -1);
        assert_eq!(rt_winit_event_loop_wait_events(i64::MAX, 0), -1);
    }

    #[test]
    fn stale_event_accessors_use_disjoint_sentinels() {
        let stale = i64::MAX;
        assert_eq!(rt_winit_event_get_type(stale), -1);
        assert_eq!(rt_winit_event_key_keycode(stale), -1);
        assert_eq!(rt_winit_event_key_pressed(stale), -1);
        assert_eq!(rt_winit_event_key_packed(stale), -1);
        assert_eq!(rt_winit_event_key_mods(stale), -1);
        assert_eq!(rt_winit_event_modifiers(stale), -1);
        assert_eq!(rt_winit_event_text_len(stale), -1);
        assert_eq!(rt_winit_event_text_byte(stale, 0), -1);
        assert_eq!(rt_winit_event_ime_cursor_start(stale), -1);
        assert_eq!(rt_winit_event_ime_cursor_end(stale), -1);
        assert_eq!(rt_winit_event_window_width(stale), -1);
        assert_eq!(rt_winit_event_window_height(stale), -1);
        assert_eq!(rt_winit_event_scale_factor_milli(stale), -1);
        assert_eq!(rt_winit_event_mouse_button(stale), -1);
        assert_eq!(rt_winit_event_mouse_pressed(stale), -1);
        assert_eq!(rt_winit_event_mouse_x_milli(stale), i64::MIN);
        assert_eq!(rt_winit_event_mouse_y_milli(stale), i64::MIN);
        assert_eq!(rt_winit_event_wheel_y_milli(stale), i64::MIN);
        assert_eq!(rt_winit_event_wheel_unit(stale), -1);
        assert_eq!(rt_winit_event_window_x(stale), i64::MIN);
        assert_eq!(rt_winit_event_window_y(stale), i64::MIN);
        assert_eq!(rt_winit_window_has_softbuffer(stale), -1);
    }

    #[test]
    fn modifier_bitmask_and_wheel_sign_normalize_canonically() {
        assert_eq!(modifiers_bitmask(ModifiersState::empty()), 0);
        assert_eq!(modifiers_bitmask(ModifiersState::SHIFT), MOD_SHIFT);
        assert_eq!(modifiers_bitmask(ModifiersState::CONTROL), MOD_CTRL);
        assert_eq!(modifiers_bitmask(ModifiersState::ALT), MOD_ALT);
        assert_eq!(modifiers_bitmask(ModifiersState::SUPER), MOD_META);
        let all = ModifiersState::SHIFT
            | ModifiersState::CONTROL
            | ModifiersState::ALT
            | ModifiersState::SUPER;
        assert_eq!(modifiers_bitmask(all), MOD_SHIFT | MOD_CTRL | MOD_ALT | MOD_META);

        // winit positive LineDelta.y = scroll UP -> canonical negative = UP
        assert_eq!(normalize_wheel_delta(MouseScrollDelta::LineDelta(1.5, 3.0)), (1.5, -3.0));
        // winit negative LineDelta.y = scroll DOWN -> canonical positive = DOWN
        assert_eq!(normalize_wheel_delta(MouseScrollDelta::LineDelta(0.0, -2.0)), (0.0, 2.0));
        assert_eq!(normalize_wheel_delta(MouseScrollDelta::LineDelta(0.0, 0.0)), (0.0, 0.0));
        assert_eq!(
            normalize_wheel_delta(MouseScrollDelta::PixelDelta(PhysicalPosition::new(4.0, -16.0))),
            (4.0, 16.0)
        );
    }

    #[test]
    fn oversized_preedit_uses_the_same_refusal_lane_as_text() {
        let mut inner = Inner::default();
        inner.store_event(StoredEvent::ImePreedit {
            window_id: 1,
            text: "a".repeat(MAX_EVENT_TEXT_BYTES + 1),
            cursor_start: 0,
            cursor_end: 0,
        });
        let id = inner.lease_next_event(Some(1));
        assert!(matches!(
            inner.stored_events.remove(&id),
            Some(StoredEvent::InputOverflow { window_id: 1 })
        ));
    }

    #[test]
    fn ime_preedit_and_resize_focus_clearing_work_in_inner() {
        let mut inner = Inner::default();
        let id = next_native_id();
        inner.store_event(StoredEvent::ImePreedit {
            window_id: 1,
            text: "한글".to_string(),
            cursor_start: 0,
            cursor_end: 6,
        });
        assert!(id > 0);
        let ev_id = inner.lease_next_event(Some(1));
        let ev = inner.stored_events.get(&ev_id).expect("stored event present");
        assert_eq!(ev.type_code(), EVENT_IME_PREEDIT);
        match ev {
            StoredEvent::ImePreedit { text, cursor_start, cursor_end, .. } => {
                assert_eq!(text.as_str(), "한글");
                assert_eq!(*cursor_start, 0);
                assert_eq!(*cursor_end, 6);
            }
            _ => panic!("expected ImePreedit"),
        }
        assert_eq!(SURFACE_KIND_WIN32, 3);
        assert_eq!(SURFACE_KIND_APPKIT, 4);
        assert_eq!(raw_wheel_delta(MouseScrollDelta::LineDelta(1.5, 3.0)), (1.5, 3.0));
        assert_eq!(raw_wheel_delta(MouseScrollDelta::LineDelta(0.0, -2.0)), (0.0, -2.0));
        assert_eq!(wheel_delta_unit(&MouseScrollDelta::LineDelta(0.0, 1.0)), WHEEL_UNIT_LINE);
        assert_eq!(
            wheel_delta_unit(&MouseScrollDelta::PixelDelta(PhysicalPosition::new(0.0, 8.0))),
            WHEEL_UNIT_PIXEL
        );
    }

    #[test]
    fn surface_handle_queries_fail_closed_for_stale_window() {
        assert_eq!(rt_winit_window_surface_kind(i64::MAX), 0);
        assert_eq!(rt_winit_window_surface_display(i64::MAX), 0);
        assert_eq!(rt_winit_window_surface_window(i64::MAX), 0);
    }

    #[test]
    fn argb_staging_discards_alpha_and_keeps_rgb() {
        let source = [0xFF12_3456, 0x8011_2233, 0x0044_5566];
        let mut destination = [0; 3];
        copy_staged_row(&mut destination, &source, true);
        assert_eq!(destination, [0x0012_3456, 0x0011_2233, 0x0044_5566]);
        copy_staged_row(&mut destination, &source, false);
        assert_eq!(destination, source);
        assert_eq!(rt_winit_window_present_argb_staged(i64::MAX, 1, 1), 0);
    }

    #[test]
    fn invalid_staging_descriptor_fails_without_allocation() {
        assert_eq!(rt_winit_window_staging_ptr(i64::MAX, i64::MAX, i64::MAX), 0);
        assert_eq!(rt_winit_window_staging_ptr(i64::MAX, -1, 1), 0);
        assert_eq!(rt_winit_window_stage_clear(i64::MAX, -1, 1, 0), 0);
        assert_eq!(rt_winit_window_present_staged(i64::MAX, 1, 1), 0);
    }

    #[test]
    fn bmp_writer_rejects_invalid_extent_before_pointer_access() {
        assert_eq!(rt_winit_save_pixels_bmp(1, -1, 1, 1, 1, 0, 0), 0);
        assert_eq!(rt_winit_save_pixels_bmp(1, 2, 2, 1, 3, 0, 0), 0);
    }

    #[test]
    fn buffer_free_and_readback_fail_closed() {
        let id = next_buffer_id();
        with_buffers(|buffers| {
            buffers.insert(
                id,
                PixelBuf {
                    width: 2,
                    height: 2,
                    pixels: vec![0; 4],
                },
            );
        });
        assert_eq!(rt_winit_buffer_get_pixels(id, 0, 0, 0, 0, 0, 0), 4);

        let mut undersized = [0u32; 3];
        assert_eq!(
            rt_winit_buffer_get_pixels(
                id,
                undersized.as_mut_ptr() as i64,
                undersized.len() as i64,
                0,
                0,
                0,
                0,
            ),
            -1
        );
        assert_eq!(rt_winit_buffer_free(id, 0, 0, 0, 0, 0, 0), 1);
        assert_eq!(rt_winit_buffer_free(id, 0, 0, 0, 0, 0, 0), 0);
        assert_eq!(rt_winit_buffer_get_pixels(id, 0, 0, 0, 0, 0, 0), -1);
    }

    #[test]
    fn csd_pack_unpack_and_resize_codes_fail_closed() {
        let packed = ((-12_i64 & 0xFFFF_FFFF) << 32) | (48_i64 & 0xFFFF_FFFF);
        assert_eq!(unpack_i32_pair(packed), (-12, 48));
        assert_eq!(unpack_i32_pair(((1280_i64) << 32) | 800_i64), (1280, 800));
        assert_eq!(resize_direction_from_code(0), None);
        assert_eq!(resize_direction_from_code(1), Some(ResizeDirection::North));
        assert_eq!(resize_direction_from_code(8), Some(ResizeDirection::SouthWest));
        assert_eq!(resize_direction_from_code(9), None);
        assert_eq!(spl_winit_window_set_decorations(i64::MAX, 0), 0);
        assert_eq!(spl_winit_window_drag(i64::MAX), 0);
        assert_eq!(spl_winit_window_drag_resize(i64::MAX, 7), 0);
        assert_eq!(spl_winit_window_drag_resize(i64::MAX, 99), 0);
        assert_eq!(spl_winit_window_set_minimized(i64::MAX, 1), 0);
        assert_eq!(spl_winit_window_set_maximized(i64::MAX, 1), 0);
        assert_eq!(spl_winit_window_is_maximized(i64::MAX), 0);
        assert_eq!(spl_winit_stage_blit_rect(0, 0, 10, 10, 0, 0, 5, 5, std::ptr::null()), 0);
    }

    #[test]
    fn packed_argb_redraw_retains_only_presented_rgb() {
        let mut frame = Vec::new();
        let (mut w, mut h) = (0, 0);
        let staging = [0xff123456, 0x80112233];
        commit_staged_rect(&mut frame, &mut w, &mut h, &staging, 2, 1, true, 0, 0, 2, 1);
        assert_eq!(frame, [0x123456, 0x112233]);
        let changed = [0xff000000, 0x40abcdef];
        commit_staged_rect(&mut frame, &mut w, &mut h, &changed, 2, 1, true, 1, 0, 2, 1);
        assert_eq!(frame, [0x123456, 0xabcdef]);
    }

    #[test]
    fn keyboard_shortcuts_do_not_commit_printable_text() {
        for modifiers in [MOD_CTRL, MOD_CTRL | MOD_SHIFT, MOD_META, MOD_META | MOD_ALT] {
            assert!(!keyboard_modifiers_allow_text(modifiers));
        }
        for modifiers in [0, MOD_SHIFT, MOD_ALT, MOD_CTRL | MOD_ALT] {
            assert!(keyboard_modifiers_allow_text(modifiers));
        }
    }

    #[test]
    fn committed_frame_retention_and_redraw_blit_preserve_last_commit() {
        let mut committed = Vec::new();
        let mut cw = 0u32;
        let mut ch = 0u32;
        let mut staging = vec![0xFF112233u32, 0xFF445566, 0xFF778899, 0xFFAABBCC];

        commit_staged_rect(&mut committed, &mut cw, &mut ch, &staging, 2, 2, false, 0, 0, 2, 2);
        assert_eq!((cw, ch), (2, 2));
        assert_eq!(committed, staging);

        // Mutating staging before present_staged must NOT leak uncommitted pixels
        // into the committed frame used by WindowEvent::RedrawRequested.
        staging.fill(0xFF000000);
        assert_eq!(committed[0], 0xFF112233);
        assert_eq!(committed[3], 0xFFAABBCC);

        // Committing a partial dirty rect updates only that subrect.
        staging[3] = 0xFFDEADBE;
        commit_staged_rect(&mut committed, &mut cw, &mut ch, &staging, 2, 2, false, 1, 1, 2, 2);
        assert_eq!(committed, vec![0xFF112233, 0xFF445566, 0xFF778899, 0xFFDEADBE]);

        // 1:1 redraw blit
        let mut out_1x = vec![0u32; 4];
        assert!(blit_committed_frame(&mut out_1x, 2, 2, &committed, 2, 2));
        assert_eq!(out_1x, committed);

        // 2x nearest-neighbor upscale redraw blit
        let mut out_2x = vec![0u32; 16];
        assert!(blit_committed_frame(&mut out_2x, 4, 4, &committed, 2, 2));
        assert_eq!(out_2x[0], 0xFF112233);
        assert_eq!(out_2x[3], 0xFF445566);
        assert_eq!(out_2x[12], 0xFF778899);
        assert_eq!(out_2x[15], 0xFFDEADBE);

        // Invalid or mismatched dimensions fail closed without panicking.
        let mut wrong = vec![0u32; 3];
        assert!(!blit_committed_frame(&mut wrong, 2, 2, &committed, 2, 2));
        assert!(!blit_committed_frame(&mut out_1x, 0, 2, &committed, 2, 2));
    }

    #[test]
    fn bulk_event_text_copy_and_ime_controls_contract() {
        let txt_ev = StoredEvent::Text {
            window_id: 1,
            text: "한글 Hello 😀".to_string(),
            origin_keycode: 0,
            origin_pressed: false,
        };
        let expected = "한글 Hello 😀".as_bytes();
        let mut buf = vec![0u8; expected.len()];
        assert_eq!(
            copy_stored_event_text(&txt_ev, buf.as_mut_ptr(), buf.len() as i64),
            expected.len() as i64
        );
        assert_eq!(buf.as_slice(), expected);

        let mut partial = [0u8; 6];
        assert_eq!(
            copy_stored_event_text(&txt_ev, partial.as_mut_ptr(), 6),
            6
        );
        assert_eq!(&partial, &expected[..6]);

        let preedit_ev = StoredEvent::ImePreedit {
            window_id: 1,
            text: "日本語".to_string(),
            cursor_start: 0,
            cursor_end: 9,
        };
        let mut jp = vec![0u8; 9];
        assert_eq!(copy_stored_event_text(&preedit_ev, jp.as_mut_ptr(), 9), 9);
        assert_eq!(jp.as_slice(), "日本語".as_bytes());

        let empty_ev = StoredEvent::ImePreedit {
            window_id: 1,
            text: String::new(),
            cursor_start: -1,
            cursor_end: -1,
        };
        assert_eq!(copy_stored_event_text(&empty_ev, std::ptr::null_mut(), 0), 0);
        assert_eq!(copy_stored_event_text(&txt_ev, std::ptr::null_mut(), 4), -1);
        assert_eq!(copy_stored_event_text(&txt_ev, buf.as_mut_ptr(), -1), -1);

        let non_text = StoredEvent::Close { window_id: 1 };
        assert_eq!(copy_stored_event_text(&non_text, buf.as_mut_ptr(), 4), -1);

        unsafe {
            assert_eq!(rt_winit_event_text_copy(i64::MAX, buf.as_mut_ptr(), 4), -1);
            assert_eq!(rt_winit_event_text_copy(1, std::ptr::null_mut(), 4), -1);
            assert_eq!(rt_winit_event_text_copy(1, buf.as_mut_ptr(), -1), -1);
        }

        assert_eq!(ime_purpose_from_code(0), Some(ImePurpose::Normal));
        assert_eq!(ime_purpose_from_code(1), Some(ImePurpose::Password));
        assert_eq!(ime_purpose_from_code(2), Some(ImePurpose::Terminal));
        assert_eq!(ime_purpose_from_code(-1), None);
        assert_eq!(ime_purpose_from_code(3), None);

        assert_eq!(rt_winit_window_set_ime_allowed(i64::MAX, 1), 0);
        assert_eq!(rt_winit_window_set_ime_cursor_area(i64::MAX, 0, 0), 0);
        assert_eq!(
            rt_winit_window_set_ime_cursor_area(1, 0, ((-1_i64 & 0xFFFF_FFFF) << 32) | 10),
            0
        );
        assert_eq!(rt_winit_window_set_ime_purpose(i64::MAX, 0), 0);
        assert_eq!(rt_winit_window_set_ime_purpose(1, 99), 0);
    }

    #[test]
    fn csd_env_defaults_to_auto_native_and_honors_explicit_flags() {
        assert!(!csd_enabled_from_value(None));
        assert!(!csd_enabled_from_value(Some("0")));
        assert!(!csd_enabled_from_value(Some("false")));
        assert!(!csd_enabled_from_value(Some("off")));
        assert!(csd_enabled_from_value(Some("1")));
        assert!(csd_enabled_from_value(Some("true")));
        assert!(csd_enabled_from_value(Some("on")));
    }

    #[test]
    fn buffer_age_repair_handles_ages_0_1_2_3_and_expired_history() {
        let mut history: VecDeque<(u32, u32, u32, u32)> = VecDeque::new();
        // Frame 1 presented rect (10, 10, 50, 50)
        history.push_back((10, 10, 50, 50));
        // Frame 2 presented rect (200, 100, 260, 140)
        history.push_back((200, 100, 260, 140));
        let cur = (300, 200, 340, 230);

        // Age 0 (fresh / unknown buffer) -> full repair
        assert_eq!(
            compute_buffer_age_repair_rect(cur, 0, &history, 800, 600),
            (0, 0, 800, 600)
        );
        // Age 1 (same backbuffer as last present) -> current damage only
        assert_eq!(
            compute_buffer_age_repair_rect(cur, 1, &history, 800, 600),
            cur
        );
        // Age 2 (double-buffered alternating) -> union cur + previous 1
        assert_eq!(
            compute_buffer_age_repair_rect(cur, 2, &history, 800, 600),
            (200, 100, 340, 230)
        );
        // Age 3 (triple-buffered) -> union cur + previous 2
        assert_eq!(
            compute_buffer_age_repair_rect(cur, 3, &history, 800, 600),
            (10, 10, 340, 230)
        );
        // Age 4 (> history.len() + 1, expired history) -> full repair
        assert_eq!(
            compute_buffer_age_repair_rect(cur, 4, &history, 800, 600),
            (0, 0, 800, 600)
        );
    }

    #[test]
    fn frame_mode_and_platform_capabilities_resolve_with_native_fallback() {
        // macOS (AppKit): supports Integrated titlebar + preserves scaled left traffic-light reservation
        let mac_auto_plain = query_surface_frame_capabilities(
            SURFACE_KIND_APPKIT,
            FrameMode::Auto,
            false,
            false,
            true,
            Option::None,
            2.0,
            Option::None,
        );
        assert!(mac_auto_plain.supports_integrated_titlebar);
        assert_eq!(mac_auto_plain.confirmed_frame_mode, FrameMode::Native);
        assert_eq!(mac_auto_plain.left_reserved_px, 160);
        assert_eq!(mac_auto_plain.right_reserved_px, 0);

        let mac_auto_controls = query_surface_frame_capabilities(
            SURFACE_KIND_APPKIT,
            FrameMode::Auto,
            true,
            false,
            true,
            Option::None,
            1.0,
            Some(84),
        );
        assert_eq!(mac_auto_controls.confirmed_frame_mode, FrameMode::Integrated);
        assert_eq!(mac_auto_controls.left_reserved_px, 84);

        // Windows (Win32): Integrated with controls, right caption reservation scaled
        let win_integrated = query_surface_frame_capabilities(
            SURFACE_KIND_WIN32,
            FrameMode::Auto,
            true,
            false,
            true,
            Option::None,
            1.5,
            Option::None,
        );
        assert_eq!(win_integrated.confirmed_frame_mode, FrameMode::Integrated);
        assert_eq!(win_integrated.right_reserved_px, 207);
        assert_eq!(win_integrated.left_reserved_px, 0);

        // X11: Integrated falls back cleanly to Native + client-space toolbar; EWMH supported
        let x11_fallback = query_surface_frame_capabilities(
            SURFACE_KIND_XLIB,
            FrameMode::Integrated,
            true,
            false,
            true,
            Option::None,
            1.0,
            Option::None,
        );
        assert!(!x11_fallback.supports_integrated_titlebar);
        assert!(x11_fallback.supports_ewmh_moveresize);
        assert_eq!(x11_fallback.confirmed_frame_mode, FrameMode::Native);

        // Wayland: SSD available -> Native; SSD absent -> requires CSD -> Client
        let wl_ssd = query_surface_frame_capabilities(
            SURFACE_KIND_WAYLAND,
            FrameMode::Auto,
            true,
            true,
            true,
            Option::None,
            1.0,
            Option::None,
        );
        assert!(wl_ssd.supports_xdg_decoration);
        assert!(!wl_ssd.requires_client_decorations);
        assert_eq!(wl_ssd.confirmed_frame_mode, FrameMode::Native);
        assert_eq!(
            negotiate_wayland_decoration(FrameMode::Auto, true, Option::None),
            WaylandDecorationIntent::ServerSide
        );

        let wl_csd = query_surface_frame_capabilities(
            SURFACE_KIND_WAYLAND,
            FrameMode::Auto,
            true,
            false,
            false,
            Option::None,
            1.0,
            Option::None,
        );
        assert!(wl_csd.requires_client_decorations);
        assert_eq!(wl_csd.confirmed_frame_mode, FrameMode::Client);
        assert_eq!(
            negotiate_wayland_decoration(FrameMode::Auto, false, Option::None),
            WaylandDecorationIntent::ClientSide
        );

        // Legacy SIMPLE_GUI_CSD=1 and =0 overrides on Auto
        assert_eq!(
            resolve_frame_mode(FrameMode::Auto, false, true, false, Some("1")),
            FrameMode::Client
        );
        assert_eq!(
            resolve_frame_mode(FrameMode::Auto, true, true, true, Some("0")),
            FrameMode::Native
        );
    }

    #[test]
    fn chrome_hit_map_enforces_precedence_and_zero_widget_drag_overlap() {
        // Deliberately supply a full-width drag caption rect (0..1000, 0..38) that
        // overlaps caption buttons, interactive widgets, and top resize edge to prove
        // ChromeHitMap carves out every blocker and guarantees ZERO overlap.
        let entries = [
            (TitleBarHitZone::Caption, ChromeHitRect::new(0, 0, 1000, 38)),
            (TitleBarHitZone::ResizeEdge(1), ChromeHitRect::new(8, 0, 984, 4)),
            (TitleBarHitZone::ResizeEdge(6), ChromeHitRect::new(0, 0, 8, 8)),
            (TitleBarHitZone::Minimize, ChromeHitRect::new(874, 2, 28, 24)),
            (TitleBarHitZone::Maximize, ChromeHitRect::new(910, 2, 28, 24)),
            (TitleBarHitZone::Close, ChromeHitRect::new(946, 2, 28, 24)),
            (TitleBarHitZone::InteractiveWidget, ChromeHitRect::new(16, 6, 240, 28)), // Tabs
            (TitleBarHitZone::InteractiveWidget, ChromeHitRect::new(264, 6, 224, 28)), // Search
            (TitleBarHitZone::InteractiveWidget, ChromeHitRect::new(496, 6, 48, 28)), // Disabled Share
        ];
        let map = ChromeHitMap::from_entries(7, FrameMode::Client, &entries);
        assert!(map.verify_zero_overlap());

        // 1. Caption buttons win even at py=3 inside top resize border band!
        assert_eq!(map.hit_test(950, 3), TitleBarHitZone::Close);
        assert_eq!(map.hit_test(915, 3), TitleBarHitZone::Maximize);
        assert_eq!(map.hit_test(880, 3), TitleBarHitZone::Minimize);

        // 2. Interactive (and disabled) header widgets win and NEVER report Caption
        assert_eq!(map.hit_test(100, 18), TitleBarHitZone::InteractiveWidget);
        assert_eq!(map.hit_test(320, 18), TitleBarHitZone::InteractiveWidget);
        assert_eq!(map.hit_test(510, 18), TitleBarHitZone::InteractiveWidget);

        // 3. Resize edges win outside caption buttons & widgets
        assert_eq!(map.hit_test(2, 2), TitleBarHitZone::ResizeEdge(6));
        assert_eq!(map.hit_test(600, 2), TitleBarHitZone::ResizeEdge(1));

        // 4. Blank titlebar space resolves to Caption drag
        assert_eq!(map.hit_test(650, 20), TitleBarHitZone::Caption);

        // 5. Below titlebar resolves to Client
        assert_eq!(map.hit_test(400, 120), TitleBarHitZone::Client);
    }

    #[test]
    fn win32_nchittest_wayland_and_x11_ewmh_intents_map_deterministically() {
        let entries = [
            (TitleBarHitZone::Caption, ChromeHitRect::new(0, 0, 800, 38)),
            (TitleBarHitZone::InteractiveWidget, ChromeHitRect::new(80, 6, 200, 26)),
            (TitleBarHitZone::ResizeEdge(7), ChromeHitRect::new(792, 592, 8, 8)),
            (TitleBarHitZone::Close, ChromeHitRect::new(756, 6, 32, 26)),
        ];
        let map = ChromeHitMap::from_entries(1, FrameMode::Integrated, &entries);

        // DwmDefWindowProc hit (e.g. Windows 11 Snap layout maximize button) takes top priority
        assert_eq!(
            resolve_win32_nchittest(Some(WIN32_HTMAXBUTTON), &map, 700, 12),
            WIN32_HTMAXBUTTON
        );
        // Header widget returns HTCLIENT so Simple receives click/IME rather than HTCAPTION drag
        assert_eq!(resolve_win32_nchittest(Option::None, &map, 120, 16), WIN32_HTCLIENT);
        // Empty titlebar returns HTCAPTION
        assert_eq!(resolve_win32_nchittest(Option::None, &map, 420, 16), WIN32_HTCAPTION);
        // Resize corner returns HTBOTTOMRIGHT
        assert_eq!(
            resolve_win32_nchittest(Option::None, &map, 796, 596),
            WIN32_HTBOTTOMRIGHT
        );
        assert_eq!(resolve_win32_nchittest(Option::None, &map, 760, 12), WIN32_HTCLOSE);

        // Wayland & X11 move/resize intents
        assert_eq!(
            host_move_resize_intent_for_zone(TitleBarHitZone::Caption),
            HostMoveResizeIntent::InteractiveMove
        );
        assert_eq!(
            host_move_resize_intent_for_zone(TitleBarHitZone::ResizeEdge(5)),
            HostMoveResizeIntent::InteractiveResize(ResizeDirection::NorthEast)
        );
        assert_eq!(
            host_move_resize_intent_for_zone(TitleBarHitZone::InteractiveWidget),
            HostMoveResizeIntent::None
        );
        assert_eq!(
            x11_ewmh_moveresize_direction(TitleBarHitZone::Caption),
            Some(X11_EWMH_MOVERESIZE_MOVE)
        );
        assert_eq!(
            x11_ewmh_moveresize_direction(TitleBarHitZone::ResizeEdge(6)),
            Some(X11_EWMH_MOVERESIZE_SIZE_TOPLEFT)
        );
        assert_eq!(
            x11_ewmh_moveresize_direction(TitleBarHitZone::InteractiveWidget),
            Option::None
        );
    }

    #[test]
    fn frame_capabilities_and_chrome_hit_ffi_fail_closed_on_invalid_inputs() {
        let mut out = [0_i32; 8];
        assert_eq!(
            spl_winit_query_frame_capabilities(0, 0, 0, out.as_mut_ptr() as i64, 8),
            0
        );
        assert_eq!(
            spl_winit_query_frame_capabilities(i64::MAX, 0, 0, out.as_mut_ptr() as i64, 8),
            0
        );
        assert_eq!(spl_winit_query_frame_capabilities(1, 0, 0, 0, 8), 0);
        assert_eq!(
            spl_winit_query_frame_capabilities(1, 0, 0, out.as_mut_ptr() as i64, 7),
            0
        );
        assert_eq!(
            spl_winit_query_frame_capabilities(1, 99, 0, out.as_mut_ptr() as i64, 8),
            0
        );
        assert_eq!(spl_winit_apply_frame_mode(i64::MAX, 0, 0), 0);
        assert_eq!(spl_winit_apply_frame_mode(1, 99, 0), 0);
        assert_eq!(spl_winit_set_chrome_hit_rects(0, 1, 1, 0, 0), 0);
        assert_eq!(spl_winit_set_chrome_hit_rects(1, 1, 1, 0, 1), 0);
        assert_eq!(
            spl_winit_set_chrome_hit_rects(1, 1, 1, out.as_ptr() as i64, 1000),
            0
        );
        assert_eq!(spl_winit_hit_test_chrome(0, 10, 10), -1);
        assert_eq!(spl_winit_hit_test_chrome(i64::MAX, 10, 10), -1);
    }
}

mod clipboard;
mod open_files;
