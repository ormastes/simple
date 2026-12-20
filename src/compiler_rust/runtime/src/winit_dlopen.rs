//! Rust runtime lazy `dlopen` parity bridge for the `rt_winit_*` C-ABI family.
//!
//! Mirrors `src/runtime/runtime_winit_dlopen.h` symbol-for-symbol so both the
//! Rust runtime lane (`simple-runtime` / `libsimple_native_all`) and the C
//! runtime lane (`runtime_native.c`) expose the exact same 48 `rt_winit_*`
//! exports, resolving `build/sffi/libspl_winit.{dylib,so,dll}` (or
//! `$SIMPLE_SPL_WINIT_PATH`) lazily on first call and failing closed with
//! canonical disjoint sentinels when absent.

use std::ffi::CString;
#[cfg(unix)]
use std::fs::OpenOptions;
#[cfg(target_os = "linux")]
use std::os::fd::AsRawFd;
#[cfg(unix)]
use std::os::raw::{c_char, c_void};
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::sync::OnceLock;

use crate::value::heap::HeapObjectType;
use crate::value::RuntimeValue;
use crate::{rt_string_data, rt_string_len};

#[cfg(unix)]
unsafe extern "C" {
    fn dlopen(filename: *const c_char, flag: i32) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> i32;
}

type FnI64_0 = unsafe extern "C" fn() -> i64;
type FnI64_1 = unsafe extern "C" fn(i64) -> i64;
type FnI64_2 = unsafe extern "C" fn(i64, i64) -> i64;
type FnI64_3 = unsafe extern "C" fn(i64, i64, i64) -> i64;
type FnI64_4 = unsafe extern "C" fn(i64, i64, i64, i64) -> i64;
type FnI64_6 = unsafe extern "C" fn(i64, i64, i64, i64, i64, i64) -> i64;
type FnBool1 = unsafe extern "C" fn(i64) -> bool;

struct WinitApi {
    event_loop_new: FnI64_0,
    event_loop_poll_events: FnI64_2,
    window_poll_event: Option<FnI64_2>,
    event_loop_wait_events: FnI64_2,
    event_loop_window_count: Option<FnI64_1>,
    event_loop_free: FnBool1,
    window_new: FnI64_4,
    window_staging_ptr: FnI64_3,
    window_stage_clear: Option<FnI64_4>,
    window_stage_blit_rect: Option<FnI64_6>,
    window_stage_fill_rect: Option<FnI64_6>,
    window_present_staged: FnI64_3,
    window_free: FnBool1,
    window_position_x: FnI64_1,
    window_position_y: FnI64_1,
    window_set_position: FnI64_3,
    window_set_fullscreen: FnI64_2,
    window_is_fullscreen: FnI64_1,
    window_set_decorations: Option<FnI64_2>,
    window_drag: Option<FnI64_1>,
    window_drag_resize: Option<FnI64_2>,
    window_set_minimized: Option<FnI64_2>,
    window_set_maximized: Option<FnI64_2>,
    window_is_maximized: Option<FnI64_1>,
    window_inner_width: FnI64_1,
    window_inner_height: FnI64_1,
    window_surface_kind: FnI64_1,
    window_surface_display: FnI64_1,
    window_surface_window: FnI64_1,
    window_scale_factor_milli: FnI64_1,
    event_get_type: FnI64_1,
    event_get_window_id: Option<FnI64_1>,
    event_window_x: FnI64_1,
    event_window_y: FnI64_1,
    event_key_scancode: FnI64_1,
    event_key_keycode: FnI64_1,
    event_key_pressed: FnI64_1,
    event_key_packed: Option<FnI64_1>,
    event_key_shifted: FnI64_1,
    event_text_len: FnI64_1,
    event_text_byte: FnI64_2,
    event_mouse_button: FnI64_1,
    event_mouse_pressed: FnI64_1,
    event_mouse_x_milli: FnI64_1,
    event_mouse_y_milli: FnI64_1,
    event_wheel_x_milli: FnI64_1,
    event_wheel_y_milli: FnI64_1,
    event_free: FnBool1,
}

static API: OnceLock<Option<WinitApi>> = OnceLock::new();

fn candidate_paths() -> (Vec<String>, bool) {
    if let Ok(override_path) = std::env::var("SIMPLE_SPL_WINIT_PATH") {
        if !override_path.is_empty() {
            return (vec![override_path], true);
        }
    }
    let mut out = Vec::new();
    if let Ok(project_root) = std::env::var("SIMPLE_PROJECT_ROOT") {
        if !project_root.is_empty() {
            out.push(format!("{project_root}/build/sffi/libspl_winit.dylib"));
            out.push(format!("{project_root}/build/sffi/libspl_winit.so"));
            out.push(format!("{project_root}/build/sffi/libspl_winit.dll"));
            out.push(format!("{project_root}/build/sffi/spl_winit.dll"));
        }
    }
    out.push("build/sffi/libspl_winit.dylib".to_string());
    out.push("build/sffi/libspl_winit.so".to_string());
    out.push("build/sffi/libspl_winit.dll".to_string());
    out.push("build/sffi/spl_winit.dll".to_string());
    (out, false)
}

#[cfg(unix)]
fn sym_addr(handle: *mut c_void, name: &str) -> Option<usize> {
    let csym = CString::new(name).ok()?;
    let ptr = unsafe { dlsym(handle, csym.as_ptr()) };
    if ptr.is_null() {
        None
    } else {
        Some(ptr as usize)
    }
}

#[cfg(unix)]
unsafe fn cast_fn<T: Copy>(addr: usize) -> T {
    std::mem::transmute_copy(&addr)
}

#[cfg(unix)]
fn try_load_candidate(path: &str) -> Option<WinitApi> {
    if path.is_empty() {
        return None;
    }
    #[cfg(not(target_os = "linux"))]
    let load_path = if path.contains('/') {
        path.to_string()
    } else {
        format!("./{path}")
    };
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
        .open(path)
        .ok()?;
    let meta = file.metadata().ok()?;
    if !meta.is_file() {
        return None;
    }
    #[cfg(target_os = "linux")]
    let load_path = format!("/proc/self/fd/{}", file.as_raw_fd());

    let cpath = CString::new(load_path).ok()?;
    let handle = unsafe { dlopen(cpath.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
    drop(file);
    if handle.is_null() {
        return None;
    }

    let build = (|| -> Option<WinitApi> {
        Some(unsafe {
            WinitApi {
                event_loop_new: cast_fn(sym_addr(handle, "rt_winit_event_loop_new")?),
                event_loop_poll_events: cast_fn(sym_addr(handle, "rt_winit_event_loop_poll_events")?),
                window_poll_event: sym_addr(handle, "rt_winit_window_poll_event").map(|a| cast_fn(a)),
                event_loop_wait_events: cast_fn(sym_addr(handle, "rt_winit_event_loop_wait_events")?),
                event_loop_window_count: sym_addr(handle, "rt_winit_event_loop_window_count").map(|a| cast_fn(a)),
                event_loop_free: cast_fn(sym_addr(handle, "rt_winit_event_loop_free")?),
                window_new: cast_fn(sym_addr(handle, "rt_winit_window_new")?),
                window_staging_ptr: cast_fn(sym_addr(handle, "rt_winit_window_staging_ptr")?),
                window_stage_clear: sym_addr(handle, "rt_winit_window_stage_clear").map(|a| cast_fn(a)),
                window_stage_blit_rect: sym_addr(handle, "rt_winit_window_stage_blit_rect").map(|a| cast_fn(a)),
                window_stage_fill_rect: sym_addr(handle, "rt_winit_window_stage_fill_rect").map(|a| cast_fn(a)),
                window_present_staged: cast_fn(sym_addr(handle, "rt_winit_window_present_staged")?),
                window_free: cast_fn(sym_addr(handle, "rt_winit_window_free")?),
                window_position_x: cast_fn(sym_addr(handle, "rt_winit_window_position_x")?),
                window_position_y: cast_fn(sym_addr(handle, "rt_winit_window_position_y")?),
                window_set_position: cast_fn(sym_addr(handle, "rt_winit_window_set_position")?),
                window_set_fullscreen: cast_fn(sym_addr(handle, "rt_winit_window_set_fullscreen")?),
                window_is_fullscreen: cast_fn(sym_addr(handle, "rt_winit_window_is_fullscreen")?),
                window_set_decorations: sym_addr(handle, "rt_winit_window_set_decorations").map(|a| cast_fn(a)),
                window_drag: sym_addr(handle, "rt_winit_window_drag").map(|a| cast_fn(a)),
                window_drag_resize: sym_addr(handle, "rt_winit_window_drag_resize").map(|a| cast_fn(a)),
                window_set_minimized: sym_addr(handle, "rt_winit_window_set_minimized").map(|a| cast_fn(a)),
                window_set_maximized: sym_addr(handle, "rt_winit_window_set_maximized").map(|a| cast_fn(a)),
                window_is_maximized: sym_addr(handle, "rt_winit_window_is_maximized").map(|a| cast_fn(a)),
                window_inner_width: cast_fn(sym_addr(handle, "rt_winit_window_inner_width")?),
                window_inner_height: cast_fn(sym_addr(handle, "rt_winit_window_inner_height")?),
                window_surface_kind: cast_fn(sym_addr(handle, "rt_winit_window_surface_kind")?),
                window_surface_display: cast_fn(sym_addr(handle, "rt_winit_window_surface_display")?),
                window_surface_window: cast_fn(sym_addr(handle, "rt_winit_window_surface_window")?),
                window_scale_factor_milli: cast_fn(sym_addr(handle, "rt_winit_window_scale_factor_milli")?),
                event_get_type: cast_fn(sym_addr(handle, "rt_winit_event_get_type")?),
                event_get_window_id: sym_addr(handle, "rt_winit_event_get_window_id").map(|a| cast_fn(a)),
                event_window_x: cast_fn(sym_addr(handle, "rt_winit_event_window_x")?),
                event_window_y: cast_fn(sym_addr(handle, "rt_winit_event_window_y")?),
                event_key_scancode: cast_fn(sym_addr(handle, "rt_winit_event_key_scancode")?),
                event_key_keycode: cast_fn(sym_addr(handle, "rt_winit_event_key_keycode")?),
                event_key_pressed: cast_fn(sym_addr(handle, "rt_winit_event_key_pressed")?),
                event_key_packed: sym_addr(handle, "rt_winit_event_key_packed").map(|a| cast_fn(a)),
                event_key_shifted: cast_fn(sym_addr(handle, "rt_winit_event_key_shifted")?),
                event_text_len: cast_fn(sym_addr(handle, "rt_winit_event_text_len")?),
                event_text_byte: cast_fn(sym_addr(handle, "rt_winit_event_text_byte")?),
                event_mouse_button: cast_fn(sym_addr(handle, "rt_winit_event_mouse_button")?),
                event_mouse_pressed: cast_fn(sym_addr(handle, "rt_winit_event_mouse_pressed")?),
                event_mouse_x_milli: cast_fn(sym_addr(handle, "rt_winit_event_mouse_x_milli")?),
                event_mouse_y_milli: cast_fn(sym_addr(handle, "rt_winit_event_mouse_y_milli")?),
                event_wheel_x_milli: cast_fn(sym_addr(handle, "rt_winit_event_wheel_x_milli")?),
                event_wheel_y_milli: cast_fn(sym_addr(handle, "rt_winit_event_wheel_y_milli")?),
                event_free: cast_fn(sym_addr(handle, "rt_winit_event_free")?),
            }
        })
    })();

    if build.is_none() {
        unsafe {
            let _ = dlclose(handle);
        }
    }
    build
}

#[cfg(not(unix))]
fn try_load_candidate(_path: &str) -> Option<WinitApi> {
    None
}

fn resolve_api() -> Option<WinitApi> {
    if std::env::var("SIMPLE_SPL_WINIT_REQUIRE_SIGNATURE").is_ok_and(|v| v == "1")
        || std::env::var("SIMPLE_SPL_WINIT_ED25519_PUBKEY").is_ok_and(|v| !v.is_empty())
    {
        return None;
    }
    let (paths, explicit_only) = candidate_paths();
    for path in paths {
        if Path::new(&path).exists() {
            if let Some(api) = try_load_candidate(&path) {
                return Some(api);
            }
        }
        if explicit_only {
            return None;
        }
    }
    None
}

fn api() -> Option<&'static WinitApi> {
    API.get_or_init(resolve_api).as_ref()
}

fn owned_title_cstr(value: RuntimeValue) -> Option<CString> {
    if value.heap_type() != Some(HeapObjectType::String) {
        return None;
    }
    let length = rt_string_len(value);
    let data = rt_string_data(value);
    if length < 0 || (length != 0 && data.is_null()) {
        return None;
    }
    let bytes = if length == 0 {
        &[]
    } else {
        unsafe { std::slice::from_raw_parts(data, usize::try_from(length).ok()?) }
    };
    CString::new(bytes).ok()
}

#[no_mangle]
pub extern "C" fn rt_winit_event_loop_new() -> i64 {
    api().map_or(0, |a| unsafe { (a.event_loop_new)() })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_loop_poll_events(el: i64, max: i64) -> i64 {
    api().map_or(-1, |a| unsafe { (a.event_loop_poll_events)(el, max) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_poll_event(win: i64, max: i64) -> i64 {
    api().and_then(|a| a.window_poll_event).map_or(-1, |f| unsafe { f(win, max) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_loop_wait_events(el: i64, timeout_ms: i64) -> i64 {
    api().map_or(-1, |a| unsafe { (a.event_loop_wait_events)(el, timeout_ms) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_loop_window_count(el: i64) -> i64 {
    api().and_then(|a| a.event_loop_window_count).map_or(-1, |f| unsafe { f(el) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_loop_free(el: i64) -> bool {
    api().is_some_and(|a| unsafe { (a.event_loop_free)(el) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_new(el: i64, w: i64, h: i64, title: RuntimeValue) -> i64 {
    let Some(a) = api() else { return 0 };
    let Some(cstr) = owned_title_cstr(title) else { return 0 };
    unsafe { (a.window_new)(el, w, h, cstr.as_ptr() as usize as i64) }
}

#[no_mangle]
pub extern "C" fn rt_winit_window_staging_ptr(win: i64, w: i64, h: i64) -> i64 {
    api().map_or(0, |a| unsafe { (a.window_staging_ptr)(win, w, h) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_stage_clear(win: i64, w: i64, h: i64, color: i64) -> i64 {
    api().and_then(|a| a.window_stage_clear).map_or(0, |f| unsafe { f(win, w, h, color) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_stage_blit_rect(window_id: i64, dst_xy_packed: i64, src_wh_packed: i64, rect_xy_packed: i64, rect_wh_packed: i64, pixels_ptr: i64) -> i64 {
    api().and_then(|a| a.window_stage_blit_rect).map_or(0, |f| unsafe { f(window_id, dst_xy_packed, src_wh_packed, rect_xy_packed, rect_wh_packed, pixels_ptr) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_stage_fill_rect(win: i64, x: i64, y: i64, w: i64, h: i64, color: i64) -> i64 {
    api().and_then(|a| a.window_stage_fill_rect).map_or(0, |f| unsafe { f(win, x, y, w, h, color) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_present_staged(win: i64, w: i64, h: i64) -> i64 {
    api().map_or(0, |a| unsafe { (a.window_present_staged)(win, w, h) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_free(win: i64) -> bool {
    api().is_some_and(|a| unsafe { (a.window_free)(win) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_position_x(win: i64) -> i64 {
    api().map_or(i64::MIN, |a| unsafe { (a.window_position_x)(win) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_position_y(win: i64) -> i64 {
    api().map_or(i64::MIN, |a| unsafe { (a.window_position_y)(win) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_set_position(win: i64, x: i64, y: i64) -> i64 {
    api().map_or(0, |a| unsafe { (a.window_set_position)(win, x, y) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_set_fullscreen(win: i64, on: bool) -> bool {
    api().is_some_and(|a| unsafe { (a.window_set_fullscreen)(win, i64::from(on)) != 0 })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_is_fullscreen(win: i64) -> bool {
    api().is_some_and(|a| unsafe { (a.window_is_fullscreen)(win) != 0 })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_set_decorations(window_id: i64, decorated: i64) -> i64 {
    api().and_then(|a| a.window_set_decorations).map_or(0, |f| unsafe { f(window_id, decorated) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_drag(window_id: i64) -> i64 {
    api().and_then(|a| a.window_drag).map_or(0, |f| unsafe { f(window_id) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_drag_resize(window_id: i64, dir_code: i64) -> i64 {
    api().and_then(|a| a.window_drag_resize).map_or(0, |f| unsafe { f(window_id, dir_code) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_set_minimized(window_id: i64, minimized: i64) -> i64 {
    api().and_then(|a| a.window_set_minimized).map_or(0, |f| unsafe { f(window_id, minimized) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_set_maximized(window_id: i64, maximized: i64) -> i64 {
    api().and_then(|a| a.window_set_maximized).map_or(0, |f| unsafe { f(window_id, maximized) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_is_maximized(window_id: i64) -> i64 {
    api().and_then(|a| a.window_is_maximized).map_or(0, |f| unsafe { f(window_id) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_inner_width(win: i64) -> i64 {
    api().map_or(-1, |a| unsafe { (a.window_inner_width)(win) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_inner_height(win: i64) -> i64 {
    api().map_or(-1, |a| unsafe { (a.window_inner_height)(win) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_surface_kind(win: i64) -> i64 {
    api().map_or(0, |a| unsafe { (a.window_surface_kind)(win) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_surface_display(win: i64) -> i64 {
    api().map_or(0, |a| unsafe { (a.window_surface_display)(win) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_surface_window(win: i64) -> i64 {
    api().map_or(0, |a| unsafe { (a.window_surface_window)(win) })
}

#[no_mangle]
pub extern "C" fn rt_winit_window_scale_factor_milli(win: i64) -> i64 {
    api().map_or(-1, |a| unsafe { (a.window_scale_factor_milli)(win) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_get_type(ev: i64) -> i64 {
    api().map_or(-1, |a| unsafe { (a.event_get_type)(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_get_window_id(ev: i64) -> i64 {
    api().and_then(|a| a.event_get_window_id).map_or(0, |f| unsafe { f(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_window_x(ev: i64) -> i64 {
    api().map_or(i64::MIN, |a| unsafe { (a.event_window_x)(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_window_y(ev: i64) -> i64 {
    api().map_or(i64::MIN, |a| unsafe { (a.event_window_y)(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_key_scancode(ev: i64) -> i64 {
    api().map_or(-1, |a| unsafe { (a.event_key_scancode)(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_key_keycode(ev: i64) -> i64 {
    api().map_or(-1, |a| unsafe { (a.event_key_keycode)(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_key_pressed(ev: i64) -> i64 {
    api().map_or(-1, |a| unsafe { (a.event_key_pressed)(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_key_packed(ev: i64) -> i64 {
    api().and_then(|a| a.event_key_packed).map_or(-1, |f| unsafe { f(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_key_shifted(ev: i64) -> i64 {
    api().map_or(-1, |a| unsafe { (a.event_key_shifted)(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_text_len(ev: i64) -> i64 {
    api().map_or(-1, |a| unsafe { (a.event_text_len)(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_text_byte(ev: i64, index: i64) -> i64 {
    api().map_or(-1, |a| unsafe { (a.event_text_byte)(ev, index) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_mouse_button(ev: i64) -> i64 {
    api().map_or(-1, |a| unsafe { (a.event_mouse_button)(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_mouse_pressed(ev: i64) -> i64 {
    api().map_or(-1, |a| unsafe { (a.event_mouse_pressed)(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_mouse_x_milli(ev: i64) -> i64 {
    api().map_or(i64::MIN, |a| unsafe { (a.event_mouse_x_milli)(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_mouse_y_milli(ev: i64) -> i64 {
    api().map_or(i64::MIN, |a| unsafe { (a.event_mouse_y_milli)(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_wheel_x_milli(ev: i64) -> i64 {
    api().map_or(i64::MIN, |a| unsafe { (a.event_wheel_x_milli)(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_wheel_y_milli(ev: i64) -> i64 {
    api().map_or(i64::MIN, |a| unsafe { (a.event_wheel_y_milli)(ev) })
}

#[no_mangle]
pub extern "C" fn rt_winit_event_free(ev: i64) -> bool {
    api().is_some_and(|a| unsafe { (a.event_free)(ev) })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rt_string_new;

    #[test]
    fn title_cstr_rejects_embedded_nul_and_non_strings() {
        let ok = rt_string_new(b"Simple Winit".as_ptr(), 12);
        assert_eq!(owned_title_cstr(ok).unwrap().to_bytes(), b"Simple Winit");

        let bad = rt_string_new(b"bad\0title".as_ptr(), 9);
        assert!(owned_title_cstr(bad).is_none());

        assert!(owned_title_cstr(RuntimeValue::from_int(42)).is_none());
    }
}
