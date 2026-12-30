//! Cross-platform OS clipboard read/write for `spl_winit`.
//!
//! Exports:
//!   * `rt_winit_clipboard_write_utf8(win, ptr, len) -> i64` (1 on success, <= 0 on failure)
//!   * `rt_winit_clipboard_read_utf8(win, dst, cap) -> i64` (bytes written >= 0, or < 0 on error)
//!   * Linux X11 async requestor (`rt_winit_clipboard_v1` / `rt_winit_clipboard_take_v1`),
//!     retained for backwards compatibility with the cap raised to 64 KiB.

#[cfg(target_os = "linux")]
mod stream;

use super::PUMP;

pub(crate) const LIMIT: usize = 65536;
#[cfg(target_os = "linux")]
const PENDING: i64 = -1;
const STALE: i64 = -2;
const FAILED: i64 = -3;
#[cfg(target_os = "linux")]
const EXPIRED: i64 = -4;
const TOO_LARGE: i64 = -5;

fn validate_window_handle(win: i64) -> Result<(), i64> {
    if win < 0 {
        return Err(STALE);
    }
    if win == 0 {
        return Ok(());
    }
    let exists = PUMP.with(|cell| {
        cell.borrow()
            .as_ref()
            .is_some_and(|ps| ps.inner.windows.contains_key(&win))
    });
    if exists {
        Ok(())
    } else {
        Err(STALE)
    }
}

/// Write UTF-8 text (up to 64 KiB) to the OS clipboard.
/// Returns `1` on success, or a negative error code on failure
/// (`STALE = -2`, `FAILED = -3`, `TOO_LARGE = -5`).
///
/// # Safety
/// When `len > 0`, `ptr` must point to `len` readable bytes for the duration of the call.
#[no_mangle]
pub unsafe extern "C" fn rt_winit_clipboard_write_utf8(
    win: i64,
    ptr: *const u8,
    len: i64,
) -> i64 {
    if let Err(code) = validate_window_handle(win) {
        return code;
    }
    if len < 0 {
        return FAILED;
    }
    let n = len as usize;
    if n > LIMIT {
        return TOO_LARGE;
    }
    if n > 0 && ptr.is_null() {
        return FAILED;
    }
    let slice = if n == 0 {
        &[]
    } else {
        unsafe { std::slice::from_raw_parts(ptr, n) }
    };
    let Ok(text) = std::str::from_utf8(slice) else {
        return FAILED;
    };
    platform_write_utf8(win, text)
}

/// Read UTF-8 text (up to 64 KiB) from the OS clipboard into `dst`.
/// Returns bytes written (`>= 0`) on success, or a negative error code on failure
/// (`STALE = -2`, `FAILED = -3`, `EXPIRED = -4`, `TOO_LARGE = -5`).
///
/// # Safety
/// When `cap > 0`, `dst` must point to `cap` writable bytes for the duration of the call.
#[no_mangle]
pub unsafe extern "C" fn rt_winit_clipboard_read_utf8(
    win: i64,
    dst: *mut u8,
    cap: i64,
) -> i64 {
    if let Err(code) = validate_window_handle(win) {
        return code;
    }
    if cap < 0 {
        return FAILED;
    }
    let cap_usize = (cap as usize).min(LIMIT);
    if cap_usize > 0 && dst.is_null() {
        return FAILED;
    }
    let bytes = match platform_read_utf8(win) {
        Ok(b) => b,
        Err(code) => return code,
    };
    if bytes.len() > LIMIT || bytes.len() > cap_usize {
        return TOO_LARGE;
    }
    if !bytes.is_empty() {
        if dst.is_null() {
            return FAILED;
        }
        unsafe {
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, bytes.len());
        }
    }
    bytes.len() as i64
}

// ============================================================================
// macOS backend: NSPasteboard::generalPasteboard() + NSPasteboardTypeString
// ============================================================================
#[cfg(target_os = "macos")]
fn platform_write_utf8(_win: i64, text: &str) -> i64 {
    use objc2::rc::autoreleasepool;
    use objc2_app_kit::{NSPasteboard, NSPasteboardTypeString};
    use objc2_foundation::NSString;

    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        autoreleasepool(|_| unsafe {
            let pb = NSPasteboard::generalPasteboard();
            let _ = pb.clearContents();
            let ns_str = NSString::from_str(text);
            if pb.setString_forType(&ns_str, NSPasteboardTypeString) {
                1
            } else {
                FAILED
            }
        })
    }));
    res.unwrap_or(FAILED)
}

#[cfg(target_os = "macos")]
fn platform_read_utf8(_win: i64) -> Result<Vec<u8>, i64> {
    use objc2::rc::autoreleasepool;
    use objc2_app_kit::{NSPasteboard, NSPasteboardTypeString};

    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        autoreleasepool(|_| unsafe {
            let pb = NSPasteboard::generalPasteboard();
            match pb.stringForType(NSPasteboardTypeString) {
                Some(ns_str) => {
                    let bytes = ns_str.to_string().into_bytes();
                    if bytes.len() > LIMIT {
                        Err(TOO_LARGE)
                    } else {
                        Ok(bytes)
                    }
                }
                None => Ok(Vec::new()),
            }
        })
    }));
    match res {
        Ok(inner) => inner,
        Err(_) => Err(FAILED),
    }
}

// ============================================================================
// Windows backend: Win32 OpenClipboard / CF_UNICODETEXT (UTF-16LE)
// ============================================================================
#[cfg(target_os = "windows")]
mod win32_clip {
    use super::{FAILED, LIMIT, PUMP, TOO_LARGE};
    use raw_window_handle::{HasWindowHandle, RawWindowHandle};
    use std::ffi::c_void;

    const CF_UNICODETEXT: u32 = 13;
    const GMEM_MOVEABLE: u32 = 0x0002;

    #[link(name = "user32")]
    extern "system" {
        fn OpenClipboard(hwnd: *mut c_void) -> i32;
        fn EmptyClipboard() -> i32;
        fn SetClipboardData(format: u32, hmem: *mut c_void) -> *mut c_void;
        fn GetClipboardData(format: u32) -> *mut c_void;
        fn CloseClipboard() -> i32;
    }

    #[link(name = "kernel32")]
    extern "system" {
        fn GlobalAlloc(flags: u32, bytes: usize) -> *mut c_void;
        fn GlobalLock(hmem: *mut c_void) -> *mut c_void;
        fn GlobalUnlock(hmem: *mut c_void) -> i32;
        fn GlobalFree(hmem: *mut c_void) -> *mut c_void;
        fn GlobalSize(hmem: *mut c_void) -> usize;
    }

    struct ClipboardGuard;
    impl Drop for ClipboardGuard {
        fn drop(&mut self) {
            unsafe {
                CloseClipboard();
            }
        }
    }

    struct GlobalLockGuard(*mut c_void);
    impl Drop for GlobalLockGuard {
        fn drop(&mut self) {
            unsafe {
                GlobalUnlock(self.0);
            }
        }
    }

    fn window_hwnd(win: i64) -> *mut c_void {
        if win <= 0 {
            return std::ptr::null_mut();
        }
        PUMP.with(|cell| {
            let borrow = cell.borrow();
            let Some(slot) = borrow.as_ref().and_then(|ps| ps.inner.windows.get(&win)) else {
                return std::ptr::null_mut();
            };
            match slot.window.window_handle().map(|h| h.as_raw()) {
                Ok(RawWindowHandle::Win32(h)) => h.hwnd.get() as usize as *mut c_void,
                _ => std::ptr::null_mut(),
            }
        })
    }

    pub(super) fn write_utf8(win: i64, text: &str) -> i64 {
        let hwnd = window_hwnd(win);
        let wide: Vec<u16> = text.encode_utf16().chain(std::iter::once(0)).collect();
        let Some(byte_len) = wide.len().checked_mul(std::mem::size_of::<u16>()) else {
            return FAILED;
        };
        unsafe {
            if OpenClipboard(hwnd) == 0 {
                return FAILED;
            }
            let _clip = ClipboardGuard;
            if EmptyClipboard() == 0 {
                return FAILED;
            }
            let hmem = GlobalAlloc(GMEM_MOVEABLE, byte_len);
            if hmem.is_null() {
                return FAILED;
            }
            let ptr = GlobalLock(hmem) as *mut u16;
            if ptr.is_null() {
                GlobalFree(hmem);
                return FAILED;
            }
            std::ptr::copy_nonoverlapping(wide.as_ptr(), ptr, wide.len());
            GlobalUnlock(hmem);
            if SetClipboardData(CF_UNICODETEXT, hmem).is_null() {
                GlobalFree(hmem);
                return FAILED;
            }
            1
        }
    }

    pub(super) fn read_utf8(win: i64) -> Result<Vec<u8>, i64> {
        let hwnd = window_hwnd(win);
        unsafe {
            if OpenClipboard(hwnd) == 0 {
                return Err(FAILED);
            }
            let _clip = ClipboardGuard;
            let hdata = GetClipboardData(CF_UNICODETEXT);
            if hdata.is_null() {
                return Ok(Vec::new());
            }
            let byte_size = GlobalSize(hdata);
            if byte_size < 2 {
                return Ok(Vec::new());
            }
            let ptr = GlobalLock(hdata) as *const u16;
            if ptr.is_null() {
                return Err(FAILED);
            }
            let _lock = GlobalLockGuard(hdata);
            let max_u16s = (byte_size / 2).min(LIMIT + 2);
            let slice = std::slice::from_raw_parts(ptr, max_u16s);
            let nul_pos = slice.iter().position(|&c| c == 0).unwrap_or(slice.len());
            let decoded = String::from_utf16_lossy(&slice[..nul_pos]);
            let bytes = decoded.into_bytes();
            if bytes.len() > LIMIT {
                return Err(TOO_LARGE);
            }
            Ok(bytes)
        }
    }
}

#[cfg(target_os = "windows")]
fn platform_write_utf8(win: i64, text: &str) -> i64 {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        win32_clip::write_utf8(win, text)
    }))
    .unwrap_or(FAILED)
}

#[cfg(target_os = "windows")]
fn platform_read_utf8(win: i64) -> Result<Vec<u8>, i64> {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        win32_clip::read_utf8(win)
    })) {
        Ok(res) => res,
        Err(_) => Err(FAILED),
    }
}

// ============================================================================
// Linux backend: X11 selection requestor (64 KiB) + bounded selection owner
// ============================================================================
#[cfg(target_os = "linux")]
mod linux_clip {
    use super::{stream, EXPIRED, FAILED, LIMIT, PENDING, STALE, TOO_LARGE};
    use crate::{next_native_id, rt_winit_window_surface_kind, PUMP, SURFACE_KIND_XLIB};
    use std::sync::{
        atomic::{AtomicU64, AtomicUsize, Ordering},
        mpsc::{self, Receiver, TryRecvError},
    };
    use std::time::{Duration, Instant};
    use x11rb::{
        connection::Connection,
        protocol::{xproto::*, Event},
        wrapper::ConnectionExt as _,
        CURRENT_TIME, NONE,
    };
    use x11rb_protocol::parse_display::ParsedDisplay;

    pub(super) const TIMEOUT: Duration = Duration::from_millis(1500);
    type Reply = Result<Vec<u8>, i64>;

    pub(super) static ACTIVE: AtomicUsize = AtomicUsize::new(0);
    static OWNER_GEN: AtomicU64 = AtomicU64::new(0);

    struct Permit;
    impl Drop for Permit {
        fn drop(&mut self) {
            ACTIVE.fetch_sub(1, Ordering::Relaxed);
        }
    }

    pub(crate) struct Read {
        pub(super) id: i64,
        pub(super) until: Instant,
        pub(super) receiver: Receiver<Reply>,
        pub(super) ready: Option<Vec<u8>>,
    }

    pub(super) fn selection(display: ParsedDisplay, until: Instant) -> Reply {
        let (conn, screen) = stream::connection(display, until).ok_or(FAILED)?;
        let root = conn.setup().roots[screen].root;
        let window = conn.generate_id().map_err(|_| FAILED)?;
        conn.create_window(
            0,
            window,
            root,
            0,
            0,
            1,
            1,
            0,
            WindowClass::INPUT_ONLY,
            0,
            &CreateWindowAux::new(),
        )
        .map_err(|_| FAILED)?
        .check()
        .map_err(|_| FAILED)?;
        let atom = |name: &[u8]| {
            conn.intern_atom(false, name)
                .map_err(|_| FAILED)?
                .reply()
                .map(|reply| reply.atom)
                .map_err(|_| FAILED)
        };
        let clipboard = atom(b"CLIPBOARD")?;
        let utf8 = atom(b"UTF8_STRING")?;
        let property = atom(b"_SIMPLE_PASTE")?;
        conn.convert_selection(window, clipboard, utf8, property, CURRENT_TIME)
            .map_err(|_| FAILED)?;
        conn.flush().map_err(|_| FAILED)?;
        while Instant::now() < until {
            match conn.poll_for_event().map_err(|_| FAILED)? {
                Some(Event::SelectionNotify(ev))
                    if ev.requestor == window && ev.selection == clipboard && ev.target == utf8 =>
                {
                    if ev.property == NONE || ev.property != property {
                        return Err(FAILED);
                    }
                    // Read at most LIMIT bytes. Reject INCR and partial properties.
                    let value = conn
                        .get_property(true, window, property, AtomEnum::ANY, 0, (LIMIT / 4) as u32)
                        .map_err(|_| FAILED)?
                        .reply()
                        .map_err(|_| FAILED)?;
                    if value.bytes_after != 0 || value.value.len() > LIMIT {
                        return Err(TOO_LARGE);
                    }
                    if value.type_ != utf8
                        || value.format != 8
                        || value.value.contains(&0)
                        || std::str::from_utf8(&value.value).is_err()
                    {
                        return Err(FAILED);
                    }
                    return Ok(value.value);
                }
                Some(Event::Error(_)) => return Err(FAILED),
                _ => std::thread::park_timeout(Duration::from_millis(4)),
            }
        }
        Err(EXPIRED)
    }

    pub(super) fn write_utf8_x11(text: &str) -> i64 {
        if stream::display().is_none() {
            return FAILED;
        }
        let payload = text.as_bytes().to_vec();
        let gen = OWNER_GEN.fetch_add(1, Ordering::SeqCst) + 1;
        let (ready_tx, ready_rx) = mpsc::sync_channel::<bool>(1);
        let spawned = std::thread::Builder::new()
            .name("winit-clip-owner".into())
            .spawn(move || {
                let Ok((conn, screen)) = x11rb::connect(None) else {
                    let _ = ready_tx.send(false);
                    return;
                };
                let root = conn.setup().roots[screen].root;
                let Ok(owner) = conn.generate_id() else {
                    let _ = ready_tx.send(false);
                    return;
                };
                if conn
                    .create_window(
                        0,
                        owner,
                        root,
                        0,
                        0,
                        1,
                        1,
                        0,
                        WindowClass::INPUT_ONLY,
                        0,
                        &CreateWindowAux::new(),
                    )
                    .ok()
                    .and_then(|c| c.check().ok())
                    .is_none()
                {
                    let _ = ready_tx.send(false);
                    return;
                }
                let intern = |name: &[u8]| -> Option<Atom> {
                    conn.intern_atom(false, name)
                        .ok()?
                        .reply()
                        .ok()
                        .map(|r| r.atom)
                };
                let (
                    Some(clipboard),
                    Some(targets),
                    Some(utf8),
                    Some(text_plain_utf8),
                    Some(string_atom),
                ) = (
                    intern(b"CLIPBOARD"),
                    intern(b"TARGETS"),
                    intern(b"UTF8_STRING"),
                    intern(b"text/plain;charset=utf-8"),
                    intern(b"STRING"),
                )
                else {
                    let _ = ready_tx.send(false);
                    return;
                };
                if conn
                    .set_selection_owner(owner, clipboard, CURRENT_TIME)
                    .ok()
                    .and_then(|c| c.check().ok())
                    .is_none()
                {
                    let _ = ready_tx.send(false);
                    return;
                }
                let _ = conn.flush();
                let _ = ready_tx.send(true);
                let target_list = [targets, utf8, text_plain_utf8, string_atom];
                while OWNER_GEN.load(Ordering::Relaxed) == gen {
                    match conn.poll_for_event() {
                        Ok(Some(Event::SelectionClear(ev))) if ev.selection == clipboard => break,
                        Ok(Some(Event::SelectionRequest(req))) => {
                            let dest_prop = if req.property == NONE {
                                req.target
                            } else {
                                req.property
                            };
                            let mut reply_prop = NONE;
                            if req.target == targets {
                                if conn
                                    .change_property32(
                                        PropMode::REPLACE,
                                        req.requestor,
                                        dest_prop,
                                        AtomEnum::ATOM,
                                        &target_list,
                                    )
                                    .is_ok()
                                {
                                    reply_prop = dest_prop;
                                }
                            } else if req.target == utf8
                                || req.target == text_plain_utf8
                                || req.target == string_atom
                            {
                                if conn
                                    .change_property8(
                                        PropMode::REPLACE,
                                        req.requestor,
                                        dest_prop,
                                        req.target,
                                        &payload,
                                    )
                                    .is_ok()
                                {
                                    reply_prop = dest_prop;
                                }
                            }
                            let _ = conn.send_event(
                                false,
                                req.requestor,
                                EventMask::NO_EVENT,
                                SelectionNotifyEvent {
                                    response_type: SELECTION_NOTIFY_EVENT,
                                    sequence: 0,
                                    time: req.time,
                                    requestor: req.requestor,
                                    selection: req.selection,
                                    target: req.target,
                                    property: reply_prop,
                                },
                            );
                            let _ = conn.flush();
                        }
                        Ok(Some(_)) => {}
                        Ok(None) => std::thread::sleep(Duration::from_millis(4)),
                        Err(_) => break,
                    }
                }
            });
        if spawned.is_err() {
            return FAILED;
        }
        match ready_rx.recv_timeout(Duration::from_millis(500)) {
            Ok(true) => 1,
            _ => FAILED,
        }
    }

    pub(super) fn read_utf8_x11() -> Result<Vec<u8>, i64> {
        let Some(display) = stream::display() else {
            return Err(FAILED);
        };
        selection(display, Instant::now() + TIMEOUT)
    }

    pub(super) fn start(slot: &mut Option<Read>, display: ParsedDisplay) -> i64 {
        if slot.is_some() {
            return PENDING;
        }
        let id = next_native_id();
        if id <= 0 {
            return FAILED;
        }
        // Even a stalled server handshake cannot create unbounded worker threads.
        if ACTIVE
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| {
                (n < 8).then_some(n + 1)
            })
            .is_err()
        {
            return PENDING;
        }
        let permit = Permit;
        let (sender, receiver) = mpsc::sync_channel(1);
        let until = Instant::now() + TIMEOUT;
        let worker = std::thread::Builder::new()
            .name("winit-paste".into())
            .spawn(move || {
                let _permit = permit;
                let reply = selection(display, until);
                let _ = sender.send(if Instant::now() >= until {
                    Err(EXPIRED)
                } else {
                    reply
                });
            });
        if worker.is_err() {
            return FAILED;
        }
        *slot = Some(Read {
            id,
            until,
            receiver,
            ready: None,
        });
        id
    }

    pub(super) fn access(slot: &mut Option<Read>, id: i64, index: i64) -> i64 {
        let Some(read) = slot.as_mut().filter(|r| r.id == id) else {
            return STALE;
        };
        if index == -2 {
            *slot = None;
            return 0;
        }
        if read.ready.is_none() {
            let reply = if Instant::now() >= read.until {
                Err(EXPIRED)
            } else {
                match read.receiver.try_recv() {
                    Ok(result) => result,
                    Err(TryRecvError::Empty) => return PENDING,
                    Err(TryRecvError::Disconnected) => Err(FAILED),
                }
            };
            match reply {
                Ok(data) => read.ready = Some(data),
                Err(code) => {
                    *slot = None;
                    return code;
                }
            }
        }
        read.ready.as_ref().unwrap().len() as i64
    }

    // id=0 queries capability (-1) or starts a request (0). For a positive
    // request token, -1 checks length and -2 discards the result.
    #[no_mangle]
    pub extern "C" fn rt_winit_clipboard_v1(win: i64, id: i64, index: i64) -> i64 {
        if id == 0 && rt_winit_window_surface_kind(win) != SURFACE_KIND_XLIB {
            return 0;
        }
        PUMP.with(|cell| {
            let mut pump = cell.borrow_mut();
            let Some(window) = pump.as_mut().and_then(|p| p.inner.windows.get_mut(&win)) else {
                return STALE;
            };
            match (id, index) {
                (0, -1) => i64::from(stream::display().is_some()),
                (0, 0) => stream::display().map_or(0, |display| start(&mut window.clipboard, display)),
                (1.., -1 | -2) => access(&mut window.clipboard, id, index),
                _ => STALE,
            }
        })
    }

    /// Consume a ready selection into caller-owned storage. A failed capacity
    /// check consumes this result as well. Never retain the output pointer.
    ///
    /// # Safety
    /// A non-null output must point to capacity writable bytes, disjoint from
    /// the provider's selection buffer for the duration of the call.
    #[no_mangle]
    pub unsafe extern "C" fn rt_winit_clipboard_take_v1(
        win: i64,
        id: i64,
        output: *mut u8,
        capacity: i64,
    ) -> i64 {
        PUMP.with(|cell| {
            let mut pump = cell.borrow_mut();
            let Some(window) = pump.as_mut().and_then(|p| p.inner.windows.get_mut(&win)) else {
                return STALE;
            };
            let slot = &mut window.clipboard;
            let size = access(slot, id, -1);
            if size < 0 {
                return size;
            }
            let data = slot.take().unwrap().ready.unwrap();
            if capacity != size || size > LIMIT as i64 || (size != 0 && output.is_null()) {
                return FAILED;
            }
            if size > 0 {
                unsafe {
                    std::ptr::copy_nonoverlapping(data.as_ptr(), output, data.len());
                }
            }
            size
        })
    }
}

#[cfg(target_os = "linux")]
pub(super) use linux_clip::Read;

#[cfg(target_os = "linux")]
fn platform_write_utf8(_win: i64, text: &str) -> i64 {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        linux_clip::write_utf8_x11(text)
    }))
    .unwrap_or(FAILED)
}

#[cfg(target_os = "linux")]
fn platform_read_utf8(_win: i64) -> Result<Vec<u8>, i64> {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(linux_clip::read_utf8_x11)) {
        Ok(res) => res,
        Err(_) => Err(FAILED),
    }
}

#[cfg(not(any(target_os = "macos", target_os = "windows", target_os = "linux")))]
fn platform_write_utf8(_win: i64, _text: &str) -> i64 {
    FAILED
}

#[cfg(not(any(target_os = "macos", target_os = "windows", target_os = "linux")))]
fn platform_read_utf8(_win: i64) -> Result<Vec<u8>, i64> {
    Err(FAILED)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clipboard_cap_is_64k_and_bounds_fail_closed() {
        assert_eq!(LIMIT, 65536);
        let sample = b"hello";
        let mut out = [0u8; 16];
        unsafe {
            assert_eq!(rt_winit_clipboard_write_utf8(-1, sample.as_ptr(), 5), STALE);
            assert_eq!(rt_winit_clipboard_write_utf8(i64::MAX, sample.as_ptr(), 5), STALE);
            assert_eq!(rt_winit_clipboard_write_utf8(0, std::ptr::null(), 5), FAILED);
            assert_eq!(rt_winit_clipboard_write_utf8(0, sample.as_ptr(), -1), FAILED);
            assert_eq!(
                rt_winit_clipboard_write_utf8(0, sample.as_ptr(), (LIMIT + 1) as i64),
                TOO_LARGE
            );
            let bad_utf8 = [0xFFu8, 0xFEu8];
            assert_eq!(rt_winit_clipboard_write_utf8(0, bad_utf8.as_ptr(), 2), FAILED);

            assert_eq!(rt_winit_clipboard_read_utf8(-1, out.as_mut_ptr(), 16), STALE);
            assert_eq!(rt_winit_clipboard_read_utf8(i64::MAX, out.as_mut_ptr(), 16), STALE);
            assert_eq!(rt_winit_clipboard_read_utf8(0, std::ptr::null_mut(), 16), FAILED);
            assert_eq!(rt_winit_clipboard_read_utf8(0, out.as_mut_ptr(), -1), FAILED);
        }
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn macos_pasteboard_utf8_roundtrip_and_64k_cap() {
        // Preserve any prior host clipboard string and restore it afterward.
        let mut saved_buf = vec![0u8; LIMIT];
        let saved_len = unsafe {
            rt_winit_clipboard_read_utf8(0, saved_buf.as_mut_ptr(), saved_buf.len() as i64)
        };
        let saved = if saved_len >= 0 {
            Some(saved_buf[..saved_len as usize].to_vec())
        } else {
            None
        };

        let samples = [
            "Hello 한글 日本語 中文 العربية 😀".to_string(),
            String::new(),
            "A".repeat(LIMIT),
        ];
        for text in &samples {
            let bytes = text.as_bytes();
            let wrote = unsafe {
                rt_winit_clipboard_write_utf8(0, bytes.as_ptr(), bytes.len() as i64)
            };
            assert_eq!(wrote, 1);

            let mut buf = vec![0u8; LIMIT];
            let read_len =
                unsafe { rt_winit_clipboard_read_utf8(0, buf.as_mut_ptr(), buf.len() as i64) };
            assert_eq!(read_len, bytes.len() as i64);
            assert_eq!(&buf[..read_len as usize], bytes);

            if bytes.len() > 4 {
                let mut small = [0u8; 4];
                let small_res = unsafe {
                    rt_winit_clipboard_read_utf8(0, small.as_mut_ptr(), small.len() as i64)
                };
                assert_eq!(small_res, TOO_LARGE);
            }
        }

        if let Some(orig) = saved {
            unsafe {
                let _ = rt_winit_clipboard_write_utf8(0, orig.as_ptr(), orig.len() as i64);
            }
        }
    }

    #[cfg(target_os = "linux")]
    mod linux_tests {
        use super::super::linux_clip::*;
        use super::super::{stream, EXPIRED, FAILED, LIMIT, PENDING, STALE, TOO_LARGE};
        use crate::{rt_winit_event_loop_new, rt_winit_window_free, rt_winit_window_new};
        use std::sync::atomic::Ordering;
        use std::sync::mpsc;
        use std::time::{Duration, Instant};
        use x11rb::connection::Connection;
        use x11rb::protocol::xproto::*;
        use x11rb::protocol::Event;
        use x11rb::wrapper::ConnectionExt as _;
        use x11rb::CURRENT_TIME;

        static X11_TEST: std::sync::Mutex<()> = std::sync::Mutex::new(());

        #[test]
        fn timeout_consumes_only_matching_request() {
            let (_sender, receiver) = mpsc::sync_channel(1);
            let mut slot = Some(Read {
                id: 4,
                until: Instant::now(),
                receiver,
                ready: None,
            });
            assert_eq!(access(&mut slot, 5, -1), STALE);
            assert_eq!(access(&mut slot, 4, -1), EXPIRED);
            assert_eq!(access(&mut slot, 4, -1), STALE);
            assert!(slot.is_none());
        }

        #[test]
        #[ignore = "requires a private authenticated X11 display with a silent selection owner"]
        fn x11_stalled_owner_releases_worker_capacity() {
            let _guard = X11_TEST.lock().unwrap();
            let (conn, screen) = x11rb::connect(None).unwrap();
            let owner = conn.generate_id().unwrap();
            conn.create_window(
                0,
                owner,
                conn.setup().roots[screen].root,
                0,
                0,
                1,
                1,
                0,
                WindowClass::INPUT_ONLY,
                0,
                &CreateWindowAux::new(),
            )
            .unwrap()
            .check()
            .unwrap();
            let clipboard = conn
                .intern_atom(false, b"CLIPBOARD")
                .unwrap()
                .reply()
                .unwrap()
                .atom;
            conn.set_selection_owner(owner, clipboard, CURRENT_TIME)
                .unwrap()
                .check()
                .unwrap();
            let baseline = std::fs::read_dir("/proc/self/fd").unwrap().count();
            let mut slots: [Option<Read>; 8] = std::array::from_fn(|_| None);
            let mut ids = Vec::new();
            let until = Instant::now() + TIMEOUT + Duration::from_millis(800);
            for slot in &mut slots {
                let id = start(slot, stream::display().unwrap());
                assert!(id > 0);
                ids.push(id);
            }
            assert_eq!(start(&mut None, stream::display().unwrap()), PENDING);
            let mut requests = 0;
            while Instant::now() < until && ACTIVE.load(Ordering::Relaxed) > 0 {
                if let Some(Event::SelectionRequest(_)) = conn.poll_for_event().unwrap() {
                    requests += 1;
                }
                std::thread::sleep(Duration::from_millis(5));
            }
            assert_eq!(requests, 8);
            assert_eq!(ACTIVE.load(Ordering::Relaxed), 0);
            for (id, slot) in ids.into_iter().zip(&mut slots) {
                assert_eq!(access(slot, id, -1), EXPIRED);
                assert_eq!(access(slot, id, -1), STALE);
            }
            assert_eq!(
                std::fs::read_dir("/proc/self/fd").unwrap().count(),
                baseline
            );
        }

        #[test]
        #[ignore = "requires a private X11 display for selection ownership"]
        fn x11_selection_round_trip() {
            let _guard = X11_TEST.lock().unwrap();
            let el = rt_winit_event_loop_new();
            let win = rt_winit_window_new(el, 320, 240, 0);
            assert!(win > 0);
            let op = |id, index| rt_winit_clipboard_v1(win, id, index);
            assert_eq!(op(0, -1), 1);
            let (conn, screen) = x11rb::connect(None).unwrap();
            let owner = conn.generate_id().unwrap();
            conn.create_window(
                0,
                owner,
                conn.setup().roots[screen].root,
                0,
                0,
                1,
                1,
                0,
                WindowClass::INPUT_ONLY,
                0,
                &CreateWindowAux::new(),
            )
            .unwrap()
            .check()
            .unwrap();
            let clipboard = conn
                .intern_atom(false, b"CLIPBOARD")
                .unwrap()
                .reply()
                .unwrap()
                .atom;
            conn.set_selection_owner(owner, clipboard, CURRENT_TIME)
                .unwrap()
                .check()
                .unwrap();
            for data in [
                "가\t2\r\n3\t4".as_bytes().to_vec(),
                vec![88; LIMIT],
                vec![97; 2],
                vec![65; LIMIT + 1],
                vec![],
                vec![255],
            ] {
                let id = op(0, 0);
                assert!(id > 0);
                assert_eq!(op(0, 0), PENDING);
                assert_eq!(op(id + 1, -1), STALE);
                assert_eq!(op(id, -1), PENDING);
                let until = Instant::now() + TIMEOUT;
                let req = loop {
                    assert!(Instant::now() < until);
                    if let Some(Event::SelectionRequest(req)) = conn.poll_for_event().unwrap() {
                        break req;
                    }
                    std::thread::sleep(Duration::from_millis(2));
                };
                conn.change_property8(
                    PropMode::REPLACE,
                    req.requestor,
                    req.property,
                    req.target,
                    &data,
                )
                .unwrap();
                conn.send_event(
                    false,
                    req.requestor,
                    EventMask::NO_EVENT,
                    SelectionNotifyEvent {
                        response_type: SELECTION_NOTIFY_EVENT,
                        sequence: 0,
                        time: req.time,
                        requestor: req.requestor,
                        selection: req.selection,
                        target: req.target,
                        property: req.property,
                    },
                )
                .unwrap();
                conn.flush().unwrap();
                let len = loop {
                    let n = op(id, -1);
                    if n != PENDING {
                        break n;
                    }
                    std::thread::sleep(Duration::from_millis(2));
                };
                if data.len() > LIMIT {
                    assert_eq!(len, TOO_LARGE);
                } else if std::str::from_utf8(&data).is_err() {
                    assert_eq!(len, FAILED);
                } else {
                    assert_eq!(len, data.len() as i64);
                    let mut buffer = vec![0; len as usize];
                    let take = |token, buf: &mut [u8]| unsafe {
                        rt_winit_clipboard_take_v1(win, token, buf.as_mut_ptr(), buf.len() as i64)
                    };
                    assert_eq!(take(id + 1, &mut buffer), STALE);
                    if len == 2 {
                        assert_eq!(take(id, &mut buffer[..1]), FAILED);
                        assert_eq!(buffer, vec![0, 0]);
                        assert_eq!(take(id, &mut buffer), STALE);
                        continue;
                    }
                    let start = Instant::now();
                    let copied = take(id, &mut buffer);
                    if data.len() == LIMIT {
                        eprintln!(
                            "X11 ready selection bulk take: {copied} bytes in {:?}",
                            start.elapsed()
                        );
                    }
                    assert_eq!(copied, len);
                    assert_eq!(buffer, data);
                    assert_eq!(take(id, &mut buffer), STALE);
                }
                assert_eq!(op(id, -1), STALE);
            }
            let pending = op(0, 0);
            assert!(pending > 0);
            assert!(rt_winit_window_free(win));
            assert_eq!(op(pending, -1), STALE);
            // A dropped receiver must release its permit even when the owner is silent.
            let deadline = Instant::now() + TIMEOUT + Duration::from_millis(500);
            while Instant::now() < deadline && ACTIVE.load(Ordering::Relaxed) != 0 {
                std::thread::sleep(Duration::from_millis(5));
            }
            assert_eq!(ACTIVE.load(Ordering::Relaxed), 0);
        }
    }
}
