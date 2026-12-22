//! Allocation for runtime values: running out of memory stops the process
//! with one message, it is never reported as nil, a short array or a dropped
//! element. Text and exit code match the C runtime
//! (src/runtime/runtime_oom_private.h).

use std::alloc::Layout;
use std::io::Write;

#[cold]
#[inline(never)]
fn stop(what: &str, bytes: usize) -> ! {
    crate::sandbox_exit::before_fatal_memory();
    // Built on the stack and written in one piece: nothing here may allocate.
    let mut message = [0u8; 160];
    let mut rest = &mut message[..];
    let _ = writeln!(rest, "panic: out of memory: {what}: {bytes} bytes");
    let left = rest.len();
    let message = &message[..message.len() - left];
    // write() and _exit(): exit() hangs while another thread is blocked in a
    // stdio read, and is undefined when two threads stop at once.
    #[cfg(unix)]
    unsafe {
        libc::write(2, message.as_ptr().cast(), message.len());
        libc::_exit(1)
    }
    #[cfg(not(unix))]
    {
        let _ = std::io::stderr().write_all(message);
        std::process::exit(1)
    }
}

/// `std::alloc::alloc` that never returns null.
/// # Safety
/// As for `std::alloc::alloc`.
#[inline]
pub(crate) unsafe fn alloc(what: &str, layout: Layout) -> *mut u8 {
    let ptr = std::alloc::alloc(layout);
    if ptr.is_null() {
        stop(what, layout.size());
    }
    ptr
}

/// `std::alloc::alloc_zeroed` that never returns null.
/// # Safety
/// As for `std::alloc::alloc_zeroed`.
#[inline]
pub(crate) unsafe fn alloc_zeroed(what: &str, layout: Layout) -> *mut u8 {
    let ptr = std::alloc::alloc_zeroed(layout);
    if ptr.is_null() {
        stop(what, layout.size());
    }
    ptr
}

/// `std::alloc::realloc` that never returns null.
/// # Safety
/// As for `std::alloc::realloc`.
#[inline]
pub(crate) unsafe fn realloc(what: &str, old: *mut u8, layout: Layout, bytes: usize) -> *mut u8 {
    let ptr = std::alloc::realloc(old, layout, bytes);
    if ptr.is_null() {
        stop(what, bytes);
    }
    ptr
}

/// `Vec::reserve_exact` that stops with the message instead of aborting.
pub(crate) fn reserve(what: &str, bytes: &mut Vec<u8>, additional: usize) {
    if bytes.try_reserve_exact(additional).is_err() {
        stop(what, additional);
    }
}
