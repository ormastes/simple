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
    // Write directly to fd 2 and exit without atexit/stdio teardown:
    // std::process::exit() / C exit() hangs while another thread is blocked
    // in a stdio read, and is undefined when two threads stop at once.
    // Never call Rust's blocking std::io::stdout().flush() here: it acquires
    // Rust's ReentrantLock (deadlocking if another thread holds stdout().lock())
    // and can lazily allocate LineWriter's buffer on first use.
    // Flush C stdout non-blockingly on Unix (matching rt_oom_stop in
    // src/runtime/runtime_oom_private.h) so text printed just before the OOM
    // stop is not lost.
    #[cfg(unix)]
    unsafe {
        let _ = libc::write(2, message.as_ptr().cast(), message.len());
        #[cfg(any(
            target_os = "linux",
            target_os = "android",
            target_os = "macos",
            target_os = "ios",
            target_os = "freebsd",
            target_os = "dragonfly"
        ))]
        {
            extern "C" {
                #[cfg(any(
                    target_os = "macos",
                    target_os = "ios",
                    target_os = "freebsd",
                    target_os = "dragonfly"
                ))]
                #[link_name = "__stdoutp"]
                static c_stdout: *mut libc::FILE;
                #[cfg(any(target_os = "linux", target_os = "android"))]
                #[link_name = "stdout"]
                static c_stdout: *mut libc::FILE;
                fn ftrylockfile(stream: *mut libc::FILE) -> libc::c_int;
                fn funlockfile(stream: *mut libc::FILE);
            }
            if ftrylockfile(c_stdout) == 0 {
                libc::fflush(c_stdout);
                funlockfile(c_stdout);
            }
        }
        libc::_exit(1)
    }
    #[cfg(windows)]
    unsafe {
        extern "C" {
            fn _write(fd: i32, buf: *const core::ffi::c_void, count: u32) -> i32;
            fn __acrt_iob_func(idx: u32) -> *mut core::ffi::c_void;
            fn fflush(stream: *mut core::ffi::c_void) -> i32;
            fn _exit(status: i32) -> !;
        }
        let _ = _write(2, message.as_ptr().cast(), message.len() as u32);
        let _ = fflush(__acrt_iob_func(1));
        _exit(1)
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = std::io::stderr().write_all(message);
        std::process::abort()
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
