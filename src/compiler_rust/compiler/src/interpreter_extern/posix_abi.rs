//! Interpreter registrations for the bare POSIX libc externs that hosted
//! standard-library modules call directly:
//!
//! * `src/lib/nogc_sync_mut/io/path_identity_abi.spl` (non-Windows branch):
//!   `malloc`, `free`, `realpath`, `readlink`
//! * `src/lib/nogc_sync_mut/io/_PathIdentityPosix/errno_abi.spl`: the host's
//!   errno-address owner (see [`ERRNO_ADDRESS_NAME`])
//! * `src/lib/nogc_sync_mut/io/retained_file_abi.spl` (non-Windows branch):
//!   `open`, `read`, `pread`, `write`, `close`, `fsync`, and on Linux `statx`,
//!   `openat` and `geteuid` (its `@when(os="linux")` block declares exactly
//!   those three; serving only `statx` left every retained-file open that
//!   walks beneath a directory descriptor dead with "unknown extern
//!   function: openat")
//! * `src/lib/nogc_sync_mut/io/linux_machine_policy_abi_v1.spl` (Linux
//!   branch): `getuid`, `getgid`, `getegid`, `gettid`, `getpid`,
//!   `readlinkat`, `fstatfs`, `ioctl`, `sysconf` (the runtime-core
//!   `ioctl(fd, request, argp)` three-argument form is accepted too)
//! * `src/lib/nogc_sync_mut/io/host_identity_store_abi_v1.spl` and
//!   `src/lib/nogc_sync_mut/io/linux_protected_storage_abi_v1.spl` (Linux
//!   branch): `mkdirat`, `fchmod`, `linkat`, `renameat`, `unlinkat`, `flock`
//! * `src/lib/nogc_sync_mut/io/darwin_image_owner.spl` (macOS branch):
//!   `_NSGetExecutablePath`, `proc_listallpids`, `proc_pidinfo`, `proc_pid_rusage`
//!
//! This is the POSIX twin of `windows_abi.rs`: the native link path resolves
//! these names against libc, but the seed interpreter had no implementation
//! for the POSIX branch, so every interpreted path-identity check
//! (`_native_build_entry_closure` -> `path_final_existing` /
//! `path_entry_present`) died with "unknown extern function: malloc". Every
//! call here is the real libc function; nothing is emulated.
//!
//! Interpreter-specific guarantees that the raw libc symbols do not give:
//!
//! * **Ownership registry.** Every pointer handed out by `malloc`, and every
//!   buffer `realpath` allocates (`resolved == 0`), is recorded. `free` only
//!   releases a recorded pointer and refuses a foreign or already-freed
//!   address with an explicit error instead of corrupting the heap. Both
//!   sides use the same libc allocator, so `free(realpath(...))` is exact.
//! * **errno capture.** Simple owners take the errno address, make the call,
//!   then read errno through that address (`volatile_read_u32`). A
//!   tree-walking interpreter runs arbitrary Rust between those statements,
//!   which may itself change the thread's real errno. So every libc call
//!   bridged here (and every dynamic-SFFI call, `dynamic_sffi::call_fptr`,
//!   which reaches unbridged libc functions such as `link`) captures errno
//!   immediately into an interpreter-owned, 4-byte aligned thread-local cell,
//!   and the errno-address extern returns that cell's address.
//! * **Exact arity.** Every name checks its argument count before touching
//!   libc, so a mismatched declaration is an error, not undefined behaviour.
//!
//! Hosts: only the errno spelling of THIS host is claimed: `__error` on
//! Darwin/FreeBSD/DragonFly, `__errno_location` on Linux/Android, `__errno`
//! on NetBSD/OpenBSD. Every other spelling, and all of them on a Unix host
//! not listed, falls through to the explicit `unknown extern function` error
//! rather than a silent stub. Windows is served by `windows_abi.rs`; this
//! module is not compiled there.

use crate::error::CompileError;
use crate::value::Value;
use std::cell::Cell;
use std::collections::BTreeSet;
use std::sync::Mutex;

/// Declared libc externs implemented on every Unix host ([`LINUX_NAMES`] are
/// added on Linux in [`is_supported_name`]).
const COMMON_NAMES: &[&str] = &[
    "malloc", "free", "realpath", "readlink", "open", "read", "pread", "write", "close", "fsync", "umask",
];

/// Externs `retained_file_abi.spl` and `linux_machine_policy_abi_v1.spl`
/// declare only in their Linux branches. They are claimed only there, so a
/// host whose `.spl` branch does not declare them keeps the explicit
/// unknown-extern error.
pub const LINUX_NAMES: &[&str] = &[
    "statx",
    "openat",
    "geteuid",
    "getuid",
    "getgid",
    "getegid",
    "setuid",
    "setgid",
    "gettid",
    "getpid",
    "readlinkat",
    "fstatfs",
    "ioctl",
    "sysconf",
    "mkdirat",
    "fchmod",
    "linkat",
    "renameat",
    "unlinkat",
    "flock",
];

/// Externs `darwin_image_owner.spl` declares only in its macOS branch. They
/// are claimed only there, so non-macOS hosts keep the explicit unknown-extern error.
pub const MACOS_NAMES: &[&str] = &["_NSGetExecutablePath", "proc_listallpids", "proc_pidinfo", "proc_pid_rusage"];

#[cfg(target_os = "macos")]
extern "C" {
    fn _NSGetExecutablePath(buf: *mut libc::c_char, bufsize: *mut u32) -> libc::c_int;
    fn proc_listallpids(buffer: *mut libc::c_void, buffersize: libc::c_int) -> libc::c_int;
    fn proc_pidinfo(
        pid: libc::c_int,
        flavor: libc::c_int,
        arg: u64,
        buffer: *mut libc::c_void,
        buffersize: libc::c_int,
    ) -> libc::c_int;
    fn proc_pid_rusage(pid: libc::c_int, flavor: libc::c_int, buffer: *mut libc::c_void) -> libc::c_int;
}

/// The libc errno-address function of this host, or `None` on a Unix host
/// with no known spelling.
#[cfg(any(target_os = "macos", target_os = "ios", target_os = "freebsd", target_os = "dragonfly"))]
pub const ERRNO_ADDRESS_NAME: Option<&str> = Some("__error");
#[cfg(any(target_os = "linux", target_os = "android"))]
pub const ERRNO_ADDRESS_NAME: Option<&str> = Some("__errno_location");
#[cfg(any(target_os = "netbsd", target_os = "openbsd"))]
pub const ERRNO_ADDRESS_NAME: Option<&str> = Some("__errno");
#[cfg(not(any(
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "dragonfly",
    target_os = "linux",
    target_os = "android",
    target_os = "netbsd",
    target_os = "openbsd"
)))]
pub const ERRNO_ADDRESS_NAME: Option<&str> = None;

/// Every errno-address spelling any host uses; exactly one (or none) is
/// claimed on a given host.
pub const ALL_ERRNO_SPELLINGS: &[&str] = &["__error", "__errno_location", "__errno"];

/// Pointers this module handed out (via `malloc` or an allocating `realpath`)
/// that have not been released yet.
static OWNED: Mutex<BTreeSet<usize>> = Mutex::new(BTreeSet::new());

thread_local! {
    /// Interpreter-owned errno cell; its address is what the errno-address
    /// extern returns. Thread-local statics keep a stable address for the
    /// thread's lifetime, and `Cell<i32>` is 4-byte aligned, which is what
    /// `rt_volatile_read_u32` requires.
    static ERRNO_CELL: Cell<i32> = const { Cell::new(0) };
}

/// True when `name` is one of the POSIX libc externs this module implements.
pub fn is_supported_name(name: &str) -> bool {
    COMMON_NAMES.contains(&name)
        || ERRNO_ADDRESS_NAME == Some(name)
        || (cfg!(target_os = "linux") && LINUX_NAMES.contains(&name))
        || (cfg!(target_os = "macos") && MACOS_NAMES.contains(&name))
}

fn check_arity(name: &str, args: &[Value], allowed: &[usize]) -> Result<(), CompileError> {
    if allowed.contains(&args.len()) {
        return Ok(());
    }
    let expected = allowed.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(" or ");
    Err(CompileError::semantic(format!(
        "{name} expects {expected} argument(s), got {}",
        args.len()
    )))
}

fn owned() -> std::sync::MutexGuard<'static, BTreeSet<usize>> {
    // A poisoned registry would mean a panic mid-update; the set itself is
    // still consistent (single insert/remove per lock), so keep using it.
    OWNED.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Record the thread's current errno in the interpreter-owned cell. Called
/// right after every libc call bridged here and by `dynamic_sffi::call_fptr`.
pub(crate) fn capture_errno() {
    let code = std::io::Error::last_os_error().raw_os_error().unwrap_or(0);
    ERRNO_CELL.with(|cell| cell.set(code));
}

fn errno_cell_address() -> i64 {
    ERRNO_CELL.with(|cell| cell.as_ptr() as usize as i64)
}

/// `malloc(size) -> i64`: libc allocation, recorded in the ownership registry.
/// A zero, negative or pointer-width-overflowing size yields 0 (the `.spl`
/// callers treat 0 as `PATH_IDENTITY_ALLOCATION`).
fn malloc_fn(size: i64) -> Value {
    let Ok(size) = usize::try_from(size) else {
        return Value::Int(0);
    };
    if size == 0 {
        return Value::Int(0);
    }
    let ptr = unsafe { libc::malloc(size) };
    if ptr.is_null() {
        return Value::Int(0);
    }
    owned().insert(ptr as usize);
    Value::Int(ptr as usize as i64)
}

/// `free(pointer)`: releases a pointer this module handed out. `0` is a no-op
/// (as in libc); any other unrecorded address is a foreign pointer or a double
/// free and is refused with an explicit error, never passed to the allocator.
fn free_fn(raw: i64) -> Result<Value, CompileError> {
    if raw == 0 {
        return Ok(Value::Nil);
    }
    let Ok(addr) = usize::try_from(raw) else {
        return Err(CompileError::runtime(format!(
            "free: address {raw} is not a pointer this interpreter handed out"
        )));
    };
    if !owned().remove(&addr) {
        return Err(CompileError::runtime(format!(
            "free: address {addr:#x} was not returned by malloc/realpath in this interpreter, or was already freed"
        )));
    }
    unsafe { libc::free(addr as *mut libc::c_void) };
    Ok(Value::Nil)
}

/// `realpath(path, resolved) -> i64`: with `resolved == 0` libc allocates the
/// result, which is recorded so the caller's `free` is accepted. A null or
/// negative `path` yields 0 without calling libc.
fn realpath_fn(path: i64, resolved: i64) -> Value {
    let (Ok(path), Ok(resolved)) = (usize::try_from(path), usize::try_from(resolved)) else {
        ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
        return Value::Int(0);
    };
    if path == 0 {
        ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
        return Value::Int(0);
    }
    let result = unsafe { libc::realpath(path as *const libc::c_char, resolved as *mut libc::c_char) };
    capture_errno();
    if result.is_null() {
        return Value::Int(0);
    }
    if resolved == 0 {
        owned().insert(result as usize);
    }
    Value::Int(result as usize as i64)
}

/// `readlink(path, buffer, capacity) -> i64`. A null `path` or `buffer`, or a
/// negative capacity, yields -1 with EINVAL without calling libc.
fn readlink_fn(path: i64, buffer: i64, capacity: i64) -> Value {
    let (Ok(path), Ok(buffer), Ok(capacity)) =
        (usize::try_from(path), usize::try_from(buffer), usize::try_from(capacity))
    else {
        ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
        return Value::Int(-1);
    };
    if path == 0 || buffer == 0 {
        ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
        return Value::Int(-1);
    }
    let observed = unsafe { libc::readlink(path as *const libc::c_char, buffer as *mut libc::c_char, capacity) };
    capture_errno();
    Value::Int(observed as i64)
}

/// `_NSGetExecutablePath(buf, bufsize) -> i32`: macOS dyld image path query.
/// Null, negative, or unaligned pointers fail closed with -1 and EINVAL without calling dyld.
#[cfg(target_os = "macos")]
fn ns_get_executable_path_fn(buf: i64, bufsize: i64) -> Value {
    let (Ok(buf), Ok(bufsize)) = (usize::try_from(buf), usize::try_from(bufsize)) else {
        ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
        return Value::Int(-1);
    };
    if buf == 0 || bufsize == 0 || bufsize % std::mem::align_of::<u32>() != 0 {
        ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
        return Value::Int(-1);
    }
    let result = unsafe { _NSGetExecutablePath(buf as *mut libc::c_char, bufsize as *mut u32) } as i64;
    capture_errno();
    Value::Int(result)
}

#[cfg(target_os = "macos")]
fn proc_listallpids_fn(buf: i64, bufsize: i64) -> Value {
    let Ok(bufsize_i32) = i32::try_from(bufsize) else {
        ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
        return Value::Int(-1);
    };
    if bufsize_i32 < 0 {
        ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
        return Value::Int(-1);
    }
    let ptr_arg: *mut libc::c_void = if buf == 0 {
        if bufsize_i32 != 0 {
            ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
            return Value::Int(-1);
        }
        std::ptr::null_mut()
    } else {
        let Ok(addr) = usize::try_from(buf) else {
            ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
            return Value::Int(-1);
        };
        if addr % std::mem::align_of::<i32>() != 0 {
            ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
            return Value::Int(-1);
        }
        addr as *mut libc::c_void
    };
    let result = unsafe { proc_listallpids(ptr_arg, bufsize_i32) } as i64;
    capture_errno();
    Value::Int(result)
}

#[cfg(target_os = "macos")]
fn proc_pidinfo_fn(pid: i64, flavor: i64, arg: i64, buf: i64, bufsize: i64) -> Value {
    let (Ok(pid_i32), Ok(flavor_i32), Ok(buf_addr), Ok(bufsize_i32)) = (
        i32::try_from(pid),
        i32::try_from(flavor),
        usize::try_from(buf),
        i32::try_from(bufsize),
    ) else {
        ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
        return Value::Int(-1);
    };
    if buf_addr == 0 || bufsize_i32 <= 0 {
        ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
        return Value::Int(-1);
    }
    let result = unsafe {
        proc_pidinfo(
            pid_i32,
            flavor_i32,
            arg as u64,
            buf_addr as *mut libc::c_void,
            bufsize_i32,
        )
    } as i64;
    capture_errno();
    Value::Int(result)
}

#[cfg(target_os = "macos")]
fn proc_pid_rusage_fn(pid: i64, flavor: i64, buf: i64) -> Value {
    let (Ok(pid_i32), Ok(flavor_i32), Ok(buf_addr)) = (
        i32::try_from(pid),
        i32::try_from(flavor),
        usize::try_from(buf),
    ) else {
        ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
        return Value::Int(-1);
    };
    if flavor_i32 != 2 || buf_addr == 0 || buf_addr % std::mem::align_of::<u64>() != 0 {
        ERRNO_CELL.with(|cell| cell.set(libc::EINVAL));
        return Value::Int(-1);
    }
    let result = unsafe { proc_pid_rusage(pid_i32, flavor_i32, buf_addr as *mut libc::c_void) } as i64;
    capture_errno();
    Value::Int(result)
}

fn ptr<T>(value: i64) -> *mut T {
    value as usize as *mut T
}

/// Dispatch a POSIX libc extern by name against pre-evaluated argument values.
pub fn dispatch(name: &str, args: &[Value]) -> Result<Value, CompileError> {
    if ERRNO_ADDRESS_NAME == Some(name) {
        check_arity(name, args, &[0])?;
        return Ok(Value::Int(errno_cell_address()));
    }
    let arity: &[usize] = match name {
        "malloc" | "free" | "close" | "fsync" | "umask" => &[1],
        "realpath" => &[2],
        "readlink" | "read" | "write" => &[3],
        // libc `open` is variadic; runtime-core declarations omit `mode`.
        "open" => &[2, 3],
        "pread" => &[4],
        "statx" if cfg!(target_os = "linux") => &[5],
        // Fixed four-argument form: the declaration always passes `mode`.
        "openat" if cfg!(target_os = "linux") => &[4],
        "geteuid" | "getuid" | "getgid" | "getegid" | "gettid" | "getpid" if cfg!(target_os = "linux") => &[0],
        "setuid" | "setgid" if cfg!(target_os = "linux") => &[1],
        "readlinkat" if cfg!(target_os = "linux") => &[4],
        "fstatfs" if cfg!(target_os = "linux") => &[2],
        // libc `ioctl` is variadic: linux_machine_policy_abi_v1.spl declares
        // the nsfs `(fd, request)` form, runtime-core `(fd, request, argp)`.
        "ioctl" if cfg!(target_os = "linux") => &[2, 3],
        "sysconf" if cfg!(target_os = "linux") => &[1],
        "mkdirat" | "unlinkat" if cfg!(target_os = "linux") => &[3],
        "fchmod" | "flock" if cfg!(target_os = "linux") => &[2],
        "renameat" if cfg!(target_os = "linux") => &[4],
        "linkat" if cfg!(target_os = "linux") => &[5],
        "_NSGetExecutablePath" if cfg!(target_os = "macos") => &[2],
        "proc_listallpids" if cfg!(target_os = "macos") => &[2],
        "proc_pidinfo" if cfg!(target_os = "macos") => &[5],
        "proc_pid_rusage" if cfg!(target_os = "macos") => &[3],
        _ => return Err(super::common::unknown_function(name)),
    };
    check_arity(name, args, arity)?;
    // Convert every argument before the libc call so a conversion error can
    // never happen between the call and the errno capture.
    let a: Vec<i64> = args.iter().map(|v| v.as_int()).collect::<Result<_, _>>()?;
    match name {
        "malloc" => return Ok(malloc_fn(a[0])),
        "free" => return free_fn(a[0]),
        "realpath" => return Ok(realpath_fn(a[0], a[1])),
        "readlink" => return Ok(readlink_fn(a[0], a[1], a[2])),
        #[cfg(target_os = "macos")]
        "_NSGetExecutablePath" => return Ok(ns_get_executable_path_fn(a[0], a[1])),
        #[cfg(target_os = "macos")]
        "proc_listallpids" => return Ok(proc_listallpids_fn(a[0], a[1])),
        #[cfg(target_os = "macos")]
        "proc_pidinfo" => return Ok(proc_pidinfo_fn(a[0], a[1], a[2], a[3], a[4])),
        #[cfg(target_os = "macos")]
        "proc_pid_rusage" => return Ok(proc_pid_rusage_fn(a[0], a[1], a[2])),
        _ => {}
    }
    // SAFETY: these are the exact libc entry points the declaring `.spl`
    // modules bind in the native lane; pointer and fd arguments are raw host
    // values owned by that Simple code, exactly as in the native lane.
    let result: i64 = unsafe {
        match name {
            "open" => {
                // The two-argument runtime-core declaration has no mode; with
                // O_CREAT give the conventional 0644 instead of a mode-000 file.
                let mode = if a.len() == 3 {
                    a[2] as libc::c_uint
                } else if a[1] as libc::c_int & libc::O_CREAT != 0 {
                    0o644
                } else {
                    0
                };
                libc::open(ptr(a[0]), a[1] as libc::c_int, mode) as i64
            }
            "read" => libc::read(a[0] as libc::c_int, ptr(a[1]), a[2] as usize) as i64,
            "pread" => libc::pread(a[0] as libc::c_int, ptr(a[1]), a[2] as usize, a[3] as libc::off_t) as i64,
            "write" => libc::write(a[0] as libc::c_int, ptr(a[1]), a[2] as usize) as i64,
            "close" => libc::close(a[0] as libc::c_int) as i64,
            "fsync" => libc::fsync(a[0] as libc::c_int) as i64,
            "umask" => libc::umask(a[0] as libc::mode_t) as i64,
            #[cfg(target_os = "linux")]
            "statx" => libc::statx(
                a[0] as libc::c_int,
                ptr(a[1]),
                a[2] as libc::c_int,
                a[3] as libc::c_uint,
                ptr(a[4]),
            ) as i64,
            #[cfg(target_os = "linux")]
            "openat" => libc::openat(a[0] as libc::c_int, ptr(a[1]), a[2] as libc::c_int, a[3] as libc::c_uint) as i64,
            // geteuid cannot fail and does not set errno; the capture below
            // then records whatever the thread already had, as libc would leave it.
            #[cfg(target_os = "linux")]
            "geteuid" => libc::geteuid() as i64,
            // Credential and id queries cannot fail; as with geteuid the
            // errno capture records the thread's existing value.
            #[cfg(target_os = "linux")]
            "getuid" => libc::getuid() as i64,
            #[cfg(target_os = "linux")]
            "getgid" => libc::getgid() as i64,
            #[cfg(target_os = "linux")]
            "getegid" => libc::getegid() as i64,
            // privdrop_v1.spl tries to become root again after a drop.
            #[cfg(target_os = "linux")]
            "setuid" => libc::setuid(a[0] as libc::uid_t) as i64,
            #[cfg(target_os = "linux")]
            "setgid" => libc::setgid(a[0] as libc::gid_t) as i64,
            #[cfg(target_os = "linux")]
            "gettid" => libc::gettid() as i64,
            #[cfg(target_os = "linux")]
            "getpid" => libc::getpid() as i64,
            #[cfg(target_os = "linux")]
            "readlinkat" => libc::readlinkat(a[0] as libc::c_int, ptr(a[1]), ptr(a[2]), a[3] as usize) as i64,
            #[cfg(target_os = "linux")]
            "fstatfs" => libc::fstatfs(a[0] as libc::c_int, ptr(a[1])) as i64,
            #[cfg(target_os = "linux")]
            "ioctl" => {
                let argp = if a.len() == 3 { a[2] } else { 0 };
                libc::ioctl(a[0] as libc::c_int, a[1] as libc::c_ulong as _, argp as usize as *mut libc::c_void) as i64
            }
            #[cfg(target_os = "linux")]
            "sysconf" => libc::sysconf(a[0] as libc::c_int) as i64,
            #[cfg(target_os = "linux")]
            "mkdirat" => libc::mkdirat(a[0] as libc::c_int, ptr(a[1]), a[2] as libc::mode_t) as i64,
            #[cfg(target_os = "linux")]
            "fchmod" => libc::fchmod(a[0] as libc::c_int, a[1] as libc::mode_t) as i64,
            #[cfg(target_os = "linux")]
            "linkat" => libc::linkat(
                a[0] as libc::c_int,
                ptr(a[1]),
                a[2] as libc::c_int,
                ptr(a[3]),
                a[4] as libc::c_int,
            ) as i64,
            #[cfg(target_os = "linux")]
            "renameat" => libc::renameat(a[0] as libc::c_int, ptr(a[1]), a[2] as libc::c_int, ptr(a[3])) as i64,
            #[cfg(target_os = "linux")]
            "unlinkat" => libc::unlinkat(a[0] as libc::c_int, ptr(a[1]), a[2] as libc::c_int) as i64,
            #[cfg(target_os = "linux")]
            "flock" => libc::flock(a[0] as libc::c_int, a[1] as libc::c_int) as i64,
            _ => return Err(super::common::unknown_function(name)),
        }
    };
    capture_errno();
    Ok(Value::Int(result))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int_of(v: Result<Value, CompileError>) -> i64 {
        v.unwrap().as_int().unwrap()
    }

    fn c_text(text: &str) -> i64 {
        let buffer = int_of(dispatch("malloc", &[Value::Int(text.len() as i64 + 1)]));
        assert_ne!(buffer, 0);
        unsafe {
            std::ptr::copy_nonoverlapping(text.as_ptr(), buffer as *mut u8, text.len());
            *((buffer as usize + text.len()) as *mut u8) = 0;
        }
        buffer
    }

    #[test]
    fn claims_exactly_the_declared_posix_names() {
        for name in COMMON_NAMES {
            assert!(is_supported_name(name), "{name}");
        }
        assert!(!is_supported_name("rt_malloc"));
        assert!(!is_supported_name("GetProcessHeap"));
        for name in LINUX_NAMES {
            assert_eq!(is_supported_name(name), cfg!(target_os = "linux"), "{name}");
        }
        for name in MACOS_NAMES {
            assert_eq!(is_supported_name(name), cfg!(target_os = "macos"), "{name}");
        }
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn ns_get_executable_path_returns_executable_and_reports_truncation() {
        let buffer = int_of(dispatch("malloc", &[Value::Int(4096)]));
        let size_cell = int_of(dispatch("malloc", &[Value::Int(4)]));
        assert_ne!(buffer, 0);
        assert_ne!(size_cell, 0);

        unsafe { *(size_cell as *mut u32) = 4096 };
        let rc = int_of(dispatch(
            "_NSGetExecutablePath",
            &[Value::Int(buffer), Value::Int(size_cell)],
        ));
        assert_eq!(rc, 0);
        let path = unsafe { std::ffi::CStr::from_ptr(buffer as *const libc::c_char) }
            .to_str()
            .unwrap();
        assert!(!path.is_empty());
        assert!(path.starts_with('/'));

        unsafe { *(size_cell as *mut u32) = 1 };
        let trunc_rc = int_of(dispatch(
            "_NSGetExecutablePath",
            &[Value::Int(buffer), Value::Int(size_cell)],
        ));
        assert_eq!(trunc_rc, -1);
        assert!(unsafe { *(size_cell as *const u32) } > 1);

        assert_eq!(
            int_of(dispatch("_NSGetExecutablePath", &[Value::Int(0), Value::Int(size_cell)])),
            -1
        );
        assert_eq!(
            int_of(dispatch("_NSGetExecutablePath", &[Value::Int(buffer), Value::Int(0)])),
            -1
        );
        assert!(dispatch("_NSGetExecutablePath", &[Value::Int(buffer)]).is_err());

        dispatch("free", &[Value::Int(size_cell)]).unwrap();
        dispatch("free", &[Value::Int(buffer)]).unwrap();
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn darwin_libproc_queries_current_pid_and_rejects_bad_args() {
        let est = int_of(dispatch("proc_listallpids", &[Value::Int(0), Value::Int(0)]));
        assert!(est > 0);
        let cap = (est + 128).min(65536);
        let pid_bytes = cap * 4;
        let pids_buf = int_of(dispatch("malloc", &[Value::Int(pid_bytes)]));
        let info_buf = int_of(dispatch("malloc", &[Value::Int(232)]));
        assert!(pids_buf != 0 && info_buf != 0);

        let count = int_of(dispatch("proc_listallpids", &[Value::Int(pids_buf), Value::Int(pid_bytes)]));
        assert!(count > 0);

        let me = unsafe { libc::getpid() } as i64;
        let got = int_of(dispatch(
            "proc_pidinfo",
            &[Value::Int(me), Value::Int(2), Value::Int(0), Value::Int(info_buf), Value::Int(232)],
        ));
        assert_eq!(got, 232);
        let pbi_pid = unsafe { *((info_buf + 12) as *const u32) } as i64;
        assert_eq!(pbi_pid, me);

        assert_eq!(
            int_of(dispatch("proc_listallpids", &[Value::Int(0), Value::Int(16)])),
            -1
        );
        assert_eq!(
            int_of(dispatch("proc_listallpids", &[Value::Int(pids_buf), Value::Int(-4)])),
            -1
        );
        assert_eq!(
            int_of(dispatch(
                "proc_pidinfo",
                &[Value::Int(me), Value::Int(2), Value::Int(0), Value::Int(0), Value::Int(232)]
            )),
            -1
        );
        assert!(dispatch("proc_listallpids", &[Value::Int(0)]).is_err());
        assert!(dispatch("proc_pidinfo", &[Value::Int(me)]).is_err());

        let rusage_buf = int_of(dispatch("malloc", &[Value::Int(160)]));
        assert!(rusage_buf != 0);
        assert_eq!(
            int_of(dispatch("proc_pid_rusage", &[Value::Int(me), Value::Int(2), Value::Int(rusage_buf)])),
            0
        );
        let fp = unsafe { *((rusage_buf + 72) as *const u64) };
        assert!(fp > 0);
        assert_eq!(
            int_of(dispatch("proc_pid_rusage", &[Value::Int(me), Value::Int(2), Value::Int(0)])),
            -1
        );
        assert_eq!(
            int_of(dispatch("proc_pid_rusage", &[Value::Int(me), Value::Int(99), Value::Int(rusage_buf)])),
            -1
        );
        assert!(dispatch("proc_pid_rusage", &[Value::Int(me)]).is_err());

        dispatch("free", &[Value::Int(rusage_buf)]).unwrap();
        dispatch("free", &[Value::Int(info_buf)]).unwrap();
        dispatch("free", &[Value::Int(pids_buf)]).unwrap();
    }

    /// `retained_file_abi.spl` opens a no-follow child beneath an owned
    /// directory descriptor; before `openat` was served every such open died
    /// with "unknown extern function: openat" in the interpreter.
    #[cfg(target_os = "linux")]
    #[test]
    fn openat_opens_a_child_beneath_a_directory_descriptor_and_reports_errno() {
        let temp = tempfile::tempdir().unwrap();
        std::fs::write(temp.path().join("child"), b"below").unwrap();
        let dir = c_text(temp.path().to_str().unwrap());
        let dir_fd = int_of(dispatch(
            "open",
            &[Value::Int(dir), Value::Int((libc::O_RDONLY | libc::O_DIRECTORY) as i64)],
        ));
        assert!(dir_fd >= 0);
        let child = c_text("child");
        let flags = (libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC) as i64;
        let fd = int_of(dispatch(
            "openat",
            &[Value::Int(dir_fd), Value::Int(child), Value::Int(flags), Value::Int(0)],
        ));
        assert!(fd >= 0);
        let buffer = c_text("     ");
        assert_eq!(int_of(dispatch("read", &[Value::Int(fd), Value::Int(buffer), Value::Int(5)])), 5);
        assert_eq!(unsafe { std::slice::from_raw_parts(buffer as *const u8, 5) }, b"below");
        assert_eq!(int_of(dispatch("close", &[Value::Int(fd)])), 0);

        // A missing child fails with ENOENT through the interpreter's errno cell.
        let absent = c_text("absent");
        assert_eq!(
            int_of(dispatch(
                "openat",
                &[Value::Int(dir_fd), Value::Int(absent), Value::Int(flags), Value::Int(0)]
            )),
            -1
        );
        let cell = int_of(dispatch(ERRNO_ADDRESS_NAME.unwrap(), &[]));
        assert_eq!(unsafe { *(cell as *const i32) }, libc::ENOENT);

        // A symlink child is refused by O_NOFOLLOW (ELOOP), which is the
        // property the retained-file owner relies on.
        std::os::unix::fs::symlink(temp.path().join("child"), temp.path().join("link")).unwrap();
        let link = c_text("link");
        assert_eq!(
            int_of(dispatch(
                "openat",
                &[Value::Int(dir_fd), Value::Int(link), Value::Int(flags), Value::Int(0)]
            )),
            -1
        );
        assert_eq!(unsafe { *(cell as *const i32) }, libc::ELOOP);

        assert_eq!(int_of(dispatch("close", &[Value::Int(dir_fd)])), 0);
        for p in [dir, child, buffer, absent, link] {
            dispatch("free", &[Value::Int(p)]).unwrap();
        }
        // The fixed four-argument declaration is the only accepted arity.
        assert!(dispatch("openat", &[Value::Int(0), Value::Int(0), Value::Int(0)]).is_err());
    }

    #[test]
    fn umask_sets_and_restores_creation_mask() {
        assert!(dispatch("umask", &[]).is_err());
        assert!(dispatch("umask", &[Value::Int(0o077), Value::Int(0)]).is_err());
        let previous = int_of(dispatch("umask", &[Value::Int(0o077)]));
        let observed = int_of(dispatch("umask", &[Value::Int(previous)]));
        assert_eq!(observed, 0o077);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn geteuid_is_the_real_effective_uid_and_takes_no_arguments() {
        assert_eq!(int_of(dispatch("geteuid", &[])), unsafe { libc::geteuid() } as i64);
        assert!(dispatch("geteuid", &[Value::Int(0)]).is_err());
    }

    /// linux_machine_policy_abi_v1.spl's process-identity owner reads these
    /// from the real process; before they were served the seed died with
    /// "unknown extern function: gettid".
    #[cfg(target_os = "linux")]
    #[test]
    fn linux_machine_policy_ids_are_the_real_process_values() {
        assert_eq!(int_of(dispatch("getuid", &[])), unsafe { libc::getuid() } as i64);
        assert_eq!(int_of(dispatch("getgid", &[])), unsafe { libc::getgid() } as i64);
        assert_eq!(int_of(dispatch("getegid", &[])), unsafe { libc::getegid() } as i64);
        assert_eq!(int_of(dispatch("getpid", &[])), std::process::id() as i64);
        assert_eq!(int_of(dispatch("gettid", &[])), unsafe { libc::gettid() } as i64);
        for name in ["getuid", "getgid", "getegid", "gettid", "getpid"] {
            assert!(dispatch(name, &[Value::Int(0)]).is_err(), "{name} takes no arguments");
        }
        let pages = int_of(dispatch("sysconf", &[Value::Int(libc::_SC_PHYS_PAGES as i64)]));
        assert_eq!(pages, unsafe { libc::sysconf(libc::_SC_PHYS_PAGES) } as i64);
        assert!(pages > 0);
        assert!(dispatch("sysconf", &[]).is_err());
    }

    /// privdrop_v1.spl reads -1 as "root cannot be regained". Skipped when the
    /// tests run as root, where the call would change the test process.
    #[cfg(target_os = "linux")]
    #[test]
    fn setuid_and_setgid_to_root_are_refused_without_privilege() {
        if unsafe { libc::geteuid() } == 0 {
            return;
        }
        assert_eq!(int_of(dispatch("setuid", &[Value::Int(0)])), -1);
        assert_eq!(int_of(dispatch("setgid", &[Value::Int(0)])), -1);
        assert!(dispatch("setuid", &[]).is_err());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn readlinkat_fstatfs_and_ioctl_reach_libc_with_errno() {
        // readlinkat(AT_FDCWD, "/proc/self/exe") is the running test binary.
        let name = c_text("/proc/self/exe");
        let buffer = int_of(dispatch("malloc", &[Value::Int(4096)]));
        let n = int_of(dispatch(
            "readlinkat",
            &[Value::Int(libc::AT_FDCWD as i64), Value::Int(name), Value::Int(buffer), Value::Int(4096)],
        ));
        assert!(n > 0);
        let got = unsafe { std::slice::from_raw_parts(buffer as *const u8, n as usize) };
        assert_eq!(std::path::Path::new(std::str::from_utf8(got).unwrap()), std::env::current_exe().unwrap());
        assert!(dispatch("readlinkat", &[Value::Int(0), Value::Int(0), Value::Int(0)]).is_err());

        // fstatfs on an open directory fills the caller-owned statfs buffer.
        let root = c_text("/");
        let fd = int_of(dispatch("open", &[Value::Int(root), Value::Int((libc::O_RDONLY | libc::O_DIRECTORY) as i64)]));
        assert!(fd >= 0);
        let statfs_buf = int_of(dispatch("malloc", &[Value::Int(std::mem::size_of::<libc::statfs>() as i64)]));
        assert_eq!(int_of(dispatch("fstatfs", &[Value::Int(fd), Value::Int(statfs_buf)])), 0);
        let mut expected: libc::statfs = unsafe { std::mem::zeroed() };
        assert_eq!(unsafe { libc::fstatfs(fd as libc::c_int, &mut expected) }, 0);
        assert_eq!(unsafe { (*(statfs_buf as *const libc::statfs)).f_type }, expected.f_type);

        // A regular directory is not a terminal: ioctl(TCGETS) fails ENOTTY
        // in both the two- and three-argument forms, through the errno cell.
        let cell = int_of(dispatch(ERRNO_ADDRESS_NAME.unwrap(), &[]));
        assert_eq!(int_of(dispatch("ioctl", &[Value::Int(fd), Value::Int(libc::TCGETS as i64)])), -1);
        assert_eq!(unsafe { *(cell as *const i32) }, libc::ENOTTY);
        let termios = int_of(dispatch("malloc", &[Value::Int(std::mem::size_of::<libc::termios>() as i64)]));
        assert_eq!(
            int_of(dispatch("ioctl", &[Value::Int(fd), Value::Int(libc::TCGETS as i64), Value::Int(termios)])),
            -1
        );
        assert_eq!(unsafe { *(cell as *const i32) }, libc::ENOTTY);
        assert!(dispatch("ioctl", &[Value::Int(fd)]).is_err());

        assert_eq!(int_of(dispatch("close", &[Value::Int(fd)])), 0);
        for p in [name, buffer, root, statfs_buf, termios] {
            dispatch("free", &[Value::Int(p)]).unwrap();
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn directory_storage_externs_reach_libc_with_errno() {
        use std::os::unix::fs::PermissionsExt;

        let temp = tempfile::tempdir().unwrap();
        let dir = c_text(temp.path().to_str().unwrap());
        let dir_fd = int_of(dispatch(
            "open",
            &[Value::Int(dir), Value::Int((libc::O_RDONLY | libc::O_DIRECTORY) as i64)],
        ));
        assert!(dir_fd >= 0);
        let cell = int_of(dispatch(ERRNO_ADDRESS_NAME.unwrap(), &[]));

        // mkdirat creates a subdirectory and reports EEXIST on duplicate.
        let sub = c_text("sub");
        assert_eq!(
            int_of(dispatch("mkdirat", &[Value::Int(dir_fd), Value::Int(sub), Value::Int(0o700)])),
            0
        );
        assert!(temp.path().join("sub").is_dir());
        assert_eq!(
            int_of(dispatch("mkdirat", &[Value::Int(dir_fd), Value::Int(sub), Value::Int(0o700)])),
            -1
        );
        assert_eq!(unsafe { *(cell as *const i32) }, libc::EEXIST);

        // fchmod updates mode bits and reports EBADF on an invalid fd.
        let orig = c_text("orig");
        let file_fd = int_of(dispatch(
            "openat",
            &[
                Value::Int(dir_fd),
                Value::Int(orig),
                Value::Int((libc::O_CREAT | libc::O_RDWR | libc::O_CLOEXEC) as i64),
                Value::Int(0o600),
            ],
        ));
        assert!(file_fd >= 0);
        assert_eq!(int_of(dispatch("fchmod", &[Value::Int(file_fd), Value::Int(0o640)])), 0);
        assert_eq!(
            std::fs::metadata(temp.path().join("orig")).unwrap().permissions().mode() & 0o777,
            0o640
        );
        assert_eq!(int_of(dispatch("fchmod", &[Value::Int(-1), Value::Int(0o600)])), -1);
        assert_eq!(unsafe { *(cell as *const i32) }, libc::EBADF);

        // flock acquires and releases an exclusive non-blocking lock, and reports EBADF.
        assert_eq!(
            int_of(dispatch("flock", &[Value::Int(file_fd), Value::Int((libc::LOCK_EX | libc::LOCK_NB) as i64)])),
            0
        );
        assert_eq!(int_of(dispatch("flock", &[Value::Int(file_fd), Value::Int(libc::LOCK_UN as i64)])), 0);
        assert_eq!(int_of(dispatch("flock", &[Value::Int(-1), Value::Int(libc::LOCK_EX as i64)])), -1);
        assert_eq!(unsafe { *(cell as *const i32) }, libc::EBADF);
        assert_eq!(int_of(dispatch("close", &[Value::Int(file_fd)])), 0);

        // linkat creates a hard link and reports ENOENT for a missing source.
        let linked = c_text("linked");
        let missing = c_text("missing");
        assert_eq!(
            int_of(dispatch(
                "linkat",
                &[Value::Int(dir_fd), Value::Int(orig), Value::Int(dir_fd), Value::Int(linked), Value::Int(0)]
            )),
            0
        );
        assert!(temp.path().join("linked").exists());
        assert_eq!(
            int_of(dispatch(
                "linkat",
                &[Value::Int(dir_fd), Value::Int(missing), Value::Int(dir_fd), Value::Int(linked), Value::Int(0)]
            )),
            -1
        );
        assert_eq!(unsafe { *(cell as *const i32) }, libc::ENOENT);

        // renameat moves the linked entry and reports ENOENT for a missing source.
        let renamed = c_text("renamed");
        assert_eq!(
            int_of(dispatch(
                "renameat",
                &[Value::Int(dir_fd), Value::Int(linked), Value::Int(dir_fd), Value::Int(renamed)]
            )),
            0
        );
        assert!(!temp.path().join("linked").exists());
        assert!(temp.path().join("renamed").exists());
        assert_eq!(
            int_of(dispatch(
                "renameat",
                &[Value::Int(dir_fd), Value::Int(missing), Value::Int(dir_fd), Value::Int(renamed)]
            )),
            -1
        );
        assert_eq!(unsafe { *(cell as *const i32) }, libc::ENOENT);

        // unlinkat removes files and AT_REMOVEDIR directories, and reports ENOENT.
        assert_eq!(int_of(dispatch("unlinkat", &[Value::Int(dir_fd), Value::Int(orig), Value::Int(0)])), 0);
        assert_eq!(int_of(dispatch("unlinkat", &[Value::Int(dir_fd), Value::Int(renamed), Value::Int(0)])), 0);
        assert_eq!(
            int_of(dispatch("unlinkat", &[Value::Int(dir_fd), Value::Int(sub), Value::Int(libc::AT_REMOVEDIR as i64)])),
            0
        );
        assert!(!temp.path().join("sub").exists());
        assert_eq!(int_of(dispatch("unlinkat", &[Value::Int(dir_fd), Value::Int(missing), Value::Int(0)])), -1);
        assert_eq!(unsafe { *(cell as *const i32) }, libc::ENOENT);

        // Arity mismatches fail closed before calling libc.
        assert!(dispatch("mkdirat", &[Value::Int(dir_fd), Value::Int(sub)]).is_err());
        assert!(dispatch("fchmod", &[Value::Int(dir_fd)]).is_err());
        assert!(dispatch("linkat", &[Value::Int(dir_fd), Value::Int(orig), Value::Int(dir_fd), Value::Int(linked)]).is_err());
        assert!(dispatch("renameat", &[Value::Int(dir_fd), Value::Int(orig), Value::Int(dir_fd)]).is_err());
        assert!(dispatch("unlinkat", &[Value::Int(dir_fd), Value::Int(orig)]).is_err());
        assert!(dispatch("flock", &[Value::Int(dir_fd)]).is_err());

        assert_eq!(int_of(dispatch("close", &[Value::Int(dir_fd)])), 0);
        for p in [dir, sub, orig, linked, missing, renamed] {
            dispatch("free", &[Value::Int(p)]).unwrap();
        }
    }

    /// Only this host's errno spelling is claimed; every other spelling falls
    /// through to the explicit unknown-extern error.
    #[test]
    fn only_the_hosts_errno_owner_is_claimed() {
        let host = ERRNO_ADDRESS_NAME;
        assert!(
            host.is_some()
                || !cfg!(any(
                    target_os = "linux",
                    target_os = "macos",
                    target_os = "freebsd",
                    target_os = "netbsd",
                    target_os = "openbsd"
                )),
            "a mainstream Unix host must claim its errno owner"
        );
        for spelling in ALL_ERRNO_SPELLINGS {
            assert_eq!(is_supported_name(spelling), host == Some(*spelling), "{spelling}");
            if host != Some(*spelling) {
                assert!(dispatch(spelling, &[]).is_err(), "{spelling} must not be served on this host");
            }
        }
        if let Some(owner) = host {
            assert!(dispatch(owner, &[Value::Int(0)]).is_err(), "errno owner takes no arguments");
        }
    }

    #[test]
    fn rejects_wrong_arity_without_calling_libc() {
        assert!(dispatch("malloc", &[]).is_err());
        assert!(dispatch("malloc", &[Value::Int(8), Value::Int(8)]).is_err());
        assert!(dispatch("free", &[]).is_err());
        assert!(dispatch("readlink", &[Value::Int(0)]).is_err());
        assert!(dispatch("open", &[Value::Int(0)]).is_err());
    }

    #[test]
    fn malloc_free_round_trip_and_double_free_refused() {
        let addr = int_of(dispatch("malloc", &[Value::Int(16)]));
        assert_ne!(addr, 0);
        assert!(dispatch("free", &[Value::Int(addr)]).is_ok());
        assert!(dispatch("free", &[Value::Int(addr)]).is_err(), "double free must be refused");
        assert!(dispatch("free", &[Value::Int(0)]).is_ok(), "free(0) is a no-op");
        assert!(dispatch("free", &[Value::Int(0x1000)]).is_err(), "foreign pointer must be refused");
        assert_eq!(dispatch("malloc", &[Value::Int(0)]).unwrap(), Value::Int(0));
        assert_eq!(dispatch("malloc", &[Value::Int(-1)]).unwrap(), Value::Int(0));
    }

    #[test]
    fn null_pointers_fail_closed_without_calling_libc() {
        assert_eq!(dispatch("realpath", &[Value::Int(0), Value::Int(0)]).unwrap(), Value::Int(0));
        let buf = c_text("x");
        assert_eq!(
            dispatch("readlink", &[Value::Int(0), Value::Int(buf), Value::Int(1)]).unwrap(),
            Value::Int(-1)
        );
        if let Some(owner) = ERRNO_ADDRESS_NAME {
            let cell = int_of(dispatch(owner, &[]));
            assert_eq!(unsafe { *(cell as *const i32) }, libc::EINVAL);
        }
        dispatch("free", &[Value::Int(buf)]).unwrap();
    }

    #[test]
    fn resolves_a_real_path_and_reports_readlink_errno_through_the_cell() {
        let temp = tempfile::tempdir().unwrap();
        let file = temp.path().join("plain");
        std::fs::write(&file, b"x").unwrap();
        let input = c_text(file.to_str().unwrap());
        let resolved = int_of(dispatch("realpath", &[Value::Int(input), Value::Int(0)]));
        assert_ne!(resolved, 0);
        let resolved_text = unsafe { std::ffi::CStr::from_ptr(resolved as *const libc::c_char) };
        assert_eq!(
            std::path::Path::new(resolved_text.to_str().unwrap()),
            file.canonicalize().unwrap()
        );
        // The allocating realpath result is owned, so free accepts it once.
        dispatch("free", &[Value::Int(resolved)]).unwrap();
        assert!(dispatch("free", &[Value::Int(resolved)]).is_err());

        let out = c_text("..");
        let missing = c_text(temp.path().join("absent").to_str().unwrap());
        let Some(errno_name) = ERRNO_ADDRESS_NAME else {
            for p in [input, out, missing] {
                dispatch("free", &[Value::Int(p)]).unwrap();
            }
            return;
        };
        // readlink on a non-symlink fails with EINVAL; on a missing leaf, ENOENT.
        assert_eq!(int_of(dispatch("readlink", &[Value::Int(input), Value::Int(out), Value::Int(1)])), -1);
        let errno_cell = int_of(dispatch(errno_name, &[]));
        assert_eq!(errno_cell % 4, 0);
        // Rust work between the call and the read must not disturb the cell.
        let _noise = std::fs::metadata("/definitely/not/here");
        assert_eq!(unsafe { *(errno_cell as *const i32) }, libc::EINVAL);
        assert_eq!(int_of(dispatch("readlink", &[Value::Int(missing), Value::Int(out), Value::Int(1)])), -1);
        assert_eq!(unsafe { *(errno_cell as *const i32) }, libc::ENOENT);
        for p in [input, out, missing] {
            dispatch("free", &[Value::Int(p)]).unwrap();
        }
    }

    #[test]
    fn two_argument_open_reads_a_file_back() {
        let temp = tempfile::tempdir().unwrap();
        let file = temp.path().join("data");
        std::fs::write(&file, b"hello").unwrap();
        let path = c_text(file.to_str().unwrap());
        let fd = int_of(dispatch("open", &[Value::Int(path), Value::Int(libc::O_RDONLY as i64)]));
        assert!(fd >= 0);
        let buffer = c_text("     ");
        assert_eq!(int_of(dispatch("read", &[Value::Int(fd), Value::Int(buffer), Value::Int(5)])), 5);
        let bytes = unsafe { std::slice::from_raw_parts(buffer as *const u8, 5) };
        assert_eq!(bytes, b"hello");
        assert_eq!(int_of(dispatch("close", &[Value::Int(fd)])), 0);
        for p in [path, buffer] {
            dispatch("free", &[Value::Int(p)]).unwrap();
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn mkdirat_and_directory_storage_externs_run_through_interpreter() {
        let temp = tempfile::tempdir().unwrap();
        let dir_path = temp.path().to_str().unwrap();
        let src = format!(
            "\
extern fn malloc(size: u64) -> i64
extern fn free(ptr: i64)
extern fn open(path: i64, flags: i32, mode: u32) -> i32
extern fn openat(dirfd: i32, path: i64, flags: i32, mode: u32) -> i32
extern fn close(fd: i32) -> i32
extern fn mkdirat(parent: i32, name: i64, mode: u32) -> i32
extern fn fchmod(fd: i32, mode: u32) -> i32
extern fn linkat(sp: i32, s: i64, tp: i32, t: i64, flags: i32) -> i32
extern fn renameat(sp: i32, s: i64, tp: i32, t: i64) -> i32
extern fn unlinkat(parent: i32, name: i64, flags: i32) -> i32
extern fn flock(fd: i32, op: i32) -> i32
extern fn __errno_location() -> i64
extern fn rt_volatile_write_u8(addr: i64, byte: i64)
extern fn rt_volatile_read_u32(addr: i64) -> i64

fn cstr(s: text) -> i64:
    val n = s.len()
    val p = malloc((n + 1) as u64)
    var i = 0
    while i < n:
        rt_volatile_write_u8(p + i, s.byte_at(i))
        i = i + 1
    rt_volatile_write_u8(p + n, 0)
    p

fn probe() -> i64:
    val dir = cstr(\"{dir_path}\")
    val dfd = open(dir, {o_rdonly_dir}, 0u32)
    free(dir)
    if dfd < 0:
        return 1
    val sub = cstr(\"sub\")
    val r1 = mkdirat(dfd, sub, 448u32)
    val r2 = mkdirat(dfd, sub, 448u32)
    val e2 = rt_volatile_read_u32(__errno_location())
    val orig = cstr(\"orig\")
    val ffd = openat(dfd, orig, {o_creat_rdwr}, 384u32)
    val r3 = fchmod(ffd, 416u32)
    val r4 = flock(ffd, {lock_ex_nb})
    val r5 = flock(ffd, {lock_un})
    val _c1 = close(ffd)
    val lnk = cstr(\"lnk\")
    val r6 = linkat(dfd, orig, dfd, lnk, 0)
    val ren = cstr(\"ren\")
    val r7 = renameat(dfd, lnk, dfd, ren)
    val r8 = unlinkat(dfd, orig, 0)
    val r9 = unlinkat(dfd, ren, 0)
    val r10 = unlinkat(dfd, sub, {at_removedir})
    val _c2 = close(dfd)
    free(sub)
    free(orig)
    free(lnk)
    free(ren)
    if r1 == 0 and r2 == -1 and e2 == {eexist} and r3 == 0 and r4 == 0 and r5 == 0 and r6 == 0 and r7 == 0 and r8 == 0 and r9 == 0 and r10 == 0:
        return 42
    99

main = probe()
",
            o_rdonly_dir = libc::O_RDONLY | libc::O_DIRECTORY,
            o_creat_rdwr = libc::O_CREAT | libc::O_RDWR | libc::O_CLOEXEC,
            lock_ex_nb = libc::LOCK_EX | libc::LOCK_NB,
            lock_un = libc::LOCK_UN,
            at_removedir = libc::AT_REMOVEDIR,
            eexist = libc::EEXIST,
        );
        let module = simple_parser::Parser::new(&src).parse().expect("parse");
        let code = crate::interpreter::evaluate_module(&module.items).expect("evaluate");
        assert_eq!(code, 42);
    }
}
