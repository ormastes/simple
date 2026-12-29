//! High-level File Operations
//!
//! This module provides high-level file operations including:
//! - Canonicalize: Resolve absolute paths with symbolic links
//! - Read/Write: High-level text file I/O
//! - ReadLines: Read file as array of lines
//! - Append: Append text to files
//! - Binary I/O: Read/write raw bytes
//! - Copy: Copy files from source to destination
//! - Remove: Delete files
//! - Rename/Move: Move or rename files

use crate::value::collections::{
    rt_array_get, rt_array_len, rt_array_new, rt_array_new_uninit, rt_array_push,
    rt_byte_array_new, rt_string_data, rt_string_len, rt_string_new, rt_string_new_with_len_hash, RuntimeArray,
};
use crate::value::{HeapHeader, HeapObjectType, RuntimeValue};
use memmap2::MmapOptions;
#[cfg(test)]
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::fs::{File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
#[cfg(unix)]
use std::os::fd::AsRawFd;
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
#[cfg(windows)]
use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
use std::path::Path;
use std::sync::{Mutex, OnceLock};
use std::time::SystemTime;

const READ_FILE_CAPABILITY_ID: u64 = 0x2e97_865a_b851_28c3;
const WRITE_FILE_CAPABILITY_ID: u64 = 0x2fa1_6c1d_95e4_306a;

struct WriteAtCache {
    path: String,
    file: File,
    position: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct FileStamp {
    len: u64,
    modified: Option<SystemTime>,
}

struct MmapLenCache {
    path: String,
    stamp: FileStamp,
    len: i64,
}

thread_local! {
    static WRITE_AT_CACHE: RefCell<Option<WriteAtCache>> = const { RefCell::new(None) };
}

fn mmap_len_cache() -> &'static Mutex<Option<MmapLenCache>> {
    static CACHE: OnceLock<Mutex<Option<MmapLenCache>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(None))
}

#[cfg(test)]
fn security_metadata_id(value: &str) -> u64 {
    let mut hash = 0xcbf29ce484222325_u64;
    for byte in value.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    hash
}

fn runtime_capability_allowed(capability_id: u64) -> bool {
    crate::security_runtime::rt_security_sandbox_capability_allowed(capability_id)
}

fn file_stamp(path: &Path) -> Option<FileStamp> {
    let metadata = std::fs::metadata(path).ok()?;
    Some(FileStamp {
        len: metadata.len(),
        modified: metadata.modified().ok(),
    })
}

#[cfg(unix)]
fn write_all_cached_at(file: &File, data: &[u8], offset: usize, sequential: bool) -> bool {
    let fd = file.as_raw_fd();
    let mut written = 0usize;
    while written < data.len() {
        let ptr = unsafe { data.as_ptr().add(written) } as *const libc::c_void;
        let len = data.len() - written;
        let rc = if sequential {
            unsafe { libc::write(fd, ptr, len) }
        } else {
            unsafe { libc::pwrite(fd, ptr, len, (offset + written) as libc::off_t) }
        };
        if rc <= 0 {
            return false;
        }
        written += rc as usize;
    }
    true
}

#[cfg(not(unix))]
fn write_all_cached_at(file: &mut File, data: &[u8], offset: usize, sequential: bool) -> bool {
    if !sequential && file.seek(SeekFrom::Start(offset as u64)).is_err() {
        return false;
    }
    file.write_all(data).is_ok()
}

fn invalidate_file_caches(path: &str) {
    WRITE_AT_CACHE.with(|cache| {
        let mut guard = cache.borrow_mut();
        if guard.as_ref().map(|cached| cached.path.as_str()) == Some(path) {
            *guard = None;
        }
    });
    invalidate_read_mmap_caches(path);
}

fn invalidate_read_mmap_caches(path: &str) {
    if let Ok(mut guard) = mmap_len_cache().lock() {
        if guard.as_ref().map(|cached| cached.path.as_str()) == Some(path) {
            *guard = None;
        }
    }
}

/// Drop all cached file reads. A spawned subprocess can rewrite arbitrary files
/// without going through this process's write path, so the per-path stamp check
/// can still be fooled by a same-length rewrite landing in the same filesystem
/// mtime tick. Clearing the read caches after a subprocess runs guarantees the
/// next read reflects on-disk state. Cheap: these are single-slot caches.
pub fn invalidate_all_read_caches() {
    if let Ok(mut guard) = mmap_len_cache().lock() {
        *guard = None;
    }
}

fn tagged_text_to_bytes(value: i64) -> Option<&'static [u8]> {
    let text = RuntimeValue::from_raw(value as u64);
    let len = rt_string_len(text);
    if len < 0 {
        return None;
    }
    let data = rt_string_data(text);
    if data.is_null() {
        return None;
    }
    unsafe { Some(std::slice::from_raw_parts(data, len as usize)) }
}

fn tagged_text_to_str(value: i64) -> Option<&'static str> {
    std::str::from_utf8(tagged_text_to_bytes(value)?).ok()
}

unsafe fn path_from_raw_or_tagged(path_ptr: *const u8, path_len: u64) -> Option<&'static str> {
    if path_len == 0 {
        let tagged = path_ptr as i64;
        if RuntimeValue::from_raw(tagged as u64).is_heap() {
            return tagged_text_to_str(tagged);
        }
    }
    if path_ptr.is_null() {
        return None;
    }
    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    std::str::from_utf8(path_bytes).ok()
}

fn string_to_tagged_text(value: &str) -> i64 {
    rt_string_new(value.as_ptr(), value.len() as u64).to_raw() as i64
}

pub(crate) unsafe fn bytes_to_runtime_array(bytes: &[u8]) -> RuntimeValue {
    if bytes.is_empty() {
        return rt_byte_array_new(0);
    }
    let array_handle = rt_byte_array_new(bytes.len() as u64);
    if array_handle.is_nil() {
        return RuntimeValue::NIL;
    }
    let arr = array_handle.as_heap_ptr() as *mut RuntimeArray;
    if arr.is_null() || (*arr).data.is_null() {
        return RuntimeValue::NIL;
    }
    std::ptr::copy_nonoverlapping(bytes.as_ptr(), (*arr).data as *mut u8, bytes.len());
    (*arr).len = bytes.len() as u64;
    array_handle
}

/// Canonicalize a file path: the ONE cross-engine contract.
///
/// Returns the real absolute path with every symlink resolved (realpath(3)
/// semantics; on Windows `GetFinalPathNameByHandleW`, which also expands 8.3
/// short names, with the `\\?\` verbatim prefix stripped). The path must
/// exist. Failure (missing path, unreadable component, invalid UTF-8, null
/// pointer) returns `NIL` -- the same explicit failure value on every engine.
///
/// The interpreter twin (compiler/src/interpreter_extern/file_io.rs) and the
/// C runtime (src/runtime/runtime_native.c) implement this identical contract;
/// the pure-Simple owner (src/runtime/simple_core/core_fs.spl) delegates to
/// libc realpath and therefore reports NIL on SimpleOS, whose libc returns
/// ENOSYS by design. This used to be a lexical "join cwd, drop . and .."
/// normalization that never touched the filesystem, so `/tmp` stayed `/tmp`
/// on a native macOS build but became `/private/tmp` under the interpreter.
/// The comment justifying that ("libc::realpath segfaults in self-hosted
/// binaries") is refuted in-tree: `rt_path_absolute` in path.rs has always
/// called `Path::canonicalize`, and the C `rt_path_absolute` calls realpath.
#[no_mangle]
pub unsafe extern "C" fn rt_file_canonicalize(path_ptr: *const u8, path_len: u64) -> RuntimeValue {
    if path_ptr.is_null() {
        return RuntimeValue::NIL;
    }

    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return RuntimeValue::NIL,
    };
    if path_str.is_empty() {
        return RuntimeValue::NIL;
    }

    match std::fs::canonicalize(Path::new(path_str)) {
        Ok(canonical) => {
            let text = super::path::strip_verbatim_prefix(canonical.to_string_lossy().into_owned());
            rt_string_new(text.as_ptr(), text.len() as u64)
        }
        Err(_) => RuntimeValue::NIL,
    }
}

/// Read entire file as text
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_file_read_text(path_ptr: *const u8, path_len: u64) -> RuntimeValue {
    if !runtime_capability_allowed(READ_FILE_CAPABILITY_ID) {
        return RuntimeValue::NIL;
    }
    if path_ptr.is_null() {
        return RuntimeValue::NIL;
    }

    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return RuntimeValue::NIL,
    };

    let path = Path::new(path_str);
    let stamp = match file_stamp(path) {
        Some(stamp) => stamp,
        None => return RuntimeValue::NIL,
    };

    match File::open(path) {
        Ok(mut file) => {
            // Do NOT size the read buffer from `stamp.len` (stat(2) st_size):
            // pseudo-filesystems (procfs, sysfs, etc.) report st_size == 0 for
            // files that generate content on read, so a stat-sized buffer
            // reads zero bytes and silently "succeeds" with an empty string
            // instead of the real content (e.g. rt_file_read_text("/proc/meminfo")
            // always returned "" rather than the meminfo text). Read to EOF
            // instead, using the stat length only as a capacity hint.
            let mut raw = Vec::with_capacity(stamp.len as usize);
            if file.read_to_end(&mut raw).is_err() || std::str::from_utf8(&raw).is_err() {
                return RuntimeValue::NIL;
            }
            // Source admission hashes the on-disk bytes. Preserve CRLF and
            // standalone CR just like the C runtime and bounded reader;
            // newline interpretation belongs to the consumer.
            // Allocate via rt_string_new (no process-global cache): sets
            // STRING_HASH_UNCOMPUTED, tracks transient/session heap scopes, and
            // avoids returning unflagged shared pointers across drops/writes.
            rt_string_new(raw.as_ptr(), raw.len() as u64)
        }
        Err(_) => RuntimeValue::NIL,
    }
}

/// Why the last `rt_file_read_regular_no_follow_bounded` call returned `NIL`.
///
/// That function has eight indistinguishable `NIL` returns, and its Simple
/// caller can only report "returned nil". The Stage 2 bootstrap failure stayed
/// unexplainable across many sessions for exactly that reason: the AOT
/// diagnostic was written successfully, read back as nil, and nothing could say
/// which admission arm rejected it. `rt_secure_temp_dir_diag` solved the same
/// problem for the staging directory; this is its counterpart for the reader.
/// Starts at a sentinel rather than zero so a readout is never ambiguous:
/// `READ_NF_NEVER_CALLED` means the reader never ran, `READ_NF_OK` means it
/// succeeded, 1..=10 name a rejected arm, and a literal 0 means this diagnostic
/// extern is itself unresolved in the lane that read it. Zero used to collapse
/// all three of those onto one number, which is how a readout of "arm 0" got
/// read as a success it was not.
/// Thread-local, NOT a global. A process-wide cell is worthless here: the
/// bootstrap reads with 24 jobs in flight, so a concurrent successful read on
/// another thread overwrites the code before the failing caller can report it.
/// Measured — the first cut was a global atomic and answered "read succeeded"
/// for a call that had plainly returned nil.
thread_local! {
    static READ_NO_FOLLOW_LAST_FAILURE: std::cell::Cell<i64> =
        const { std::cell::Cell::new(READ_NF_NEVER_CALLED) };
}

// Failure-arm codes. Small integers so the value crosses the SFFI boundary
// without allocating inside a path that is already failing.
const READ_NF_NEVER_CALLED: i64 = 77;
const READ_NF_OK: i64 = 100;
const READ_NF_CAPABILITY: i64 = 1;
const READ_NF_BAD_ARGS: i64 = 2;
const READ_NF_BAD_UTF8_PATH: i64 = 3;
const READ_NF_OPEN: i64 = 4;
const READ_NF_METADATA: i64 = 5;
const READ_NF_NOT_REGULAR: i64 = 6;
const READ_NF_TOO_LARGE: i64 = 7;
const READ_NF_REPARSE: i64 = 8;
const READ_NF_READ: i64 = 9;
const READ_NF_BAD_UTF8_CONTENT: i64 = 10;
/// Created, but the value did not decode as a heap string on the way out.
/// This separates "the string was born bad" from "it went bad after crossing
/// into Simple" -- the caller sees a present-but-undecodable text? and cannot
/// tell those apart, and they have completely different owners.
const READ_NF_BORN_UNDECODABLE: i64 = 101;

fn read_no_follow_fail(code: i64) -> RuntimeValue {
    READ_NO_FOLLOW_LAST_FAILURE.with(|cell| cell.set(code));
    RuntimeValue::NIL
}

/// Read the arm code recorded by the most recent bounded no-follow read.
#[no_mangle]
pub extern "C" fn rt_file_read_regular_no_follow_last_failure() -> i64 {
    READ_NO_FOLLOW_LAST_FAILURE.with(|cell| cell.get())
}

/// Open, classify, and bounded-read one regular file through the same handle.
///
/// Rust twin of the C `rt_read_regular_no_follow_buffer` static helper in
/// `src/runtime/runtime_native.c`: one admission + bounded read shared by the
/// text and byte-array entry points, so both lanes factor the same arm codes
/// through one helper. Unix uses `O_NOFOLLOW`; Windows opens the reparse point
/// itself and rejects reparse-point and directory attributes from that handle.
/// Unsupported hosts fail closed with the same arm 9 as the C lane.
///
/// Does NOT check the read capability (callers do) and does NOT UTF-8-validate
/// the content (the text caller does). Returns the arm code (`READ_NF_OK` on
/// success) plus the raw bytes; an allocated empty `Vec` remains a successful
/// empty-file result.
fn zeroize_vec(buf: &mut Vec<u8>) {
    for b in buf.iter_mut() {
        unsafe { std::ptr::write_volatile(b, 0) };
    }
    std::sync::atomic::compiler_fence(std::sync::atomic::Ordering::SeqCst);
}

unsafe fn rt_read_regular_no_follow_buffer(
    path_ptr: *const u8,
    path_len: u64,
    max_bytes: i64,
) -> (i64, Vec<u8>) {
    if path_ptr.is_null() || max_bytes < 0 {
        return (READ_NF_BAD_ARGS, Vec::new());
    }
    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(path) if !path.is_empty() && !path.as_bytes().contains(&0) => path,
        _ => return (READ_NF_BAD_UTF8_PATH, Vec::new()),
    };
    let path = Path::new(path_str);
    let mut options = OpenOptions::new();
    options.read(true);
    #[cfg(unix)]
    // Reach same-handle admission even for a FIFO with no writer.
    options.custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_NONBLOCK);
    #[cfg(windows)]
    options.custom_flags(0x0020_0000); // FILE_FLAG_OPEN_REPARSE_POINT
    #[cfg(not(any(unix, windows)))]
    return (READ_NF_READ, Vec::new());
    let mut file = match options.open(path) {
        Ok(file) => file,
        Err(_) => return (READ_NF_OPEN, Vec::new()),
    };
    let metadata = match file.metadata() {
        Ok(metadata) => metadata,
        Err(_) => return (READ_NF_METADATA, Vec::new()),
    };
    if !metadata.is_file() {
        return (READ_NF_NOT_REGULAR, Vec::new());
    }
    if metadata.len() > max_bytes as u64 {
        return (READ_NF_TOO_LARGE, Vec::new());
    }
    #[cfg(windows)]
    if metadata.file_attributes() & 0x0000_0400 != 0 {
        // FILE_ATTRIBUTE_REPARSE_POINT
        return (READ_NF_REPARSE, Vec::new());
    }
    let read_limit = match (max_bytes as u64).checked_add(1) {
        Some(limit) => limit,
        None => return (READ_NF_TOO_LARGE, Vec::new()),
    };
    let initial_cap = (metadata.len() as usize)
        .saturating_add(1)
        .min(read_limit as usize);
    let mut raw = Vec::with_capacity(initial_cap);
    let mut bounded = file.take(read_limit);
    if bounded.read_to_end(&mut raw).is_err() {
        zeroize_vec(&mut raw);
        return (READ_NF_READ, Vec::new());
    }
    if raw.len() as i64 > max_bytes {
        zeroize_vec(&mut raw);
        return (READ_NF_TOO_LARGE, Vec::new());
    }
    (READ_NF_OK, raw)
}

#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_file_read_regular_no_follow_bounded(
    path_ptr: *const u8,
    path_len: u64,
    max_bytes: i64,
) -> RuntimeValue {
    if !runtime_capability_allowed(READ_FILE_CAPABILITY_ID) {
        return read_no_follow_fail(READ_NF_CAPABILITY);
    }
    let (code, raw) = rt_read_regular_no_follow_buffer(path_ptr, path_len, max_bytes);
    if code != READ_NF_OK {
        return read_no_follow_fail(code);
    }
    if std::str::from_utf8(&raw).is_err() {
        return read_no_follow_fail(READ_NF_BAD_UTF8_CONTENT);
    }
    let value = rt_string_new(raw.as_ptr(), raw.len() as u64);
    let born_len = crate::value::collections::rt_string_len(value);
    let code = if born_len == raw.len() as i64 {
        READ_NF_OK
    } else {
        READ_NF_BORN_UNDECODABLE
    };
    READ_NO_FOLLOW_LAST_FAILURE.with(|cell| cell.set(code));
    value
}

/// Raw pointer/length ABI twin of [`rt_file_read_text`] for the low-level sffi
/// tier (`src/compiler/70.backend/sffi_minimal.spl`). Distinct name so the raw
/// `(ptr, len) -> i64?` view never shares a name with the typed
/// `(text) -> text?` view: the seed keys extern return types by bare name.
#[no_mangle]
pub unsafe extern "C" fn rt_file_read_text_raw(path_ptr: *const u8, path_len: u64) -> RuntimeValue {
    rt_file_read_text(path_ptr, path_len)
}

/// Raw pointer/length ABI twin of [`rt_file_read_regular_no_follow_bounded`];
/// see [`rt_file_read_text_raw`].
#[no_mangle]
pub unsafe extern "C" fn rt_file_read_regular_no_follow_bounded_raw(
    path_ptr: *const u8,
    path_len: u64,
    max_bytes: i64,
) -> RuntimeValue {
    rt_file_read_regular_no_follow_bounded(path_ptr, path_len, max_bytes)
}

/// Byte-array sibling of `rt_file_read_regular_no_follow_bounded` for binary
/// payloads (images, archives). Identical admission arms and bound (O_NOFOLLOW
/// open, regular-file check via metadata, hard byte cap, EINTR-safe bounded
/// read via `Read::take`); the content is returned as a `[u8]` byte-array
/// RuntimeValue instead of being UTF-8 decoded, which the text form must
/// reject. Second lane of the C `rt_file_read_regular_no_follow_bounded_bytes`
/// in `src/runtime/runtime_native.c`.
#[no_mangle]
pub unsafe extern "C" fn rt_file_read_regular_no_follow_bounded_bytes(
    path_ptr: *const u8,
    path_len: u64,
    max_bytes: i64,
) -> RuntimeValue {
    if !runtime_capability_allowed(READ_FILE_CAPABILITY_ID) {
        return read_no_follow_fail(READ_NF_CAPABILITY);
    }
    let (code, mut raw) = rt_read_regular_no_follow_buffer(path_ptr, path_len, max_bytes);
    if code != READ_NF_OK {
        zeroize_vec(&mut raw);
        return read_no_follow_fail(code);
    }
    let value = bytes_to_runtime_array(&raw);
    zeroize_vec(&mut raw);
    READ_NO_FOLLOW_LAST_FAILURE.with(|cell| cell.set(READ_NF_OK));
    value
}

/// Read entire file as text (RuntimeValue wrapper)
/// Takes a RuntimeValue string, extracts ptr/len, and calls rt_file_read_text.
/// Returns the string directly on success, NIL on failure.
/// (Compiled Simple code expects a plain string, not an Option/Enum wrapper.)
#[no_mangle]
pub unsafe extern "C" fn rt_file_read_text_rv(path: RuntimeValue) -> RuntimeValue {
    use crate::value::collections::{rt_string_data, rt_string_len};
    if path.is_nil() || path.0 == 0 {
        return RuntimeValue::NIL;
    }
    let len = rt_string_len(path);
    let ptr = rt_string_data(path);
    if ptr.is_null() {
        return RuntimeValue::NIL;
    }
    rt_file_read_text(ptr, len as u64)
}

/// Atomically write `content` to `path` (RuntimeValue text args, mirrors the C
/// runtime's `rt_file_atomic_write` in `src/runtime/runtime_native.c`).
///
/// Semantics kept identical to the C definition: reject empty or NUL-bearing
/// paths, create missing parent directories, write to a same-directory temp
/// file, then `rename()` over the target. On Unix, an existing target's mode
/// is preserved. Returns 1 on success, 0 on any failure.
///
/// This lives in the Rust runtime staticlib because the single-file
/// `compile --native` link resolves `libsimple_runtime.a` from the cargo
/// target dirs BEFORE `build/simple-core` (see
/// `NativeBinaryOptions::find_runtime_library_path_for_target`), and the Rust
/// archive lacked the symbol — `use std.nogc_sync_mut.enterprise_store.store`
/// therefore failed with `codegen: undefined symbol: rt_file_atomic_write`
/// (doc/08_tracking/bug/native_link_missing_rt_file_atomic_write_2026-08-17.md).
#[no_mangle]
pub unsafe extern "C" fn rt_file_atomic_write(path: RuntimeValue, content: RuntimeValue) -> i64 {
    rt_file_atomic_write_impl(path, content, None)
}

/// Explicit-mode core-C twin. Windows owner-only writes use a protected
/// DACL on the staging file before content is written.
#[no_mangle]
pub unsafe extern "C" fn rt_file_atomic_write_mode(path: RuntimeValue, content: RuntimeValue, mode: i32) -> i64 {
    rt_file_atomic_write_impl(path, content, Some(mode))
}

// Failure record read back by `rt_file_atomic_write_last_error`. Same packed
// layout and step/domain ids as the C twin in src/runtime/runtime_native.c
// (`spl_file_atomic_write_steps` / `_domains`, 1-based, append only):
// domain << 40 | step << 32 | code (errno or Win32 error); 0 = no failure
// since the last atomic write began. Thread-local, so concurrent writers never
// overwrite each other's record and no lock is taken; the success path pays one
// cell store at entry. The interpreter lane records into this same cell.
pub const ATOMIC_WRITE_STEP_PATH_CONTRACT: i64 = 1;
pub const ATOMIC_WRITE_STEP_PATH_DECODE: i64 = 2;
pub const ATOMIC_WRITE_STEP_PARENT_CREATE: i64 = 4;
pub const ATOMIC_WRITE_STEP_PRIVATE_WRITE: i64 = 5;
pub const ATOMIC_WRITE_STEP_TEMP_OPEN: i64 = 8;
pub const ATOMIC_WRITE_STEP_WRITE: i64 = 10;
pub const ATOMIC_WRITE_STEP_PRESERVE_MODE: i64 = 12;
pub const ATOMIC_WRITE_STEP_SET_MODE: i64 = 13;
pub const ATOMIC_WRITE_STEP_COMMIT: i64 = 14;
pub const ATOMIC_WRITE_STEP_RENAME: i64 = 16;
pub const ATOMIC_WRITE_STEP_CONTENT_CONTRACT: i64 = 17;
pub const ATOMIC_WRITE_DOMAIN_CONTRACT: i64 = 1;
pub const ATOMIC_WRITE_DOMAIN_PROVIDER: i64 = 2;
pub const ATOMIC_WRITE_DOMAIN_CRT: i64 = 4;

thread_local! {
    static ATOMIC_WRITE_LAST_ERROR: std::cell::Cell<i64> = const { std::cell::Cell::new(0) };
}

/// Clear this thread's atomic-write failure record (called at write entry).
pub fn atomic_write_clear_last_error() {
    ATOMIC_WRITE_LAST_ERROR.with(|cell| cell.set(0));
}

/// Record a failed atomic-write step; `code` is the OS error (0 if none).
pub fn atomic_write_record_failure(step: i64, domain: i64, code: i64) {
    let word = (domain << 40) | (step << 32) | (code & 0xffff_ffff);
    ATOMIC_WRITE_LAST_ERROR.with(|cell| cell.set(word));
}

/// Record an `io::Error` for `step`: crt domain with its errno when the OS
/// reported one, else provider/0.
pub fn atomic_write_record_io_failure(step: i64, error: &std::io::Error) {
    match error.raw_os_error() {
        Some(code) => atomic_write_record_failure(step, ATOMIC_WRITE_DOMAIN_CRT, code as i64),
        None => atomic_write_record_failure(step, ATOMIC_WRITE_DOMAIN_PROVIDER, 0),
    }
}

/// Packed failure word of this thread's most recent atomic write; 0 after a
/// success. C twin in src/runtime/runtime_native.c.
#[no_mangle]
pub extern "C" fn rt_file_atomic_write_last_error() -> i64 {
    ATOMIC_WRITE_LAST_ERROR.with(|cell| cell.get())
}

fn atomic_write_staging_file(temp_path: &Path, content: &[u8], mode: Option<i32>) -> Result<(), (i64, std::io::Error)> {
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    options.mode(if mode.is_some() { 0o600 } else { 0o666 }); // plain writes take the umask
    // A failed exclusive open never transfers ownership of an existing path.
    let mut file = options.open(temp_path).map_err(|e| (ATOMIC_WRITE_STEP_TEMP_OPEN, e))?;
    let write_result = (|| -> Result<(), (i64, std::io::Error)> {
        file.write_all(content).map_err(|e| (ATOMIC_WRITE_STEP_WRITE, e))?;
        #[cfg(unix)]
        if let Some(mode) = mode {
            use std::os::unix::fs::PermissionsExt;
            file.set_permissions(std::fs::Permissions::from_mode((mode as u32) & 0o7777))
                .map_err(|e| (ATOMIC_WRITE_STEP_SET_MODE, e))?;
        }
        #[cfg(windows)]
        if let Some(mode) = mode {
            let mut permissions = file.metadata().map_err(|e| (ATOMIC_WRITE_STEP_SET_MODE, e))?.permissions();
            permissions.set_readonly(mode & 0o200 == 0);
            file.set_permissions(permissions).map_err(|e| (ATOMIC_WRITE_STEP_SET_MODE, e))?;
        }
        file.sync_all().map_err(|e| (ATOMIC_WRITE_STEP_COMMIT, e))?;
        Ok(())
    })();
    drop(file);
    if write_result.is_err() {
        let _ = std::fs::remove_file(temp_path);
    }
    write_result
}

unsafe fn rt_file_atomic_write_impl(path: RuntimeValue, content: RuntimeValue, mode: Option<i32>) -> i64 {
    use crate::value::collections::{rt_string_data, rt_string_len};
    atomic_write_clear_last_error();

    let decode = |v: RuntimeValue| -> Option<Vec<u8>> {
        if v.is_nil() || v.0 == 0 {
            return None;
        }
        let len = rt_string_len(v);
        if len < 0 {
            return None;
        }
        let ptr = rt_string_data(v);
        if ptr.is_null() {
            return None;
        }
        Some(std::slice::from_raw_parts(ptr, len as usize).to_vec())
    };

    let path_bytes = match decode(path) {
        Some(b) if !b.is_empty() && !b.contains(&0) => b,
        _ => {
            atomic_write_record_failure(ATOMIC_WRITE_STEP_PATH_CONTRACT, ATOMIC_WRITE_DOMAIN_CONTRACT, 0);
            return 0;
        }
    };
    let content_bytes = match decode(content) {
        Some(b) => b,
        None => {
            atomic_write_record_failure(ATOMIC_WRITE_STEP_CONTENT_CONTRACT, ATOMIC_WRITE_DOMAIN_CONTRACT, 0);
            return 0;
        }
    };
    atomic_write_path_bytes(&path_bytes, &content_bytes, mode)
}

unsafe fn atomic_write_path_bytes(path_bytes: &[u8], content_bytes: &[u8], mode: Option<i32>) -> i64 {
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s.to_string(),
        Err(_) => {
            atomic_write_record_failure(ATOMIC_WRITE_STEP_PATH_DECODE, ATOMIC_WRITE_DOMAIN_PROVIDER, 0);
            return 0;
        }
    };
    let target = std::path::PathBuf::from(&path_str);

    #[cfg(unix)]
    let existing_mode = std::fs::metadata(&target).ok().map(|m| {
        use std::os::unix::fs::PermissionsExt;
        m.permissions().mode()
    });

    if let Some(parent) = target.parent() {
        if !parent.as_os_str().is_empty() && !parent.exists() {
            if let Err(error) = std::fs::create_dir_all(parent) {
                atomic_write_record_io_failure(ATOMIC_WRITE_STEP_PARENT_CREATE, &error);
                return 0;
            }
        }
    }

    #[cfg(windows)]
    if let Some(private_mode) = mode.filter(|value| value & 0o77 == 0) {
        extern "C" {
            fn rt_hosted_fs_private_atomic_write_utf8(path: *const u8, path_len: u64,
                content: *const u8, content_len: u64, mode: i32) -> i32;
        }
        let ok = rt_hosted_fs_private_atomic_write_utf8(path_bytes.as_ptr(),
            path_bytes.len() as u64, content_bytes.as_ptr(), content_bytes.len() as u64, private_mode) != 0;
        if !ok {
            atomic_write_record_failure(ATOMIC_WRITE_STEP_PRIVATE_WRITE, ATOMIC_WRITE_DOMAIN_PROVIDER, 0);
        }
        return i64::from(ok);
    }

    static SEQUENCE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let temp_path = std::path::PathBuf::from(format!(
        "{}.tmp.{}.{}",
        path_str,
        std::process::id(),
        SEQUENCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));

    if let Err((step, error)) = atomic_write_staging_file(&temp_path, content_bytes, mode) {
        atomic_write_record_io_failure(step, &error);
        return 0;
    }

    #[cfg(unix)]
    if let Some(mode) = existing_mode.filter(|_| mode.is_none()) {
        use std::os::unix::fs::PermissionsExt;
        if let Err(error) = std::fs::set_permissions(&temp_path, std::fs::Permissions::from_mode(mode)) {
            atomic_write_record_io_failure(ATOMIC_WRITE_STEP_PRESERVE_MODE, &error);
            let _ = std::fs::remove_file(&temp_path);
            return 0;
        }
    }

    // Uncoordinated same-path writers are allowed; a Windows replace can fail
    // transiently while the target is held, so retry here, never in callers.
    let attempts = if cfg!(windows) { 8 } else { 1 };
    let mut moved = false;
    let mut rename_error = None;
    for attempt in 0..attempts {
        match std::fs::rename(&temp_path, &target) {
            Ok(()) => moved = true,
            Err(error) => rename_error = Some(error),
        }
        if moved {
            break;
        }
        if attempt + 1 < attempts {
            std::thread::sleep(std::time::Duration::from_millis(1 << attempt));
        }
    }
    if !moved {
        if let Some(error) = rename_error {
            atomic_write_record_io_failure(ATOMIC_WRITE_STEP_RENAME, &error);
        }
        let _ = std::fs::remove_file(&temp_path);
        return 0;
    }
    1
}

/// Byte twin of `rt_file_atomic_write`; C twin in `runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_file_atomic_write_bytes_array(path: RuntimeValue, data: RuntimeValue) -> bool {
    atomic_write_clear_last_error();
    let path_ptr = rt_string_data(path);
    let path_len = rt_string_len(path);
    if path_ptr.is_null() || path_len <= 0 {
        atomic_write_record_failure(ATOMIC_WRITE_STEP_PATH_CONTRACT, ATOMIC_WRITE_DOMAIN_CONTRACT, 0);
        return false;
    }
    let Some(bytes) = crate::value::collections::byte_array_bytes(data) else {
        atomic_write_record_failure(ATOMIC_WRITE_STEP_CONTENT_CONTRACT, ATOMIC_WRITE_DOMAIN_CONTRACT, 0);
        return false;
    };
    let path_bytes = unsafe { std::slice::from_raw_parts(path_ptr, path_len as usize) };
    if path_bytes.contains(&0) {
        atomic_write_record_failure(ATOMIC_WRITE_STEP_PATH_CONTRACT, ATOMIC_WRITE_DOMAIN_CONTRACT, 0);
        return false;
    }
    unsafe { atomic_write_path_bytes(path_bytes, &bytes, None) != 0 }
}

/// Write text to file
#[no_mangle]
pub unsafe extern "C" fn rt_file_write_text(
    path_ptr: *const u8,
    path_len: u64,
    content_ptr: *const u8,
    content_len: u64,
) -> bool {
    if !runtime_capability_allowed(WRITE_FILE_CAPABILITY_ID) {
        return false;
    }
    if path_ptr.is_null() || content_ptr.is_null() {
        return false;
    }

    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };

    let content_bytes = std::slice::from_raw_parts(content_ptr, content_len as usize);
    let content_str = match std::str::from_utf8(content_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };

    invalidate_file_caches(path_str);
    std::fs::write(path_str, content_str).is_ok()
}
#[cfg(windows)]
mod win_excl {
    //! Windows twin of the POSIX `O_EXCL|O_NOFOLLOW` copy and `link()`+inode
    //! recheck: C counterpart is `src/runtime/platform/runtime_win_excl_file.h`.
    use std::fs::{File, OpenOptions};
    use std::io::{Read, Write};
    use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
    use std::os::windows::io::AsRawHandle;
    use std::path::{Path, PathBuf};
    use windows_sys::Win32::Storage::FileSystem::{GetFileInformationByHandle, BY_HANDLE_FILE_INFORMATION};

    const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
    const FILE_ATTRIBUTE_DIRECTORY: u32 = 0x10;
    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x400;
    const SHARE_ALL: u32 = 0x7;

    pub unsafe fn paths(sp: *const u8, sl: u64, dp: *const u8, dl: u64) -> Option<(PathBuf, PathBuf)> {
        if sp.is_null() || dp.is_null() || sl == 0 || dl == 0 {
            return None;
        }
        let s = std::slice::from_raw_parts(sp, sl as usize);
        let d = std::slice::from_raw_parts(dp, dl as usize);
        if s.contains(&0) || d.contains(&0) {
            return None;
        }
        Some((PathBuf::from(std::str::from_utf8(s).ok()?), PathBuf::from(std::str::from_utf8(d).ok()?)))
    }

    fn file_id(f: &File) -> Option<(u32, u32, u32)> {
        let mut info: BY_HANDLE_FILE_INFORMATION = unsafe { std::mem::zeroed() };
        if unsafe { GetFileInformationByHandle(f.as_raw_handle() as _, &mut info) } == 0 {
            return None;
        }
        Some((info.dwVolumeSerialNumber, info.nFileIndexHigh, info.nFileIndexLow))
    }

    /// Open `p` without following a reparse point; it must be a regular file.
    fn open_regular_no_follow(p: &Path) -> Option<File> {
        let f = OpenOptions::new()
            .read(true)
            .share_mode(SHARE_ALL)
            .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
            .open(p)
            .ok()?;
        let attrs = f.metadata().ok()?.file_attributes();
        if attrs & (FILE_ATTRIBUTE_REPARSE_POINT | FILE_ATTRIBUTE_DIRECTORY) != 0 {
            return None;
        }
        Some(f)
    }

    pub fn copy_create_excl_no_follow(src: &Path, dst: &Path) -> bool {
        let mut input = match open_regular_no_follow(src) {
            Some(f) => f,
            None => return false,
        };
        let mut output = match OpenOptions::new()
            .write(true)
            .create_new(true)
            .share_mode(0)
            .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
            .open(dst)
        {
            Ok(f) => f,
            Err(_) => return false,
        };
        let mut buf = vec![0u8; 65536];
        let mut ok = true;
        loop {
            match input.read(&mut buf) {
                Ok(0) => break,
                Ok(n) => {
                    if output.write_all(&buf[..n]).is_err() {
                        ok = false;
                        break;
                    }
                }
                Err(_) => {
                    ok = false;
                    break;
                }
            }
        }
        ok = ok && output.sync_all().is_ok();
        drop(output);
        drop(input);
        if !ok {
            let _ = std::fs::remove_file(dst);
        }
        ok
    }

    pub fn link_create_excl_no_follow(src: &Path, dst: &Path) -> bool {
        let input = match open_regular_no_follow(src) {
            Some(f) => f,
            None => return false,
        };
        let src_id = match file_id(&input) {
            Some(id) => id,
            None => return false,
        };
        if std::fs::hard_link(src, dst).is_err() {
            return false;
        }
        let ok = match open_regular_no_follow(dst) {
            Some(f) => file_id(&f) == Some(src_id),
            None => false,
        };
        if !ok {
            let _ = std::fs::remove_file(dst);
        }
        ok
    }

    // FSCTL_DUPLICATE_EXTENTS_TO_FILE and the DUPE_EXTENTS_DATA layout are
    // ABI-fixed by winioctl.h; the Win32_System_Ioctl feature is not enabled
    // on this crate's windows-sys, so they are defined locally. C twin:
    // RT_WIN_DUPE_EXTENTS_DATA in src/runtime/platform/runtime_win_excl_file.h.
    const FSCTL_DUPLICATE_EXTENTS_TO_FILE: u32 = 0x0009_8344;

    #[repr(C)]
    struct DupeExtentsData {
        source_file_handle: windows_sys::Win32::Foundation::HANDLE,
        source_start_offset: i64,
        target_start_offset: i64,
        byte_count: i64,
    }

    fn volume_cluster_size(file: &std::fs::File, path: &Path) -> Option<u64> {
        use std::os::windows::ffi::OsStrExt;
        use windows_sys::Win32::Storage::FileSystem::{
            GetDiskFreeSpaceW, GetFinalPathNameByHandleW, GetVolumePathNameW,
        };
        let handle = file.as_raw_handle() as windows_sys::Win32::Foundation::HANDLE;
        let needed = unsafe { GetFinalPathNameByHandleW(handle, std::ptr::null_mut(), 0, 0) };
        let wide: Vec<u16> = if needed > 0 {
            let mut buf = vec![0u16; needed as usize + 1];
            let got = unsafe {
                GetFinalPathNameByHandleW(handle, buf.as_mut_ptr(), buf.len() as u32, 0)
            };
            if got > 0 && got <= needed {
                buf.truncate(got as usize + 1);
                buf
            } else if let Some(w) = path.to_str().and_then(super::win_widen_long_path) {
                w
            } else {
                let mut w: Vec<u16> = path.as_os_str().encode_wide().collect();
                w.push(0);
                w
            }
        } else if let Some(w) = path.to_str().and_then(super::win_widen_long_path) {
            w
        } else {
            let mut w: Vec<u16> = path.as_os_str().encode_wide().collect();
            w.push(0);
            w
        };
        let cap = wide.len().max(260) + 2;
        let mut vol = vec![0u16; cap];
        let mut spc: u32 = 0;
        let mut bps: u32 = 0;
        let ok = unsafe {
            GetVolumePathNameW(wide.as_ptr(), vol.as_mut_ptr(), vol.len() as u32) != 0
                && GetDiskFreeSpaceW(
                    vol.as_ptr(),
                    &mut spc,
                    &mut bps,
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                ) != 0
        };
        if !ok || spc == 0 || bps == 0 {
            return None;
        }
        (spc as u64).checked_mul(bps as u64)
    }

    /// Block-clone `src` into the not-yet-existing `dst` (ReFS / Dev Drive
    /// copy-on-write). Sparse, compressed, and encrypted sources are rejected
    /// upfront. True only when every source byte is cloned; a volume without
    /// block-clone support, a cross-volume pair, or any other refusal answers
    /// false with no destination left behind, so callers fall back to a byte
    /// copy. An empty source clones to the empty destination without the
    /// ioctl. For non-empty sources, ReFS requires destination `EndOfFile` to
    /// be set before `FSCTL_DUPLICATE_EXTENTS_TO_FILE` and `ByteCount` to be a
    /// multiple of the volume cluster size, so the destination is extended to
    /// `align_up(len, cluster)`, cloned, and truncated back to `len` when
    /// `rounded != len`.
    pub fn clone_extents(src: &Path, dst: &Path) -> bool {
        use std::os::windows::fs::MetadataExt;
        use windows_sys::Win32::System::IO::DeviceIoControl;
        const UNSUPPORTED_ATTRS: u32 = 0x200 | 0x800 | 0x4000; // SPARSE | COMPRESSED | ENCRYPTED
        let input = match open_regular_no_follow(src) {
            Some(f) => f,
            None => return false,
        };
        let meta = match input.metadata() {
            Ok(m) => m,
            Err(_) => return false,
        };
        if (meta.file_attributes() & UNSUPPORTED_ATTRS) != 0 {
            return false;
        }
        let len = meta.len();
        let output = match OpenOptions::new()
            .write(true)
            .create_new(true)
            .share_mode(0)
            .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
            .open(dst)
        {
            Ok(f) => f,
            Err(_) => return false,
        };
        let mut ok = true;
        if len > 0 {
            let rounded = match volume_cluster_size(&output, dst) {
                Some(cluster) if cluster > 0 => {
                    let rem = len % cluster;
                    if rem == 0 {
                        Some(len)
                    } else {
                        len.checked_add(cluster - rem)
                    }
                }
                _ => None,
            };
            match rounded {
                Some(r) if r <= i64::MAX as u64 => {
                    ok = output.set_len(r).is_ok();
                    if ok {
                        let dup = DupeExtentsData {
                            source_file_handle: input.as_raw_handle() as _,
                            source_start_offset: 0,
                            target_start_offset: 0,
                            byte_count: r as i64,
                        };
                        let mut returned: u32 = 0;
                        ok = unsafe {
                            DeviceIoControl(
                                output.as_raw_handle() as _,
                                FSCTL_DUPLICATE_EXTENTS_TO_FILE,
                                &dup as *const DupeExtentsData as *const core::ffi::c_void,
                                std::mem::size_of::<DupeExtentsData>() as u32,
                                std::ptr::null_mut(),
                                0,
                                &mut returned,
                                std::ptr::null_mut(),
                            ) != 0
                        };
                    }
                    if ok && r != len {
                        ok = output.set_len(len).is_ok();
                    }
                }
                _ => ok = false,
            }
        }
        ok = ok && output.sync_all().is_ok();
        drop(output);
        drop(input);
        if !ok {
            let _ = std::fs::remove_file(dst);
        }
        ok
    }
}


/// Copy `source` to `destination`, refusing to overwrite an existing
/// destination and refusing to follow a symlink at either path.
///
/// Rust twin of `rt_file_copy_create_excl_no_follow` in
/// `src/runtime/runtime.c` — that giant monolithic C runtime is NOT compiled
/// into this crate (see the file whitelist in `runtime/build.rs`'s
/// `compile_c_runtime_sources`), so a native build needs a real definition of
/// this symbol here too, or linking fails with `undefined symbol`.
///
/// Mirrors the C function's semantics exactly: `source` is opened with
/// `O_RDONLY|O_NOFOLLOW` and must stat as a regular file (a symlinked or
/// missing source fails); `destination` is opened with
/// `O_WRONLY|O_CREAT|O_EXCL|O_NOFOLLOW` at mode `0600` (an existing path —
/// regular file or symlink — fails with `EEXIST`/`ELOOP` before any data is
/// touched); the bytes are copied and `fsync`ed; any failure along the way
/// removes the partially-written destination before returning `false`.
/// On Windows: source opened with FILE_FLAG_OPEN_REPARSE_POINT must be a regular file, destination is CREATE_NEW (`win_excl`), matching the C `runtime_win_excl_file.h`.
#[no_mangle]
pub unsafe extern "C" fn rt_file_copy_create_excl_no_follow(
    source_ptr: *const u8,
    source_len: u64,
    destination_ptr: *const u8,
    destination_len: u64,
) -> bool {
    #[cfg(windows)]
    {
        match win_excl::paths(source_ptr, source_len, destination_ptr, destination_len) {
            Some((s, d)) => win_excl::copy_create_excl_no_follow(&s, &d),
            None => false,
        }
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (source_ptr, source_len, destination_ptr, destination_len);
        false
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;

        if source_ptr.is_null() || destination_ptr.is_null() || source_len == 0 || destination_len == 0 {
            return false;
        }
        let source_bytes = std::slice::from_raw_parts(source_ptr, source_len as usize);
        let destination_bytes = std::slice::from_raw_parts(destination_ptr, destination_len as usize);
        if source_bytes.contains(&0) || destination_bytes.contains(&0) {
            return false;
        }
        let source_path = Path::new(std::ffi::OsStr::from_bytes(source_bytes));
        let destination_path = Path::new(std::ffi::OsStr::from_bytes(destination_bytes));

        let mut input = match OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
            .open(source_path)
        {
            Ok(f) => f,
            Err(_) => return false,
        };
        match input.metadata() {
            Ok(m) if m.is_file() => {}
            _ => return false,
        }

        let mut output = match OpenOptions::new()
            .write(true)
            .create_new(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
            .mode(0o600)
            .open(destination_path)
        {
            Ok(f) => f,
            Err(_) => return false,
        };

        let ok = std::io::copy(&mut input, &mut output).is_ok() && output.sync_all().is_ok();
        drop(output);
        drop(input);
        if !ok {
            let _ = std::fs::remove_file(destination_path);
        }
        ok
    }
}

/// Hard-link `source` to `destination`, refusing to replace an existing
/// destination and refusing to follow a symlink at either path.
///
/// Rust twin of `rt_file_link_create_excl_no_follow` in
/// `src/runtime/runtime.c` — same "not compiled into this crate" gap as
/// `rt_file_copy_create_excl_no_follow` above.
///
/// Mirrors the C function's semantics exactly: `source` is opened with
/// `O_RDONLY|O_NOFOLLOW` and must stat as a regular file; `link(2)` itself
/// refuses an existing `destination` (`EEXIST`, whether that path is a
/// regular file or a symlink); after linking, the destination is re-stat'd
/// (`lstat`, i.e. `symlink_metadata`, never following) and must be a regular
/// file with the SAME device/inode as the originally-opened source — a
/// mismatch (e.g. `source` was swapped between the open and the link) removes
/// the destination and fails. On Windows the link is made with `CreateHardLinkW` and the file id is rechecked (`win_excl`).
#[no_mangle]
pub unsafe extern "C" fn rt_file_link_create_excl_no_follow(
    source_ptr: *const u8,
    source_len: u64,
    destination_ptr: *const u8,
    destination_len: u64,
) -> bool {
    #[cfg(windows)]
    {
        match win_excl::paths(source_ptr, source_len, destination_ptr, destination_len) {
            Some((s, d)) => win_excl::link_create_excl_no_follow(&s, &d),
            None => false,
        }
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (source_ptr, source_len, destination_ptr, destination_len);
        false
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        use std::os::unix::fs::MetadataExt as UnixMetadataExt;

        if source_ptr.is_null() || destination_ptr.is_null() || source_len == 0 || destination_len == 0 {
            return false;
        }
        let source_bytes = std::slice::from_raw_parts(source_ptr, source_len as usize);
        let destination_bytes = std::slice::from_raw_parts(destination_ptr, destination_len as usize);
        if source_bytes.contains(&0) || destination_bytes.contains(&0) {
            return false;
        }
        let source_path = Path::new(std::ffi::OsStr::from_bytes(source_bytes));
        let destination_path = Path::new(std::ffi::OsStr::from_bytes(destination_bytes));

        let input = match OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
            .open(source_path)
        {
            Ok(f) => f,
            Err(_) => return false,
        };
        let source_meta = match input.metadata() {
            Ok(m) if m.is_file() => m,
            _ => return false,
        };

        if std::fs::hard_link(source_path, destination_path).is_err() {
            drop(input);
            return false;
        }

        let ok = match std::fs::symlink_metadata(destination_path) {
            Ok(dest_meta) => {
                dest_meta.file_type().is_file()
                    && dest_meta.dev() == source_meta.dev()
                    && dest_meta.ino() == source_meta.ino()
            }
            Err(_) => false,
        };
        if !ok {
            let _ = std::fs::remove_file(destination_path);
        }
        drop(input);
        ok
    }
}

/// Block-clone (copy-on-write) share of one regular file under a new name:
/// `FSCTL_DUPLICATE_EXTENTS_TO_FILE` on Windows (ReFS / Dev Drive), `FICLONE`
/// on Linux (btrfs / XFS reflink), `clonefile(2)` on macOS (APFS).
///
/// Rust twin of `rt_file_clone_extents` in `src/runtime/runtime_native.c`
/// (weak twin in `src/runtime/runtime.c`) — same "not compiled into this
/// crate" gap as `rt_file_link_create_excl_no_follow` above.
///
/// Mirrors the C contract exactly: the source must be a regular file, never
/// followed; the destination must not exist and is never overwritten; true
/// only when every source byte is cloned; any refusal (unsupported volume,
/// cross-volume pair, special source) answers false with no destination left
/// behind, so callers fall back to a byte copy.
#[no_mangle]
pub unsafe extern "C" fn rt_file_clone_extents(
    source_ptr: *const u8,
    source_len: u64,
    destination_ptr: *const u8,
    destination_len: u64,
) -> bool {
    #[cfg(windows)]
    {
        match win_excl::paths(source_ptr, source_len, destination_ptr, destination_len) {
            Some((s, d)) => win_excl::clone_extents(&s, &d),
            None => false,
        }
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (source_ptr, source_len, destination_ptr, destination_len);
        false
    }
    #[cfg(all(unix, target_os = "linux"))]
    {
        use std::os::unix::ffi::OsStrExt;

        if source_ptr.is_null() || destination_ptr.is_null() || source_len == 0 || destination_len == 0 {
            return false;
        }
        let source_bytes = std::slice::from_raw_parts(source_ptr, source_len as usize);
        let destination_bytes = std::slice::from_raw_parts(destination_ptr, destination_len as usize);
        if source_bytes.contains(&0) || destination_bytes.contains(&0) {
            return false;
        }
        let source_path = Path::new(std::ffi::OsStr::from_bytes(source_bytes));
        let destination_path = Path::new(std::ffi::OsStr::from_bytes(destination_bytes));

        let input = match OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
            .open(source_path)
        {
            Ok(f) => f,
            Err(_) => return false,
        };
        match input.metadata() {
            Ok(m) if m.is_file() => {}
            _ => return false,
        }
        let output = match OpenOptions::new()
            .write(true)
            .create_new(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
            .mode(0o600)
            .open(destination_path)
        {
            Ok(f) => f,
            Err(_) => return false,
        };
        let ok = libc::ioctl(output.as_raw_fd(), libc::FICLONE, input.as_raw_fd()) == 0;
        drop(output);
        drop(input);
        if !ok {
            let _ = std::fs::remove_file(destination_path);
        }
        ok
    }
    #[cfg(all(unix, target_os = "macos"))]
    {
        use std::os::unix::ffi::OsStrExt;

        extern "C" {
            fn clonefile(src: *const libc::c_char, dst: *const libc::c_char, flags: u32) -> libc::c_int;
        }
        const CLONE_NOFOLLOW: u32 = 0x1;

        if source_ptr.is_null() || destination_ptr.is_null() || source_len == 0 || destination_len == 0 {
            return false;
        }
        let source_bytes = std::slice::from_raw_parts(source_ptr, source_len as usize);
        let destination_bytes = std::slice::from_raw_parts(destination_ptr, destination_len as usize);
        if source_bytes.contains(&0) || destination_bytes.contains(&0) {
            return false;
        }
        let source_path = Path::new(std::ffi::OsStr::from_bytes(source_bytes));

        let input = match OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
            .open(source_path)
        {
            Ok(f) => f,
            Err(_) => return false,
        };
        match input.metadata() {
            Ok(m) if m.is_file() => {}
            _ => return false,
        }
        drop(input);
        let (Ok(source_c), Ok(destination_c)) = (
            std::ffi::CString::new(source_bytes),
            std::ffi::CString::new(destination_bytes),
        ) else {
            return false;
        };
        // CLONE_NOFOLLOW: a source swapped to a link after the check fails
        // instead of cloning the link target.
        clonefile(source_c.as_ptr(), destination_c.as_ptr(), CLONE_NOFOLLOW) == 0
    }
    #[cfg(all(unix, not(any(target_os = "linux", target_os = "macos"))))]
    {
        let _ = (source_ptr, source_len, destination_ptr, destination_len);
        false
    }
}

/// Widen a UTF-8 path to a NUL-terminated UTF-16 buffer and, once it is long
/// enough to hit the MAX_PATH ceiling, fully qualify it and add the
/// extended-length ("\\?\") prefix so a WIDE Win32 call is not itself capped
/// at MAX_PATH -- a wide call is not exempt on its own, only the prefix lifts
/// the ceiling (to ~32,767 characters). Twin of the C runtime's
/// `rt_widen_long_path_rc` (src/runtime/runtime.c, runtime_native.c) and
/// `spl_secure_widen_long_path` (src/runtime/runtime_secure_staging.c):
/// `rt_file_fsync`/`rt_file_rename` are implemented HERE, in Rust, not in
/// those C twins, which is why fixing only the C side left this bug live --
/// see the "generation-publication-failed" incident this fixes. Returns
/// `None` when the path is short enough that no widening is needed, or when
/// widening fails for any reason; callers fall back to the original path.
#[cfg(windows)]
fn win_widen_long_path(path: &str) -> Option<Vec<u16>> {
    use std::os::windows::ffi::OsStrExt;
    use windows::core::PCWSTR;
    use windows::Win32::Storage::FileSystem::GetFullPathNameW;

    let mut wide: Vec<u16> = std::ffi::OsStr::new(path).encode_wide().collect();
    if wide.len() < 248 {
        return None;
    }
    for unit in wide.iter_mut() {
        if *unit == b'/' as u16 {
            *unit = b'\\' as u16;
        }
    }
    // Already extended-length or a UNC path: hand it back unchanged (just
    // NUL-terminated) rather than double-prefixing it.
    if wide.len() >= 2 && wide[0] == b'\\' as u16 && wide[1] == b'\\' as u16 {
        wide.push(0);
        return Some(wide);
    }
    wide.push(0);
    unsafe {
        let needed = GetFullPathNameW(PCWSTR(wide.as_ptr()), None, None);
        if needed == 0 {
            return None;
        }
        let mut full = vec![0u16; needed as usize];
        let written = GetFullPathNameW(PCWSTR(wide.as_ptr()), Some(&mut full), None);
        if written == 0 || written as usize >= full.len() {
            return None;
        }
        full.truncate(written as usize);
        let mut out: Vec<u16> = vec![b'\\' as u16, b'\\' as u16, b'?' as u16, b'\\' as u16];
        out.extend_from_slice(&full);
        out.push(0);
        Some(out)
    }
}

/// CreateFileW + FlushFileBuffers over a widened path, for a durability sync
/// on Windows. `FILE_FLAG_BACKUP_SEMANTICS` is required even for the common
/// regular-file case here: `native_noop_admission.spl` also fsyncs the
/// PARENT DIRECTORY after a rename (the POSIX fsync-the-parent-dir idiom via
/// this same `rt_file_fsync` extern), and `CreateFile` refuses to open a
/// directory handle at all without that flag (`ERROR_ACCESS_DENIED`); the
/// flag is harmless on a regular file.
#[cfg(windows)]
unsafe fn win_fsync_path(path_str: &str) -> bool {
    use windows::core::PCWSTR;
    use windows::Win32::Foundation::CloseHandle;
    use windows::Win32::Storage::FileSystem::{
        CreateFileW, FlushFileBuffers, FILE_ATTRIBUTE_NORMAL, FILE_FLAGS_AND_ATTRIBUTES,
        FILE_FLAG_BACKUP_SEMANTICS, FILE_GENERIC_READ, FILE_GENERIC_WRITE, FILE_SHARE_MODE,
        OPEN_EXISTING,
    };

    let widened = win_widen_long_path(path_str);
    let narrow_fallback;
    let wide_ptr: PCWSTR = match &widened {
        Some(w) => PCWSTR(w.as_ptr()),
        None => {
            let mut w: Vec<u16> = std::os::windows::ffi::OsStrExt::encode_wide(std::ffi::OsStr::new(path_str)).collect();
            w.push(0);
            narrow_fallback = w;
            PCWSTR(narrow_fallback.as_ptr())
        }
    };
    let flags = FILE_FLAGS_AND_ATTRIBUTES(FILE_ATTRIBUTE_NORMAL.0 | FILE_FLAG_BACKUP_SEMANTICS.0);
    let handle = match CreateFileW(
        wide_ptr,
        FILE_GENERIC_READ.0 | FILE_GENERIC_WRITE.0,
        FILE_SHARE_MODE(0x1 | 0x2 | 0x4), /* FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE */
        None,
        OPEN_EXISTING,
        flags,
        None,
    ) {
        Ok(h) => h,
        Err(_) => return false,
    };
    let ok = FlushFileBuffers(handle).is_ok();
    let _ = CloseHandle(handle);
    ok
}

/// Synchronize file contents and metadata with durable storage.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_file_fsync(path_ptr: *const u8, path_len: u64) -> bool {
    if path_ptr.is_null() {
        return false;
    }

    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };

    #[cfg(windows)]
    {
        // `OpenOptions::open` below encodes the path to UTF-16 and calls
        // CreateFileW directly with no widening -- Rust's std does not
        // auto-prefix long paths (rust-lang/rust#38909) -- so a bootstrap
        // generation path that exceeds MAX_PATH (260 chars) failed
        // identically here even after the C-side rt_file_fsync twins were
        // fixed, because THIS is the definition that actually links: the
        // runtime crate provides a strong `rt_file_fsync`, and
        // runtime_native.c's copy is `SPL_CORE_C_WEAK` specifically so the
        // Rust one wins when both are linked.
        return win_fsync_path(path_str);
    }
    #[cfg(not(windows))]
    match OpenOptions::new().read(true).open(Path::new(path_str)) {
        Ok(file) => file.sync_all().is_ok(),
        Err(_) => false,
    }
}

/// Make directory-entry changes durable (`rt_dir_sync(path) -> bool`).
/// Unix: open the directory and fsync it. Windows/NTFS has no portable
/// directory fsync and journals metadata, so report whether `path` is an
/// existing directory. Missing path or non-directory is false.
#[no_mangle]
pub unsafe extern "C" fn rt_dir_sync(path_ptr: *const u8, path_len: u64) -> bool {
    if path_ptr.is_null() {
        return false;
    }
    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path = match std::str::from_utf8(path_bytes) {
        Ok(s) => Path::new(s),
        Err(_) => return false,
    };
    if !path.is_dir() {
        return false;
    }
    #[cfg(windows)]
    {
        true
    }
    #[cfg(not(windows))]
    {
        std::fs::File::open(path).and_then(|dir| dir.sync_all()).is_ok()
    }
}

/// Read `rel` under the trusted `root`, refusing a reparse point/symlink at
/// every component at open time (see `under_root`). Returns a `[u8]` value, or
/// NIL with the arm recorded for `rt_file_read_regular_no_follow_last_failure`.
#[no_mangle]
pub unsafe extern "C" fn rt_file_read_under_root_bytes(
    root_ptr: *const u8,
    root_len: u64,
    rel_ptr: *const u8,
    rel_len: u64,
    max_bytes: i64,
) -> RuntimeValue {
    if !runtime_capability_allowed(READ_FILE_CAPABILITY_ID) {
        return read_no_follow_fail(READ_NF_CAPABILITY);
    }
    if root_ptr.is_null() || rel_ptr.is_null() {
        return read_no_follow_fail(READ_NF_BAD_ARGS);
    }
    let root = std::str::from_utf8(std::slice::from_raw_parts(root_ptr, root_len as usize));
    let rel = std::str::from_utf8(std::slice::from_raw_parts(rel_ptr, rel_len as usize));
    let (Ok(root), Ok(rel)) = (root, rel) else {
        return read_no_follow_fail(READ_NF_BAD_UTF8_PATH);
    };
    match super::under_root::read_under_root(root, rel, max_bytes) {
        Ok(mut raw) => {
            let value = bytes_to_runtime_array(&raw);
            zeroize_vec(&mut raw);
            READ_NO_FOLLOW_LAST_FAILURE.with(|cell| cell.set(READ_NF_OK));
            value
        }
        Err(code) => read_no_follow_fail(code),
    }
}

/// Write `data` to `rel` under the trusted `root` through a verified directory
/// chain (todo 479); atomic temp-and-rename inside the held parent.
#[no_mangle]
pub extern "C" fn rt_file_write_under_root_bytes(root: RuntimeValue, rel: RuntimeValue, data: RuntimeValue) -> bool {
    if !runtime_capability_allowed(WRITE_FILE_CAPABILITY_ID) {
        return false;
    }
    let (root_ptr, root_len) = (rt_string_data(root), rt_string_len(root));
    let (rel_ptr, rel_len) = (rt_string_data(rel), rt_string_len(rel));
    if root_ptr.is_null() || root_len <= 0 || rel_ptr.is_null() || rel_len <= 0 {
        return false;
    }
    let Some(bytes) = crate::value::collections::byte_array_bytes(data) else {
        return false;
    };
    let root = std::str::from_utf8(unsafe { std::slice::from_raw_parts(root_ptr, root_len as usize) });
    let rel = std::str::from_utf8(unsafe { std::slice::from_raw_parts(rel_ptr, rel_len as usize) });
    match (root, rel) {
        (Ok(root), Ok(rel)) => super::under_root::write_under_root(root, rel, &bytes),
        _ => false,
    }
}

/// Root-relative permissions retain the same no-follow handle model as reads
/// and writes. This is the split-text ABI twin of runtime_native.c.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_file_apply_under_root_posix_mode(
    root_ptr: *const u8, root_len: u64, rel_ptr: *const u8, rel_len: u64, mode: i64,
) -> i64 {
    if !runtime_capability_allowed(WRITE_FILE_CAPABILITY_ID) || root_ptr.is_null() || rel_ptr.is_null() ||
        root_len == 0 || rel_len == 0 || root_len > 32767 || rel_len > 32767 {
        return 0;
    }
    let root = std::str::from_utf8(std::slice::from_raw_parts(root_ptr, root_len as usize));
    let rel = std::str::from_utf8(std::slice::from_raw_parts(rel_ptr, rel_len as usize));
    match (root, rel) {
        (Ok(root), Ok(rel)) => super::under_root::apply_mode_under_root(root, rel, mode),
        _ => 0,
    }
}

/// Explicit RuntimeValue ABI; it delegates to the same validated filesystem
/// operation rather than guessing permissions from a path-based stat.
#[no_mangle]
pub extern "C" fn rt_file_apply_under_root_mode_tagged_v1(root: RuntimeValue, rel: RuntimeValue, mode: i64) -> i64 {
    let (root_ptr, root_len) = (rt_string_data(root), rt_string_len(root));
    let (rel_ptr, rel_len) = (rt_string_data(rel), rt_string_len(rel));
    if root_len <= 0 || rel_len <= 0 { return 0; }
    unsafe { rt_file_apply_under_root_posix_mode(root_ptr, root_len as u64, rel_ptr, rel_len as u64, mode) }
}

/// Tagged-text ABI: 1 when `path` and all ancestors back to `/` are non-symlinks,
/// directories, UID 0-owned, and not group/world writable; 0 otherwise.
#[no_mangle]
pub extern "C" fn rt_dir_is_root_owned_no_follow_tagged_v1(path: RuntimeValue) -> i64 {
    if !runtime_capability_allowed(READ_FILE_CAPABILITY_ID) {
        return 0;
    }
    let (ptr, len) = (rt_string_data(path), rt_string_len(path));
    if ptr.is_null() || len <= 0 {
        return 0;
    }
    let Ok(path_str) = std::str::from_utf8(unsafe { std::slice::from_raw_parts(ptr, len as usize) }) else {
        return 0;
    };
    if super::under_root::dir_is_root_owned_no_follow(path_str) { 1 } else { 0 }
}

/// Tagged-text ABI: bounded no-follow regular-file read where every ancestor
/// directory back to `/` and the leaf file itself are UID 0-owned and not group/world writable.
#[no_mangle]
pub extern "C" fn rt_file_read_root_owned_no_follow_bounded_tagged_v1(
    path: RuntimeValue,
    max_bytes: i64,
) -> RuntimeValue {
    if !runtime_capability_allowed(READ_FILE_CAPABILITY_ID) {
        return read_no_follow_fail(READ_NF_CAPABILITY);
    }
    let (ptr, len) = (rt_string_data(path), rt_string_len(path));
    if ptr.is_null() || len <= 0 {
        return read_no_follow_fail(READ_NF_BAD_ARGS);
    }
    let Ok(path_str) = std::str::from_utf8(unsafe { std::slice::from_raw_parts(ptr, len as usize) }) else {
        return read_no_follow_fail(READ_NF_BAD_UTF8_PATH);
    };
    match super::under_root::read_root_owned_no_follow(path_str, max_bytes) {
        Ok(mut raw) => {
            let value = unsafe { bytes_to_runtime_array(&raw) };
            zeroize_vec(&mut raw);
            READ_NO_FOLLOW_LAST_FAILURE.with(|cell| cell.set(READ_NF_OK));
            value
        }
        Err(code) => read_no_follow_fail(code),
    }
}

/// Synchronize the cached write-at handle when it matches `path`.
///
/// Falls back to `rt_file_fsync` when the current thread has no matching
/// write-at cache. This keeps the public path-based API durable while avoiding
/// an open-per-fence cycle on WAL-style sequential append loops.
#[no_mangle]
pub unsafe extern "C" fn rt_file_fsync_cached(path_ptr: *const u8, path_len: u64) -> bool {
    let Some(path_str) = path_from_raw_or_tagged(path_ptr, path_len) else {
        return false;
    };
    let synced_cached = WRITE_AT_CACHE.with(|cache| {
        let guard = cache.borrow();
        match guard.as_ref() {
            Some(cached) if cached.path == path_str => Some(cached.file.sync_all().is_ok()),
            _ => None,
        }
    });
    match synced_cached {
        Some(ok) => ok,
        None => rt_file_fsync(path_ptr, path_len),
    }
}

/// Copy file from src to dest
#[no_mangle]
pub unsafe extern "C" fn rt_file_copy(src_ptr: *const u8, src_len: u64, dest_ptr: *const u8, dest_len: u64) -> bool {
    if src_ptr.is_null() || dest_ptr.is_null() {
        return false;
    }

    let src_bytes = std::slice::from_raw_parts(src_ptr, src_len as usize);
    let src_str = match std::str::from_utf8(src_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };

    let dest_bytes = std::slice::from_raw_parts(dest_ptr, dest_len as usize);
    let dest_str = match std::str::from_utf8(dest_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };

    std::fs::copy(src_str, dest_str).is_ok()
}

/// Remove/delete a file
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_file_remove(path_ptr: *const u8, path_len: u64) -> bool {
    if path_ptr.is_null() {
        return false;
    }

    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };

    invalidate_file_caches(path_str);
    std::fs::remove_file(path_str).is_ok()
}

/// Codegen alias for `rt_file_remove`: the compiler emits `rt_file_delete` for the
/// Simple-facing `delete` builtin. The AOT loader rewrites this name, but the Cranelift
/// JIT registers symbols by exact name, so expose `rt_file_delete` as a real exported
/// symbol that forwards to `rt_file_remove`.
#[export_name = "rt_file_delete"]
pub unsafe extern "C" fn rt_file_delete_alias(path_ptr: *const u8, path_len: u64) -> bool {
    rt_file_remove(path_ptr, path_len)
}

/// Return file size in bytes, or -1 on failure.
#[no_mangle]
pub unsafe extern "C" fn rt_file_size(path_ptr: *const u8, path_len: u64) -> i64 {
    if path_ptr.is_null() {
        return -1;
    }

    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return -1,
    };

    match std::fs::metadata(path_str) {
        Ok(metadata) => metadata.len() as i64,
        Err(_) => -1,
    }
}

/// Compute the SHA256 hash of a file and return it as a hex string.
#[no_mangle]
pub unsafe extern "C" fn rt_file_hash_sha256(path_ptr: *const u8, path_len: u64) -> RuntimeValue {
    if path_ptr.is_null() {
        return RuntimeValue::NIL;
    }

    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return RuntimeValue::NIL,
    };

    let mut file = match std::fs::File::open(path_str) {
        Ok(file) => file,
        Err(_) => return RuntimeValue::NIL,
    };

    let mut hasher = ring::digest::Context::new(&ring::digest::SHA256);
    // Compiler and runtime identities hash large native artifacts. Keep this
    // scratch bounded rather than retaining an entire executable in memory.
    let mut buffer = [0_u8; 64 * 1024];
    loop {
        match file.read(&mut buffer) {
            Ok(0) => break,
            Ok(length) => hasher.update(&buffer[..length]),
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => return RuntimeValue::NIL,
        }
    }
    let digest = hasher.finish();
    const LOWER_HEX: &[u8; 16] = b"0123456789abcdef";
    let mut hex = [0_u8; 64];
    for (output, byte) in hex.chunks_exact_mut(2).zip(digest.as_ref().iter().copied()) {
        output[0] = LOWER_HEX[(byte >> 4) as usize];
        output[1] = LOWER_HEX[(byte & 15) as usize];
    }
    rt_string_new(hex.as_ptr(), hex.len() as u64)
}

/// Acquire an exclusive OS file lock and return its owned descriptor.
///
/// The text ABI is the compiler's expanded `(ptr, len)` representation. The
/// returned descriptor must be consumed exactly once by `rt_file_unlock`.
#[no_mangle]
pub unsafe extern "C" fn rt_file_lock(path_ptr: *const u8, path_len: u64, timeout_secs: i64) -> i64 {
    let Some(path) = (unsafe { path_from_raw_or_tagged(path_ptr, path_len) }) else {
        return -1;
    };
    let Ok(path) = std::ffi::CString::new(path.as_bytes()) else {
        return -1;
    };

    #[cfg(unix)]
    {
        let fd = unsafe { libc::open(path.as_ptr(), libc::O_RDWR | libc::O_CREAT | libc::O_CLOEXEC, 0o644) };
        if fd < 0 {
            return -1;
        }

        if timeout_secs <= 0 {
            if unsafe { libc::flock(fd, libc::LOCK_EX | libc::LOCK_NB) } == 0 {
                return i64::from(fd);
            }
            unsafe { libc::close(fd) };
            return -1;
        }

        let timeout = std::time::Duration::from_secs(timeout_secs as u64);
        let deadline = std::time::Instant::now().checked_add(timeout);
        loop {
            if unsafe { libc::flock(fd, libc::LOCK_EX | libc::LOCK_NB) } == 0 {
                return i64::from(fd);
            }
            let error = std::io::Error::last_os_error().raw_os_error();
            if !matches!(error, Some(libc::EWOULDBLOCK) | Some(libc::EAGAIN) | Some(libc::EINTR))
                || deadline.is_none_or(|limit| std::time::Instant::now() >= limit)
            {
                unsafe { libc::close(fd) };
                return -1;
            }
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
    }

    #[cfg(not(unix))]
    {
        // Windows: LockFileEx on the opened file, mirroring the C runtime
        // (src/runtime/platform/platform_win.h). The previous stub returned
        // -1 unconditionally, which made every compiled-code file_lock call
        // fail on Windows -- in particular the SCV source-inventory
        // publication lock, whose failure blocked release legs with
        // SCV-E-ADMISSION git-event-apply:inventory-publication-failed.
        use windows::Win32::Foundation::{
            CloseHandle, GENERIC_READ, GENERIC_WRITE, HANDLE, INVALID_HANDLE_VALUE,
        };
        use windows::Win32::Storage::FileSystem::{
            CreateFileA, LockFileEx, FILE_ATTRIBUTE_NORMAL, FILE_FLAGS_AND_ATTRIBUTES,
            FILE_SHARE_MODE, LOCK_FILE_FLAGS, LOCKFILE_EXCLUSIVE_LOCK,
            LOCKFILE_FAIL_IMMEDIATELY, OPEN_ALWAYS,
        };
        use windows::Win32::System::IO::OVERLAPPED;

        let handle = match unsafe {
            CreateFileA(
                windows::core::PCSTR(path.as_ptr() as *const u8),
                GENERIC_READ.0 | GENERIC_WRITE.0,
                FILE_SHARE_MODE(0x1 | 0x2), /* FILE_SHARE_READ | FILE_SHARE_WRITE */
                None,
                OPEN_ALWAYS,
                FILE_FLAGS_AND_ATTRIBUTES(FILE_ATTRIBUTE_NORMAL.0),
                None,
            )
        } {
            Ok(h) if h != INVALID_HANDLE_VALUE => h,
            _ => return -1,
        };

        let mut overlapped = OVERLAPPED::default();
        if timeout_secs <= 0 {
            let locked = unsafe {
                LockFileEx(
                    handle,
                    LOCK_FILE_FLAGS(LOCKFILE_EXCLUSIVE_LOCK.0 | LOCKFILE_FAIL_IMMEDIATELY.0),
                    0,
                    u32::MAX,
                    u32::MAX,
                    &mut overlapped,
                )
            }
            .is_ok();
            if locked {
                return handle.0 as i64;
            }
            unsafe { let _ = CloseHandle(handle); };
            return -1;
        }

        let timeout = std::time::Duration::from_secs(timeout_secs as u64);
        let deadline = std::time::Instant::now().checked_add(timeout);
        loop {
            let locked = unsafe {
                LockFileEx(
                    handle,
                    LOCK_FILE_FLAGS(LOCKFILE_EXCLUSIVE_LOCK.0 | LOCKFILE_FAIL_IMMEDIATELY.0),
                    0,
                    u32::MAX,
                    u32::MAX,
                    &mut overlapped,
                )
            }
            .is_ok();
            if locked {
                return handle.0 as i64;
            }
            if deadline.is_none_or(|limit| std::time::Instant::now() >= limit) {
                unsafe { let _ = CloseHandle(handle); };
                return -1;
            }
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
    }
}

/// Release a descriptor returned by `rt_file_lock`.
#[no_mangle]
pub unsafe extern "C" fn rt_file_unlock(handle: i64) -> bool {
    #[cfg(unix)]
    {
        let Ok(fd) = i32::try_from(handle) else {
            return false;
        };
        if fd < 0 {
            return false;
        }
        let unlocked = unsafe { libc::flock(fd, libc::LOCK_UN) } == 0;
        let closed = unsafe { libc::close(fd) } == 0;
        unlocked && closed
    }

    #[cfg(not(unix))]
    {
        use windows::Win32::Foundation::{CloseHandle, HANDLE};
        use windows::Win32::Storage::FileSystem::UnlockFileEx;
        use windows::Win32::System::IO::OVERLAPPED;

        if handle <= 0 {
            return false;
        }
        let file = HANDLE(handle as *mut core::ffi::c_void);
        let mut overlapped = OVERLAPPED::default();
        let unlocked = unsafe { UnlockFileEx(file, 0, u32::MAX, u32::MAX, &mut overlapped) }.is_ok();
        let closed = unsafe { CloseHandle(file) }.is_ok();
        unlocked && closed
    }
}

#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_file_mmap_read_text(path_ptr: *const u8, path_len: u64) -> RuntimeValue {
    let path = match path_from_raw_or_tagged(path_ptr, path_len) {
        Some(path) => path,
        None => return RuntimeValue::NIL,
    };
    match std::fs::File::open(Path::new(path)) {
        Ok(file) => match MmapOptions::new().map(&file) {
            Ok(map) => match std::str::from_utf8(&map) {
                Ok(content) => rt_string_new_with_len_hash(content.as_ptr(), content.len() as u64),
                Err(_) => {
                    let content = String::from_utf8_lossy(&map);
                    rt_string_new_with_len_hash(content.as_ptr(), content.len() as u64)
                }
            },
            Err(_) => RuntimeValue::NIL,
        },
        Err(_) => RuntimeValue::NIL,
    }
}

#[no_mangle]
pub unsafe extern "C" fn rt_file_mmap_len(path_ptr: *const u8, path_len: u64) -> i64 {
    let path = match path_from_raw_or_tagged(path_ptr, path_len) {
        Some(path) => path,
        None => return -1,
    };
    if let Ok(guard) = mmap_len_cache().lock() {
        if let Some(cached) = guard.as_ref() {
            // Validate the file stamp: a path-only hit returns a stale length
            // after the file was rewritten out-of-process.
            if cached.path == path && file_stamp(Path::new(path)) == Some(cached.stamp) {
                return cached.len;
            }
        }
    }
    let path_ref = Path::new(path);
    let stamp = match file_stamp(path_ref) {
        Some(stamp) => stamp,
        None => return -1,
    };
    let file = match std::fs::File::open(path_ref) {
        Ok(file) => file,
        Err(_) => return -1,
    };
    match MmapOptions::new().map(&file) {
        Ok(map) => {
            let len = map.len() as i64;
            if let Ok(mut guard) = mmap_len_cache().lock() {
                *guard = Some(MmapLenCache {
                    path: path.to_string(),
                    stamp,
                    len,
                });
            }
            len
        }
        Err(_) => -1,
    }
}

#[no_mangle]
pub unsafe extern "C" fn rt_file_mmap_read_text_rv(path: RuntimeValue) -> RuntimeValue {
    if path.is_nil() || path.0 == 0 {
        return RuntimeValue::NIL;
    }
    let len = rt_string_len(path);
    let ptr = rt_string_data(path);
    if ptr.is_null() {
        return RuntimeValue::NIL;
    }
    rt_file_mmap_read_text(ptr, len as u64)
}

#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_file_mmap_read_bytes(path_ptr: *const u8, path_len: u64) -> RuntimeValue {
    let path = match path_from_raw_or_tagged(path_ptr, path_len) {
        Some(path) => path,
        None => return RuntimeValue::NIL,
    };
    let bytes = match std::fs::read(Path::new(path)) {
        Ok(bytes) => bytes,
        Err(_) => return RuntimeValue::NIL,
    };
    bytes_to_runtime_array(&bytes)
}

#[no_mangle]
pub unsafe extern "C" fn rt_file_mmap_read_bytes_rv(path: RuntimeValue) -> RuntimeValue {
    if path.is_nil() || path.0 == 0 {
        return RuntimeValue::NIL;
    }
    let len = rt_string_len(path);
    let ptr = rt_string_data(path);
    if ptr.is_null() {
        return RuntimeValue::NIL;
    }
    rt_file_mmap_read_bytes(ptr, len as u64)
}

#[no_mangle]
pub extern "C" fn rt_file_read_text_at(path: i64, offset: i64, size: i64) -> i64 {
    rt_file_read_text_at_checked(path, offset, size)
}

/// Checked offset read. A managed empty text is a successful zero-byte read;
/// `RuntimeValue::NIL` is the only failure result.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_file_read_text_at_checked(path: i64, offset: i64, size: i64) -> i64 {
    let Some(path) = tagged_text_to_str(path) else {
        return RuntimeValue::NIL.to_raw() as i64;
    };
    if offset < 0 || size < 0 {
        return RuntimeValue::NIL.to_raw() as i64;
    }
    if size == 0 {
        return string_to_tagged_text("");
    }
    let Ok(mut file) = std::fs::File::open(Path::new(path)) else {
        return RuntimeValue::NIL.to_raw() as i64;
    };
    if file.seek(SeekFrom::Start(offset as u64)).is_err() {
        return RuntimeValue::NIL.to_raw() as i64;
    }
    let Ok(mut size) = usize::try_from(size) else {
        return RuntimeValue::NIL.to_raw() as i64;
    };
    // `size` is a caller cap, not the expected length (the SCV inventory
    // passes 1 GiB for every source). Reserving and zero-filling the cap per
    // file dominated cold inventory init; allocate only what the file holds.
    // Twin of the same clamp in runtime_native.c.
    if let Ok(meta) = file.metadata() {
        if meta.is_file() {
            let remaining = meta.len().saturating_sub(offset as u64);
            if let Ok(remaining) = usize::try_from(remaining) {
                size = size.min(remaining);
            }
        }
    }
    if size == 0 {
        return string_to_tagged_text("");
    }
    let mut buf = Vec::new();
    crate::oom::reserve("file read", &mut buf, size);
    buf.resize(size, 0);
    match file.read(&mut buf) {
        Ok(read_len) => {
            buf.truncate(read_len);
            string_to_tagged_text(&String::from_utf8_lossy(&buf))
        }
        Err(_) => RuntimeValue::NIL.to_raw() as i64,
    }
}

#[no_mangle]
pub extern "C" fn rt_file_write_text_at(path: i64, offset: i64, data: i64) -> i64 {
    let Some(path) = tagged_text_to_str(path) else {
        return -1;
    };
    let Some(data_bytes) = tagged_text_to_bytes(data) else {
        return -1;
    };
    invalidate_read_mmap_caches(path);
    let start = offset.max(0) as usize;
    WRITE_AT_CACHE.with(|cache| {
        let mut guard = cache.borrow_mut();
        if guard.as_ref().map(|cached| cached.path.as_str()) != Some(path) {
            let file = match OpenOptions::new()
                .create(true)
                .write(true)
                .truncate(false)
                .open(Path::new(path))
            {
                Ok(file) => file,
                Err(_) => return -1,
            };
            *guard = Some(WriteAtCache {
                path: path.to_string(),
                file,
                position: 0,
            });
        }
        let Some(cached) = guard.as_mut() else {
            return -1;
        };
        let sequential = cached.position == start;
        #[cfg(unix)]
        let wrote = write_all_cached_at(&cached.file, data_bytes, start, sequential);
        #[cfg(not(unix))]
        let wrote = write_all_cached_at(&mut cached.file, data_bytes, start, sequential);
        if wrote {
            cached.position = start + data_bytes.len();
            data_bytes.len() as i64
        } else {
            -1
        }
    })
}

/* fs.spl:122 `extern fn rt_file_mode(path: text) -> i64` -- the file's
 * permission bits, or -1 when they cannot be read. -1 (not 0) is the
 * contract both consumers test (credential/store.spl:835 `if mode < 0`,
 * dual_fs/__init__.spl:143 "unknown" sentinel), matching the C runtime
 * implementation (runtime_native.c rt_file_mode). On Windows st_mode
 * carries only the read/write bits; masking is identical, there is simply
 * less to report. */
#[no_mangle]
pub extern "C" fn rt_file_mode(path: i64) -> i64 {
    let Some(path) = tagged_text_to_str(path) else {
        return -1;
    };
    let Ok(metadata) = std::fs::metadata(Path::new(path)) else {
        return -1;
    };
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        (metadata.permissions().mode() & 0o7777) as i64
    }
    #[cfg(not(unix))]
    {
        if metadata.permissions().readonly() {
            0o444
        } else {
            0o644
        }
    }
}

#[no_mangle]
pub extern "C" fn rt_file_write_text_at_cached(offset: i64, data: i64) -> i64 {
    let Some(data_bytes) = tagged_text_to_bytes(data) else {
        return -1;
    };
    let start = offset.max(0) as usize;
    WRITE_AT_CACHE.with(|cache| {
        let mut guard = cache.borrow_mut();
        let Some(cached) = guard.as_mut() else {
            return -1;
        };
        let sequential = cached.position == start;
        #[cfg(unix)]
        let wrote = write_all_cached_at(&cached.file, data_bytes, start, sequential);
        #[cfg(not(unix))]
        let wrote = write_all_cached_at(&mut cached.file, data_bytes, start, sequential);
        if wrote {
            cached.position = start + data_bytes.len();
            data_bytes.len() as i64
        } else {
            -1
        }
    })
}

#[no_mangle]
pub extern "C" fn rt_file_write_text_at_cached_repeat(iterations: i64, data: i64) -> i64 {
    if iterations <= 0 {
        return 0;
    }
    let Some(data_bytes) = tagged_text_to_bytes(data) else {
        return -1;
    };
    WRITE_AT_CACHE.with(|cache| {
        let mut guard = cache.borrow_mut();
        let Some(cached) = guard.as_mut() else {
            return -1;
        };
        #[cfg(unix)]
        {
            let count = iterations as usize;
            if count <= 1024 {
                let mut iovecs = Vec::with_capacity(count);
                for _ in 0..count {
                    iovecs.push(libc::iovec {
                        iov_base: data_bytes.as_ptr() as *mut libc::c_void,
                        iov_len: data_bytes.len(),
                    });
                }
                let expected = data_bytes.len().saturating_mul(count);
                let rc = unsafe { libc::writev(cached.file.as_raw_fd(), iovecs.as_ptr(), iovecs.len() as i32) };
                if rc == expected as isize {
                    cached.position += expected;
                    return expected as i64;
                }
                if rc < 0 {
                    return -1;
                }
            }
        }
        let mut total = 0i64;
        for _ in 0..iterations {
            let start = cached.position;
            #[cfg(unix)]
            let wrote = write_all_cached_at(&cached.file, data_bytes, start, true);
            #[cfg(not(unix))]
            let wrote = write_all_cached_at(&mut cached.file, data_bytes, start, true);
            if !wrote {
                return -1;
            }
            cached.position = start + data_bytes.len();
            total += data_bytes.len() as i64;
        }
        total
    })
}

#[cfg(unix)]
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_mmap(path: i64, size: i64, offset: i64, readonly: i64) -> i64 {
    let Some(path) = tagged_text_to_str(path) else {
        return 0;
    };
    if size <= 0 || offset < 0 {
        return 0;
    }
    if !runtime_capability_allowed(READ_FILE_CAPABILITY_ID)
        || (readonly == 0 && !runtime_capability_allowed(WRITE_FILE_CAPABILITY_ID))
    {
        return 0;
    }
    let Ok(size) = usize::try_from(size) else {
        return 0;
    };
    let Ok(offset) = libc::off_t::try_from(offset) else {
        return 0;
    };
    let Some(end) = (offset as u64).checked_add(size as u64) else {
        return 0;
    };
    let file = if readonly != 0 {
        File::open(path)
    } else {
        OpenOptions::new().read(true).write(true).open(path)
    };
    let Ok(file) = file else {
        return 0;
    };
    if file.metadata().map_or(true, |metadata| metadata.len() < end) {
        return 0;
    }
    let protection = if readonly != 0 {
        libc::PROT_READ
    } else {
        libc::PROT_READ | libc::PROT_WRITE
    };
    let address = unsafe {
        libc::mmap(
            std::ptr::null_mut(),
            size,
            protection,
            libc::MAP_SHARED,
            file.as_raw_fd(),
            offset,
        )
    };
    if address == libc::MAP_FAILED {
        0
    } else if (address as usize) > i64::MAX as usize {
        unsafe { libc::munmap(address, size) };
        0
    } else {
        address as usize as i64
    }
}

/// Windows twin of the unix `rt_mmap`: same bounds and capability contract,
/// CreateFileMappingW + MapViewOfFile instead of mmap(2). The view keeps the
/// file and section alive, so both handles are closed before returning.
/// Released by `rt_munmap` (UnmapViewOfFile). The CACHING op is a no-op on
/// Windows at the SOSIX facade and never reaches this symbol.
#[cfg(windows)]
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_mmap(path: i64, size: i64, offset: i64, readonly: i64) -> i64 {
    use std::os::windows::io::AsRawHandle;
    use windows_sys::Win32::Foundation::{CloseHandle, HANDLE};
    use windows_sys::Win32::System::Memory::{
        CreateFileMappingW, MapViewOfFile, FILE_MAP_READ, FILE_MAP_WRITE, PAGE_READONLY, PAGE_READWRITE,
        UnmapViewOfFile,
    };

    let Some(path) = tagged_text_to_str(path) else {
        return 0;
    };
    if size <= 0 || offset < 0 {
        return 0;
    }
    if !runtime_capability_allowed(READ_FILE_CAPABILITY_ID)
        || (readonly == 0 && !runtime_capability_allowed(WRITE_FILE_CAPABILITY_ID))
    {
        return 0;
    }
    let Ok(size) = usize::try_from(size) else {
        return 0;
    };
    let Some(end) = (offset as u64).checked_add(size as u64) else {
        return 0;
    };
    let file = if readonly != 0 {
        File::open(path)
    } else {
        OpenOptions::new().read(true).write(true).open(path)
    };
    let Ok(file) = file else {
        return 0;
    };
    if file.metadata().map_or(true, |metadata| metadata.len() < end) {
        return 0;
    }
    let (protect, access) = if readonly != 0 {
        (PAGE_READONLY, FILE_MAP_READ)
    } else {
        (PAGE_READWRITE, FILE_MAP_WRITE)
    };
    let address = unsafe {
        let mapping = CreateFileMappingW(file.as_raw_handle() as HANDLE, std::ptr::null(), protect, 0, 0, std::ptr::null());
        if mapping.is_null() {
            return 0;
        }
        let view = MapViewOfFile(
            mapping,
            access,
            ((offset as u64) >> 32) as u32,
            ((offset as u64) & 0xFFFF_FFFF) as u32,
            size,
        );
        CloseHandle(mapping);
        view.Value
    };
    if address.is_null() {
        0
    } else if (address as usize) > i64::MAX as usize {
        unsafe {
            UnmapViewOfFile(windows_sys::Win32::System::Memory::MEMORY_MAPPED_VIEW_ADDRESS { Value: address })
        };
        0
    } else {
        address as usize as i64
    }
}

#[cfg(not(any(unix, windows)))]
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_mmap(_path: i64, _size: i64, _offset: i64, _readonly: i64) -> i64 {
    0
}

/// Writer-side twin of `rt_mmap`: create (or truncate) `path`, set its length
/// to exactly `size` bytes, and return a read-write shared mapping of the
/// whole file (0 on any failure). The caller fills the view, `rt_msync` +
/// `rt_munmap`, then publishes with an atomic rename (temp+rename).
#[no_mangle]
pub extern "C" fn rt_mmap_create(path: i64, size: i64) -> i64 {
    let Some(path_str) = tagged_text_to_str(path) else {
        return 0;
    };
    if size <= 0 || !runtime_capability_allowed(WRITE_FILE_CAPABILITY_ID) {
        return 0;
    }
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(true)
        .open(path_str);
    let Ok(file) = file else {
        return 0;
    };
    if file.set_len(size as u64).is_err() {
        return 0;
    }
    drop(file);
    rt_mmap(path, size, 0, 0)
}

#[cfg(unix)]
#[no_mangle]
pub extern "C" fn rt_munmap(addr: i64, size: i64) -> bool {
    let Ok(size) = usize::try_from(size) else {
        return false;
    };
    addr > 0 && size > 0 && unsafe { libc::munmap(addr as usize as *mut libc::c_void, size) == 0 }
}

#[cfg(windows)]
#[no_mangle]
pub extern "C" fn rt_munmap(addr: i64, size: i64) -> bool {
    use windows_sys::Win32::System::Memory::{UnmapViewOfFile, MEMORY_MAPPED_VIEW_ADDRESS};
    addr > 0
        && size > 0
        && unsafe {
            UnmapViewOfFile(MEMORY_MAPPED_VIEW_ADDRESS { Value: addr as usize as *mut std::ffi::c_void }) != 0
        }
}

#[cfg(not(any(unix, windows)))]
#[no_mangle]
pub extern "C" fn rt_munmap(_addr: i64, _size: i64) -> bool {
    false
}

#[cfg(unix)]
#[no_mangle]
pub extern "C" fn rt_madvise(addr: i64, size: i64, advice: i64) -> bool {
    let Ok(size) = usize::try_from(size) else {
        return false;
    };
    let advice = match advice {
        0 => libc::MADV_NORMAL,
        1 => libc::MADV_RANDOM,
        2 => libc::MADV_SEQUENTIAL,
        3 => libc::MADV_WILLNEED,
        4 => libc::MADV_DONTNEED,
        _ => return false,
    };
    addr > 0 && size > 0 && unsafe { libc::madvise(addr as usize as *mut libc::c_void, size, advice) == 0 }
}

/// Windows has no madvise; mirror the C twin: validate the arguments and the
/// advice code, report success for a known code (advice is a hint everywhere).
#[cfg(windows)]
#[no_mangle]
pub extern "C" fn rt_madvise(addr: i64, size: i64, advice: i64) -> bool {
    addr > 0 && size > 0 && (0..=4).contains(&advice)
}

#[cfg(not(any(unix, windows)))]
#[no_mangle]
pub extern "C" fn rt_madvise(_addr: i64, _size: i64, _advice: i64) -> bool {
    false
}

#[cfg(unix)]
#[no_mangle]
pub extern "C" fn rt_msync(addr: i64, size: i64) -> bool {
    let Ok(size) = usize::try_from(size) else {
        return false;
    };
    addr > 0 && size > 0 && unsafe { libc::msync(addr as usize as *mut libc::c_void, size, libc::MS_SYNC) == 0 }
}

#[cfg(windows)]
#[no_mangle]
pub extern "C" fn rt_msync(addr: i64, size: i64) -> bool {
    use windows_sys::Win32::System::Memory::FlushViewOfFile;
    let Ok(size) = usize::try_from(size) else {
        return false;
    };
    addr > 0 && size > 0 && unsafe { FlushViewOfFile(addr as usize as *const std::ffi::c_void, size) != 0 }
}

#[cfg(not(any(unix, windows)))]
#[no_mangle]
pub extern "C" fn rt_msync(_addr: i64, _size: i64) -> bool {
    false
}

#[no_mangle]
pub extern "C" fn rt_getpid() -> i64 {
    std::process::id() as i64
}

/// Parent process id, or 0 when unknown. Rust-lane twin of the C
/// `rt_getppid` in `src/runtime/platform/runtime_parent_watch.h` (same
/// semantics: POSIX getppid(); Windows th32ParentProcessID, frozen at creation).
#[no_mangle]
pub extern "C" fn rt_getppid() -> i64 {
    parent_watch::getppid()
}

/// Start the parent-death watchdog thread (idempotent). Returns 1 started or
/// already running, 0 not started, -1 parent already gone. Rust-lane twin of
/// the C `rt_parent_watchdog_start` (runtime_parent_watch.h).
#[no_mangle]
pub extern "C" fn rt_parent_watchdog_start(expected_ppid: i64, interval_ms: i64) -> i64 {
    parent_watch::start(expected_ppid, interval_ms)
}

mod parent_watch {
    use std::sync::atomic::{AtomicBool, Ordering};

    static INSTALLED: AtomicBool = AtomicBool::new(false);

    #[cfg(unix)]
    pub fn getppid() -> i64 {
        unsafe { libc::getppid() as i64 }
    }

    #[cfg(unix)]
    pub fn start(expected_ppid: i64, interval_ms: i64) -> i64 {
        if expected_ppid <= 1 {
            return 0;
        }
        if getppid() != expected_ppid {
            return -1;
        }
        if INSTALLED.compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst).is_err() {
            return 1;
        }
        let interval = std::time::Duration::from_millis(interval_ms.max(100) as u64);
        let spawned = std::thread::Builder::new()
            .name("simple-parent-watch".into())
            .spawn(move || loop {
                std::thread::sleep(interval);
                if getppid() != expected_ppid {
                    eprintln!("[simple-runtime] parent process exited, exiting");
                    unsafe { libc::_exit(0) };
                }
            });
        if spawned.is_err() {
            INSTALLED.store(false, Ordering::SeqCst);
            return 0;
        }
        1
    }

    #[cfg(windows)]
    pub fn getppid() -> i64 {
        use windows::Win32::Foundation::CloseHandle;
        use windows::Win32::System::Diagnostics::ToolHelp::{
            CreateToolhelp32Snapshot, Process32FirstW, Process32NextW, PROCESSENTRY32W, TH32CS_SNAPPROCESS,
        };
        let me = std::process::id();
        unsafe {
            let Ok(snap) = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0) else {
                return 0;
            };
            let mut entry = PROCESSENTRY32W { dwSize: std::mem::size_of::<PROCESSENTRY32W>() as u32, ..Default::default() };
            let mut parent = 0i64;
            if Process32FirstW(snap, &mut entry).is_ok() {
                loop {
                    if entry.th32ProcessID == me {
                        parent = entry.th32ParentProcessID as i64;
                        break;
                    }
                    if Process32NextW(snap, &mut entry).is_err() {
                        break;
                    }
                }
            }
            let _ = CloseHandle(snap);
            parent
        }
    }

    #[cfg(windows)]
    pub fn start(expected_ppid: i64, _interval_ms: i64) -> i64 {
        use windows::Win32::Foundation::{CloseHandle, ERROR_INVALID_PARAMETER, FILETIME, HANDLE, WAIT_OBJECT_0};
        use windows::Win32::System::Threading::{
            GetCurrentProcess, GetProcessTimes, OpenProcess, WaitForSingleObject, INFINITE,
            PROCESS_QUERY_LIMITED_INFORMATION, PROCESS_SYNCHRONIZE,
        };
        if expected_ppid <= 0 {
            return 0;
        }
        if INSTALLED.load(Ordering::SeqCst) {
            return 1;
        }
        unsafe {
            let parent = match OpenProcess(PROCESS_SYNCHRONIZE | PROCESS_QUERY_LIMITED_INFORMATION, false, expected_ppid as u32) {
                Ok(h) => h,
                Err(e) => return if e.code() == ERROR_INVALID_PARAMETER.to_hresult() { -1 } else { 0 },
            };
            let ft = |h: HANDLE| -> Option<u64> {
                let (mut c, mut x, mut k, mut u) = (FILETIME::default(), FILETIME::default(), FILETIME::default(), FILETIME::default());
                GetProcessTimes(h, &mut c, &mut x, &mut k, &mut u).ok()?;
                Some(((c.dwHighDateTime as u64) << 32) | c.dwLowDateTime as u64)
            };
            // A "parent" younger than us is a reused PID: the real parent is gone.
            if let (Some(p), Some(me)) = (ft(parent), ft(GetCurrentProcess())) {
                if p > me {
                    let _ = CloseHandle(parent);
                    return -1;
                }
            }
            if WaitForSingleObject(parent, 0) == WAIT_OBJECT_0 {
                let _ = CloseHandle(parent);
                return -1;
            }
            if INSTALLED.compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst).is_err() {
                let _ = CloseHandle(parent);
                return 1;
            }
            let raw = parent.0 as usize;
            let spawned = std::thread::Builder::new()
                .name("simple-parent-watch".into())
                .spawn(move || {
                    let h = HANDLE(raw as *mut core::ffi::c_void);
                    if WaitForSingleObject(h, INFINITE) == WAIT_OBJECT_0 {
                        eprintln!("[simple-runtime] parent process exited, exiting");
                        windows::Win32::System::Threading::ExitProcess(0);
                    }
                });
            if spawned.is_err() {
                let _ = CloseHandle(parent);
                INSTALLED.store(false, Ordering::SeqCst);
                return 0;
            }
            1
        }
    }

    #[cfg(not(any(unix, windows)))]
    pub fn getppid() -> i64 {
        0
    }

    #[cfg(not(any(unix, windows)))]
    pub fn start(_expected_ppid: i64, _interval_ms: i64) -> i64 {
        0
    }
}

/// Rename/move a file or directory
#[no_mangle]
pub unsafe extern "C" fn rt_file_rename(from_ptr: *const u8, from_len: u64, to_ptr: *const u8, to_len: u64) -> bool {
    if from_ptr.is_null() || to_ptr.is_null() {
        return false;
    }

    let from_bytes = std::slice::from_raw_parts(from_ptr, from_len as usize);
    let from_str = match std::str::from_utf8(from_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };

    let to_bytes = std::slice::from_raw_parts(to_ptr, to_len as usize);
    let to_str = match std::str::from_utf8(to_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };

    #[cfg(windows)]
    {
        // std::fs::rename encodes to UTF-16 and calls MoveFileExW with no
        // widening, same MAX_PATH-capped defect as rt_file_fsync above (and
        // the same reason fixing only the C-side rt_file_rename twin did not
        // clear the bootstrap blocker: this Rust definition is the one that
        // links). Prefer the widened, extended-length-prefixed call, falling back to the
        // original (possibly un-widened) path only when a path cannot be
        // widened.
        use windows::core::PCWSTR;
        use windows::Win32::Storage::FileSystem::{MoveFileExW, MOVE_FILE_FLAGS};

        let from_wide = win_widen_long_path(from_str);
        let to_wide = win_widen_long_path(to_str);
        let from_narrow;
        let to_narrow;
        let from_ptr: PCWSTR = match &from_wide {
            Some(w) => PCWSTR(w.as_ptr()),
            None => {
                let mut w: Vec<u16> =
                    std::os::windows::ffi::OsStrExt::encode_wide(std::ffi::OsStr::new(from_str)).collect();
                w.push(0);
                from_narrow = w;
                PCWSTR(from_narrow.as_ptr())
            }
        };
        let to_ptr: PCWSTR = match &to_wide {
            Some(w) => PCWSTR(w.as_ptr()),
            None => {
                let mut w: Vec<u16> =
                    std::os::windows::ffi::OsStrExt::encode_wide(std::ffi::OsStr::new(to_str)).collect();
                w.push(0);
                to_narrow = w;
                PCWSTR(to_narrow.as_ptr())
            }
        };
        // Atomic replace of an existing FILE destination (POSIX rename(2),
        // the C twin's rt_win_long_path_rename); a directory destination is
        // never replaced, as on POSIX.
        let to_is_dir = std::fs::metadata(to_str).map(|m| m.is_dir()).unwrap_or(false);
        let flags = if to_is_dir { 0 } else { 0x1 /* MOVEFILE_REPLACE_EXISTING */ };
        return MoveFileExW(from_ptr, to_ptr, MOVE_FILE_FLAGS(flags)).is_ok();
    }
    #[cfg(not(windows))]
    std::fs::rename(from_str, to_str).is_ok()
}

/// Read file as array of lines
/// Returns an array of strings, one per line
#[no_mangle]
pub unsafe extern "C" fn rt_file_read_lines(path_ptr: *const u8, path_len: u64) -> RuntimeValue {
    if path_ptr.is_null() {
        return RuntimeValue::NIL;
    }

    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return RuntimeValue::NIL,
    };

    match std::fs::read_to_string(path_str) {
        Ok(content) => {
            let lines: Vec<&str> = content.lines().collect();
            let array_handle = rt_array_new(lines.len() as u64);

            for line in lines {
                let bytes = line.as_bytes();
                let str_value = rt_string_new(bytes.as_ptr(), bytes.len() as u64);
                rt_array_push(array_handle, str_value);
            }

            array_handle
        }
        Err(_) => RuntimeValue::NIL,
    }
}

/// Append text to file (creates file if it doesn't exist)
#[no_mangle]
pub unsafe extern "C" fn rt_file_append_text(
    path_ptr: *const u8,
    path_len: u64,
    content_ptr: *const u8,
    content_len: u64,
) -> bool {
    if path_ptr.is_null() || content_ptr.is_null() {
        return false;
    }

    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };

    let content_bytes = std::slice::from_raw_parts(content_ptr, content_len as usize);
    let content_str = match std::str::from_utf8(content_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };

    match OpenOptions::new().create(true).append(true).open(path_str) {
        Ok(mut file) => file.write_all(content_str.as_bytes()).is_ok(),
        Err(_) => false,
    }
}

/// Read file as raw bytes
/// Returns an array of integers (0-255)
#[no_mangle]
pub unsafe extern "C" fn rt_file_read_bytes(path_ptr: *const u8, path_len: u64) -> RuntimeValue {
    if path_ptr.is_null() {
        return RuntimeValue::NIL;
    }

    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return RuntimeValue::NIL,
    };

    match read_bytes_retrying(path_str) {
        Ok(bytes) => bytes_to_runtime_array(&bytes),
        Err(_) => RuntimeValue::NIL,
    }
}

/// `fs::read` with a bounded retry on Windows sharing/lock violations
/// (`ERROR_SHARING_VIOLATION` 32 / `ERROR_LOCK_VIOLATION` 33: an on-access
/// scanner briefly holding a freshly written file) and the OS error surfaced
/// under `SIMPLE_FILE_IO_DEBUG=1`. Twin of the interpreter extern in
/// `compiler/src/interpreter_extern/file_io.rs` (bug doc
/// seed_file_read_bytes_nil_after_in_process_write_2026-11-12.md).
pub(crate) fn read_bytes_retrying(path: &str) -> std::io::Result<Vec<u8>> {
    const MAX_ATTEMPTS: u32 = 10;
    let mut attempt = 0u32;
    loop {
        match std::fs::read(path) {
            Ok(bytes) => return Ok(bytes),
            Err(err)
                if attempt + 1 < MAX_ATTEMPTS
                    && (err.kind() == std::io::ErrorKind::Interrupted
                        || matches!(err.raw_os_error(), Some(32) | Some(33))) =>
            {
                attempt += 1;
                std::thread::sleep(std::time::Duration::from_millis(5 * u64::from(attempt)));
            }
            Err(err) => {
                if std::env::var_os("SIMPLE_FILE_IO_DEBUG").is_some() {
                    eprintln!("rt_file_read_bytes: read failed for {path:?} after {} attempt(s): {err}", attempt + 1);
                }
                return Err(err);
            }
        }
    }
}

/// Create a byte array ([u8]) from a raw memory pointer.
/// Used by LLVM memory buffer emission to avoid temp file I/O.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_bytes_from_raw(ptr: i64, len: i64) -> RuntimeValue {
    if ptr == 0 || len <= 0 {
        return rt_array_new(0);
    }
    let src = ptr as usize as *const u8;
    let slice = std::slice::from_raw_parts(src, len as usize);
    bytes_to_runtime_array(slice)
}

/// Create a [u32] array from a raw pointer to `count` little-endian u32 values.
/// One-call return-value marshalling for GPU framebuffer readbacks: a per-element
/// FFI read loop costs seconds at 1024x768 and minutes at Retina physical
/// resolution, while this fills the array Rust-side in one call.
#[no_mangle]
pub unsafe extern "C" fn rt_u32s_from_raw(ptr: i64, count: i64) -> RuntimeValue {
    if ptr == 0 || count <= 0 {
        return rt_array_new(0);
    }
    let src = ptr as usize as *const u32;
    let slice = std::slice::from_raw_parts(src, count as usize);
    let array = rt_array_new_uninit(count as u64);
    if array.is_nil() {
        return rt_array_new(0);
    }
    if let Some(arr) = crate::value::heap::get_typed_ptr_mut::<RuntimeArray>(array, HeapObjectType::Array) {
        let data_ptr = (*arr).data;
        if !data_ptr.is_null() && (*arr).capacity >= count as u64 {
            let slots = std::slice::from_raw_parts_mut(data_ptr, count as usize);
            for (slot, &value) in slots.iter_mut().zip(slice.iter()) {
                *slot = RuntimeValue::from_int(value as i64);
            }
            (*arr).len = count as u64;
            return array;
        }
    }
    rt_array_new(0)
}

/// Copy a Simple `[u32]` into caller-owned native memory.
#[no_mangle]
pub unsafe extern "C" fn rt_write_u32s_to_raw(ptr: i64, values: RuntimeValue) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let len = rt_array_len(values);
    if len <= 0 {
        return 0;
    }
    let dst = ptr as usize as *mut u32;
    if let Some(arr) = crate::value::heap::get_typed_ptr_mut::<RuntimeArray>(values, HeapObjectType::Array) {
        if !(*arr).is_byte_packed()
            && !(*arr).is_u64_packed()
            && !(*arr).is_f64_packed()
            && !(*arr).data.is_null()
        {
            let n = ((*arr).len as usize).min(len as usize);
            let slots = std::slice::from_raw_parts((*arr).data, n);
            for (i, slot) in slots.iter().enumerate() {
                *dst.add(i) = slot.as_int() as u32;
            }
            return n as i64;
        }
    }
    for index in 0..len {
        dst.add(index as usize)
            .write(rt_array_get(values, index).as_int() as u32);
    }
    len
}

/// Copy a checked strided rectangle from a Simple `[u32]` array to packed raw
/// pixels. The array stores runtime values rather than packed u32 words, so it
/// must be decoded element-by-element inside this one runtime boundary.
#[no_mangle]
pub unsafe extern "C" fn rt_write_u32s_strided_to_raw(
    ptr: i64,
    capacity_bytes: i64,
    destination_row_bytes: i64,
    values: RuntimeValue,
    source_stride: i64,
    source_x: i64,
    source_y: i64,
    width: i64,
    height: i64,
) -> i64 {
    if ptr <= 0
        || capacity_bytes < 0
        || destination_row_bytes <= 0
        || source_stride <= 0
        || source_x < 0
        || source_y < 0
        || width <= 0
        || height <= 0
        || width > destination_row_bytes / 4
        || width > source_stride
        || source_x > source_stride - width
    {
        return 0;
    }
    let row_bytes = match width.checked_mul(4) {
        Some(value) => value,
        None => return 0,
    };
    if row_bytes > capacity_bytes {
        return 0;
    }
    let source_end_row = match source_y.checked_add(height) {
        Some(value) => value,
        None => return 0,
    };
    if source_end_row > rt_array_len(values) / source_stride {
        return 0;
    }
    let copied = match width.checked_mul(height) {
        Some(value) => value,
        None => return 0,
    };
    let last_row_bytes = match height
        .checked_sub(1)
        .and_then(|rows| rows.checked_mul(destination_row_bytes))
    {
        Some(value) => value,
        None => return 0,
    };
    if last_row_bytes > capacity_bytes - row_bytes {
        return 0;
    }
    let dst = ptr as usize as *mut u8;
    for row in 0..height {
        let source_base = (source_y + row) * source_stride + source_x;
        let destination_base = row * destination_row_bytes;
        for col in 0..width {
            let word = rt_array_get(values, source_base + col).as_int() as u32;
            std::ptr::copy_nonoverlapping(
                word.to_le_bytes().as_ptr(),
                dst.add((destination_base + col * 4) as usize),
                4,
            );
        }
    }
    copied
}

/// Copy the first `count` u32 values and return their wire checksum.
#[no_mangle]
pub unsafe extern "C" fn rt_write_u32s_to_raw_checksum(ptr: i64, values: RuntimeValue, count: i64) -> i64 {
    if ptr == 0 || count < 0 || count > rt_array_len(values) {
        return 0;
    }
    let dst = ptr as usize as *mut u32;
    let mut checksum = 0i64;
    for index in 0..count {
        let value = rt_array_get(values, index).as_int() as u32;
        dst.add(index as usize).write(value);
        checksum = (checksum + i64::from(value & 0x7fff_ffff)) % 2_147_483_647;
    }
    if checksum == 0 {
        1
    } else {
        checksum
    }
}

/// Copy an exact FillU32 result and return its wire checksum, or `-1` on mismatch.
#[no_mangle]
pub unsafe extern "C" fn rt_write_fill_u32s_to_raw_checksum(
    ptr: i64,
    values: RuntimeValue,
    count: i64,
    expected: i64,
) -> i64 {
    if ptr == 0 || count <= 0 || count != rt_array_len(values) || expected < 0 || expected > i64::from(u32::MAX) {
        return 0;
    }
    let dst = ptr as usize as *mut u32;
    let expected = expected as u32;
    let mut checksum = 0i64;
    let mut exact = true;
    for index in 0..count {
        let value = rt_array_get(values, index).as_int() as u32;
        dst.add(index as usize).write(value);
        checksum = (checksum + i64::from(value & 0x7fff_ffff)) % 2_147_483_647;
        exact &= value == expected;
    }
    if !exact {
        -1
    } else if checksum == 0 {
        1
    } else {
        checksum
    }
}

/// Convert a text RuntimeValue to a byte array ([u8]).
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_text_to_bytes(text: RuntimeValue) -> RuntimeValue {
    // Keep the established tagged-byte result and invalid/empty input behavior,
    // using the existing exact-capacity bulk fill instead of one push per byte.
    // The core-C counterpart retains its independent packed-byte memcpy path.
    crate::value::collections::rt_string_bytes(text)
}

/// Convert bytes to UTF-8 text. STRICT (owner decision 2026-11-23): malformed
/// UTF-8 returns NIL, never U+FFFD, matching the C runtime twin.
/// Invalid array representations/elements also return NIL; binary callers
/// must retain their [u8] arrays instead of passing them through text.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_bytes_to_text(bytes: RuntimeValue) -> RuntimeValue {
    // rt_array_len accepts zero-payload immediates as empty for legacy callers.
    // This typed byte decoder requires a genuine non-null array receiver.
    if !bytes.is_heap() || bytes.as_heap_ptr().is_null() {
        return RuntimeValue::NIL;
    }
    let len = crate::value::collections::rt_array_len(bytes);
    if len < 0 {
        return RuntimeValue::NIL;
    }

    // PERF (2026-09-06): a `[u8]` built by ordinary Simple code is stored in
    // the PACKED byte representation, whose elements are `u8` by construction
    // — neither rejection below can fire for it. Reading its bytes as one
    // slice therefore returns exactly what the loop would have built, while
    // skipping a boxed `rt_array_get` call per byte. That per-element round
    // trip cost ~46 ns/BYTE on the codegen (Cranelift JIT) lane, which made
    // every bulk bytes->text conversion in the stdlib (base64 decode output,
    // utf8 validation, file reads) an order of magnitude slower than the
    // pure-Simple loop that produced the bytes (~2 ns/byte). Boxed-element
    // arrays keep the checked loop verbatim, so out-of-range or non-int
    // elements still yield NIL exactly as before.
    // See doc/08_tracking/bug/codegen_lane_still_slow_base64url_utf8_time_utils_2026-08-18.md
    if let Some(packed) = crate::value::collections::packed_byte_array_bytes(bytes) {
        // Text is UTF-8, not an unchecked binary carrier: malformed input is
        // rejected (NIL) rather than repaired.
        return match std::str::from_utf8(&packed) {
            Ok(text) => rt_string_new(text.as_ptr(), text.len() as u64),
            Err(_) => RuntimeValue::NIL,
        };
    }

    let mut out = Vec::with_capacity(len as usize);
    for i in 0..len {
        let value = crate::value::collections::rt_array_get(bytes, i);
        if !value.is_int() {
            return RuntimeValue::NIL;
        }
        let byte = value.as_int();
        if !(0..=255).contains(&byte) {
            return RuntimeValue::NIL;
        }
        out.push(byte as u8);
    }

    match std::str::from_utf8(&out) {
        Ok(text) => rt_string_new(text.as_ptr(), text.len() as u64),
        Err(_) => RuntimeValue::NIL,
    }
}

/// TLS wire carrier: preserve exact bytes in counted text without changing
/// the public strict (UTF-8-rejecting) bytes-to-text contract.
#[no_mangle]
pub extern "C" fn rt_tls_wire_from_bytes(bytes: RuntimeValue) -> RuntimeValue {
    if !bytes.is_heap() || bytes.as_heap_ptr().is_null() {
        return RuntimeValue::NIL;
    }
    if let Some(packed) = crate::value::collections::packed_byte_array_bytes(bytes) {
        return rt_string_new(packed.as_ptr(), packed.len() as u64);
    }
    let len = crate::value::collections::rt_array_len(bytes);
    if len < 0 { return RuntimeValue::NIL; }
    let mut out = Vec::with_capacity(len as usize);
    for i in 0..len {
        let value = crate::value::collections::rt_array_get(bytes, i);
        if !value.is_int() || !(0..=255).contains(&value.as_int()) {
            return RuntimeValue::NIL;
        }
        out.push(value.as_int() as u8);
    }
    rt_string_new(out.as_ptr(), out.len() as u64)
}

/// Managed text-to-byte-array facade over the existing conversion owner.
#[no_mangle]
pub extern "C" fn rt_string_to_byte_array(text: RuntimeValue) -> RuntimeValue {
    rt_text_to_bytes(text)
}

/// Non-optional text facade: invalid byte arrays retain the empty-text fallback.
#[no_mangle]
pub extern "C" fn rt_string_from_byte_array(bytes: RuntimeValue) -> RuntimeValue {
    let text = rt_bytes_to_text(bytes);
    if text.is_nil() {
        rt_string_new(std::ptr::null(), 0)
    } else {
        text
    }
}

/// Write raw bytes to file
/// Takes an array of integers (0-255)
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_file_write_bytes(
    path_ptr: *const u8,
    path_len: u64,
    data_ptr: *const u8,
    data_len: u64,
) -> bool {
    if path_ptr.is_null() {
        return false;
    }

    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };

    if data_ptr.is_null() {
        return data_len == 0 && std::fs::write(path_str, []).is_ok();
    }
    let data = std::slice::from_raw_parts(data_ptr, data_len as usize);
    std::fs::write(path_str, data).is_ok()
}

/// Owner-preserving file write. Both UTF-8 path and packed data remain owned
/// by this frame for the complete filesystem call.
#[no_mangle]
pub extern "C" fn rt_file_write_bytes_array(path: RuntimeValue, data: RuntimeValue) -> bool {
    let path_ptr = rt_string_data(path);
    let path_len = rt_string_len(path);
    if path_ptr.is_null() || path_len < 0 {
        return false;
    }
    let Some(bytes) = crate::value::collections::byte_array_bytes(data) else {
        return false;
    };
    unsafe { rt_file_write_bytes(path_ptr, path_len as u64, bytes.as_ptr(), bytes.len() as u64) }
}

/// Bytes available to the caller on the volume holding `path` (Simple text).
/// Rust twin of runtime_disk_headroom.c `rt_host_disk_headroom_bytes_v1`; 0 when
/// unknown (callers treat 0 as "cannot measure", never as "disk full").
#[no_mangle]
pub extern "C" fn rt_host_disk_headroom_bytes_v1(path: RuntimeValue) -> i64 {
    let path_ptr = rt_string_data(path);
    let path_len = rt_string_len(path);
    if path_ptr.is_null() || path_len <= 0 || path_len >= 4096 {
        return 0;
    }
    let bytes = unsafe { std::slice::from_raw_parts(path_ptr, path_len as usize) };
    let Ok(text) = std::str::from_utf8(bytes) else {
        return 0;
    };
    if text.contains('\0') {
        return 0;
    }
    host_disk_headroom(text)
}

#[cfg(windows)]
fn host_disk_headroom(path: &str) -> i64 {
    use windows_sys::Win32::Storage::FileSystem::GetDiskFreeSpaceExW;
    let wide: Vec<u16> = path.encode_utf16().chain(std::iter::once(0)).collect();
    let mut available: u64 = 0;
    if unsafe { GetDiskFreeSpaceExW(wide.as_ptr(), &mut available, std::ptr::null_mut(), std::ptr::null_mut()) } == 0 {
        return 0;
    }
    i64::try_from(available).unwrap_or(i64::MAX)
}

#[cfg(unix)]
fn host_disk_headroom(path: &str) -> i64 {
    let Ok(c_path) = std::ffi::CString::new(path) else {
        return 0;
    };
    let mut stat: libc::statvfs = unsafe { std::mem::zeroed() };
    if unsafe { libc::statvfs(c_path.as_ptr(), &mut stat) } != 0 {
        return 0;
    }
    let available = (stat.f_bavail as u128) * (stat.f_frsize as u128);
    i64::try_from(available).unwrap_or(i64::MAX)
}

#[cfg(not(any(windows, unix)))]
fn host_disk_headroom(_path: &str) -> i64 {
    0
}

/// Wrap a host native shared library in a role-2 SMF envelope.
#[no_mangle]
pub unsafe extern "C" fn rt_file_wrap_smf_dynlib(
    input_path_ptr: *const u8,
    input_path_len: u64,
    output_path_ptr: *const u8,
    output_path_len: u64,
    arch_code: i64,
) -> bool {
    if input_path_ptr.is_null() || output_path_ptr.is_null() {
        return false;
    }
    let input_path_bytes = std::slice::from_raw_parts(input_path_ptr, input_path_len as usize);
    let output_path_bytes = std::slice::from_raw_parts(output_path_ptr, output_path_len as usize);
    let input_path = match std::str::from_utf8(input_path_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };
    let output_path = match std::str::from_utf8(output_path_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };
    let mut out = match std::fs::read(input_path) {
        Ok(bytes) if !bytes.is_empty() => bytes,
        _ => return false,
    };
    let stub_len = out.len() as u32;
    out.reserve(128);
    out.extend_from_slice(&[83, 77, 70, 0]);
    while out.len() < stub_len as usize + 52 {
        out.push(0);
    }
    out.extend_from_slice(&stub_len.to_le_bytes());
    out.extend_from_slice(&stub_len.to_le_bytes());
    out.push(2);
    out.push(arch_code.clamp(0, 255) as u8);
    out.push(0);
    while out.len() < stub_len as usize + 128 {
        out.push(0);
    }
    std::fs::write(output_path, out).is_ok()
}

/// Extract the native shared-library stub from a role-2 SMF envelope.
#[no_mangle]
pub unsafe extern "C" fn rt_file_extract_smf_dynlib(
    input_path_ptr: *const u8,
    input_path_len: u64,
    output_path_ptr: *const u8,
    output_path_len: u64,
) -> bool {
    if input_path_ptr.is_null() || output_path_ptr.is_null() {
        return false;
    }
    let input_path_bytes = std::slice::from_raw_parts(input_path_ptr, input_path_len as usize);
    let output_path_bytes = std::slice::from_raw_parts(output_path_ptr, output_path_len as usize);
    let input_path = match std::str::from_utf8(input_path_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };
    let output_path = match std::str::from_utf8(output_path_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };
    let bytes = match std::fs::read(input_path) {
        Ok(bytes) if bytes.len() >= 128 => bytes,
        _ => return false,
    };
    let header_offset = bytes.len() - 128;
    if bytes[header_offset..header_offset + 4] != [83, 77, 70, 0] {
        return false;
    }
    let stub_size = u32::from_le_bytes([
        bytes[header_offset + 52],
        bytes[header_offset + 53],
        bytes[header_offset + 54],
        bytes[header_offset + 55],
    ]) as usize;
    let role = bytes[header_offset + 60];
    if role != 2 || stub_size == 0 || stub_size > header_offset {
        return false;
    }
    let stub = &bytes[..stub_size];
    let has_elf = stub.len() >= 4 && stub[0..4] == [0x7F, 0x45, 0x4C, 0x46];
    let has_macho = stub.len() >= 4
        && ((stub[0] == 0xFE && stub[1] == 0xED && stub[2] == 0xFA && (stub[3] == 0xCE || stub[3] == 0xCF))
            || ((stub[0] == 0xCE || stub[0] == 0xCF) && stub[1] == 0xFA && stub[2] == 0xED && stub[3] == 0xFE)
            || (stub[0] == 0xCA && stub[1] == 0xFE && stub[2] == 0xBA && stub[3] == 0xBE)
            || (stub[0] == 0xBE && stub[1] == 0xBA && stub[2] == 0xFE && stub[3] == 0xCA));
    if !has_elf && !has_macho {
        return false;
    }
    std::fs::write(output_path, stub).is_ok()
}

/// Move file from source to destination
/// Unlike rename, this works across filesystems by copying then deleting
#[no_mangle]
pub unsafe extern "C" fn rt_file_move(src_ptr: *const u8, src_len: u64, dest_ptr: *const u8, dest_len: u64) -> bool {
    if src_ptr.is_null() || dest_ptr.is_null() {
        return false;
    }

    let src_bytes = std::slice::from_raw_parts(src_ptr, src_len as usize);
    let src_str = match std::str::from_utf8(src_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };

    let dest_bytes = std::slice::from_raw_parts(dest_ptr, dest_len as usize);
    let dest_str = match std::str::from_utf8(dest_bytes) {
        Ok(s) => s,
        Err(_) => return false,
    };

    // Try rename first (fast path, same filesystem)
    if std::fs::rename(src_str, dest_str).is_ok() {
        return true;
    }

    // Fallback: copy then delete (works across filesystems)
    if std::fs::copy(src_str, dest_str).is_ok() {
        // Only delete source if copy succeeded
        return std::fs::remove_file(src_str).is_ok();
    }

    false
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::collections::{rt_string_data, rt_string_len};
    use std::fs;
    use tempfile::TempDir;

    fn canonicalize_text(path: &str) -> Option<String> {
        let value = unsafe { rt_file_canonicalize(path.as_ptr(), path.len() as u64) };
        if value.is_nil() {
            return None;
        }
        let len = rt_string_len(value) as usize;
        let data = rt_string_data(value);
        let bytes = unsafe { std::slice::from_raw_parts(data, len) };
        Some(String::from_utf8(bytes.to_vec()).expect("utf8"))
    }

    /// Cross-engine contract: realpath semantics, NIL on failure. The
    /// interpreter twin's `canonicalize_tests` and the .spl spec
    /// test/01_unit/lib/platform/file_canonicalize_cross_engine_spec.spl pin
    /// the same cases for the other engines.
    #[test]
    fn canonicalize_resolves_symlinks_and_fails_closed() {
        let dir = TempDir::new().expect("tempdir");
        let real = dir.path().join("real.txt");
        fs::write(&real, "x").expect("write");
        let expected = fs::canonicalize(&real).expect("std canonicalize");
        let expected = expected.to_string_lossy().into_owned();

        // Existing file: equals std's answer and is absolute.
        let got = canonicalize_text(real.to_str().unwrap()).expect("existing file canonicalizes");
        assert_eq!(got, expected);
        assert!(Path::new(&got).is_absolute());

        // Symlink: resolved to the target, not kept lexically.
        #[cfg(unix)]
        {
            let link = dir.path().join("link.txt");
            std::os::unix::fs::symlink(&real, &link).expect("symlink");
            let via_link = canonicalize_text(link.to_str().unwrap()).expect("symlink canonicalizes");
            assert_eq!(via_link, expected, "symlink must resolve to its target");
            assert!(!via_link.ends_with("link.txt"));
        }

        // Missing path: explicit NIL, never a lexical guess.
        let missing = dir.path().join("does-not-exist.txt");
        assert!(canonicalize_text(missing.to_str().unwrap()).is_none());
        // Dot segments through a missing component also fail closed.
        let missing_dots = dir.path().join("nope").join("..").join("real.txt");
        assert!(canonicalize_text(missing_dots.to_str().unwrap()).is_none());

        // Empty path and null pointer fail closed.
        assert!(canonicalize_text("").is_none());
        assert!(unsafe { rt_file_canonicalize(std::ptr::null(), 0) }.is_nil());

        // Windows: no verbatim prefix leaks.
        let verbatim: String = [char::from(92u8), char::from(92u8), '?'].iter().collect();
        assert!(!got.starts_with(&verbatim), "verbatim prefix leaked: {got}");
    }

    #[test]
    fn text_to_bytes_preserves_exact_utf8_nul_and_block_boundaries() {
        use crate::value::collections::{rt_array_free, rt_string_free};

        let mut cases = vec![String::new(), "abc".into(), "한🙂".into(), "a\0b".into()];
        for length in [55, 56, 63, 64, 65, 127, 128, 129] {
            cases.push("a".repeat(length));
        }
        for text in cases {
            let input = rv_text(&text);
            let bytes = rt_text_to_bytes(input);
            assert!(!bytes.is_nil());
            assert_eq!(rt_array_len(bytes), text.len() as i64);
            for (index, byte) in text.bytes().enumerate() {
                let actual = rt_array_get(bytes, index as i64);
                assert!(actual.is_int());
                assert_eq!(actual.as_int(), i64::from(byte));
            }
            rt_array_free(bytes);
            rt_string_free(input);
        }
    }

    #[test]
    fn text_to_bytes_retains_empty_array_for_invalid_text() {
        use crate::value::collections::rt_array_free;

        for input in [RuntimeValue::NIL, RuntimeValue::from_int(7)] {
            let bytes = rt_text_to_bytes(input);
            assert!(!bytes.is_nil());
            assert_eq!(rt_array_len(bytes), 0);
            rt_array_free(bytes);
        }
    }

    // Helper to create string pointer for SFFI
    fn str_to_ptr(s: &str) -> (*const u8, u64) {
        (s.as_ptr(), s.len() as u64)
    }

    fn assert_file_sha256(path: &Path, expected: &str) {
        let name = path.to_str().unwrap();
        let actual = unsafe { rt_file_hash_sha256(name.as_ptr(), name.len() as u64) };
        assert!(!actual.is_nil());
        let bytes = unsafe {
            std::slice::from_raw_parts(rt_string_data(actual), rt_string_len(actual) as usize)
        };
        assert_eq!(bytes, expected.as_bytes());
        crate::value::collections::rt_string_free(actual);
    }

    #[test]
    fn file_sha256_streaming_preserves_binary_and_chunk_boundaries() {
        let directory = TempDir::new().unwrap();
        let path = directory.path().join("artifact.bin");
        for length in [0, 3, 65535, 65536, 65537, 131089] {
            let bytes: Vec<u8> = (0..length).map(|index| (index % 251) as u8).collect();
            fs::write(&path, &bytes).unwrap();
            assert_file_sha256(&path, &format!("{:x}", Sha256::digest(&bytes)));
        }
    }

    #[test]
    fn file_sha256_streaming_large_sparse_artifact() {
        let directory = TempDir::new().unwrap();
        let path = directory.path().join("large-artifact.bin");
        // No file-sized allocation in fixture setup. Also run this case under
        // a 64 MiB process RSS cap to reject the former whole-file read.
        fs::File::create(&path).unwrap().set_len(128 * 1024 * 1024).unwrap();
        assert_file_sha256(&path, "254bcc3fc4f27172636df4bf32de9f107f620d559b20d760197e452b97453917");
    }

    #[test]
    fn file_sha256_streaming_preserves_read_failures() {
        let directory = TempDir::new().unwrap();
        for path in [directory.path().to_path_buf(), directory.path().join("missing")] {
            let name = path.to_str().unwrap();
            assert!(unsafe { rt_file_hash_sha256(name.as_ptr(), name.len() as u64) }.is_nil());
        }
        assert!(unsafe { rt_file_hash_sha256(std::ptr::null(), 0) }.is_nil());
    }

    /// Runnable proof for `rt_file_copy_create_excl_no_follow`'s exclusive
    /// -create and no-follow guarantees: success on a fresh destination,
    /// refusal of an already-existing destination, refusal of a symlinked
    /// destination (left untouched), and refusal of a symlinked source.
    #[cfg(unix)]
    #[test]
    fn file_copy_create_excl_no_follow_refuses_existing_and_symlinked_paths() {
        let temp_dir = TempDir::new().unwrap();
        let source_path = temp_dir.path().join("source.txt");
        fs::write(&source_path, b"hello").unwrap();
        let (sp, sl) = str_to_ptr(source_path.to_str().unwrap());

        // Success: destination does not exist yet.
        let dest_path = temp_dir.path().join("dest.txt");
        let (dp, dl) = str_to_ptr(dest_path.to_str().unwrap());
        assert!(unsafe { rt_file_copy_create_excl_no_follow(sp, sl, dp, dl) });
        assert_eq!(fs::read(&dest_path).unwrap(), b"hello");

        // Refuses: destination already exists (would overwrite).
        assert!(!unsafe { rt_file_copy_create_excl_no_follow(sp, sl, dp, dl) });
        assert_eq!(fs::read(&dest_path).unwrap(), b"hello");

        // Refuses: destination is a symlink, and leaves it untouched.
        let symlink_dest = temp_dir.path().join("dest_symlink.txt");
        std::os::unix::fs::symlink(temp_dir.path().join("nonexistent"), &symlink_dest).unwrap();
        let (sdp, sdl) = str_to_ptr(symlink_dest.to_str().unwrap());
        assert!(!unsafe { rt_file_copy_create_excl_no_follow(sp, sl, sdp, sdl) });
        assert!(symlink_dest.symlink_metadata().unwrap().file_type().is_symlink());

        // Refuses: source is a symlink, and creates nothing at the destination.
        let symlink_source = temp_dir.path().join("source_symlink.txt");
        std::os::unix::fs::symlink(&source_path, &symlink_source).unwrap();
        let (ssp, ssl) = str_to_ptr(symlink_source.to_str().unwrap());
        let fresh_dest = temp_dir.path().join("dest2.txt");
        let (fdp, fdl) = str_to_ptr(fresh_dest.to_str().unwrap());
        assert!(!unsafe { rt_file_copy_create_excl_no_follow(ssp, ssl, fdp, fdl) });
        assert!(!fresh_dest.exists());
    }

    /// Runnable proof for `rt_file_link_create_excl_no_follow`'s exclusive
    /// -create and no-follow guarantees: success on a fresh destination,
    /// refusal of an already-existing destination, refusal of a symlinked
    /// destination (left untouched), and refusal of a symlinked source.
    #[cfg(unix)]
    #[test]
    fn file_link_create_excl_no_follow_refuses_existing_and_symlinked_paths() {
        let temp_dir = TempDir::new().unwrap();
        let source_path = temp_dir.path().join("source.txt");
        fs::write(&source_path, b"hello").unwrap();
        let (sp, sl) = str_to_ptr(source_path.to_str().unwrap());

        // Success: destination does not exist yet.
        let dest_path = temp_dir.path().join("dest.txt");
        let (dp, dl) = str_to_ptr(dest_path.to_str().unwrap());
        assert!(unsafe { rt_file_link_create_excl_no_follow(sp, sl, dp, dl) });
        assert_eq!(fs::read(&dest_path).unwrap(), b"hello");

        // Refuses: destination already exists (now hard-linked to source).
        assert!(!unsafe { rt_file_link_create_excl_no_follow(sp, sl, dp, dl) });

        // Refuses: destination is a symlink, and leaves it untouched.
        let symlink_dest = temp_dir.path().join("dest_symlink.txt");
        std::os::unix::fs::symlink(temp_dir.path().join("nonexistent"), &symlink_dest).unwrap();
        let (sdp, sdl) = str_to_ptr(symlink_dest.to_str().unwrap());
        assert!(!unsafe { rt_file_link_create_excl_no_follow(sp, sl, sdp, sdl) });
        assert!(symlink_dest.symlink_metadata().unwrap().file_type().is_symlink());

        // Refuses: source is a symlink, and creates nothing at the destination.
        let symlink_source = temp_dir.path().join("source_symlink.txt");
        std::os::unix::fs::symlink(&source_path, &symlink_source).unwrap();
        let (ssp, ssl) = str_to_ptr(symlink_source.to_str().unwrap());
        let fresh_dest = temp_dir.path().join("dest2.txt");
        let (fdp, fdl) = str_to_ptr(fresh_dest.to_str().unwrap());
        assert!(!unsafe { rt_file_link_create_excl_no_follow(ssp, ssl, fdp, fdl) });
        assert!(!fresh_dest.exists());
    }

    /// Runnable proof for `rt_file_clone_extents`'s exclusive-create and
    /// no-follow guarantees on every host: a fresh destination either gains a
    /// byte-identical block clone (ReFS / Dev Drive / btrfs / XFS / APFS) or
    /// is refused with no residue (NTFS and other clone-less volumes); an
    /// existing destination is never overwritten; a missing source and empty
    /// paths are refused.
    #[test]
    fn file_clone_extents_matches_the_share_contract() {
        let temp_dir = TempDir::new().unwrap();
        let source_path = temp_dir.path().join("source.bin");
        fs::write(&source_path, b"clone me").unwrap();
        let (sp, sl) = str_to_ptr(source_path.to_str().unwrap());

        // Fresh destination: clone succeeds with identical bytes on a
        // clone-capable volume, or is refused leaving nothing behind.
        let dest_path = temp_dir.path().join("dest.bin");
        let (dp, dl) = str_to_ptr(dest_path.to_str().unwrap());
        if unsafe { rt_file_clone_extents(sp, sl, dp, dl) } {
            assert_eq!(fs::read(&dest_path).unwrap(), b"clone me");
        } else {
            assert!(!dest_path.exists());
        }

        // Also exercise 0 B, cluster-aligned (4096 B), and multi-cluster
        // unaligned (4117 B) payloads to catch silent 0-byte truncation or
        // missing cluster rounding on ReFS.
        for sz in [0usize, 4096usize, 4117usize] {
            let payload: Vec<u8> = (0..sz).map(|i| ((i * 31 + 7) & 0xFF) as u8).collect();
            let s_sz = temp_dir.path().join(format!("src_{sz}.bin"));
            let d_sz = temp_dir.path().join(format!("dst_{sz}.bin"));
            fs::write(&s_sz, &payload).unwrap();
            let (s_p, s_l) = str_to_ptr(s_sz.to_str().unwrap());
            let (d_p, d_l) = str_to_ptr(d_sz.to_str().unwrap());
            let cloned = unsafe { rt_file_clone_extents(s_p, s_l, d_p, d_l) };
            if cfg!(windows) && sz == 0 {
                assert!(cloned);
                assert_eq!(fs::read(&d_sz).unwrap(), payload);
            } else if cloned {
                assert_eq!(fs::read(&d_sz).unwrap(), payload);
            } else {
                assert!(!d_sz.exists());
            }
        }

        // Refuses and never overwrites an existing destination.
        let keep_path = temp_dir.path().join("keep.bin");
        fs::write(&keep_path, b"old").unwrap();
        let (kp, kl) = str_to_ptr(keep_path.to_str().unwrap());
        assert!(!unsafe { rt_file_clone_extents(sp, sl, kp, kl) });
        assert_eq!(fs::read(&keep_path).unwrap(), b"old");

        // Refuses a missing source and null/empty paths, touching nothing.
        let missing = temp_dir.path().join("missing.bin");
        let (mp, ml) = str_to_ptr(missing.to_str().unwrap());
        assert!(!unsafe { rt_file_clone_extents(mp, ml, dp, dl) });
        assert!(!unsafe { rt_file_clone_extents(std::ptr::null(), 0, dp, dl) });
        assert!(!dest_path.exists() || fs::read(&dest_path).unwrap() == b"clone me");
    }

    #[cfg(unix)]
    #[test]
    fn file_lock_provider_owns_and_releases_real_descriptor() {
        let temp_dir = TempDir::new().unwrap();
        let lock_path = temp_dir.path().join("provider.lock");
        let path = lock_path.to_str().unwrap();

        unsafe {
            assert_eq!(rt_file_lock(std::ptr::null(), 0, 1), -1);
            assert!(!rt_file_unlock(-1));

            let handle = rt_file_lock(path.as_ptr(), path.len() as u64, 1);
            assert!(handle >= 0);

            let contended = rt_file_lock(path.as_ptr(), path.len() as u64, 1);
            assert_eq!(contended, -1);
            assert!(rt_file_unlock(handle));

            let reacquired = rt_file_lock(path.as_ptr(), path.len() as u64, 1);
            assert!(reacquired >= 0);
            assert!(rt_file_unlock(reacquired));
        }
    }

    #[cfg(unix)]
    #[test]
    fn file_lock_nonpositive_timeouts_are_bounded_and_nonblocking() {
        struct UnlockOnDrop(i64);
        impl Drop for UnlockOnDrop {
            fn drop(&mut self) {
                if self.0 >= 0 {
                    let _ = unsafe { rt_file_unlock(self.0) };
                }
            }
        }

        let temp_dir = TempDir::new().unwrap();
        let lock_path = temp_dir.path().join("nonblocking.lock");
        let path = lock_path.to_str().unwrap();
        for timeout_secs in [0, -1] {
            let handle = unsafe { rt_file_lock(path.as_ptr(), path.len() as u64, timeout_secs) };
            assert!(handle >= 0);
            let mut holder = UnlockOnDrop(handle);
            let contender_path = path.to_owned();
            let (sender, receiver) = std::sync::mpsc::channel();
            let _contender = std::thread::spawn(move || {
                let started = std::time::Instant::now();
                let result =
                    unsafe { rt_file_lock(contender_path.as_ptr(), contender_path.len() as u64, timeout_secs) };
                let elapsed = started.elapsed();
                if result >= 0 {
                    assert!(unsafe { rt_file_unlock(result) });
                }
                sender.send((result, elapsed)).unwrap();
            });

            // A blocking implementation is released after the bound so its
            // thread can finish and every descriptor is cleaned up before the
            // assertion fails.
            let outcome = receiver.recv_timeout(std::time::Duration::from_secs(2));
            assert!(unsafe { rt_file_unlock(holder.0) });
            holder.0 = -1;
            match outcome {
                Ok((contended, elapsed)) => {
                    assert_eq!(contended, -1);
                    assert!(elapsed < std::time::Duration::from_secs(1));
                }
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                    let late = receiver.recv_timeout(std::time::Duration::from_secs(2));
                    panic!("timeout_secs={timeout_secs} blocked; outcome after unlock: {late:?}");
                }
                Err(error) => panic!("contender failed: {error}"),
            }

            let reacquired = unsafe { rt_file_lock(path.as_ptr(), path.len() as u64, timeout_secs) };
            assert!(reacquired >= 0);
            assert!(unsafe { rt_file_unlock(reacquired) });
        }
    }

    #[cfg(unix)]
    #[test]
    fn test_shared_mmap_cross_process_visibility() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("shared.bin");
        let file = File::create(&file_path).unwrap();
        file.set_len(4096).unwrap();
        drop(file);
        let path = string_to_tagged_text(file_path.to_str().unwrap());

        assert_eq!(rt_mmap(path, 0, 0, 0), 0);
        assert_eq!(rt_mmap(path, 4097, 0, 0), 0);
        assert_eq!(rt_mmap(path, 1, 1, 0), 0);
        let address = rt_mmap(path, 4096, 0, 0);
        assert!(address > 0);

        let child = std::process::Command::new("sh")
            .args([
                "-c",
                "printf X | dd of=\"$1\" bs=1 seek=0 conv=notrunc 2>/dev/null",
                "sh",
            ])
            .arg(&file_path)
            .status()
            .unwrap();
        assert!(child.success());
        assert_eq!(unsafe { (address as usize as *const u8).read_volatile() }, b'X');

        unsafe { (address as usize as *mut u8).write_volatile(b'Y') };
        assert!(rt_madvise(address, 4096, 0));
        assert!(!rt_madvise(address, 4096, 5));
        assert!(rt_msync(address, 4096));
        let child_read = std::process::Command::new("sh")
            .args(["-c", "dd if=\"$1\" bs=1 count=1 2>/dev/null", "sh"])
            .arg(&file_path)
            .output()
            .unwrap();
        assert!(child_read.status.success());
        assert_eq!(child_read.stdout, b"Y");
        assert!(rt_munmap(address, 4096));

        let readonly = rt_mmap(path, 4096, 0, 1);
        assert!(readonly > 0);
        assert_eq!(unsafe { (readonly as usize as *const u8).read_volatile() }, b'Y');
        assert!(rt_munmap(readonly, 4096));
    }

    // Helper to extract string from RuntimeValue
    unsafe fn extract_string(val: RuntimeValue) -> String {
        if val.is_nil() {
            return String::new();
        }
        let len = rt_string_len(val);
        let ptr = rt_string_data(val);
        let slice = std::slice::from_raw_parts(ptr, len as usize);
        String::from_utf8_lossy(slice).to_string()
    }

    #[test]
    fn test_file_read_write_text() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("test.txt");
        let path_str = file_path.to_str().unwrap();
        let (path_ptr, path_len) = str_to_ptr(path_str);

        unsafe {
            // Write text
            let content = "Hello, World!";
            let (content_ptr, content_len) = str_to_ptr(content);
            assert!(rt_file_write_text(path_ptr, path_len, content_ptr, content_len));

            // Read text
            let result = rt_file_read_text(path_ptr, path_len);
            let read_content = extract_string(result);
            assert_eq!(read_content, content);
        }
    }

    /// Raw-ABI twins (sffi_minimal tier) are pure forwarders: identical
    /// content for an existing file, identical NIL for a missing one, and the
    /// same bound/refusal behaviour for the no-follow bounded read.
    #[test]
    fn test_file_read_raw_twins_match_typed_entrypoints() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("raw-twin.txt");
        let content = "raw twin\nline two\n";
        fs::write(&file_path, content.as_bytes()).unwrap();
        let path = file_path.to_str().unwrap();
        let (ptr, len) = str_to_ptr(path);
        let missing = temp_dir.path().join("missing.txt");
        let missing = missing.to_str().unwrap();
        let (mptr, mlen) = str_to_ptr(missing);
        unsafe {
            assert_eq!(extract_string(rt_file_read_text_raw(ptr, len)), content);
            assert_eq!(extract_string(rt_file_read_text(ptr, len)), content);
            assert!(rt_file_read_text_raw(mptr, mlen).is_nil());
            assert!(rt_file_read_text(mptr, mlen).is_nil());
            let max = content.len() as i64;
            assert_eq!(
                extract_string(rt_file_read_regular_no_follow_bounded_raw(ptr, len, max)),
                extract_string(rt_file_read_regular_no_follow_bounded(ptr, len, max))
            );
            assert!(rt_file_read_regular_no_follow_bounded_raw(ptr, len, max - 1).is_nil());
            assert!(rt_file_read_regular_no_follow_bounded_raw(mptr, mlen, max).is_nil());
        }
    }

    #[test]
    fn test_file_read_text_preserves_crlf_and_carriage_returns() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("exact-source.spl");
        let content = "# UTF-8: λ\r\nfn main():\r\n    print \"hello\"\r\n# bare\rcarriage\n";
        fs::write(&file_path, content.as_bytes()).unwrap();
        let path = file_path.to_str().unwrap();
        let (ptr, len) = str_to_ptr(path);
        unsafe {
            // Repeat to cover the cached transport as well as the first read.
            for _ in 0..2 {
                let result = rt_file_read_text(ptr, len);
                assert!(!result.is_nil());
                assert_eq!(rt_string_len(result) as usize, content.len());
                assert_eq!(extract_string(result).as_bytes(), content.as_bytes());
            }
            let path_value = rt_string_new_with_len_hash(ptr, len);
            assert_eq!(extract_string(rt_file_read_text_rv(path_value)), content);
        }
    }

    #[test]
    fn test_file_read_text_hash_freshness_and_free_safety() {
        use crate::value::collections::{rt_string_free, runtime_string_hash, RuntimeString, STRING_HASH_UNCOMPUTED};

        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("hash-fresh.txt");
        let alpha = "alpha_key";
        let beta = "beta__key";
        assert_eq!(alpha.len(), beta.len());
        fs::write(&file_path, alpha.as_bytes()).unwrap();
        let path = file_path.to_str().unwrap();
        let (ptr, len) = str_to_ptr(path);
        unsafe {
            let v1 = rt_file_read_text(ptr, len);
            assert!(!v1.is_nil());
            let v_lit = rt_string_new(alpha.as_ptr(), alpha.len() as u64);
            let p1 = v1.as_heap_ptr() as *mut RuntimeString;
            let p_lit = v_lit.as_heap_ptr() as *mut RuntimeString;
            assert_eq!((*p1).hash, STRING_HASH_UNCOMPUTED);
            assert_eq!(runtime_string_hash(p1), runtime_string_hash(p_lit));

            let v2 = rt_file_read_text(ptr, len);
            assert!(!v2.is_nil());
            assert_ne!(v1.to_raw(), v2.to_raw());
            rt_string_free(v1);

            let v3 = rt_file_read_text(ptr, len);
            assert_eq!(extract_string(v3), alpha);

            // Bypass rt_file_write_text with a same-length overwrite.
            fs::write(&file_path, beta.as_bytes()).unwrap();
            let v4 = rt_file_read_text(ptr, len);
            assert_eq!(extract_string(v4), beta);
        }
    }

    #[cfg(unix)]
    #[test]
    fn regular_no_follow_bounded_read_and_directory_sync_are_fail_closed() {
        use std::os::unix::fs::symlink;

        let temp_dir = TempDir::new().unwrap();
        let target = temp_dir.path().join("secret.hex");
        let link = temp_dir.path().join("secret-link.hex");
        fs::write(&target, "0011").unwrap();
        symlink(&target, &link).unwrap();
        let target_text = target.to_str().unwrap();
        let link_text = link.to_str().unwrap();
        unsafe {
            let accepted = rt_file_read_regular_no_follow_bounded(target_text.as_ptr(), target_text.len() as u64, 4);
            assert_eq!(extract_string(accepted), "0011");
            assert!(rt_file_read_regular_no_follow_bounded(target_text.as_ptr(), target_text.len() as u64, 3).is_nil());
            assert!(rt_file_read_regular_no_follow_bounded(link_text.as_ptr(), link_text.len() as u64, 4).is_nil());
            let directory = temp_dir.path().to_str().unwrap();
            assert!(rt_file_fsync(directory.as_ptr(), directory.len() as u64));
        }
    }

    #[test]
    fn sandbox_capability_table_gates_file_text_io() {
        const ISOLATED_CHILD: &str = "SIMPLE_FILE_OPS_SANDBOX_CAPABILITY_CHILD";
        if std::env::var_os(ISOLATED_CHILD).is_none() {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .arg("--exact")
                .arg("value::sffi::file_io::file_ops::tests::sandbox_capability_table_gates_file_text_io")
                .arg("--nocapture")
                .env(ISOLATED_CHILD, "1")
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "isolated sandbox capability test failed:\nstdout:\n{}\nstderr:\n{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            return;
        }

        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("sandboxed.txt");
        fs::write(&file_path, "allowed").unwrap();
        let path_str = file_path.to_str().unwrap();
        let (path_ptr, path_len) = str_to_ptr(path_str);
        let read_only_sandbox_id = security_metadata_id("read_only_sandbox");
        let write_only_sandbox_id = security_metadata_id("write_only_sandbox");
        let read_only_manifest = "\
sandbox_lowering:
  read_only_sandbox:
    source_backend: simple_vm
    lowered_backend: simple_vm_capability_table
    capability_handles:
      - ReadFile
";
        let write_only_manifest = "\
sandbox_lowering:
  write_only_sandbox:
    source_backend: simple_vm
    lowered_backend: simple_vm_capability_table
    capability_handles:
      - WriteFile
";

        unsafe {
            crate::security_runtime::rt_security_reset_counters();
            crate::security_runtime::rt_security_load_registry_sdn(
                read_only_manifest.as_ptr(),
                read_only_manifest.len() as u64,
            );
            crate::security_runtime::rt_security_load_registry_sdn(
                write_only_manifest.as_ptr(),
                write_only_manifest.len() as u64,
            );

            crate::security_runtime::rt_security_enter_sandbox(read_only_sandbox_id);
            let read_result = rt_file_read_text(path_ptr, path_len);
            assert_eq!(extract_string(read_result), "allowed");
            let (denied_content_ptr, denied_content_len) = str_to_ptr("denied");
            assert!(!rt_file_write_text(
                path_ptr,
                path_len,
                denied_content_ptr,
                denied_content_len
            ));
            crate::security_runtime::rt_security_exit_sandbox(read_only_sandbox_id);

            crate::security_runtime::rt_security_enter_sandbox(write_only_sandbox_id);
            assert_eq!(rt_file_read_text(path_ptr, path_len), RuntimeValue::NIL);
            let (allowed_content_ptr, allowed_content_len) = str_to_ptr("written");
            assert!(rt_file_write_text(
                path_ptr,
                path_len,
                allowed_content_ptr,
                allowed_content_len
            ));
            crate::security_runtime::rt_security_exit_sandbox(write_only_sandbox_id);
        }
    }

    #[test]
    fn test_file_copy() {
        let temp_dir = TempDir::new().unwrap();
        let src_path = temp_dir.path().join("source.txt");
        let dest_path = temp_dir.path().join("dest.txt");

        fs::write(&src_path, "test content").unwrap();

        let src_str = src_path.to_str().unwrap();
        let dest_str = dest_path.to_str().unwrap();

        unsafe {
            let (src_ptr, src_len) = str_to_ptr(src_str);
            let (dest_ptr, dest_len) = str_to_ptr(dest_str);

            assert!(rt_file_copy(src_ptr, src_len, dest_ptr, dest_len));
            assert!(dest_path.exists());

            let content = fs::read_to_string(&dest_path).unwrap();
            assert_eq!(content, "test content");
        }
    }

    #[test]
    fn test_file_fsync_existing_file() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("sync.txt");
        fs::write(&file_path, "durable").unwrap();

        let path_str = file_path.to_str().unwrap();
        let (path_ptr, path_len) = str_to_ptr(path_str);

        unsafe {
            assert!(rt_file_fsync(path_ptr, path_len));
        }
    }

    #[test]
    fn test_file_fsync_missing_file_fails() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("missing.txt");
        let path_str = file_path.to_str().unwrap();
        let (path_ptr, path_len) = str_to_ptr(path_str);

        unsafe {
            assert!(!rt_file_fsync(path_ptr, path_len));
        }
    }

    #[test]
    fn test_file_fsync_cached_uses_write_at_cache() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("cached_sync.txt");
        let path_str = file_path.to_str().unwrap();
        let path = string_to_tagged_text(path_str);
        let payload = string_to_tagged_text("durable");
        let (path_ptr, path_len) = str_to_ptr(path_str);

        assert_eq!(rt_file_write_text_at(path, 0, payload), 7);
        unsafe {
            assert!(rt_file_fsync_cached(path_ptr, path_len));
        }
        assert_eq!(fs::read_to_string(file_path).unwrap(), "durable");
    }

    #[test]
    fn test_file_remove() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("to_remove.txt");
        fs::write(&file_path, "test").unwrap();

        let path_str = file_path.to_str().unwrap();
        let (ptr, len) = str_to_ptr(path_str);

        unsafe {
            assert!(rt_file_remove(ptr, len));
            assert!(!file_path.exists());
        }
    }

    #[test]
    fn test_file_rename() {
        let temp_dir = TempDir::new().unwrap();
        let from_path = temp_dir.path().join("old.txt");
        let to_path = temp_dir.path().join("new.txt");

        fs::write(&from_path, "content").unwrap();

        let from_str = from_path.to_str().unwrap();
        let to_str = to_path.to_str().unwrap();

        unsafe {
            let (from_ptr, from_len) = str_to_ptr(from_str);
            let (to_ptr, to_len) = str_to_ptr(to_str);

            assert!(rt_file_rename(from_ptr, from_len, to_ptr, to_len));
            assert!(!from_path.exists());
            assert!(to_path.exists());
        }
    }

    #[test]
    fn test_file_read_lines() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("lines.txt");
        fs::write(&file_path, "line1\nline2\nline3").unwrap();

        let path_str = file_path.to_str().unwrap();
        let (ptr, len) = str_to_ptr(path_str);

        unsafe {
            let result = rt_file_read_lines(ptr, len);
            assert!(!result.is_nil());

            let count = crate::value::collections::rt_array_len(result);
            assert_eq!(count, 3);
        }
    }

    #[test]
    fn test_file_read_lines_empty_file() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("empty.txt");
        fs::write(&file_path, "").unwrap();

        let path_str = file_path.to_str().unwrap();
        let (ptr, len) = str_to_ptr(path_str);

        unsafe {
            let result = rt_file_read_lines(ptr, len);
            assert!(!result.is_nil());

            let count = crate::value::collections::rt_array_len(result);
            assert_eq!(count, 0);
        }
    }

    #[test]
    fn test_file_append_text() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("append.txt");
        fs::write(&file_path, "Hello").unwrap();

        let path_str = file_path.to_str().unwrap();
        let (path_ptr, path_len) = str_to_ptr(path_str);
        let (content_ptr, content_len) = str_to_ptr(", World!");

        unsafe {
            assert!(rt_file_append_text(path_ptr, path_len, content_ptr, content_len));

            let content = fs::read_to_string(&file_path).unwrap();
            assert_eq!(content, "Hello, World!");
        }
    }

    #[test]
    fn test_file_append_text_creates_file() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("new_append.txt");

        let path_str = file_path.to_str().unwrap();
        let (path_ptr, path_len) = str_to_ptr(path_str);
        let (content_ptr, content_len) = str_to_ptr("New content");

        unsafe {
            assert!(rt_file_append_text(path_ptr, path_len, content_ptr, content_len));
            assert!(file_path.exists());

            let content = fs::read_to_string(&file_path).unwrap();
            assert_eq!(content, "New content");
        }
    }

    #[test]
    fn test_file_write_text_at_runtime_value_path() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("offset.txt");
        let path = string_to_tagged_text(file_path.to_str().unwrap());
        let abc = string_to_tagged_text("abc");
        let def = string_to_tagged_text("def");

        assert_eq!(rt_file_write_text_at(path, 0, abc), 3);
        assert_eq!(rt_file_write_text_at(path, 3, def), 3);
        assert_eq!(fs::read_to_string(file_path).unwrap(), "abcdef");
    }

    #[test]
    fn test_file_write_text_at_cache_invalidates_on_remove() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("offset_remove.txt");
        let path_str = file_path.to_str().unwrap();
        let path = string_to_tagged_text(path_str);
        let old = string_to_tagged_text("old");
        let new = string_to_tagged_text("new");
        let (path_ptr, path_len) = str_to_ptr(path_str);

        assert_eq!(rt_file_write_text_at(path, 0, old), 3);
        unsafe {
            assert!(rt_file_remove(path_ptr, path_len));
        }
        assert_eq!(rt_file_write_text_at(path, 0, new), 3);
        assert_eq!(fs::read_to_string(file_path).unwrap(), "new");
    }

    #[test]
    fn test_file_read_text_at_runtime_value_path() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("read_at.txt");
        fs::write(&file_path, "0123456789").unwrap();
        let path = string_to_tagged_text(file_path.to_str().unwrap());

        let result = RuntimeValue::from_raw(rt_file_read_text_at(path, 3, 4) as u64);
        let text = unsafe { extract_string(result) };
        assert_eq!(text, "3456");

        let empty = RuntimeValue::from_raw(rt_file_read_text_at_checked(path, 10, 0) as u64);
        assert!(!empty.is_nil(), "valid empty reads must not become failure");
        assert_eq!(unsafe { extract_string(empty) }, "");
        assert!(RuntimeValue::from_raw(rt_file_read_text_at_checked(path, -1, 1) as u64).is_nil());
        assert!(RuntimeValue::from_raw(rt_file_read_text_at_checked(0, 0, 1) as u64).is_nil());
    }

    #[test]
    fn test_file_read_write_bytes() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("binary.bin");

        let path_str = file_path.to_str().unwrap();
        let (path_ptr, path_len) = str_to_ptr(path_str);

        let binary_data: [u8; 5] = [0, 127, 255, 1, 128];

        unsafe {
            // Write bytes
            assert!(rt_file_write_bytes(
                path_ptr,
                path_len,
                binary_data.as_ptr(),
                binary_data.len() as u64
            ));

            // Read bytes back
            let result = rt_file_read_bytes(path_ptr, path_len);
            assert!(!result.is_nil());

            let count = crate::value::collections::rt_array_len(result);
            assert_eq!(count, 5);
        }
    }

    #[test]
    fn test_write_u32s_to_raw_is_bit_exact() {
        let values = rt_array_new(3);
        rt_array_push(values, RuntimeValue::from_int(0));
        rt_array_push(values, RuntimeValue::from_int(0x7fff_ffff));
        rt_array_push(values, RuntimeValue::from_int(0xffff_ffff));
        let mut output = [0u32; 3];

        let written = unsafe { rt_write_u32s_to_raw(output.as_mut_ptr() as i64, values) };

        assert_eq!(written, 3);
        assert_eq!(output, [0, 0x7fff_ffff, 0xffff_ffff]);
    }

    #[test]
    fn test_write_u32s_strided_to_raw_is_exact_and_rejects_short_destination() {
        let values = rt_array_new(9);
        for value in [0x0102_0304, 2, 3, 4, 0x8000_0000, 6, 7, 8, 0xffff_ffff] {
            rt_array_push(values, RuntimeValue::from_int(value));
        }
        let mut output = [0xDEAD_BEEFu32; 15];
        let written = unsafe {
            rt_write_u32s_strided_to_raw(
                output.as_mut_ptr() as i64,
                (output.len() * std::mem::size_of::<u32>()) as i64,
                5 * 4,
                values,
                3,
                1,
                1,
                2,
                2,
            )
        };
        assert_eq!(written, 4);
        assert_eq!(
            output[0..7],
            [0x8000_0000, 6, 0xDEAD_BEEF, 0xDEAD_BEEF, 0xDEAD_BEEF, 8, 0xffff_ffff]
        );
        let unchanged = output;
        assert_eq!(
            unsafe { rt_write_u32s_strided_to_raw(output.as_mut_ptr() as i64, 6 * 4, 5 * 4, values, 3, 1, 1, 2, 2,) },
            0
        );
        assert_eq!(output, unchanged);
    }

    #[test]
    fn test_u32s_from_raw_is_bit_exact() {
        let input = [0u32, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff];

        let values = unsafe { rt_u32s_from_raw(input.as_ptr() as i64, input.len() as i64) };

        assert_eq!(crate::value::collections::rt_array_len(values), input.len() as i64);
        for (index, expected) in input.iter().enumerate() {
            assert_eq!(rt_array_get(values, index as i64).as_int() as u32, *expected);
        }
    }

    #[test]
    fn test_write_u32s_to_raw_checksum_is_bit_exact_and_count_bounded() {
        let values = rt_array_new(4);
        for value in [0x0102_0304, 0x8000_0000, 0xffff_ffff, 7] {
            rt_array_push(values, RuntimeValue::from_int(value));
        }
        let mut output = [0u32; 4];

        let checksum = unsafe { rt_write_u32s_to_raw_checksum(output.as_mut_ptr() as i64, values, 3) };

        assert_eq!(output, [0x0102_0304, 0x8000_0000, 0xffff_ffff, 0]);
        assert_eq!(checksum, 16_909_060);
        assert_eq!(unsafe { rt_write_u32s_to_raw_checksum(0, values, 3) }, 0);
        assert_eq!(
            unsafe { rt_write_u32s_to_raw_checksum(output.as_mut_ptr() as i64, values, -1) },
            0
        );
        assert_eq!(
            unsafe { rt_write_u32s_to_raw_checksum(output.as_mut_ptr() as i64, values, 5) },
            0
        );

        let zero_values = rt_array_new(1);
        rt_array_push(zero_values, RuntimeValue::from_int(0));
        let mut zero_output = [7u32];
        assert_eq!(
            unsafe { rt_write_u32s_to_raw_checksum(zero_output.as_mut_ptr() as i64, zero_values, 1) },
            1
        );
        assert_eq!(zero_output, [0]);
    }

    #[test]
    fn test_write_fill_u32s_to_raw_checksum_fuses_exact_validation() {
        let values = rt_array_new(3);
        for value in [0x0102_0304, 0x0102_0304, 0x0102_0304] {
            rt_array_push(values, RuntimeValue::from_int(value));
        }
        let mut output = [0u32; 3];
        assert_eq!(
            unsafe { rt_write_fill_u32s_to_raw_checksum(output.as_mut_ptr() as i64, values, 3, 0x0102_0304,) },
            50_727_180
        );
        assert_eq!(output, [0x0102_0304; 3]);

        let mismatch = rt_array_new(3);
        for value in [0x0102_0304, 7, 0x0102_0304] {
            rt_array_push(mismatch, RuntimeValue::from_int(value));
        }
        assert_eq!(
            unsafe { rt_write_fill_u32s_to_raw_checksum(output.as_mut_ptr() as i64, mismatch, 3, 0x0102_0304,) },
            -1
        );
        assert_eq!(output, [0x0102_0304, 7, 0x0102_0304]);

        let extra = rt_array_new(4);
        for value in [0x0102_0304, 0x0102_0304, 0x0102_0304, 0x0102_0304] {
            rt_array_push(extra, RuntimeValue::from_int(value));
        }
        assert_eq!(
            unsafe { rt_write_fill_u32s_to_raw_checksum(output.as_mut_ptr() as i64, extra, 3, 0x0102_0304,) },
            0
        );
        assert_eq!(
            unsafe { rt_write_fill_u32s_to_raw_checksum(0, values, 3, 0x0102_0304) },
            0
        );
        assert_eq!(
            unsafe { rt_write_fill_u32s_to_raw_checksum(output.as_mut_ptr() as i64, values, 0, 0x0102_0304,) },
            0
        );
        assert_eq!(
            unsafe { rt_write_fill_u32s_to_raw_checksum(output.as_mut_ptr() as i64, values, 3, -1,) },
            0
        );
        assert_eq!(
            unsafe {
                rt_write_fill_u32s_to_raw_checksum(output.as_mut_ptr() as i64, values, 3, i64::from(u32::MAX) + 1)
            },
            0
        );

        let high_bit = rt_array_new(1);
        rt_array_push(high_bit, RuntimeValue::from_int(i64::from(u32::MAX)));
        assert_eq!(
            unsafe { rt_write_fill_u32s_to_raw_checksum(output.as_mut_ptr() as i64, high_bit, 1, i64::from(u32::MAX)) },
            1
        );
    }

    #[test]
    fn test_file_move() {
        let temp_dir = TempDir::new().unwrap();
        let src_path = temp_dir.path().join("src.txt");
        let dest_path = temp_dir.path().join("dest.txt");
        fs::write(&src_path, "move me").unwrap();

        let src_str = src_path.to_str().unwrap();
        let dest_str = dest_path.to_str().unwrap();

        unsafe {
            let (src_ptr, src_len) = str_to_ptr(src_str);
            let (dest_ptr, dest_len) = str_to_ptr(dest_str);

            assert!(rt_file_move(src_ptr, src_len, dest_ptr, dest_len));
            assert!(!src_path.exists());
            assert!(dest_path.exists());

            let content = fs::read_to_string(&dest_path).unwrap();
            assert_eq!(content, "move me");
        }
    }

    #[test]
    fn test_file_move_across_dirs() {
        let temp_dir = TempDir::new().unwrap();
        let subdir = temp_dir.path().join("subdir");
        fs::create_dir(&subdir).unwrap();

        let src_path = temp_dir.path().join("file.txt");
        let dest_path = subdir.join("file.txt");
        fs::write(&src_path, "content").unwrap();

        let src_str = src_path.to_str().unwrap();
        let dest_str = dest_path.to_str().unwrap();

        unsafe {
            let (src_ptr, src_len) = str_to_ptr(src_str);
            let (dest_ptr, dest_len) = str_to_ptr(dest_str);

            assert!(rt_file_move(src_ptr, src_len, dest_ptr, dest_len));
            assert!(!src_path.exists());
            assert!(dest_path.exists());
        }
    }

    // Reproducing test for
    // doc/08_tracking/bug/native_link_missing_rt_file_atomic_write_2026-08-17.md:
    // the Rust staticlib must DEFINE rt_file_atomic_write with the C runtime's
    // semantics (write + overwrite, no temp file left behind).
    fn rv_text(s: &str) -> RuntimeValue {
        RuntimeValue::from_raw(string_to_tagged_text(s) as u64)
    }

    #[test]
    fn test_rt_file_atomic_write_writes_and_overwrites() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("atomic.txt");
        let path = rv_text(file_path.to_str().unwrap());
        unsafe {
            assert_eq!(rt_file_atomic_write(path, rv_text("first")), 1);
            assert_eq!(fs::read_to_string(&file_path).unwrap(), "first");
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                fs::set_permissions(&file_path, fs::Permissions::from_mode(0o4740)).unwrap();
            }
            assert_eq!(rt_file_atomic_write(path, rv_text("second")), 1);
            assert_eq!(fs::read_to_string(&file_path).unwrap(), "second");
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                assert_eq!(fs::metadata(&file_path).unwrap().permissions().mode() & 0o7777, 0o4740);
            }
        }
        // No .tmp.* residue in the directory.
        let leftovers: Vec<_> = fs::read_dir(temp_dir.path())
            .unwrap()
            .filter_map(Result::ok)
            .filter(|e| e.file_name().to_string_lossy().contains(".tmp."))
            .collect();
        assert!(leftovers.is_empty());
    }

    // Similar-problem test: edge semantics shared with the C definition —
    // missing parent directories are created; an empty path is rejected.
    #[cfg(windows)]
    fn assert_owner_only_acl(path: &std::path::Path) {
        use std::os::windows::ffi::OsStrExt;
        use windows_sys::Win32::Foundation::{CloseHandle, HANDLE};
        use windows_sys::Win32::Security::{
            ACCESS_ALLOWED_ACE, DACL_SECURITY_INFORMATION, EqualSid, GetAce, GetFileSecurityW,
            GetSecurityDescriptorControl, GetSecurityDescriptorDacl, GetTokenInformation,
            INHERITED_ACE, SE_DACL_PROTECTED, TOKEN_QUERY, TOKEN_USER, TokenUser,
        };
        use windows_sys::Win32::System::Threading::{GetCurrentProcess, OpenProcessToken};
        let wide: Vec<u16> = path.as_os_str().encode_wide().chain(Some(0)).collect();
        unsafe {
            let mut token: HANDLE = std::ptr::null_mut();
            assert_ne!(OpenProcessToken(GetCurrentProcess(), TOKEN_QUERY, &mut token), 0);
            let mut user_len = 0u32;
            GetTokenInformation(token, TokenUser, std::ptr::null_mut(), 0, &mut user_len);
            assert!(user_len as usize >= std::mem::size_of::<TOKEN_USER>());
            let mut user_buf = vec![0u64; (user_len as usize + 7) / 8];
            let token_ok = GetTokenInformation(
                token,
                TokenUser,
                user_buf.as_mut_ptr().cast(),
                user_len,
                &mut user_len,
            );
            let _ = CloseHandle(token);
            assert_ne!(token_ok, 0);
            let current_user_sid = (*user_buf.as_ptr().cast::<TOKEN_USER>()).User.Sid;
            assert!(!current_user_sid.is_null());

            let mut required = 0;
            GetFileSecurityW(wide.as_ptr(), DACL_SECURITY_INFORMATION, std::ptr::null_mut(), 0, &mut required);
            assert!(required > 0);
            let mut storage = vec![0u64; (required as usize + 7) / 8];
            let descriptor = storage.as_mut_ptr().cast();
            assert_ne!(GetFileSecurityW(wide.as_ptr(), DACL_SECURITY_INFORMATION, descriptor,
                required, &mut required), 0);
            let mut control = 0;
            let mut revision = 0;
            assert_ne!(GetSecurityDescriptorControl(descriptor, &mut control, &mut revision), 0);
            assert_ne!(control & SE_DACL_PROTECTED, 0);
            let mut present = 0;
            let mut defaulted = 0;
            let mut acl = std::ptr::null_mut();
            assert_ne!(GetSecurityDescriptorDacl(descriptor, &mut present, &mut acl, &mut defaulted), 0);
            assert!(present != 0 && !acl.is_null());
            assert_eq!((*acl).AceCount, 1);
            let mut raw = std::ptr::null_mut();
            assert_ne!(GetAce(acl, 0, &mut raw), 0);
            let ace = &*raw.cast::<ACCESS_ALLOWED_ACE>();
            // winnt.h ACCESS_ALLOWED_ACE_TYPE = 0; avoid enabling the
            // unrelated SystemServices feature just for this constant.
            assert_eq!(ace.Header.AceType, 0);
            assert_eq!(u32::from(ace.Header.AceFlags) & INHERITED_ACE, 0);
            let sid = std::ptr::addr_of!(ace.SidStart).cast_mut().cast();
            assert_ne!(EqualSid(sid, current_user_sid), 0);
        }
    }

    #[test]
    fn test_rt_file_atomic_write_mode_collision_preserves_foreign_staging() {
        let temp_dir = TempDir::new().unwrap();
        let staged = temp_dir.path().join("occupied.tmp");
        fs::write(&staged, "foreign sentinel").unwrap();
        assert!(atomic_write_staging_file(&staged, b"must not replace", Some(0o600)).is_err());
        assert_eq!(fs::read_to_string(&staged).unwrap(), "foreign sentinel");
    }

    #[test]
    fn test_rt_file_atomic_write_mode_private_replacement_and_failures() {
        let temp_dir = TempDir::new().unwrap();
        let file_path = temp_dir.path().join("private-token.txt");
        fs::write(&file_path, "old inherited value").unwrap();
        let path = rv_text(file_path.to_str().unwrap());
        unsafe {
            assert_eq!(rt_file_atomic_write_mode(path, rv_text("first synthetic token"), 0o600), 1);
            assert_eq!(fs::read_to_string(&file_path).unwrap(), "first synthetic token");
            #[cfg(windows)]
            assert_owner_only_acl(&file_path);
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                assert_eq!(fs::metadata(&file_path).unwrap().permissions().mode() & 0o7777, 0o600);
            }
            assert_eq!(rt_file_atomic_write_mode(path, rv_text("second synthetic token"), 0o600), 1);
            assert_eq!(fs::read_to_string(&file_path).unwrap(), "second synthetic token");
            #[cfg(windows)]
            assert_owner_only_acl(&file_path);
            assert_eq!(rt_file_atomic_write_mode(rv_text(""), rv_text("refused"), 0o600), 0);
            assert_eq!(rt_file_atomic_write_mode(rv_text(temp_dir.path().to_str().unwrap()), rv_text("refused"), 0o600), 0);
        }
        assert!(fs::read_dir(temp_dir.path()).unwrap().filter_map(Result::ok)
            .all(|entry| !entry.file_name().to_string_lossy().contains(".tmp.")));
    }

    #[test]
    fn test_rt_file_atomic_write_creates_parents_and_rejects_empty_path() {
        let temp_dir = TempDir::new().unwrap();
        let nested = temp_dir.path().join("a/b/c/atomic.txt");
        let path = rv_text(nested.to_str().unwrap());
        unsafe {
            assert_eq!(rt_file_atomic_write(path, rv_text("deep")), 1);
            assert_eq!(fs::read_to_string(&nested).unwrap(), "deep");
            assert_eq!(rt_file_atomic_write(rv_text(""), rv_text("x")), 0);

            let occupied = temp_dir.path().join("occupied");
            fs::create_dir(&occupied).unwrap();
            let before = fs::read_dir(temp_dir.path()).unwrap().count();
            assert_eq!(
                rt_file_atomic_write(rv_text(occupied.to_str().unwrap()), rv_text("x")),
                0
            );
            assert!(occupied.is_dir());
            assert_eq!(fs::read_dir(temp_dir.path()).unwrap().count(), before);
        }
    }

    #[test]
    fn test_rt_file_atomic_write_last_error_names_step_and_errno() {
        let step = |word: i64| (word >> 32) & 0xff;
        let domain = |word: i64| (word >> 40) & 0xff;
        let code = |word: i64| word & 0xffff_ffff;
        let temp_dir = TempDir::new().unwrap();
        unsafe {
            assert_eq!(rt_file_atomic_write(rv_text(""), rv_text("x")), 0);
            assert_eq!(step(rt_file_atomic_write_last_error()), ATOMIC_WRITE_STEP_PATH_CONTRACT);

            let ok_path = temp_dir.path().join("ok.txt");
            assert_eq!(rt_file_atomic_write(rv_text(ok_path.to_str().unwrap()), rv_text("x")), 1);
            assert_eq!(rt_file_atomic_write_last_error(), 0, "success clears the record");

            let occupied = temp_dir.path().join("occupied");
            fs::create_dir(&occupied).unwrap();
            assert_eq!(rt_file_atomic_write(rv_text(occupied.to_str().unwrap()), rv_text("x")), 0);
            let word = rt_file_atomic_write_last_error();
            assert_eq!(step(word), ATOMIC_WRITE_STEP_RENAME);
            #[cfg(unix)]
            {
                assert_eq!(domain(word), ATOMIC_WRITE_DOMAIN_CRT);
                assert_eq!(code(word), libc::EISDIR as i64);
            }

            #[cfg(unix)]
            if libc::geteuid() != 0 {
                use std::os::unix::fs::PermissionsExt;
                let ro = temp_dir.path().join("ro");
                fs::create_dir(&ro).unwrap();
                fs::set_permissions(&ro, fs::Permissions::from_mode(0o500)).unwrap();
                let target = ro.join("f.txt");
                assert_eq!(rt_file_atomic_write_mode(rv_text(target.to_str().unwrap()), rv_text("x"), 0o600), 0);
                let word = rt_file_atomic_write_last_error();
                fs::set_permissions(&ro, fs::Permissions::from_mode(0o700)).unwrap();
                assert_eq!(step(word), ATOMIC_WRITE_STEP_TEMP_OPEN);
                assert_eq!(domain(word), ATOMIC_WRITE_DOMAIN_CRT);
                assert_eq!(code(word), libc::EACCES as i64);
            }
        }
    }
}


#[cfg(test)]
mod byte_text_utf8_invariant_tests {
    use super::*;
    use crate::value::collections::{
        rt_array_new, rt_array_push, rt_string_data, rt_string_len,
    };

    fn boxed(bytes: &[u8]) -> RuntimeValue {
        let array = rt_array_new(bytes.len() as u64);
        assert!(!array.is_nil());
        for byte in bytes {
            assert!(rt_array_push(array, RuntimeValue::from_int(i64::from(*byte))));
        }
        array
    }

    fn assert_decoded(value: RuntimeValue, expected: &str) {
        assert!(!value.is_nil());
        let length = rt_string_len(value);
        assert!(length >= 0);
        let data = rt_string_data(value);
        assert!(!data.is_null());
        let bytes = unsafe { std::slice::from_raw_parts(data, length as usize) };
        // Establish the invariant before exercising any str operation.
        let actual = std::str::from_utf8(bytes).expect("decoder constructed invalid RuntimeString");
        assert_eq!(actual.as_bytes(), expected.as_bytes());
        assert_eq!(actual.chars().count(), expected.chars().count());
    }

    fn assert_raw(value: RuntimeValue, expected: &[u8]) {
        assert!(!value.is_nil());
        let length = rt_string_len(value);
        let data = rt_string_data(value);
        assert_eq!(length as usize, expected.len());
        let actual = unsafe { std::slice::from_raw_parts(data, length as usize) };
        assert_eq!(actual, expected);
    }

    #[test]
    fn tls_wire_carrier_preserves_all_bytes_and_nul() {
        let all: Vec<u8> = (0..=255).collect();
        assert_raw(rt_tls_wire_from_bytes(unsafe { bytes_to_runtime_array(&all) }), &all);
        assert_raw(rt_tls_wire_from_bytes(boxed(&all)), &all);
        let mixed = [0xc2, 0x80, 0, 0xe2, 0x82, 0xac, 0xff];
        assert_raw(rt_tls_wire_from_bytes(unsafe { bytes_to_runtime_array(&mixed) }), &mixed);
    }

    #[test]
    fn text_byte_facade_roundtrip_copies_utf8_and_embedded_nul() {
        use crate::value::collections::{rt_array_free, rt_string_free};
        for expected in ["", "ASCII", "A\0B", "한글😀e\u{301}"] {
            let input = rt_string_new(expected.as_ptr(), expected.len() as u64);
            let bytes = rt_string_to_byte_array(input);
            rt_string_free(input);
            assert_eq!(crate::value::collections::rt_array_len(bytes), expected.len() as i64);
            for (index, byte) in expected.bytes().enumerate() {
                assert_eq!(crate::value::collections::rt_array_get(bytes, index as i64),
                           RuntimeValue::from_int(i64::from(byte)));
            }
            let output = rt_string_from_byte_array(bytes);
            rt_array_free(bytes);
            assert_decoded(output, expected);
            rt_string_free(output);
        }
    }

    #[test]
    fn text_byte_facade_packed_boxed_and_strict_rejection_contract() {
        use crate::value::collections::{rt_array_free, rt_string_free};
        for (input, expected) in [(&b"A\0B"[..], "A\0B"),
                                  (&[0, 0xff, 0xe2, 0x82][..], ""), // invalid UTF-8 rejected -> facade ""
                                  (&b""[..], "")] {
            for array in [unsafe { bytes_to_runtime_array(input) }, boxed(input)] {
                let text = rt_string_from_byte_array(array);
                rt_array_free(array);
                assert_decoded(text, expected);
                rt_string_free(text);
            }
        }
    }

    #[test]
    fn text_byte_facade_invalid_inputs_retain_empty_fallback_and_helper_nil() {
        use crate::value::collections::{rt_array_free, rt_string_free};
        for input in [RuntimeValue::NIL, RuntimeValue::from_int(7)] {
            let bytes = rt_string_to_byte_array(input);
            assert!(!bytes.is_nil());
            assert_eq!(crate::value::collections::rt_array_len(bytes), 0);
            rt_array_free(bytes);
        }
        for receiver in [RuntimeValue::NIL, RuntimeValue::from_int(0), RuntimeValue::from_bool(false)] {
            assert!(rt_bytes_to_text(receiver).is_nil());
            let text = rt_string_from_byte_array(receiver);
            assert_decoded(text, "");
            rt_string_free(text);
        }
        for invalid in [RuntimeValue::from_int(-1), RuntimeValue::from_int(256),
                        RuntimeValue::from_bool(true), RuntimeValue::NIL] {
            let array = rt_array_new(2);
            assert!(rt_array_push(array, RuntimeValue::from_int(65)));
            assert!(rt_array_push(array, invalid));
            assert!(rt_bytes_to_text(array).is_nil());
            let text = rt_string_from_byte_array(array);
            rt_array_free(array);
            assert_decoded(text, "");
            rt_string_free(text);
        }
    }

    #[test]
    fn malformed_packed_and_boxed_bytes_are_rejected_with_nil() {
        // Owner decision 2026-11-23 (utf8 rejection part 2): never U+FFFD.
        // Must match the C runtime (rt_bytes_to_text_layouts_selfcheck.c).
        let cases: &[&[u8]] = &[
            &[0xc0, 0xaf],                // overlong 2-byte
            &[0xe0, 0x80, 0xaf],          // overlong 3-byte
            &[0xf0, 0x80, 0x80, 0xaf],    // overlong 4-byte
            &[0x80],                      // lone continuation
            &[b'a', 0xbf, b'b'],          // continuation between ASCII
            &[0xed, 0xa0, 0x80],          // encoded high surrogate
            &[0xed, 0xbf, 0xbf],          // encoded low surrogate
            &[0xe2, 0x82],                // truncated 3-byte
            &[0xf0, 0x9f, 0x98],          // truncated 4-byte
            &[b'a', 0xe2, 0x82, b'b'],    // truncated mid-text
            &[0xe1, 0x80, 0xff],          // bad continuation
            &[0, 0xff, 0],                // invalid lead
            &[0xf4, 0x90, 0x80, 0x80],    // above U+10FFFF
        ];
        for input in cases {
            let packed = unsafe { bytes_to_runtime_array(input) };
            assert!(rt_bytes_to_text(packed).is_nil(), "packed {:x?} must be rejected", input);
            assert!(rt_bytes_to_text(boxed(input)).is_nil(), "boxed {:x?} must be rejected", input);
            // Non-optional facade keeps its empty-text fallback.
            let text = rt_string_from_byte_array(boxed(input));
            assert_decoded(text, "");
        }
    }

    #[test]
    fn valid_utf8_and_embedded_nul_are_unchanged_for_both_representations() {
        for expected in ["", "ASCII", "A\0B", "한글😀e\u{301}", "\u{7f}\u{800}\u{10000}\u{10ffff}"] {
            let input = expected.as_bytes();
            assert_decoded(rt_bytes_to_text(unsafe { bytes_to_runtime_array(input) }), expected);
            assert_decoded(rt_bytes_to_text(boxed(input)), expected);
        }
    }

    #[test]
    fn invalid_array_receivers_and_elements_keep_nil_contract() {
        let text = rt_string_new(b"text".as_ptr(), 4);
        for receiver in [RuntimeValue::NIL, RuntimeValue::from_int(0), RuntimeValue::from_bool(false), RuntimeValue::from_raw(1), RuntimeValue::from_int(7), text] {
            assert!(rt_bytes_to_text(receiver).is_nil());
        }
        for invalid in [RuntimeValue::from_int(-1), RuntimeValue::from_int(256), RuntimeValue::NIL, text] {
            let array = rt_array_new(2);
            assert!(rt_array_push(array, RuntimeValue::from_int(65)));
            assert!(rt_array_push(array, invalid));
            assert!(rt_bytes_to_text(array).is_nil());
        }
    }
}

/// Native scalar-buffer ABI; transfers an OS descriptor, never a runtime tuple.
#[no_mangle]
pub unsafe extern "C" fn rt_file_open_under_root_read_v1(root_ptr: *const u8, root_len: i64,
        rel_ptr: *const u8, rel_len: i64) -> i64 {
    if !runtime_capability_allowed(READ_FILE_CAPABILITY_ID) || root_ptr.is_null() || rel_ptr.is_null() ||
            !(1..=32760).contains(&root_len) || !(1..=32760).contains(&rel_len) { return -1; }
    let root = std::str::from_utf8(std::slice::from_raw_parts(root_ptr, root_len as usize));
    let rel = std::str::from_utf8(std::slice::from_raw_parts(rel_ptr, rel_len as usize));
    let (Ok(root), Ok(rel)) = (root, rel) else { return -1; };
    #[cfg(any(target_os = "linux", windows))]
    {
        let Ok(file) = super::under_root::open_payload_under_root(root, rel) else { return -1; };
        #[cfg(windows)]
        { use std::os::windows::io::IntoRawHandle; file.into_raw_handle() as isize as i64 }
        #[cfg(target_os = "linux")]
        { use std::os::fd::IntoRawFd; file.into_raw_fd() as i64 }
    }
    #[cfg(not(any(target_os = "linux", windows)))]
    { let _ = (root, rel); -1 }
}

/// Array-valued entry for compiled Simple (`[u8]` is a runtime array value,
/// not a ptr/len pair): append one binary record to a claimed trace fd. Same
/// contract as `rt_file_write_bytes_array`; raw twin is
/// `crate::mem_snapshot::rt_mem_trace_append_bytes`.
#[no_mangle]
pub extern "C" fn rt_mem_trace_append_array(fd: i64, data: RuntimeValue) -> i8 {
    match crate::value::collections::byte_array_bytes(data) {
        Some(bytes) if !bytes.is_empty() && bytes.len() <= 4096 => crate::mem_snapshot::mem_trace_append(fd, &bytes) as i8,
        _ => 0,
    }
}
