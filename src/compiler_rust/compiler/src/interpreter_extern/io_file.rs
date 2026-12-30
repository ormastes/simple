//! Interpreter-mode implementations of the `rt_io_file_*` family backing
//! `std.nogc_sync_mut.io.file` (`FileHandle` / `File`).
//!
//! These operate on real OS file descriptors, mirroring
//! `src/compiler_rust/runtime/src/value/sffi/file_io/io_file.rs` (the native
//! C-ABI implementation linked into compiled binaries) so interpret and
//! native/JIT execution agree. Before this file existed, tree-walk interpret
//! mode failed closed with `unknown extern function: rt_io_file_*` for the
//! whole family: the native symbols exist in the runtime crate, but nothing
//! registered them in the interpreter's static extern-function table, and
//! the dynamic dlsym fallback (`dynamic_sffi.rs`) marshals a single leaked
//! `i64` per `Value::Str` argument, not the `(ptr, len)` pair these
//! natively expect, so it cannot bridge them either. See
//! doc/08_tracking/bug/rt_io_file_family_undefined_stubbed_silent_data_loss_2026-08-05.md
//! and doc/08_tracking/bug/rt_io_file_family_interpreter_fixed_native_still_stubbed_2026-08-05.md.
//!
//! # Documented divergence from native
//!
//! On a genuine I/O error the native side returns a `RuntimeValue::NIL` that
//! a `[u8]`-typed caller detects via `.len() < 0` (a native-only bit-packed
//! sentinel). `Value` here is a plain Rust enum with no such sentinel —
//! calling `.len()` on `Value::Nil` is not the same "-1" trick — so read
//! errors return an empty `Value::array(vec![])` instead, indistinguishable
//! from EOF under interpret mode. This mirrors the EOF-return shape every
//! array-returning function here already uses, and does not affect the
//! exists/write/seek paths, which use `Bool`/`Int` as designed and need no
//! sentinel.

use crate::error::CompileError;
use crate::value::Value;
use std::fs::{File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};

#[cfg(unix)]
use std::os::unix::io::{FromRawFd, IntoRawFd};

/// Run `f` against a `File` borrowed from a raw fd without closing that fd.
///
/// `File::from_raw_fd` takes ownership, so the handle is deliberately leaked
/// with `into_raw_fd` afterwards; dropping it would close a descriptor the
/// Simple-side `FileHandle` still believes it owns.
#[cfg(unix)]
unsafe fn with_fd<T>(fd: i64, default: T, f: impl FnOnce(&mut File) -> T) -> T {
    if fd < 0 {
        return default;
    }
    let mut file = File::from_raw_fd(fd as i32);
    let out = f(&mut file);
    let _ = file.into_raw_fd();
    out
}

#[cfg(not(any(unix, windows)))]
unsafe fn with_fd<T>(_fd: i64, default: T, _f: impl FnOnce(&mut File) -> T) -> T {
    default
}

/// Windows twin of the unix `with_fd`: borrow the `File` from the raw HANDLE
/// the Simple side carries, then leak it back with `into_raw_handle` so the
/// Simple-side owner keeps closing it. Without this, every interpreter-mode
/// fd operation (read, seek, meta_size, read_all, read_line, close) silently
/// returned the default on Windows (2026-10-24: seed file_read returned empty
/// text and close reported false on a valid descriptor).
#[cfg(windows)]
unsafe fn with_fd<T>(fd: i64, default: T, f: impl FnOnce(&mut File) -> T) -> T {
    use std::os::windows::io::{FromRawHandle, IntoRawHandle};
    let handle = match win_raw_handle(fd) {
        Some(h) => h,
        None => return default,
    };
    let mut file = File::from_raw_handle(handle);
    let out = f(&mut file);
    let _ = file.into_raw_handle();
    out
}

/// Map a Simple-side descriptor to a Windows HANDLE. Descriptors 0..2 are the
/// inherited standard streams, not HANDLE values.
#[cfg(windows)]
fn win_raw_handle(fd: i64) -> Option<*mut std::ffi::c_void> {
    use std::os::windows::io::AsRawHandle;
    Some(match fd {
        0 => std::io::stdin().as_raw_handle(),
        1 => {
            let _ = std::io::Write::flush(&mut std::io::stdout());
            std::io::stdout().as_raw_handle()
        }
        2 => std::io::stderr().as_raw_handle(),
        _ if fd < 0 => return None,
        _ => fd as *mut std::ffi::c_void,
    })
}

/// Length of the longest prefix of `b` that does not end inside a UTF-8
/// scalar: a trailing lead byte whose continuation bytes have not all arrived
/// is held back so a scalar split across two writes is decoded whole.
#[cfg(any(windows, test))]
fn complete_utf8_prefix_len(b: &[u8]) -> usize {
    let n = b.len();
    for back in 1..=3.min(n) {
        let i = n - back;
        let c = b[i];
        if c & 0xC0 == 0x80 {
            continue; // continuation byte; keep looking for its lead
        }
        let need = match c {
            0xF0..=0xF4 => 4,
            0xE0..=0xEF => 3,
            0xC2..=0xDF => 2,
            _ => 1,
        };
        return if need > back { i } else { n };
    }
    n
}

/// Real-console output. Raw bytes written to a console are decoded in the
/// console's output code page (CP437 turns UTF-8 into `├⌐τòî`), and changing
/// the code page outlives the process, so convert per write instead:
/// UTF-8 -> UTF-16 -> `WriteConsoleW`. Pipes and files are not consoles and
/// keep raw bytes. Malformed UTF-8 becomes U+FFFD; an incomplete trailing
/// scalar is held until the next write to the same handle (and dropped if the
/// process ends first).
#[cfg(windows)]
mod console_utf8 {
    use super::complete_utf8_prefix_len;
    use std::sync::Mutex;
    use windows_sys::Win32::System::Console::{GetConsoleMode, WriteConsoleW};

    static PENDING: Mutex<Vec<(isize, Vec<u8>)>> = Mutex::new(Vec::new());

    /// `None`: `handle` is not a console, caller writes the bytes raw.
    pub fn write(handle: *mut std::ffi::c_void, data: &[u8]) -> Option<bool> {
        let mut mode = 0u32;
        if unsafe { GetConsoleMode(handle, &mut mode) } == 0 {
            return None;
        }
        let key = handle as isize;
        let mut pending = PENDING.lock().unwrap_or_else(|e| e.into_inner());
        let mut buf = match pending.iter().position(|(k, _)| *k == key) {
            Some(i) => pending.swap_remove(i).1,
            None => Vec::new(),
        };
        buf.extend_from_slice(data);
        let keep = complete_utf8_prefix_len(&buf);
        if keep < buf.len() {
            pending.push((key, buf[keep..].to_vec()));
        }
        let wide: Vec<u16> = String::from_utf8_lossy(&buf[..keep]).encode_utf16().collect();
        let mut pos = 0;
        while pos < wide.len() {
            let mut end = (pos + 8192).min(wide.len());
            if end < wide.len() && (0xD800..0xDC00).contains(&wide[end - 1]) {
                end -= 1; // do not split a surrogate pair
            }
            let mut written = 0u32;
            let ok = unsafe {
                WriteConsoleW(handle, wide[pos..end].as_ptr().cast(), (end - pos) as u32, &mut written, std::ptr::null())
            };
            if ok == 0 || written == 0 {
                return Some(false);
            }
            pos += written as usize;
        }
        Some(true)
    }
}

/// Write `data` to descriptor `fd` through the console path when it is a real
/// console. `Some(ok)` when handled, `None` to fall back to the raw write.
#[cfg(windows)]
fn console_write(fd: i64, data: &[u8]) -> Option<bool> {
    let handle = win_raw_handle(fd)?;
    console_utf8::write(handle, data)
}

#[cfg(not(windows))]
fn console_write(_fd: i64, _data: &[u8]) -> Option<bool> {
    None
}

fn extract_path(args: &[Value], idx: usize) -> Result<String, CompileError> {
    match args.get(idx) {
        Some(Value::Str(s)) => Ok(s.as_ref().clone()),
        _ => Err(CompileError::runtime(format!(
            "rt_io_file: argument {idx} must be a string path"
        ))),
    }
}

#[inline]
fn extract_fd(args: &[Value], idx: usize, symbol: &str) -> Result<i64, CompileError> {
    match args.get(idx) {
        Some(Value::Int(fd)) if *fd >= 0 => Ok(*fd),
        _ => Err(CompileError::runtime(format!(
            "{symbol}: argument {idx} must be a valid file descriptor"
        ))),
    }
}

#[inline]
fn extract_i64(args: &[Value], idx: usize, symbol: &str) -> Result<i64, CompileError> {
    match args.get(idx) {
        Some(Value::Int(value)) => Ok(*value),
        _ => Err(CompileError::runtime(format!(
            "{symbol}: argument {idx} must be an integer"
        ))),
    }
}

#[inline]
fn extract_bool(args: &[Value], idx: usize, symbol: &str) -> Result<bool, CompileError> {
    match args.get(idx) {
        Some(Value::Bool(value)) => Ok(*value),
        _ => Err(CompileError::runtime(format!(
            "{symbol}: argument {idx} must be boolean"
        ))),
    }
}

fn byte_of(v: &Value) -> u8 {
    match v {
        Value::Int(n) => *n as u8,
        Value::UInt { value, .. } => *value as u8,
        _ => 0u8,
    }
}

fn extract_bytes(args: &[Value], idx: usize, symbol: &str) -> Result<Vec<u8>, CompileError> {
    args.get(idx)
        .and_then(Value::try_array_bytes)
        .ok_or_else(|| CompileError::runtime(format!("{symbol}: argument {idx} must be bytes")))
}

/// Payload of a descriptor write: the native three-word ABI
/// `(fd, data_ptr, data_len)` that `sffi/fs.spl` uses (pointer from
/// `rt_array_bytes_basis_ptr`, retained by the caller until return), or the
/// legacy two-argument `(fd, bytes)` form.
fn extract_write_data(args: &[Value], symbol: &str) -> Result<Vec<u8>, CompileError> {
    if args.len() < 3 {
        return extract_bytes(args, 1, symbol);
    }
    let ptr = extract_i64(args, 1, symbol)?;
    let len = extract_i64(args, 2, symbol)?;
    if len < 0 || (len > 0 && ptr == 0) {
        return Err(CompileError::runtime(format!(
            "{symbol}: invalid byte span (pointer {ptr}, length {len})"
        )));
    }
    if len == 0 {
        return Ok(Vec::new());
    }
    Ok(unsafe { std::slice::from_raw_parts(ptr as usize as *const u8, len as usize) }.to_vec())
}

fn bytes_to_value(bytes: &[u8]) -> Value {
    Value::byte_array(bytes.to_vec())
}

fn secs_since_epoch(t: std::io::Result<std::time::SystemTime>) -> i64 {
    match t {
        Ok(time) => match time.duration_since(std::time::UNIX_EPOCH) {
            Ok(d) => d.as_secs() as i64,
            Err(_) => 0,
        },
        Err(_) => 0,
    }
}

/// Open `path` and return a file descriptor, or `-1` on error.
///
/// Mode encoding (must match `FileMode` lowering in `file.spl` and the
/// native `rt_io_file_open`): `0` ReadOnly, `1` WriteOnly, `2` ReadWrite,
/// `3` Append, `4` ReadWriteExistingNoFollow, `5` ReadOnlyExistingNoFollow.
pub fn rt_io_file_open(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let mode = extract_i64(args, 1, "rt_io_file_open")?;
    if mode == 4 || mode == 5 {
        if path.is_empty() || path.ends_with('/') || path.ends_with('\\') {
            return Ok(Value::Int(-1));
        }
        #[cfg(unix)]
        {
            use std::ffi::CString;
            let Ok(c_path) = CString::new(path.as_bytes()) else {
                return Ok(Value::Int(-1));
            };
            let access = if mode == 4 { libc::O_RDWR } else { libc::O_RDONLY };
            let fd = unsafe {
                libc::open(
                    c_path.as_ptr(),
                    access | libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC,
                )
            };
            if fd < 0 {
                return Ok(Value::Int(-1));
            }
            let mut st: libc::stat = unsafe { std::mem::zeroed() };
            if unsafe { libc::fstat(fd, &mut st) } != 0 || (st.st_mode & libc::S_IFMT) != libc::S_IFREG {
                unsafe { libc::close(fd) };
                return Ok(Value::Int(-1));
            }
            return Ok(Value::Int(fd as i64));
        }
        #[cfg(windows)]
        {
            use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
            use std::os::windows::io::IntoRawHandle;
            let mut opts = OpenOptions::new();
            opts.read(true);
            if mode == 4 {
                opts.write(true);
            }
            opts.custom_flags(0x0020_0000); // FILE_FLAG_OPEN_REPARSE_POINT
            let Ok(file) = opts.open(&path) else {
                return Ok(Value::Int(-1));
            };
            let Ok(meta) = file.metadata() else {
                return Ok(Value::Int(-1));
            };
            if !meta.is_file() || (meta.file_attributes() & 0x0000_0400) != 0 {
                return Ok(Value::Int(-1));
            }
            return Ok(Value::Int(file.into_raw_handle() as i64));
        }
        #[cfg(not(any(unix, windows)))]
        {
            return Ok(Value::Int(-1));
        }
    }
    let mut opts = OpenOptions::new();
    match mode {
        0 => {
            opts.read(true);
        }
        1 => {
            opts.write(true).create(true).truncate(true);
        }
        2 => {
            opts.read(true).write(true).create(true);
        }
        3 => {
            opts.append(true).create(true);
        }
        _ => return Err(CompileError::runtime(format!("rt_io_file_open: invalid mode {mode}"))),
    }
    #[cfg(unix)]
    {
        match opts.open(&path) {
            Ok(file) => Ok(Value::Int(file.into_raw_fd() as i64)),
            Err(_) => Ok(Value::Int(-1)),
        }
    }
    #[cfg(windows)]
    {
        use std::os::windows::io::IntoRawHandle;
        match opts.open(&path) {
            Ok(file) => Ok(Value::Int(file.into_raw_handle() as i64)),
            Err(_) => Ok(Value::Int(-1)),
        }
    }
    #[cfg(not(any(unix, windows)))]
    {
        Ok(Value::Int(-1))
    }
}

/// Two-argument open twins `rt_io_file_open_{read,write,append}(path_ptr,
/// path_len)`: `std.nogc_sync_mut.sffi.fs` calls these with
/// `rt_string_data(path)` / `rt_string_len(path)` (the three-argument form is
/// mis-passed by seed-produced candidates). The interpreter had no handler, so
/// every interpreted file open died with "unknown extern function". The
/// pointer is the interpreter's borrowed `rt_string_data` buffer, valid for
/// this call.
fn open_twin(args: &[Value], symbol: &str, mode: i64) -> Result<Value, CompileError> {
    let ptr = extract_i64(args, 0, symbol)?;
    let len = extract_i64(args, 1, symbol)?;
    if ptr == 0 || len <= 0 {
        return Ok(Value::Int(-1));
    }
    let bytes = unsafe { std::slice::from_raw_parts(ptr as usize as *const u8, len as usize) };
    let Ok(path) = std::str::from_utf8(bytes) else {
        return Ok(Value::Int(-1));
    };
    rt_io_file_open(&[Value::text(path.to_string()), Value::Int(mode)])
}

pub fn rt_io_file_open_read(args: &[Value]) -> Result<Value, CompileError> {
    open_twin(args, "rt_io_file_open_read", 0)
}

pub fn rt_io_file_open_write(args: &[Value]) -> Result<Value, CompileError> {
    open_twin(args, "rt_io_file_open_write", 1)
}

pub fn rt_io_file_open_append(args: &[Value]) -> Result<Value, CompileError> {
    open_twin(args, "rt_io_file_open_append", 3)
}

/// Read up to `size` bytes from `fd`. Returns a bare `[u8]`, empty at EOF or
/// on error (see module-level divergence note).
pub fn rt_io_file_read(args: &[Value]) -> Result<Value, CompileError> {
    let fd = extract_fd(args, 0, "rt_io_file_read")?;
    let size = extract_i64(args, 1, "rt_io_file_read")?;
    if size < 0 {
        return Err(CompileError::runtime(format!(
            "rt_io_file_read: size must be non-negative, got {size}"
        )));
    }
    let result = unsafe {
        with_fd(fd, Vec::new(), |file| {
            let mut buf = vec![0u8; size as usize];
            match file.read(&mut buf) {
                Ok(n) => {
                    buf.truncate(n);
                    buf
                }
                Err(_) => Vec::new(),
            }
        })
    };
    Ok(bytes_to_value(&result))
}

/// Read from the current position to EOF. Returns a bare `[u8]`.
pub fn rt_io_file_read_all(args: &[Value]) -> Result<Value, CompileError> {
    let fd = extract_fd(args, 0, "rt_io_file_read_all")?;
    let result = unsafe {
        with_fd(fd, Vec::new(), |file| {
            let mut buf = Vec::new();
            let _ = file.read_to_end(&mut buf);
            buf
        })
    };
    Ok(bytes_to_value(&result))
}

/// Read one newline-terminated line. Returns `Value::Nil` at EOF, matching
/// `file.spl`'s `if line == nil:` check on this `text?` extern.
pub fn rt_io_file_read_line(args: &[Value]) -> Result<Value, CompileError> {
    let fd = extract_fd(args, 0, "rt_io_file_read_line")?;
    let result = unsafe {
        with_fd(fd, None, |file| {
            let mut line: Vec<u8> = Vec::new();
            let mut byte = [0u8; 1];
            loop {
                match file.read(&mut byte) {
                    Ok(0) => break,
                    Ok(_) => {
                        line.push(byte[0]);
                        if byte[0] == b'\n' {
                            break;
                        }
                    }
                    Err(_) => return None,
                }
            }
            if line.is_empty() {
                None
            } else {
                Some(line)
            }
        })
    };
    match result {
        Some(bytes) => Ok(Value::text(String::from_utf8_lossy(&bytes).to_string())),
        None => Ok(Value::Nil),
    }
}

/// Write `data` to `fd`. Returns the byte count written, or `-1` on error.
pub fn rt_io_file_write(args: &[Value]) -> Result<Value, CompileError> {
    let fd = extract_fd(args, 0, "rt_io_file_write")?;
    let data = extract_write_data(args, "rt_io_file_write")?;
    if let Some(ok) = console_write(fd, &data) {
        return Ok(Value::Int(if ok { data.len() as i64 } else { -1 }));
    }
    let n = unsafe {
        with_fd(fd, -1i64, |file| match file.write(&data) {
            Ok(n) => n as i64,
            Err(_) => -1,
        })
    };
    Ok(Value::Int(n))
}

/// Write all of `data` to `fd`. Returns false on a short write or error.
pub fn rt_io_file_write_all(args: &[Value]) -> Result<Value, CompileError> {
    let fd = extract_fd(args, 0, "rt_io_file_write_all")?;
    let data = extract_write_data(args, "rt_io_file_write_all")?;
    if let Some(ok) = console_write(fd, &data) {
        return Ok(Value::Bool(ok));
    }
    let ok = unsafe { with_fd(fd, false, |file| file.write_all(&data).is_ok()) };
    Ok(Value::Bool(ok))
}

/// Seek. `whence`: `0` SEEK_SET, `1` SEEK_CUR, `2` SEEK_END. Returns the new
/// absolute position, or `-1` on error.
pub fn rt_io_file_seek(args: &[Value]) -> Result<Value, CompileError> {
    let fd = extract_fd(args, 0, "rt_io_file_seek")?;
    let offset = extract_i64(args, 1, "rt_io_file_seek")?;
    let whence = extract_i64(args, 2, "rt_io_file_seek")?;
    let pos = match whence {
        0 => {
            if offset < 0 {
                return Err(CompileError::runtime(
                    "rt_io_file_seek: negative SEEK_SET offset".to_string(),
                ));
            }
            SeekFrom::Start(offset as u64)
        }
        1 => SeekFrom::Current(offset),
        2 => SeekFrom::End(offset),
        _ => {
            return Err(CompileError::runtime(format!(
                "rt_io_file_seek: invalid whence {whence}"
            )))
        }
    };
    let result = unsafe {
        with_fd(fd, -1i64, |file| match file.seek(pos) {
            Ok(p) => p as i64,
            Err(_) => -1,
        })
    };
    Ok(Value::Int(result))
}

/// Flush userspace buffers and sync data to disk.
pub fn rt_io_file_flush(args: &[Value]) -> Result<Value, CompileError> {
    let fd = extract_fd(args, 0, "rt_io_file_flush")?;
    let ok = unsafe { with_fd(fd, false, |file| file.flush().is_ok() && file.sync_data().is_ok()) };
    Ok(Value::Bool(ok))
}

/// Close `fd`. Unlike the helpers above this genuinely drops the handle.
pub fn rt_io_file_close(args: &[Value]) -> Result<Value, CompileError> {
    let fd = extract_fd(args, 0, "rt_io_file_close")?;
    #[cfg(unix)]
    {
        if fd < 0 {
            return Ok(Value::Bool(false));
        }
        let file = unsafe { File::from_raw_fd(fd as i32) };
        // fsync fails with EINVAL on descriptors that cannot be synchronized
        // (procfs, sysfs, pipes): POSIX defines that as "nothing to sync", not
        // a close failure. Treating it as failure made every `file_read` of
        // /proc/meminfo return "" (slang's memory gate then refused all loads).
        // The C twin (runtime_native.c rt_io_file_close) never fsyncs at all.
        let ok = match file.sync_all() {
            Ok(()) => true,
            Err(error) => error.raw_os_error() == Some(libc::EINVAL),
        };
        drop(file);
        Ok(Value::Bool(ok))
    }
    #[cfg(windows)]
    {
        if fd <= 0 {
            return Ok(Value::Bool(false));
        }
        use std::os::windows::io::FromRawHandle;
        let file = unsafe { File::from_raw_handle(fd as *mut std::ffi::c_void) };
        // FlushFileBuffers on a handle opened without write access fails with
        // ACCESS_DENIED, so every read-only open (every `file_read`) used to
        // report "file text close failed" and `file_read` returned nothing.
        // A read-only handle has nothing to flush: that error is a success.
        let ok = match file.sync_all() {
            Ok(()) => true,
            Err(error) => error.kind() == std::io::ErrorKind::PermissionDenied,
        };
        drop(file);
        Ok(Value::Bool(ok))
    }
    #[cfg(not(any(unix, windows)))]
    {
        Ok(Value::Bool(false))
    }
}

/// i64 twin of `rt_io_file_close` (`fd -> 0/1`), the form `std` calls
/// (`sffi/fs.spl` `io_file_close`). Without it every interpreter-mode
/// `file_read` failed with `unknown extern function: rt_io_file_close_value`.
pub fn rt_io_file_close_value(args: &[Value]) -> Result<Value, CompileError> {
    match rt_io_file_close(args)? {
        Value::Bool(true) => Ok(Value::Int(1)),
        _ => Ok(Value::Int(0)),
    }
}

/// Toggle the read-only bit on the file behind `fd`.
pub fn rt_io_file_set_permissions(args: &[Value]) -> Result<Value, CompileError> {
    let fd = extract_fd(args, 0, "rt_io_file_set_permissions")?;
    let readonly = extract_bool(args, 1, "rt_io_file_set_permissions")?;
    let ok = unsafe {
        with_fd(fd, false, |file| match file.metadata() {
            Ok(meta) => {
                let mut perms = meta.permissions();
                perms.set_readonly(readonly);
                file.set_permissions(perms).is_ok()
            }
            Err(_) => false,
        })
    };
    Ok(Value::Bool(ok))
}

/// File size in bytes, or `-1` on error.
pub fn rt_io_file_meta_size(args: &[Value]) -> Result<Value, CompileError> {
    let fd = extract_fd(args, 0, "rt_io_file_meta_size")?;
    let size = unsafe {
        with_fd(fd, -1i64, |file| match file.metadata() {
            Ok(meta) => meta.len() as i64,
            Err(_) => -1,
        })
    };
    Ok(Value::Int(size))
}

/// Packed metadata flags, or `-1` on error.
/// bit 0 is_file, bit 1 is_dir, bit 2 is_symlink, bit 3 readonly.
pub fn rt_io_file_meta_flags(args: &[Value]) -> Result<Value, CompileError> {
    let fd = extract_fd(args, 0, "rt_io_file_meta_flags")?;
    let flags = unsafe {
        with_fd(fd, -1i64, |file| match file.metadata() {
            Ok(meta) => {
                let ft = meta.file_type();
                let mut flags = 0i64;
                if ft.is_file() {
                    flags |= 1;
                }
                if ft.is_dir() {
                    flags |= 2;
                }
                if ft.is_symlink() {
                    flags |= 4;
                }
                if meta.permissions().readonly() {
                    flags |= 8;
                }
                flags
            }
            Err(_) => -1,
        })
    };
    Ok(Value::Int(flags))
}

/// Modification time in seconds since the Unix epoch, `0` if unavailable.
pub fn rt_io_file_meta_modified(args: &[Value]) -> Result<Value, CompileError> {
    let fd = extract_fd(args, 0, "rt_io_file_meta_modified")?;
    let secs = unsafe {
        with_fd(fd, 0i64, |file| match file.metadata() {
            Ok(meta) => secs_since_epoch(meta.modified()),
            Err(_) => 0,
        })
    };
    Ok(Value::Int(secs))
}

/// Creation time in seconds since the Unix epoch, `0` if unavailable.
pub fn rt_io_file_meta_created(args: &[Value]) -> Result<Value, CompileError> {
    let fd = extract_fd(args, 0, "rt_io_file_meta_created")?;
    let secs = unsafe {
        with_fd(fd, 0i64, |file| match file.metadata() {
            Ok(meta) => secs_since_epoch(meta.created()),
            Err(_) => 0,
        })
    };
    Ok(Value::Int(secs))
}

/// Whether `path` exists.
pub fn rt_io_file_exists(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    Ok(Value::Bool(std::path::Path::new(&path).exists()))
}

/// Delete `path`.
pub fn rt_io_file_delete(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    Ok(Value::Bool(std::fs::remove_file(&path).is_ok()))
}

#[cfg(all(test, any(unix, windows)))]
mod close_value_tests {
    use super::*;

    #[test]
    fn close_value_reports_one_for_an_open_fd() {
        let path = std::env::temp_dir().join(format!("rt_io_close_value_{}", std::process::id()));
        let path = path.to_string_lossy().to_string();
        let fd = rt_io_file_open(&[Value::text(path.clone()), Value::Int(1)]).unwrap();
        assert!(matches!(fd, Value::Int(n) if n > 0));
        assert_eq!(rt_io_file_close_value(&[fd]).unwrap(), Value::Int(1));
        let _ = std::fs::remove_file(&path);
    }

    // procfs rejects fsync with EINVAL; a read of /proc/meminfo must still
    // close cleanly or `file_read` returns "" and slang's memory gate refuses
    // every model load on Linux.
    #[cfg(target_os = "linux")]
    #[test]
    fn close_value_reports_one_for_a_procfs_fd() {
        let fd = rt_io_file_open(&[Value::text("/proc/self/status".to_string()), Value::Int(0)]).unwrap();
        assert!(matches!(fd, Value::Int(n) if n >= 0));
        assert_eq!(rt_io_file_close_value(&[fd]).unwrap(), Value::Int(1));
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    fn open(path: &str, mode: i64) -> Value {
        rt_io_file_open(&[Value::text(path.to_string()), Value::Int(mode)]).unwrap()
    }

    fn fd_of(v: &Value) -> i64 {
        match v {
            Value::Int(n) => *n,
            other => panic!("expected fd Int, got {other:?}"),
        }
    }

    #[test]
    fn write_then_read_back_round_trips() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("interp_rt.txt");
        let path = path.to_str().unwrap();

        let fd = fd_of(&open(path, 1));
        assert!(fd >= 0, "WriteOnly open failed on a fresh path");
        let data = Value::array((0u8..10).map(|b| Value::Int((b'0' + b) as i64)).collect::<Vec<Value>>());
        let ok = rt_io_file_write_all(&[Value::Int(fd), data]).unwrap();
        assert_eq!(ok, Value::Bool(true));
        assert_eq!(rt_io_file_close(&[Value::Int(fd)]).unwrap(), Value::Bool(true));

        assert_eq!(
            rt_io_file_exists(&[Value::text(path.to_string())]).unwrap(),
            Value::Bool(true)
        );
        assert_eq!(std::fs::read(path).unwrap(), b"0123456789");
    }

    #[test]
    fn seek_and_read_after_seek_report_real_positions_and_bytes() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("interp_seek.txt");
        std::fs::write(&path, b"abcdefghij").unwrap();
        let path = path.to_str().unwrap();

        let fd = fd_of(&open(path, 0));
        assert_eq!(
            rt_io_file_seek(&[Value::Int(fd), Value::Int(4), Value::Int(0)]).unwrap(),
            Value::Int(4)
        );
        let chunk = rt_io_file_read(&[Value::Int(fd), Value::Int(3)]).unwrap();
        // Byte-sequence assertion, not a container-variant match: since
        // 69bd3215708 ("perf: optimize compiler loader and packed byte paths")
        // `rt_io_file_read` returns the packed `Value::ByteArray`.
        // `try_array_bytes` accepts either representation and is what the
        // extern boundary itself reads with.
        let bytes: Vec<u8> = chunk
            .try_array_bytes()
            .unwrap_or_else(|| panic!("expected bytes, got {chunk:?}"));
        assert_eq!(bytes, b"efg");
        assert_eq!(
            rt_io_file_seek(&[Value::Int(fd), Value::Int(0), Value::Int(1)]).unwrap(),
            Value::Int(7)
        );
        rt_io_file_close(&[Value::Int(fd)]).unwrap();
    }

    #[test]
    fn delete_removes_the_file() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("interp_gone.txt");
        std::fs::write(&path, b"x").unwrap();
        let path = path.to_str().unwrap().to_string();
        assert_eq!(
            rt_io_file_exists(&[Value::text(path.clone())]).unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            rt_io_file_delete(&[Value::text(path.clone())]).unwrap(),
            Value::Bool(true)
        );
        assert_eq!(rt_io_file_exists(&[Value::text(path)]).unwrap(), Value::Bool(false));
    }

    #[test]
    fn malformed_file_arguments_fail_before_os_io() {
        assert!(rt_io_file_open(&[Value::text("path")]).is_err());
        assert!(rt_io_file_open(&[Value::text("path"), Value::Int(99)]).is_err());
        assert!(rt_io_file_read(&[Value::Nil, Value::Int(1)]).is_err());
        assert!(rt_io_file_read(&[Value::Int(1), Value::Int(-1)]).is_err());
        assert!(rt_io_file_write(&[Value::Int(1), Value::Bool(false)]).is_err());
        assert!(rt_io_file_write_all(&[Value::Int(-1), Value::byte_array(Vec::new())]).is_err());
        assert!(rt_io_file_seek(&[Value::Int(1), Value::Int(0), Value::Int(9)]).is_err());
        assert!(rt_io_file_set_permissions(&[Value::Int(1), Value::Int(0)]).is_err());
        assert!(rt_io_file_meta_size(&[]).is_err());
    }
}

#[cfg(test)]
mod bytes_basis_write_tests {
    use super::*;
    use super::super::memory::{rt_array_bytes_basis_len, rt_array_bytes_basis_ptr};

    #[test]
    fn bytes_basis_ptr_len_feed_descriptor_write_payload() {
        let packed = Value::byte_array(b"hello".to_vec());
        assert_eq!(rt_array_bytes_basis_len(&[packed.clone()]).unwrap(), Value::Int(5));
        let ptr = match rt_array_bytes_basis_ptr(&[packed.clone()]).unwrap() {
            Value::Int(p) => p,
            other => panic!("expected Int pointer, got {other:?}"),
        };
        assert_ne!(ptr, 0);
        let args = [Value::Int(1), Value::Int(ptr), Value::Int(5)];
        assert_eq!(extract_write_data(&args, "rt_io_file_write").unwrap(), b"hello");
        // Legacy (fd, bytes) form still accepted; empty span needs no pointer.
        assert_eq!(extract_write_data(&[Value::Int(1), packed], "w").unwrap(), b"hello");
        assert!(extract_write_data(&[Value::Int(1), Value::Int(0), Value::Int(0)], "w")
            .unwrap()
            .is_empty());
        assert!(extract_write_data(&[Value::Int(1), Value::Int(0), Value::Int(3)], "w").is_err());
        assert!(extract_write_data(&[Value::Int(1), Value::Int(ptr), Value::Int(-1)], "w").is_err());
        // Boxed arrays have no byte basis: len -1, ptr 0 (caller falls back).
        let boxed = Value::array(vec![Value::Int(1)]);
        assert_eq!(rt_array_bytes_basis_len(&[boxed.clone()]).unwrap(), Value::Int(-1));
        assert_eq!(rt_array_bytes_basis_ptr(&[boxed]).unwrap(), Value::Int(0));
    }

    #[cfg(unix)]
    #[test]
    fn descriptor_write_all_accepts_ptr_len_form() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("interp_ptr_len.txt");
        let path = path.to_str().unwrap();
        let fd = match rt_io_file_open(&[Value::text(path.to_string()), Value::Int(1)]).unwrap() {
            Value::Int(n) => n,
            other => panic!("expected fd, got {other:?}"),
        };
        let packed = Value::byte_array(b"abc".to_vec());
        let ptr = rt_array_bytes_basis_ptr(&[packed.clone()]).unwrap();
        let ok = rt_io_file_write_all(&[Value::Int(fd), ptr, Value::Int(3)]).unwrap();
        assert_eq!(ok, Value::Bool(true));
        drop(packed);
        rt_io_file_close(&[Value::Int(fd)]).unwrap();
        assert_eq!(std::fs::read(path).unwrap(), b"abc");
    }
}

#[cfg(test)]
mod open_twin_tests {
    use super::*;

    #[test]
    fn two_argument_open_twins_open_by_pointer_and_length() {
        let dir = std::env::temp_dir();
        let path = dir.join(format!("simple_open_twin_{}.txt", std::process::id()));
        let path_text = path.to_string_lossy().to_string();
        let ptr = Value::Int(path_text.as_ptr() as i64);
        let len = Value::Int(path_text.len() as i64);
        let fd = rt_io_file_open_write(&[ptr.clone(), len.clone()]).unwrap();
        assert!(matches!(fd, Value::Int(n) if n >= 0), "write twin opens: {fd:?}");
        rt_io_file_close(&[fd]).unwrap();
        let fd = rt_io_file_open_read(&[ptr.clone(), len.clone()]).unwrap();
        assert!(matches!(fd, Value::Int(n) if n >= 0), "read twin opens: {fd:?}");
        rt_io_file_close(&[fd]).unwrap();
        let fd = rt_io_file_open_append(&[ptr, len]).unwrap();
        assert!(matches!(fd, Value::Int(n) if n >= 0), "append twin opens: {fd:?}");
        rt_io_file_close(&[fd]).unwrap();
        let _ = std::fs::remove_file(&path);
        assert_eq!(rt_io_file_open_read(&[Value::Int(0), Value::Int(3)]).unwrap(), Value::Int(-1));
    }
}

#[cfg(test)]
mod close_read_only_tests {
    use super::*;

    #[test]
    fn closing_a_read_only_open_reports_success() {
        let path = std::env::temp_dir().join(format!("simple_close_ro_{}.txt", std::process::id()));
        std::fs::write(&path, b"x").unwrap();
        let fd = rt_io_file_open(&[Value::text(path.to_string_lossy().to_string()), Value::Int(0)]).unwrap();
        assert!(matches!(fd, Value::Int(n) if n > 0), "read-only open: {fd:?}");
        assert_eq!(rt_io_file_close_value(&[fd]).unwrap(), Value::Int(1));
        let _ = std::fs::remove_file(&path);
    }
}

#[cfg(test)]
mod console_utf8_split_tests {
    use super::complete_utf8_prefix_len;

    #[test]
    fn holds_back_incomplete_trailing_scalar() {
        let s = "a\u{00E9}\u{754C}\u{1F600}".as_bytes();
        assert_eq!(complete_utf8_prefix_len(s), s.len());
        // Every cut inside a scalar holds back exactly that scalar's bytes.
        assert_eq!(complete_utf8_prefix_len(&s[..2]), 1); // 'a' + lead of U+00E9
        assert_eq!(complete_utf8_prefix_len(&s[..4]), 3); // + 1 of 3 bytes of U+754C
        assert_eq!(complete_utf8_prefix_len(&s[..5]), 3); // + 2 of 3 bytes
        assert_eq!(complete_utf8_prefix_len(&s[..7]), 6); // + 1 of 4 bytes of U+1F600
        assert_eq!(complete_utf8_prefix_len(&s[..9]), 6); // + 3 of 4 bytes
        assert_eq!(complete_utf8_prefix_len(b"plain ascii"), 11);
        assert_eq!(complete_utf8_prefix_len(b""), 0);
    }
}
