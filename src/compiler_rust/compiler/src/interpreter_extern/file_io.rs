//! File I/O SFFI functions for the interpreter
//!
//! This module provides interpreter implementations for the rt_* file I/O functions
//! that are declared in simple/std_lib/src/infra/file_io.spl.

use crate::error::{codes, CompileError, ErrorContext};
use crate::value::Value;
use std::collections::HashMap;
use std::fs::{self, OpenOptions};
#[cfg(windows)]
use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::sync::{LazyLock, Mutex};
#[cfg(windows)]
use std::sync::Arc;
#[cfg(unix)]
use std::ffi::CString;
#[cfg(unix)]
use std::os::unix::ffi::OsStrExt;
#[cfg(unix)]
use std::os::unix::io::FromRawFd;
#[cfg(windows)]
use std::os::windows::fs::{MetadataExt, OpenOptionsExt};

#[cfg(windows)]
static RAW_WINDOWS_FILES: LazyLock<Mutex<(i64, HashMap<i64, Arc<File>>)>> =
    LazyLock::new(|| Mutex::new((1, HashMap::new())));

#[cfg(windows)]
pub(crate) fn windows_raw_fd_file(fd: i64) -> Option<Arc<File>> {
    RAW_WINDOWS_FILES
        .lock()
        .unwrap_or_else(|error| error.into_inner())
        .1
        .get(&fd)
        .cloned()
}

// Global lock handle counter and active locks
static LOCK_HANDLES: Mutex<Option<LockState>> = Mutex::new(None);
static SYMBOL_INTERNER: LazyLock<Mutex<SymbolInterner>> = LazyLock::new(|| Mutex::new(SymbolInterner::new()));
static FILE_EXISTS_PROBE: LazyLock<Mutex<FileExistsProbeState>> =
    LazyLock::new(|| Mutex::new(FileExistsProbeState::new()));
static MEM_SNAPSHOT_FILES: LazyLock<Mutex<(i64, HashMap<i64, std::fs::File>)>> =
    LazyLock::new(|| Mutex::new((1, HashMap::new())));

struct LockState {
    next_id: i64,
    /// Open lock files whose OS lock this process holds, keyed by handle id.
    /// Each `rt_file_lock` acquires its own OS lock on its own open file
    /// description (matching `runtime_native.c` and `runtime/.../file_ops.rs`)
    /// without mutating the lock file contents.
    handles: HashMap<i64, std::fs::File>,
}

impl LockState {
    fn new() -> Self {
        LockState {
            next_id: 1,
            handles: HashMap::new(),
        }
    }
}

struct SymbolInterner {
    next_id: i64,
    ids: HashMap<String, i64>,
}

/*
 * The pure-Simple interpreter has documented single-thread, fail-closed
 * parity for failed existence probes.  It deliberately does not claim the
 * native C/Rust atomic drain contract.  It nevertheless admits its lease
 * before Path::exists, closes accepting before draining that lease, and records
 * only against its captured generation.  Concurrent callers are fail-closed.
 */
struct FileExistsProbeState {
    accepting: bool,
    closing: bool,
    generation: i64,
    in_flight: u64,
    total: u64,
    failed: u64,
}

impl FileExistsProbeState {
    fn new() -> Self {
        FileExistsProbeState {
            accepting: false,
            closing: false,
            generation: 0,
            in_flight: 0,
            total: 0,
            failed: 0,
        }
    }
}

impl SymbolInterner {
    fn new() -> Self {
        SymbolInterner {
            next_id: 1,
            ids: HashMap::new(),
        }
    }

    fn intern(&mut self, value: &str) -> i64 {
        if let Some(id) = self.ids.get(value) {
            return *id;
        }
        let id = self.next_id;
        self.next_id += 1;
        self.ids.insert(value.to_string(), id);
        id
    }
}

// Helper to create Option::Some(value)
// ponytail: dead after rt_file_read_bytes/read_lines/current_dir all return bare
// values (P3+N3+KEY2 landed together); kept for any future optional-returning extern.
#[allow(dead_code)]
fn make_some(value: Value) -> Value {
    Value::Enum {
        enum_name: "Option".to_string(),
        variant: "Some".to_string(),
        payload: Some(Box::new(value)),
    }
}

// Helper to create Option::None
#[allow(dead_code)]
fn make_none() -> Value {
    Value::Enum {
        enum_name: "Option".to_string(),
        variant: "None".to_string(),
        payload: None,
    }
}

/// Map an MSYS/Git-Bash style POSIX path to a native Windows path (TODO #1156,
/// `windows_path_duality_native_vs_shell_tmp_2026-09-18`). `/c` and `/c/x` become
/// `C:/` and `C:/x`; `/tmp` and `/tmp/x` become `<temp>` and `<temp>/x`, which is
/// where the Git-Bash `usertemp` mount points `/tmp`. Anything else (including
/// already-native `C:\..`, UNC and relative paths) returns `None` (unchanged).
#[cfg_attr(not(windows), allow(dead_code))]
fn msys_to_windows_path(path: &str, temp: Option<&str>) -> Option<String> {
    let rest = path.strip_prefix('/')?;
    let (head, tail) = match rest.find('/') {
        Some(i) => (&rest[..i], &rest[i..]),
        None => (rest, ""),
    };
    if head.len() == 1 && head.as_bytes()[0].is_ascii_alphabetic() {
        let drive = head.to_ascii_uppercase();
        let tail = if tail.is_empty() { "/" } else { tail };
        return Some(format!("{}:{}", drive, tail));
    }
    if head == "tmp" {
        let temp = temp?.trim_end_matches(|c| c == '/' || c == '\\');
        if temp.is_empty() {
            return None;
        }
        return Some(format!("{}{}", temp, tail));
    }
    None
}

/// Central seed path normaliser: every rt_file_*/rt_dir_* extern that takes a
/// host path must route it through here, including externs registered from
/// other modules (native_sffi, cranelift, bootstrap_runtime).
#[cfg(windows)]
pub(crate) fn normalize_host_path(path: String) -> String {
    let temp = std::env::var("TEMP").ok();
    msys_to_windows_path(&path, temp.as_deref()).unwrap_or(path)
}

#[cfg(not(windows))]
pub(crate) fn normalize_host_path(path: String) -> String {
    path
}

// Helper to extract path from first argument
fn extract_path(args: &[Value], idx: usize) -> Result<String, CompileError> {
    match args.get(idx) {
        Some(Value::Str(s)) => Ok(normalize_host_path(s.as_ref().clone())),
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("Argument must be a string path");
            Err(CompileError::semantic_with_context(
                format!("file_io: argument {} must be a string path", idx),
                ctx,
            ))
        }
    }
}

// Helper to extract content string
fn extract_content(args: &[Value], idx: usize) -> Result<String, CompileError> {
    match args.get(idx) {
        Some(Value::Str(s)) => Ok(s.as_ref().clone()),
        _ => {
            let ctx = ErrorContext::new()
                .with_code(codes::TYPE_MISMATCH)
                .with_help("Argument must be a string");
            Err(CompileError::semantic_with_context(
                format!("file_io: argument {} must be a string", idx),
                ctx,
            ))
        }
    }
}

fn file_exists_probe_lease_admit() -> i64 {
    let mut probe = FILE_EXISTS_PROBE
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    if !probe.accepting || probe.in_flight == u64::MAX {
        return 0;
    }
    probe.in_flight += 1;
    probe.generation
}

fn file_exists_probe_record(lease: i64, exists: bool) {
    if lease == 0 {
        return;
    }
    let mut probe = FILE_EXISTS_PROBE
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    if probe.generation == lease && (probe.accepting || probe.closing) {
        if probe.total < 0x7fff_ffff {
            probe.total += 1;
            if !exists {
                probe.failed = probe.failed.saturating_add(1).min(0x7fff_ffff);
            }
        }
    }
    probe.in_flight = probe.in_flight.saturating_sub(1);
}

/// Interpreter-only single-thread compatibility provider for the native
/// failed-existence-probe facade contract.  A positive, never-reused token
/// starts a window; -1 rejects an overlapping/draining window and -3 is a
/// fail-closed generation overflow.
pub fn rt_file_exists_probe_begin(_args: &[Value]) -> Result<Value, CompileError> {
    let mut probe = FILE_EXISTS_PROBE
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    if probe.accepting || probe.closing || probe.in_flight != 0 {
        return Ok(Value::Int(-1));
    }
    if probe.generation >= 0x7fff_ffff_ffff_ffff {
        return Ok(Value::Int(-3));
    }
    probe.generation += 1;
    probe.total = 0;
    probe.failed = 0;
    probe.accepting = true;
    Ok(Value::Int(probe.generation))
}

/// End the interpreter compatibility window.  The nonnegative result packs
/// total in high 31 bits and failed existence probes in low 32 bits, with
/// `failed <= total <= 0x7fffffff`; -2 is a stale, invalid, or already-ended
/// token. The accepted lease count is drained before snapshotting, so a
/// pre-end facade call belongs only to this token.
pub fn rt_file_exists_probe_end(args: &[Value]) -> Result<Value, CompileError> {
    let token = match args.first() {
        Some(Value::Int(value)) => *value,
        _ => return Ok(Value::Int(-2)),
    };
    let mut probe = FILE_EXISTS_PROBE
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    if !probe.accepting || token <= 0 || token != probe.generation {
        return Ok(Value::Int(-2));
    }
    probe.accepting = false;
    probe.closing = true;
    drop(probe);

    loop {
        let mut probe = FILE_EXISTS_PROBE
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        if probe.generation != token || !probe.closing {
            return Ok(Value::Int(-2));
        }
        if probe.in_flight == 0 {
            let packed = ((probe.total << 32) | probe.failed) as i64;
            probe.closing = false;
            return Ok(Value::Int(packed));
        }
        drop(probe);
        std::thread::yield_now();
    }
}

#[cfg(test)]
fn file_exists_probe_test_seed_generation(generation: i64) -> i64 {
    if !(0..=0x7fff_ffff_ffff_ffff).contains(&generation) {
        return -3;
    }
    let mut probe = FILE_EXISTS_PROBE
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    if probe.accepting || probe.closing || probe.in_flight != 0 {
        return -1;
    }
    probe.generation = generation;
    probe.total = 0;
    probe.failed = 0;
    0
}

#[cfg(test)]
fn file_exists_probe_test_seed_counters(total: u64, failed: u64) -> i64 {
    if total > 0x7fff_ffff || failed > total {
        return -3;
    }
    let mut probe = FILE_EXISTS_PROBE
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    if !probe.accepting || probe.closing || probe.in_flight != 0 {
        return -1;
    }
    probe.total = total;
    probe.failed = failed;
    0
}

// ============================================================================
// File Metadata
// ============================================================================

/// Check if file exists
pub fn rt_file_exists(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let lease = file_exists_probe_lease_admit();
    let exists = Path::new(&path).exists();
    file_exists_probe_record(lease, exists);
    Ok(Value::Bool(exists))
}

/// Check if path is a directory
pub fn rt_file_is_dir(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    Ok(Value::Bool(Path::new(&path).is_dir()))
}

/// Get a file's MODIFICATION TIME, in seconds since the Unix epoch.
///
/// The contract is set by the C runtime, where both implementations
/// (`src/runtime/runtime.c` and `src/runtime/runtime_core_host_services.c`)
/// `return (int64_t)st.st_mtime`, and both return **0** -- not -1 -- when
/// `stat` fails. The pure-Simple caller agrees: `file_modified_time` in
/// `src/lib/nogc_sync_mut/io/file_ops.spl` calls this and documents "A zero
/// result fails closed: cache users must treat it as unavailable."
///
/// This used to return `meta.len()` -- the file SIZE -- behind the comment
/// "simplified - returns size or -1", which made it a byte-for-byte duplicate
/// of `rt_file_size` right down to a copy-pasted "rt_file_size exceeds i64
/// range" error string. Nothing reported it, because it is only wrong on the
/// INTERPRET lane: the JIT/native lanes link the C function and answered
/// correctly, so the two lanes silently disagreed.
///
/// Measured on the deployed seed before this fix, for a 10-byte file:
///
///   default (JIT) lane   file_modified_time -> 1789803583   (correct epoch)
///   interpret lane       file_modified_time -> 10           (the size)
///
/// The casualty was the test manifest. `bin/simple test` runs on the interpret
/// route, so every row of `.simple/test-manifest.idx` was written with
/// `mtime == size` -- 11,629 of 11,629 -- degrading the cache's invalidation
/// fingerprint to size-only. A same-size edit to a spec then never invalidates
/// test discovery.
/// See doc/08_tracking/bug/rt_file_stat_returns_size_on_interpret_lane_2026-09-19.md
pub fn rt_file_stat(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let meta = match fs::metadata(&path) {
        Ok(m) => m,
        Err(_) => return Ok(Value::Int(0)),
    };
    use std::time::UNIX_EPOCH;
    let mtime = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0);
    Ok(Value::Int(mtime))
}

/// Get file size in bytes
pub fn rt_file_size(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_file_size requires 1 argument"));
    }
    let path = extract_path(args, 0)?;
    match fs::metadata(&path) {
        Ok(meta) => Ok(Value::Int(meta.len() as i64)),
        Err(_) => Ok(Value::Int(-1)),
    }
}

/// `rt_file_modified(path) -> i64`: native whole-second mtime via the linked
/// runtime twin (`simple_runtime::value::rt_file_modified`); -1 on failure
/// (missing file, path over 4095 bytes, invalid UTF-8). The `file_modified`
/// facade in src/lib/nogc_sync_mut/sffi/io.spl is its only live caller.
pub fn rt_file_modified(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let path_rv = simple_runtime::value::rt_string_new(path.as_ptr(), path.len() as u64);
    Ok(Value::Int(simple_runtime::value::rt_file_modified(path_rv)))
}

/// `rt_file_modified_time(path) -> i64`: same native mtime policy as
/// `rt_file_modified`; the `file_modified_time` facade in
/// src/lib/nogc_sync_mut/sffi/io.spl (re-exported through
/// std.nogc_sync_mut.io.file_ops) is its live caller, and `scv snapshot`
/// reaches it through the std.nogc_sync_mut.database/daemon_sdk lock paths.
/// Without this row the interpret lane died with
/// "unknown extern function: rt_file_modified_time" (PB-1).
pub fn rt_file_modified_time(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let path_rv = simple_runtime::value::rt_string_new(path.as_ptr(), path.len() as u64);
    Ok(Value::Int(simple_runtime::value::rt_file_modified_time(path_rv)))
}

/// Open a raw Unix file descriptor for the loader's mmap path.
#[cfg(unix)]
pub fn rt_open_fd(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime("rt_open_fd requires 3 arguments"));
    }
    let path = match &args[0] {
        Value::Str(path) => CString::new(path.as_bytes())
            .map_err(|_| CompileError::runtime("rt_open_fd path contains an interior NUL byte"))?,
        _ => return Err(CompileError::runtime("rt_open_fd path must be text")),
    };
    let flags = args[1].as_int()? as libc::c_int;
    // `open` is variadic, so the mode argument undergoes C default argument
    // promotion. `libc::mode_t` is `u32` on Linux but `u16` on macOS/*BSD, and
    // Rust rejects passing a sub-`int` type to a variadic function (E0617).
    // Promote explicitly to `c_uint`, which is what C would do implicitly.
    let mode = args[2].as_int()? as libc::mode_t as libc::c_uint;
    let fd = unsafe { libc::open(path.as_ptr(), flags, mode) };
    Ok(Value::Int(i64::from(fd)))
}

#[cfg(windows)]
pub fn rt_open_fd(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime("rt_open_fd requires 3 arguments"));
    }
    let path = extract_path(args, 0)?;
    let flags = args[1].as_int()?;
    let access = flags & 0x3;
    let mut options = OpenOptions::new();
    options
        .read(access != 1)
        .write(access != 0)
        .create((flags & 0x40) != 0)
        .truncate((flags & 0x200) != 0)
        .append((flags & 0x400) != 0);
    let file = match options.open(path) {
        Ok(file) => Arc::new(file),
        Err(_) => return Ok(Value::Int(-1)),
    };
    let mut files = RAW_WINDOWS_FILES.lock().unwrap_or_else(|error| error.into_inner());
    let token = files.0;
    files.0 = files.0.checked_add(1).unwrap_or(1);
    files.1.insert(token, file);
    Ok(Value::Int(token))
}

#[cfg(not(any(unix, windows)))]
pub fn rt_open_fd(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime("rt_open_fd is unavailable on this host"))
}

/// Close a raw Unix file descriptor. Invalid descriptors fail closed.
#[cfg(unix)]
pub fn rt_close_fd(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_close_fd requires 1 argument"));
    }
    let fd = args[0].as_int()?;
    if fd < 0 || fd > i64::from(i32::MAX) {
        return Ok(Value::Int(-1));
    }
    let status = unsafe { libc::close(fd as libc::c_int) };
    Ok(Value::Int(i64::from(status)))
}

#[cfg(windows)]
pub fn rt_close_fd(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_close_fd requires 1 argument"));
    }
    let fd = args[0].as_int()?;
    let removed = RAW_WINDOWS_FILES
        .lock()
        .unwrap_or_else(|error| error.into_inner())
        .1
        .remove(&fd);
    Ok(Value::Int(if removed.is_some() { 0 } else { -1 }))
}

#[cfg(not(any(unix, windows)))]
pub fn rt_close_fd(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime("rt_close_fd is unavailable on this host"))
}

/// Compute SHA256 hash of file by streaming in fixed-size chunks
pub fn rt_file_hash_sha256(args: &[Value]) -> Result<Value, CompileError> {
    use std::io::Read;
    let path = extract_path(args, 0)?;
    let mut file = match fs::File::open(&path) {
        Ok(file) => file,
        Err(_) => return Ok(Value::Nil),
    };
    let mut ctx = ring::digest::Context::new(&ring::digest::SHA256);
    let mut buf = [0u8; 65536];
    loop {
        match file.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => ctx.update(&buf[..n]),
            Err(_) => return Ok(Value::Nil),
        }
    }
    let digest = ctx.finish();
    let hex = digest
        .as_ref()
        .iter()
        .map(|byte| format!("{:02x}", byte))
        .collect::<String>();
    Ok(Value::text(hex))
}

// ============================================================================
// File Operations
// ============================================================================

/// Canonicalize path: realpath semantics (absolute, symlinks resolved, the
/// path must exist), `Value::Nil` on failure. This is the ONE cross-engine
/// contract shared with the native Rust runtime
/// (runtime/src/value/sffi/file_io/file_ops.rs) and the C runtime
/// (src/runtime/runtime_native.c). The former cwd-join fallback made this
/// lane the only one that never failed, so a missing path canonicalized to
/// a guess here and to nil natively.
pub fn rt_file_canonicalize(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    if path.is_empty() {
        return Ok(Value::Nil);
    }
    match fs::canonicalize(&path) {
        Ok(canonical) => Ok(Value::text(strip_verbatim_prefix(
            canonical.to_string_lossy().to_string(),
        ))),
        Err(_) => Ok(Value::Nil),
    }
}

/// Drop the Windows verbatim prefix (`\\?\C:\...` -> `C:\...`,
/// `\\?\UNC\srv\share` -> `\\srv\share`) that `fs::canonicalize` returns, so
/// the interpreter lane agrees with the runtime's `rt_path_absolute`
/// (`runtime/src/value/sffi/file_io/path.rs`) and a canonicalized path compares
/// equal to the same path produced by the cwd-join fallback. Backslash built
/// from its code point, as in that file.
#[cfg(windows)]
fn strip_verbatim_prefix(path: String) -> String {
    let sep = char::from(92u8);
    let verbatim: String = [sep, sep, '?', sep].iter().collect();
    let unc: String = format!("{}UNC{}", verbatim, sep);
    if let Some(rest) = path.strip_prefix(&unc) {
        let mut out = String::with_capacity(rest.len() + 2);
        out.push(sep);
        out.push(sep);
        out.push_str(rest);
        return out;
    }
    match path.strip_prefix(&verbatim) {
        Some(rest) => rest.to_string(),
        None => path,
    }
}

#[cfg(not(windows))]
fn strip_verbatim_prefix(path: String) -> String {
    path
}

#[cfg(test)]
mod canonicalize_tests {
    use super::*;

    /// A cwd failure must yield nil, never the relative input text.
    #[test]
    fn path_absolute_cwd_failure_is_none() {
        let got = absolute_against_cwd(Path::new("rel/child.spl"), || {
            Err(std::io::Error::new(std::io::ErrorKind::NotFound, "cwd gone"))
        });
        assert_eq!(got, None);
    }

    #[test]
    fn path_absolute_absolute_input_skips_cwd() {
        let abs = std::env::temp_dir().join("x.spl");
        let got = absolute_against_cwd(&abs, || panic!("cwd must not be read"));
        assert_eq!(got, Some(abs));
    }

    /// A missing path is made absolute against the cwd (matching
    /// runtime/src/value/sffi/file_io/path.rs); nil only when the cwd fails.
    #[test]
    fn path_absolute_of_missing_path_is_text_not_nil() {
        let got = rt_path_absolute(&[Value::text("no_such_dir_xyz/child.spl".to_string())])
            .expect("path_absolute call");
        let text = match got {
            Value::Str(s) => s.to_string(),
            other => panic!("rt_path_absolute returned {other:?} for a missing path"),
        };
        assert!(std::path::Path::new(&text).is_absolute(), "not absolute: {text}");
        assert!(text.ends_with("child.spl"), "lost leaf: {text}");
    }

    /// Canonicalizing an existing file must not leak the Windows `\\?\`
    /// verbatim prefix (the runtime lane strips it; the lanes must agree).
    #[test]
    fn canonicalize_returns_plain_absolute_path() {
        let dir = tempfile::tempdir().expect("temp dir");
        let file = dir.path().join("probe.spl");
        std::fs::write(&file, "x").expect("write probe");
        let got = rt_file_canonicalize(&[Value::text(file.to_string_lossy().to_string())])
            .expect("canonicalize call");
        let text = match got {
            Value::Str(s) => s.to_string(),
            other => panic!("expected text, got {}", other.type_name()),
        };
        let verbatim: String = [char::from(92u8), char::from(92u8), '?'].iter().collect();
        assert!(!text.starts_with(&verbatim), "verbatim prefix leaked: {}", text);
        assert!(std::path::Path::new(&text).is_absolute(), "not absolute: {}", text);
        assert!(text.ends_with("probe.spl"), "wrong target: {}", text);
    }

    /// Cross-engine contract (see runtime file_ops.rs
    /// `canonicalize_resolves_symlinks_and_fails_closed`): a symlink resolves
    /// to its target and a missing path is `Nil`, never a cwd-joined guess.
    #[test]
    fn canonicalize_resolves_symlinks_and_returns_nil_when_missing() {
        let dir = tempfile::tempdir().expect("temp dir");
        let real = dir.path().join("real.txt");
        std::fs::write(&real, "x").expect("write");
        let expected = strip_verbatim_prefix(
            std::fs::canonicalize(&real).expect("std canonicalize").to_string_lossy().to_string(),
        );

        #[cfg(unix)]
        {
            let link = dir.path().join("link.txt");
            std::os::unix::fs::symlink(&real, &link).expect("symlink");
            let got = rt_file_canonicalize(&[Value::text(link.to_string_lossy().to_string())])
                .expect("canonicalize call");
            match got {
                Value::Str(s) => assert_eq!(s.to_string(), expected),
                other => panic!("expected text, got {}", other.type_name()),
            }
        }

        let missing = dir.path().join("missing.txt");
        let got = rt_file_canonicalize(&[Value::text(missing.to_string_lossy().to_string())])
            .expect("canonicalize call");
        assert!(matches!(got, Value::Nil), "missing path must be Nil, got {}", got.type_name());

        let got = rt_file_canonicalize(&[Value::text(String::new())]).expect("canonicalize call");
        assert!(matches!(got, Value::Nil), "empty path must be Nil");
    }
}

/// Read file as text
///
/// Returns text on success and `Value::Nil` on failure, matching both native
/// C and Rust runtime providers. A valid empty file remains empty text; it is
/// never used as the failure sentinel.
pub fn rt_file_read_text(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    match fs::read_to_string(&path) {
        Ok(content) => {
            // Normalize CRLF → LF so indentation-sensitive parsing works on all platforms
            let content = if content.contains('\r') {
                content.replace('\r', "")
            } else {
                content
            };
            Ok(Value::text(content))
        }
        Err(_) => Ok(Value::Nil),
    }
}

/// `extern fn rt_fs_read_text(path: text) -> text?` (sffi/fs.spl).
///
/// Mirrors the C runtime (`runtime_native.c` `rt_fs_read_text`, which delegates
/// to `rt_file_read_text`): the whole file's BYTES become the text, unchanged,
/// and only a failed open/read yields nil. Unlike this module's
/// `rt_file_read_text` it does NOT strip `\r` and does NOT turn non-UTF-8
/// content into nil; invalid UTF-8 stays byte-exact as raw text
/// (`Value::text_from_bytes`), exactly what the C lane's
/// `rt_string_new(content, len)` returns. An empty file is "" (not nil).
pub fn rt_fs_read_text(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    match fs::read(&path) {
        Ok(bytes) => Ok(Value::text_from_bytes(bytes)),
        Err(_) => Ok(Value::Nil),
    }
}

fn open_regular_no_follow(path: &Path) -> Option<std::fs::File> {
    #[cfg(unix)]
    {
        let path = CString::new(path.as_os_str().as_bytes()).ok()?;
        // Reach same-handle admission even for a FIFO with no writer.
        let fd = unsafe { libc::open(path.as_ptr(), libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_NONBLOCK) };
        if fd < 0 {
            return None;
        }
        return Some(unsafe { std::fs::File::from_raw_fd(fd) });
    }
    #[cfg(windows)]
    {
        let mut options = OpenOptions::new();
        options.read(true).custom_flags(0x0020_0000); // FILE_FLAG_OPEN_REPARSE_POINT
        return options.open(path).ok();
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = path;
        None
    }
}

// Failure-arm codes for the interpreter twin of
// rt_file_read_regular_no_follow_bounded. Mirrors the runtime crate's
// READ_NF_* codes (runtime/src/value/sffi/file_io/file_ops.rs): the Simple
// caller reads the arm through rt_file_read_regular_no_follow_last_failure
// when the reader returns NIL, and a non-zero "never called" sentinel keeps
// the readout unambiguous (0 would mean the diagnostic extern itself is
// unresolved). Without this twin, the interpreted native-build worker dies at
// semantic time with "unknown extern function:
// rt_file_read_regular_no_follow_last_failure" the moment it typechecks
// src/lib/nogc_sync_mut/io/file_ops.spl (beta.10 windows-x86_64 leg).
thread_local! {
    static INTERP_READ_NF_LAST_FAILURE: std::cell::Cell<i64> =
        const { std::cell::Cell::new(INTERP_READ_NF_NEVER_CALLED) };
}

const INTERP_READ_NF_NEVER_CALLED: i64 = 77;
const INTERP_READ_NF_OK: i64 = 100;
const INTERP_READ_NF_BAD_ARGS: i64 = 2;
const INTERP_READ_NF_OPEN: i64 = 4;
const INTERP_READ_NF_METADATA: i64 = 5;
const INTERP_READ_NF_NOT_REGULAR: i64 = 6;
const INTERP_READ_NF_TOO_LARGE: i64 = 7;
const INTERP_READ_NF_REPARSE: i64 = 8;
const INTERP_READ_NF_READ: i64 = 9;
const INTERP_READ_NF_BAD_UTF8_CONTENT: i64 = 10;

fn interp_read_no_follow_fail(code: i64) -> Value {
    INTERP_READ_NF_LAST_FAILURE.with(|cell| cell.set(code));
    Value::Nil
}

/// Arm code recorded by the most recent interpreter bounded no-follow read.
pub fn rt_file_read_regular_no_follow_last_failure(
    _args: &[Value],
) -> Result<Value, CompileError> {
    Ok(Value::Int(
        INTERP_READ_NF_LAST_FAILURE.with(|cell| cell.get()),
    ))
}

/// Read one regular file from one no-follow handle with a hard byte bound.
pub fn rt_file_read_regular_no_follow_bounded(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let max_bytes = match args.get(1) {
        Some(Value::Int(value)) if *value >= 0 => *value,
        _ => return Ok(interp_read_no_follow_fail(INTERP_READ_NF_BAD_ARGS)),
    };
    let mut file = match open_regular_no_follow(Path::new(&path)) {
        Some(file) => file,
        None => return Ok(interp_read_no_follow_fail(INTERP_READ_NF_OPEN)),
    };
    let metadata = match file.metadata() {
        Ok(metadata) => metadata,
        Err(_) => return Ok(interp_read_no_follow_fail(INTERP_READ_NF_METADATA)),
    };
    if !metadata.is_file() {
        return Ok(interp_read_no_follow_fail(INTERP_READ_NF_NOT_REGULAR));
    }
    if metadata.len() > max_bytes as u64 {
        return Ok(interp_read_no_follow_fail(INTERP_READ_NF_TOO_LARGE));
    }
    #[cfg(windows)]
    if metadata.file_attributes() & 0x0000_0400 != 0 {
        return Ok(interp_read_no_follow_fail(INTERP_READ_NF_REPARSE));
    }
    let limit = match (max_bytes as u64).checked_add(1) {
        Some(limit) => limit,
        None => return Ok(interp_read_no_follow_fail(INTERP_READ_NF_TOO_LARGE)),
    };
    let mut bytes = Vec::new();
    let mut bounded = file.take(limit);
    if bounded.read_to_end(&mut bytes).is_err() || bytes.len() as i64 > max_bytes {
        return Ok(interp_read_no_follow_fail(INTERP_READ_NF_READ));
    }
    match String::from_utf8(bytes) {
        Ok(content) => {
            INTERP_READ_NF_LAST_FAILURE.with(|cell| cell.set(INTERP_READ_NF_OK));
            Ok(Value::text(content))
        }
        Err(_) => Ok(interp_read_no_follow_fail(INTERP_READ_NF_BAD_UTF8_CONTENT)),
    }
}

/// Decode a raw `(ptr, len)` argument pair (the low-level sffi tier,
/// `src/compiler/70.backend/sffi_minimal.spl`) into an owned UTF-8 string.
/// Rejects a null pointer, a negative length and invalid UTF-8 rather than
/// guessing.
pub(crate) fn raw_ptr_len_text(args: &[Value], index: usize, name: &str) -> Result<String, CompileError> {
    let ptr = match args.get(index) {
        Some(value) => value.as_int()?,
        None => return Err(CompileError::runtime(format!("{name} requires (ptr, len) arguments"))),
    };
    let len = match args.get(index + 1) {
        Some(value) => value.as_int()?,
        None => return Err(CompileError::runtime(format!("{name} requires (ptr, len) arguments"))),
    };
    // Paths and env names only: bound the slice so a forged length cannot
    // walk arbitrary memory. Callers are `@unsafe(capabilities: [ffi])`
    // sffi_minimal wrappers; the (ptr, len) liveness is their contract.
    const RAW_PTR_LEN_TEXT_MAX: i64 = 64 * 1024;
    if len < 0 || len > RAW_PTR_LEN_TEXT_MAX || (ptr == 0 && len != 0) {
        return Err(CompileError::runtime(format!(
            "{name} requires a nonnull pointer and a length in 0..={RAW_PTR_LEN_TEXT_MAX}"
        )));
    }
    if len == 0 {
        return Ok(String::new());
    }
    // SAFETY: the raw sffi tier's contract is that (ptr, len) names a live,
    // borrowed byte range for the duration of the call (same as the runtime's
    // own `rt_file_read_text(path_ptr, path_len)`).
    let bytes = unsafe { std::slice::from_raw_parts(ptr as *const u8, len as usize) };
    match std::str::from_utf8(bytes) {
        Ok(text) => Ok(text.to_string()),
        Err(_) => Err(CompileError::runtime(format!("{name}: argument is not valid UTF-8"))),
    }
}

/// `extern fn rt_file_read_text_raw(path_ptr: i64, path_len: i64) -> i64?`:
/// raw-ABI twin of [`rt_file_read_text`]; identical result for the same path.
pub fn rt_file_read_text_raw(args: &[Value]) -> Result<Value, CompileError> {
    let path = raw_ptr_len_text(args, 0, "rt_file_read_text_raw")?;
    rt_file_read_text(&[Value::text(path)])
}

/// `extern fn rt_file_read_regular_no_follow_bounded_raw(path_ptr, path_len, max_bytes) -> i64?`:
/// raw-ABI twin of [`rt_file_read_regular_no_follow_bounded`].
pub fn rt_file_read_regular_no_follow_bounded_raw(args: &[Value]) -> Result<Value, CompileError> {
    let path = raw_ptr_len_text(args, 0, "rt_file_read_regular_no_follow_bounded_raw")?;
    let max_bytes = args.get(2).cloned().unwrap_or(Value::Nil);
    rt_file_read_regular_no_follow_bounded(&[Value::text(path), max_bytes])
}

/// Byte-array sibling of `rt_file_read_regular_no_follow_bounded` for binary
/// payloads (images, archives). Identical admission arms and bound; the
/// content is returned as a `[u8]` value instead of being UTF-8 decoded,
/// which the text form must reject.
pub fn rt_file_read_regular_no_follow_bounded_bytes(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let max_bytes = match args.get(1) {
        Some(Value::Int(value)) if *value >= 0 => *value,
        _ => return Ok(interp_read_no_follow_fail(INTERP_READ_NF_BAD_ARGS)),
    };
    let mut file = match open_regular_no_follow(Path::new(&path)) {
        Some(file) => file,
        None => return Ok(interp_read_no_follow_fail(INTERP_READ_NF_OPEN)),
    };
    let metadata = match file.metadata() {
        Ok(metadata) => metadata,
        Err(_) => return Ok(interp_read_no_follow_fail(INTERP_READ_NF_METADATA)),
    };
    if !metadata.is_file() {
        return Ok(interp_read_no_follow_fail(INTERP_READ_NF_NOT_REGULAR));
    }
    if metadata.len() > max_bytes as u64 {
        return Ok(interp_read_no_follow_fail(INTERP_READ_NF_TOO_LARGE));
    }
    #[cfg(windows)]
    if metadata.file_attributes() & 0x0000_0400 != 0 {
        return Ok(interp_read_no_follow_fail(INTERP_READ_NF_REPARSE));
    }
    let limit = match (max_bytes as u64).checked_add(1) {
        Some(limit) => limit,
        None => return Ok(interp_read_no_follow_fail(INTERP_READ_NF_TOO_LARGE)),
    };
    let mut bytes = Vec::new();
    let mut bounded = file.take(limit);
    if bounded.read_to_end(&mut bytes).is_err() || bytes.len() as i64 > max_bytes {
        return Ok(interp_read_no_follow_fail(INTERP_READ_NF_READ));
    }
    INTERP_READ_NF_LAST_FAILURE.with(|cell| cell.set(INTERP_READ_NF_OK));
    Ok(Value::byte_array(bytes))
}

/// Read file through the mmap-named API.
///
/// The interpreter does not expose raw mapped memory, so it preserves the
/// Simple-level API contract by returning the file text directly. Native
/// codegen links this symbol to the runtime mmap implementation.
pub fn rt_file_mmap_read_text(args: &[Value]) -> Result<Value, CompileError> {
    rt_file_read_text(args)
}

/// Write text to file
pub fn rt_file_write_text(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let content = extract_content(args, 1)?;
    match fs::write(&path, &content) {
        Ok(_) => Ok(Value::Bool(true)),
        Err(_) => Ok(Value::Bool(false)),
    }
}

/// Synchronize file contents and metadata with durable storage.
pub fn rt_file_fsync(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    // Windows: FlushFileBuffers needs write access (and BACKUP_SEMANTICS for
    // directories), so delegate to the runtime's CreateFileW-based twin.
    #[cfg(windows)]
    {
        let bytes = path.as_bytes();
        return Ok(Value::Bool(unsafe {
            simple_runtime::value::rt_file_fsync(bytes.as_ptr(), bytes.len() as u64)
        }));
    }
    #[cfg(not(windows))]
    match OpenOptions::new().read(true).open(&path) {
        Ok(file) => Ok(Value::Bool(file.sync_all().is_ok())),
        Err(_) => Ok(Value::Bool(false)),
    }
}

/// Interpreter fallback for the runtime cached fsync entrypoint.
pub fn rt_file_fsync_cached(args: &[Value]) -> Result<Value, CompileError> {
    rt_file_fsync(args)
}

/// `rt_dir_sync(path) -> bool`: make directory-entry changes durable.
/// Unix: open the directory and fsync it. Windows/NTFS has no portable
/// directory fsync and journals metadata, so report whether `path` is an
/// existing directory. Missing path or non-directory is false.
pub fn rt_dir_sync(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    #[cfg(windows)]
    {
        return Ok(Value::Bool(std::path::Path::new(&path).is_dir()));
    }
    #[cfg(not(windows))]
    {
        if !std::path::Path::new(&path).is_dir() {
            return Ok(Value::Bool(false));
        }
        Ok(Value::Bool(
            std::fs::File::open(&path).and_then(|dir| dir.sync_all()).is_ok(),
        ))
    }
}

/// `rt_file_read_under_root_bytes(root, rel, max_bytes) -> [u8]?`: read `rel`
/// under the trusted `root`, refusing a link at every component at open time
/// (todo 479). Shares the runtime crate's implementation; failure arm is
/// recorded for `rt_file_read_regular_no_follow_last_failure`.
pub fn rt_file_read_under_root_bytes(args: &[Value]) -> Result<Value, CompileError> {
    let root = extract_path(args, 0)?;
    let rel = extract_path(args, 1)?;
    let max_bytes = match args.get(2) {
        Some(Value::Int(value)) if *value >= 0 => *value,
        _ => return Ok(interp_read_no_follow_fail(INTERP_READ_NF_BAD_ARGS)),
    };
    match simple_runtime::value::sffi::file_io::under_root::read_under_root(&root, &rel, max_bytes) {
        Ok(bytes) => {
            INTERP_READ_NF_LAST_FAILURE.with(|cell| cell.set(INTERP_READ_NF_OK));
            Ok(Value::byte_array(bytes))
        }
        Err(code) => Ok(interp_read_no_follow_fail(code)),
    }
}

/// `rt_dir_is_root_owned_no_follow_tagged_v1(path) -> i64`
pub fn rt_dir_is_root_owned_no_follow_tagged_v1(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    Ok(Value::Int(
        if simple_runtime::value::sffi::file_io::under_root::dir_is_root_owned_no_follow(&path) {
            1
        } else {
            0
        },
    ))
}

/// `rt_file_read_root_owned_no_follow_bounded_tagged_v1(path, max_bytes) -> [u8]?`
pub fn rt_file_read_root_owned_no_follow_bounded_tagged_v1(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let max_bytes = match args.get(1) {
        Some(Value::Int(value)) if *value >= 0 => *value,
        _ => return Ok(interp_read_no_follow_fail(INTERP_READ_NF_BAD_ARGS)),
    };
    match simple_runtime::value::sffi::file_io::under_root::read_root_owned_no_follow(&path, max_bytes) {
        Ok(bytes) => {
            INTERP_READ_NF_LAST_FAILURE.with(|cell| cell.set(INTERP_READ_NF_OK));
            Ok(Value::byte_array(bytes))
        }
        Err(code) => Ok(interp_read_no_follow_fail(code)),
    }
}

/// `rt_file_write_under_root_bytes(root, rel, data) -> bool` (todo 479).
pub fn rt_file_write_under_root_bytes(args: &[Value]) -> Result<Value, CompileError> {
    let root = extract_path(args, 0)?;
    let rel = extract_path(args, 1)?;
    let bytes: Vec<u8> = if let Some(view) = args.get(2).and_then(Value::byte_array_view) {
        view.to_vec()
    } else {
        let items: Vec<Value> = match args.get(2) {
            Some(Value::Array(items)) => items.iter().cloned().collect(),
            Some(Value::FrozenArray(items)) => items.iter().cloned().collect(),
            _ => return Ok(Value::Bool(false)),
        };
        let mut out = Vec::with_capacity(items.len());
        for item in items.iter() {
            match item {
                Value::Int(value) => out.push(*value as u8),
                Value::UInt { value, .. } => out.push(*value as u8),
                _ => return Ok(Value::Bool(false)),
            }
        }
        out
    };
    Ok(Value::Bool(simple_runtime::value::sffi::file_io::under_root::write_under_root(&root, &rel, &bytes)))
}

/// CRC32 checksum of a text string. Returns the checksum as i64.
pub fn rt_crc32_text(args: &[Value]) -> Result<Value, CompileError> {
    let text = extract_content(args, 0)?;
    let mut crc: u32 = 0xFFFFFFFF;
    for &b in text.as_bytes() {
        crc ^= b as u32;
        for _ in 0..8 {
            crc = (crc >> 1) ^ (0xEDB88320 & (0u32.wrapping_sub(crc & 1)));
        }
    }
    Ok(Value::Int((crc ^ 0xFFFFFFFF) as i64))
}

/// Atomically create a file (O_EXCL semantics). Returns false if the file already exists.
pub fn rt_file_create_excl(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let content = extract_content(args, 1)?;
    match OpenOptions::new()
        .write(true)
        .create_new(true) // O_CREAT | O_EXCL
        .open(&path)
    {
        Ok(mut file) => {
            let ok = file.write_all(content.as_bytes()).is_ok();
            Ok(Value::Bool(ok))
        }
        Err(_) => Ok(Value::Bool(false)),
    }
}

pub fn rt_mem_snapshot_open(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let target = Path::new(&path);
    if target.as_os_str().is_empty() {
        return Ok(Value::Int(-1));
    }
    #[cfg(not(unix))]
    {
        let _ = target;
        return Ok(Value::Int(-1));
    }
    #[cfg(unix)]
    {
        let file = {
            let parent = match target.parent() {
                Some(value) => value,
                None => Path::new("."),
            };
            let root = CString::new(if target.is_absolute() { "/" } else { "." }).expect("fixed path");
            let mut parent_fd =
                unsafe { libc::open(root.as_ptr(), libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC) };
            if parent_fd < 0 {
                return Ok(Value::Int(-1));
            }
            for component in parent.components() {
                use std::path::Component;
                let name = match component {
                    Component::RootDir | Component::CurDir => continue,
                    Component::Normal(value) => value,
                    Component::ParentDir | Component::Prefix(_) => {
                        unsafe { libc::close(parent_fd) };
                        return Ok(Value::Int(-1));
                    }
                };
                let name = match CString::new(name.as_bytes()) {
                    Ok(value) => value,
                    Err(_) => {
                        unsafe { libc::close(parent_fd) };
                        return Ok(Value::Int(-1));
                    }
                };
                let next = unsafe {
                    libc::openat(
                        parent_fd,
                        name.as_ptr(),
                        libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                    )
                };
                unsafe { libc::close(parent_fd) };
                if next < 0 {
                    return Ok(Value::Int(-1));
                }
                parent_fd = next;
            }
            let leaf = match target.file_name().and_then(|name| CString::new(name.as_bytes()).ok()) {
                Some(value) => value,
                None => {
                    unsafe { libc::close(parent_fd) };
                    return Ok(Value::Int(-1));
                }
            };
            let fd = unsafe {
                libc::openat(
                    parent_fd,
                    leaf.as_ptr(),
                    libc::O_WRONLY | libc::O_APPEND | libc::O_CREAT | libc::O_EXCL | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                    0o600,
                )
            };
            let open_err = if fd < 0 { Some(std::io::Error::last_os_error()) } else { None };
            unsafe { libc::close(parent_fd) };
            if fd < 0 {
                return Ok(Value::Int(
                    if open_err.as_ref().is_some_and(|e| e.kind() == std::io::ErrorKind::AlreadyExists) {
                        -2
                    } else {
                        -1
                    },
                ));
            }
            unsafe { std::fs::File::from_raw_fd(fd) }
        };
        if !file.metadata().map(|m| m.is_file()).unwrap_or(false) {
            return Ok(Value::Int(-1));
        }
        let mut files = MEM_SNAPSHOT_FILES.lock().expect("memory snapshot lock");
        let handle = files.0;
        files.0 += 1;
        files.1.insert(handle, file);
        Ok(Value::Int(handle))
    }
}

fn snapshot_int(args: &[Value], index: usize) -> Option<i64> {
    match args.get(index) {
        Some(Value::Int(value)) => Some(*value),
        _ => None,
    }
}

fn snapshot_token(value: &str) -> String {
    let mut out = String::with_capacity(value.len());
    for byte in value.bytes() {
        match byte {
            b'%' | b' ' | b'=' | b'\n' | b'\r' => out.push_str(&format!("%{byte:02X}")),
            _ => out.push(byte as char),
        }
    }
    out
}

/// Return current resident memory in KiB, or -1 when host status is unavailable.
pub fn rt_process_rss_kib(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(simple_runtime::mem_snapshot::rt_process_rss_kib()))
}

/// Return peak resident memory in KiB, or -1 when host status is unavailable.
pub fn rt_process_hwm_kib(_args: &[Value]) -> Result<Value, CompileError> {
    // Delegate to the runtime twin: it covers Linux /proc, macOS/FreeBSD
    // getrusage and Windows, where /proc/self/status alone returned -1.
    Ok(Value::Int(simple_runtime::mem_snapshot::rt_process_hwm_kib()))
}

/// Peak RSS in KiB of the child reaped by the most recent bounded/timeout
/// process run on this thread, or -1 when it was not measured.
pub fn rt_process_last_child_peak_rss_kib(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(simple_runtime::child_peak_rss::rt_process_last_child_peak_rss_kib()))
}

/// Peak commit KiB (Windows PeakPagefileUsage) of the same child, or -1 when
/// it was not measured (always -1 on unix).
pub fn rt_process_last_child_peak_commit_kib(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(simple_runtime::child_peak_rss::rt_process_last_child_peak_commit_kib()))
}

/// User+system CPU ms of the same child, or -1 when it was not measured.
pub fn rt_process_last_child_cpu_ms(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(simple_runtime::child_peak_rss::rt_process_last_child_cpu_ms()))
}

fn snapshot_monotonic_ms() -> i64 {
    #[cfg(unix)]
    unsafe {
        let mut value: libc::timespec = std::mem::zeroed();
        if libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut value) == 0 {
            return value.tv_sec.saturating_mul(1000) + value.tv_nsec.saturating_div(1_000_000);
        }
    }
    -1
}

pub fn rt_mem_snapshot_record(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 17 {
        return Ok(Value::Bool(false));
    }
    let handle = match snapshot_int(args, 0) {
        Some(v) => v,
        None => return Ok(Value::Bool(false)),
    };
    let seq = match snapshot_int(args, 1) {
        Some(v) => v,
        None => return Ok(Value::Bool(false)),
    };
    let event = snapshot_token(&extract_content(args, 2)?);
    let phase = snapshot_token(&extract_content(args, 3)?);
    let source_index = match snapshot_int(args, 4) {
        Some(v) => v,
        None => return Ok(Value::Bool(false)),
    };
    let path = snapshot_token(&extract_content(args, 5)?);
    let mut counts = [0i64; 11];
    for (slot, arg_index) in (6usize..17).enumerate() {
        counts[slot] = match snapshot_int(args, arg_index) {
            Some(v) => v,
            None => return Ok(Value::Bool(false)),
        };
    }
    let heap_live = simple_runtime::value::heap::rt_heap_live_bytes();
    let heap_peak = simple_runtime::value::heap::rt_heap_peak_bytes();
    let run_id = snapshot_token(&std::env::var("SIMPLE_EVIDENCE_RUN_ID").unwrap_or_else(|_| "none".to_string()));
    let line = format!("schema=simple.compiler.mem_snapshot.v1 run_id={run_id} seq={seq} pid={} monotonic_ms={} event={event} phase={phase} source_index={source_index} source_path_kind={} source_path={} retained_modules={} validation_keys={} validation_values={} shared_traits={} hir_names={} hir_symbols={} hir_functions={} hir_constants={} hir_enums={} hir_structs={} hir_classes={} heap_live_bytes={heap_live} heap_peak_bytes={heap_peak} rss_kib={} hwm_kib={}\n",
        std::process::id(), snapshot_monotonic_ms(),
        if path.is_empty() { "none" } else { "recorded" }, if path.is_empty() { "-" } else { &path },
        counts[0], counts[1], counts[2], counts[3], counts[4], counts[5], counts[6], counts[7], counts[8], counts[9], counts[10],
        simple_runtime::mem_snapshot::rt_process_rss_kib(), simple_runtime::mem_snapshot::rt_process_hwm_kib());
    let mut files = MEM_SNAPSHOT_FILES.lock().expect("memory snapshot lock");
    let ok = files
        .1
        .get_mut(&handle)
        .map(|file| file.write_all(line.as_bytes()).is_ok() && file.sync_all().is_ok())
        .unwrap_or(false);
    Ok(Value::Bool(ok))
}

/// Binary-safe append of one `[u8]` record to a claimed sink handle. Same
/// contract as the native `rt_mem_trace_append_array`: a non-integer element
/// fails the call, records are 1..=4096 bytes, written through (no fsync).
/// The handle must be one claimed by `rt_mem_snapshot_open` (table-gated).
pub fn rt_mem_trace_append_array(args: &[Value]) -> Result<Value, CompileError> {
    let handle = match snapshot_int(args, 0) {
        Some(v) => v,
        None => return Ok(Value::Bool(false)),
    };
    let bytes: Vec<u8> = if let Some(view) = args.get(1).and_then(Value::byte_array_view) {
        view.to_vec()
    } else {
        match args.get(1) {
            Some(Value::Array(arr)) | Some(Value::FrozenArray(arr)) => {
                let mut out = Vec::with_capacity(arr.len());
                for v in arr.iter() {
                    match v {
                        Value::Int(i) => out.push(*i as u8),
                        Value::UInt { value, .. } => out.push(*value as u8),
                        _ => return Ok(Value::Bool(false)),
                    }
                }
                out
            }
            _ => return Ok(Value::Bool(false)),
        }
    };
    if bytes.is_empty() || bytes.len() > 4096 {
        return Ok(Value::Bool(false));
    }
    let mut files = MEM_SNAPSHOT_FILES.lock().expect("memory snapshot lock");
    let ok = files
        .1
        .get_mut(&handle)
        .map(|file| file.write_all(&bytes).is_ok())
        .unwrap_or(false);
    Ok(Value::Bool(ok))
}

pub fn rt_mem_snapshot_close(args: &[Value]) -> Result<Value, CompileError> {
    let handle = match snapshot_int(args, 0) {
        Some(v) => v,
        None => return Ok(Value::Bool(false)),
    };
    let mut files = MEM_SNAPSHOT_FILES.lock().expect("memory snapshot lock");
    Ok(Value::Bool(files.1.remove(&handle).is_some()))
}

/// Write text at an absolute byte offset without rewriting the full file.
pub fn rt_file_write_text_at(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let offset = match args.get(1) {
        Some(Value::Int(n)) if *n >= 0 => *n as u64,
        _ => return Ok(Value::Int(-1)),
    };
    let content = extract_content(args, 2)?;
    let mut file = match OpenOptions::new().create(true).write(true).truncate(false).open(&path) {
        Ok(file) => file,
        Err(_) => return Ok(Value::Int(-1)),
    };
    if file.seek(SeekFrom::Start(offset)).is_err() {
        return Ok(Value::Int(-1));
    }
    match file.write_all(content.as_bytes()) {
        Ok(_) => Ok(Value::Int(content.len() as i64)),
        Err(_) => Ok(Value::Int(-1)),
    }
}

/// Read text at an absolute byte offset without reading the full file.
/// Read up to `size` bytes at `offset`. `size` is a caller cap, not the expected
/// length (SCV inventory passes 1 GiB per source file): allocate only what the
/// file still holds. Zero-filling the cap per call made the seed spend ~93% of
/// cold inventory in Vec::extend_with (single core, 40+ min). Interpreter twin
/// of the clamp in runtime file_ops.rs rt_file_read_text_at_checked.
fn read_at_capped(file: &mut fs::File, offset: u64, size: usize) -> Option<Vec<u8>> {
    let remaining = file.metadata().ok().filter(|m| m.is_file()).map(|m| m.len().saturating_sub(offset));
    let cap = match remaining {
        Some(r) => usize::try_from(r).map_or(size, |r| size.min(r)),
        None => size.min(1 << 20),
    };
    let mut buf = Vec::new();
    buf.try_reserve_exact(cap).ok()?;
    file.take(size as u64).read_to_end(&mut buf).ok()?;
    Some(buf)
}

pub fn rt_file_read_text_at(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let offset = match args.get(1) {
        Some(Value::Int(n)) if *n >= 0 => *n as u64,
        _ => return Ok(Value::text(String::new())),
    };
    let size = match args.get(2) {
        Some(Value::Int(n)) if *n >= 0 => *n as usize,
        _ => return Ok(Value::text(String::new())),
    };
    let mut file = match OpenOptions::new().read(true).open(&path) {
        Ok(file) => file,
        Err(_) => return Ok(Value::text(String::new())),
    };
    if file.seek(SeekFrom::Start(offset)).is_err() {
        return Ok(Value::text(String::new()));
    }
    match read_at_capped(&mut file, offset, size) {
        Some(buf) => Ok(Value::text(String::from_utf8_lossy(&buf).to_string())),
        None => Ok(Value::text(String::new())),
    }
}

/// Checked offset read: `nil` denotes failure while an allocated empty text is
/// a valid zero-byte/EOF result.
pub fn rt_file_read_text_at_checked(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let offset = match args.get(1) {
        Some(Value::Int(n)) if *n >= 0 => *n as u64,
        _ => return Ok(Value::Nil),
    };
    let size = match args.get(2) {
        Some(Value::Int(n)) if *n >= 0 => usize::try_from(*n).ok(),
        _ => None,
    };
    let Some(size) = size else {
        return Ok(Value::Nil);
    };
    let mut file = match OpenOptions::new().read(true).open(&path) {
        Ok(file) => file,
        Err(_) => return Ok(Value::Nil),
    };
    if file.seek(SeekFrom::Start(offset)).is_err() {
        return Ok(Value::Nil);
    }
    match read_at_capped(&mut file, offset, size) {
        Some(buf) => Ok(Value::text(String::from_utf8_lossy(&buf).to_string())),
        None => Ok(Value::Nil),
    }
}

fn atomic_write_parent(path: &Path) -> &Path {
    path.parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."))
}

// Failure steps go to the runtime crate's thread-local record, the same cell
// the compiled lanes write, so `rt_file_atomic_write_last_error` answers for
// whichever lane performed the write.
use simple_runtime::value::sffi::file_io::file_ops as atomic_record;

fn atomic_write_fail(step: i64, error: &std::io::Error) -> bool {
    atomic_record::atomic_write_record_io_failure(step, error);
    false
}

fn atomic_write_content_refused() -> bool {
    atomic_record::atomic_write_record_failure(atomic_record::ATOMIC_WRITE_STEP_CONTENT_CONTRACT,
        atomic_record::ATOMIC_WRITE_DOMAIN_CONTRACT, 0);
    false
}

fn atomic_write_file(path: &Path, content: &[u8]) -> bool {
    atomic_record::atomic_write_clear_last_error();
    let parent = atomic_write_parent(path);
    if let Err(error) = fs::create_dir_all(parent) {
        return atomic_write_fail(atomic_record::ATOMIC_WRITE_STEP_PARENT_CREATE, &error);
    }
    let permissions = fs::metadata(path).ok().map(|metadata| metadata.permissions());
    static SEQUENCE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let mut temp_name = path.as_os_str().to_os_string();
    temp_name.push(format!(
        ".tmp.{}.{}",
        std::process::id(),
        SEQUENCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    let temp_path = std::path::PathBuf::from(temp_name);
    // Not tempfile::NamedTempFile: its 0600 would reach new files. create_new
    // uses 0666 & ~umask, matching file_write and the native runtimes.
    let mut temp = match fs::OpenOptions::new().write(true).create_new(true).open(&temp_path) {
        Ok(temp) => temp,
        Err(error) => return atomic_write_fail(atomic_record::ATOMIC_WRITE_STEP_TEMP_OPEN, &error),
    };
    let mut staged = temp.write_all(content).map_err(|e| (atomic_record::ATOMIC_WRITE_STEP_WRITE, e));
    if let (Ok(()), Some(permissions)) = (&staged, permissions) {
        staged = temp
            .set_permissions(permissions)
            .map_err(|e| (atomic_record::ATOMIC_WRITE_STEP_PRESERVE_MODE, e));
    }
    if staged.is_ok() {
        staged = temp.sync_all().map_err(|e| (atomic_record::ATOMIC_WRITE_STEP_COMMIT, e));
    }
    drop(temp);
    if staged.is_ok() {
        staged = fs::rename(&temp_path, path).map_err(|e| (atomic_record::ATOMIC_WRITE_STEP_RENAME, e));
    }
    match staged {
        Ok(()) => true,
        Err((step, error)) => {
            let _ = fs::remove_file(&temp_path);
            atomic_write_fail(step, &error)
        }
    }
}

/// Packed failure word of this thread's most recent atomic write (any lane);
/// 0 after a success. Layout: domain << 40 | step << 32 | errno.
pub fn rt_file_atomic_write_last_error(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(atomic_record::rt_file_atomic_write_last_error()))
}

/// Atomically write text to a file through a same-directory unique temp file.
pub fn rt_file_atomic_write(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let content = extract_content(args, 1)?;
    Ok(Value::Bool(atomic_write_file(Path::new(&path), content.as_bytes())))
}

/// Atomically write bytes to a file; same provider as `rt_file_atomic_write`.
pub fn rt_file_atomic_write_bytes(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    if let Some(bytes) = args.get(1).and_then(Value::byte_array_view) {
        return Ok(Value::Bool(atomic_write_file(Path::new(&path), bytes)));
    }
    let items: Vec<Value> = match args.get(1) {
        Some(Value::Array(items)) => items.iter().cloned().collect(),
        Some(Value::FrozenArray(items)) => items.iter().cloned().collect(),
        _ => return Ok(Value::Bool(atomic_write_content_refused())),
    };
    let mut bytes = Vec::with_capacity(items.len());
    for item in items.iter() {
        match item {
            Value::Int(value) => bytes.push(*value as u8),
            Value::UInt { value, .. } => bytes.push(*value as u8),
            _ => return Ok(Value::Bool(atomic_write_content_refused())),
        }
    }
    Ok(Value::Bool(atomic_write_file(Path::new(&path), &bytes)))
}

/// Atomically write text to a file with an EXPLICIT permission mode.
///
/// This is the write path for secret-bearing files (credential keys, tokens,
/// session state). It exists because every other writer in this module creates
/// the file permissively and only then narrows it:
///
///   - `rt_file_write_text` uses `fs::write`, i.e. 0666 & ~umask (usually 0644),
///   - the native runtime's writer uses `open(..., 0644)`,
///   - `rt_file_atomic_write` COPIES THE EXISTING TARGET'S MODE onto the temp,
///     so re-writing a secret into an already-0644 file keeps it 0644.
///
/// In all three the file is world/group-readable for a window before any
/// `chmod` lands, and any process that opens it in that window keeps its
/// descriptor. Here the mode is applied to the temp file BEFORE it is written
/// and before it is renamed into place, and `tempfile` creates that temp at
/// 0600 to begin with, so the target is never observable at a wider mode — not
/// even momentarily.
///
/// Note this REPLACES the metadata-copy that `atomic_write_file` performs; the
/// caller's mode is authoritative, otherwise an existing permissive file would
/// silently defeat the request.
///
/// Args: (path, content, mode). Mode is the usual octal permission bits, e.g.
/// 0o600. Returns false on any failure, leaving the original file untouched.
pub fn rt_file_atomic_write_mode(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let content = extract_content(args, 1)?;
    let mode = match args.get(2) {
        Some(Value::Int(n)) if *n >= 0 => *n as u32,
        _ => {
            return Err(CompileError::runtime(
                "rt_file_atomic_write_mode: mode must be a non-negative integer",
            ))
        }
    };
    Ok(Value::Bool(atomic_write_file_mode(
        Path::new(&path),
        content.as_bytes(),
        mode,
    )))
}

/// Atomic write with the caller's mode forced onto the temp before it lands.
fn atomic_write_file_mode(path: &Path, content: &[u8], mode: u32) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;

        use atomic_record::{
            ATOMIC_WRITE_STEP_COMMIT, ATOMIC_WRITE_STEP_PARENT_CREATE, ATOMIC_WRITE_STEP_RENAME,
            ATOMIC_WRITE_STEP_SET_MODE, ATOMIC_WRITE_STEP_TEMP_OPEN, ATOMIC_WRITE_STEP_WRITE,
        };

        atomic_record::atomic_write_clear_last_error();
        let parent = atomic_write_parent(path);
        if let Err(error) = fs::create_dir_all(parent) {
            return atomic_write_fail(ATOMIC_WRITE_STEP_PARENT_CREATE, &error);
        }
        // tempfile wraps open errors with path context, so the errno may be
        // absent here; the record then reads provider/0 for temp-open.
        let mut temp = match tempfile::NamedTempFile::new_in(parent) {
            Ok(temp) => temp,
            Err(error) => return atomic_write_fail(ATOMIC_WRITE_STEP_TEMP_OPEN, &error),
        };
        // Narrow BEFORE the secret bytes are written, so the content never
        // exists on disk under a wider mode even transiently.
        if let Err(error) = temp.as_file().set_permissions(fs::Permissions::from_mode(mode)) {
            return atomic_write_fail(ATOMIC_WRITE_STEP_SET_MODE, &error);
        }
        if let Err(error) = temp.write_all(content) {
            return atomic_write_fail(ATOMIC_WRITE_STEP_WRITE, &error);
        }
        if let Err(error) = temp.as_file().sync_all() {
            return atomic_write_fail(ATOMIC_WRITE_STEP_COMMIT, &error);
        }
        match temp.persist(path) {
            Ok(_) => true,
            Err(error) => atomic_write_fail(ATOMIC_WRITE_STEP_RENAME, &error.error),
        }
    }
    #[cfg(windows)]
    {
        // Owner-only request: the runtime provider creates the staging file with a
        // protected current-user DACL BEFORE any byte is written, then renames.
        if mode & 0o077 == 0 {
            extern "C" {
                fn rt_hosted_fs_private_atomic_write_utf8(
                    path: *const u8,
                    path_len: u64,
                    content: *const u8,
                    content_len: u64,
                    mode: i32,
                ) -> i32;
            }
            let Some(path_str) = path.to_str() else { return false };
            if fs::create_dir_all(atomic_write_parent(path)).is_err() {
                return false;
            }
            return unsafe {
                rt_hosted_fs_private_atomic_write_utf8(
                    path_str.as_ptr(),
                    path_str.len() as u64,
                    content.as_ptr(),
                    content.len() as u64,
                    mode as i32,
                ) != 0
            };
        }
        atomic_write_file(path, content)
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = mode;
        atomic_write_file(path, content)
    }
}

/// Read a file's permission mode. Returns the octal permission bits (e.g. 384
/// for 0o600), or -1 if the file cannot be stat'd.
///
/// Added because the runtime exposed NO mode-read primitive at all, which meant
/// a spec could only ever trust `chmod`'s own return value and could not assert
/// what actually landed on disk. `rt_file_stat_readonly` is not a substitute --
/// it collapses the whole mode to one bool and cannot distinguish 0600 from
/// 0644, which is exactly the distinction that matters for a secret.
pub fn rt_file_mode(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        match fs::metadata(&path) {
            Ok(metadata) => Ok(Value::Int((metadata.permissions().mode() & 0o7777) as i64)),
            Err(_) => Ok(Value::Int(-1)),
        }
    }
    #[cfg(not(unix))]
    {
        match fs::metadata(&path) {
            Ok(metadata) => Ok(Value::Int(if metadata.permissions().readonly() {
                0o444
            } else {
                0o644
            })),
            Err(_) => Ok(Value::Int(-1)),
        }
    }
}

/// Copy file
pub fn rt_file_copy(args: &[Value]) -> Result<Value, CompileError> {
    let src = extract_path(args, 0)?;
    let dest = extract_path(args, 1)?;
    match fs::copy(&src, &dest) {
        Ok(_) => Ok(Value::Bool(true)),
        Err(_) => Ok(Value::Bool(false)),
    }
}

/// Remove file
pub fn rt_file_remove(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    match fs::remove_file(&path) {
        Ok(_) => Ok(Value::Bool(true)),
        Err(_) => Ok(Value::Bool(false)),
    }
}

/// Rename file
pub fn rt_file_rename(args: &[Value]) -> Result<Value, CompileError> {
    let from = extract_path(args, 0)?;
    let to = extract_path(args, 1)?;
    // Windows: delegate to the runtime twin (atomic replace of an existing
    // file destination, long-path aware), matching POSIX rename(2).
    #[cfg(windows)]
    {
        return Ok(Value::Bool(unsafe {
            simple_runtime::value::rt_file_rename(
                from.as_ptr(),
                from.len() as u64,
                to.as_ptr(),
                to.len() as u64,
            )
        }));
    }
    #[cfg(not(windows))]
    match fs::rename(&from, &to) {
        Ok(_) => Ok(Value::Bool(true)),
        Err(_) => Ok(Value::Bool(false)),
    }
}

/// Read file as lines.
///
/// Returns a bare packed `Value::ByteArray` on success and `Value::Nil` on failure --
/// NOT an `Option::Some`/`None`-wrapped enum. Every real `.spl` call site
/// (`src/compiler_rust/lib/std/src/infra/file_io.spl`,
/// `src/lib/nogc_sync_mut/ffi/io.spl`, `src/lib/nogc_sync_mut/sffi/io.spl`)
/// declares this extern as returning a plain `[text]`/`List<text>` and
/// consumes the result directly, with no caller pattern-matching
/// `Some(...)`/`None` on it. This is the identical make_some/make_none
/// latent bug already fixed for the sibling `rt_file_read_bytes`
/// (commit fec74762272 / doc
/// native_build_fresh_seed_optionwrap_landmine_2026-07-18.md, which flagged
/// this exact function as "worth the same audit if it ever surfaces") -- see
/// doc/08_tracking/bug/rt_file_read_lines_current_dir_optionwrap_2026-07-18.md.
pub fn rt_file_read_lines(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    match fs::read_to_string(&path) {
        Ok(content) => {
            let lines: Vec<Value> = content.lines().map(|l| Value::text(l.to_string())).collect();
            Ok(Value::array(lines))
        }
        Err(_) => Ok(Value::Nil),
    }
}

/// Append text to file
pub fn rt_file_append_text(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let content = extract_content(args, 1)?;
    match OpenOptions::new().create(true).append(true).open(&path) {
        Ok(mut file) => match file.write_all(content.as_bytes()) {
            Ok(_) => Ok(Value::Bool(true)),
            Err(_) => Ok(Value::Bool(false)),
        },
        Err(_) => Ok(Value::Bool(false)),
    }
}

/// Read file as bytes.
///
/// Returns a bare `Value::Array` on success and `Value::Nil` on failure --
/// NOT an `Option::Some`/`None`-wrapped enum. Most `.spl` callers declare
/// this extern as returning a plain (non-optional) `[u8]` and consume the
/// result directly (e.g. `src/compiler/70.backend/backend/
/// llvm_backend_tools.spl`, `src/app/office/pptx_export.spl`) -- an
/// `Option`-wrapped return left those call sites holding a boxed enum where
/// a raw array was expected (see bug doc
/// native_build_fresh_seed_optionwrap_landmine_2026-07-18.md). This mirrors
/// the fix already applied to the sibling `rt_string_bytes_fn` (bug
/// seed_flat_registry_len_i64_2026-07-17): a handful of `.spl` files declare
/// this as `[u8]?` and consume it via `match ...: Some(value): ... nil: ...`
/// (e.g. `src/lib/nogc_sync_mut/sfm/container.spl`) -- those call sites will
/// no longer match the `Some(value)` arm against a bare array; `nil:` still
/// matches `Value::Nil` correctly (`Value::is_nil_like`). Not touched by
/// native (non-interpreted) compilation: natively compiled code calls the
/// C runtime symbol directly (`src/runtime/runtime_native.c`), never this
/// interpreter-only extern binding.
pub fn rt_file_read_bytes(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    match read_bytes_retrying(&path, "rt_file_read_bytes") {
        Ok(bytes) => Ok(Value::byte_array(bytes)),
        Err(_) => Ok(Value::Nil),
    }
}

/// Windows `ERROR_SHARING_VIOLATION` / `ERROR_LOCK_VIOLATION`: another process
/// (typically an on-access scanner or indexer) holds a freshly written file
/// with an exclusive share mode for a few milliseconds. The file exists and
/// has its full size, so `file_size` succeeds while `fs::read` fails.
fn is_transient_read_error(err: &std::io::Error) -> bool {
    matches!(err.kind(), std::io::ErrorKind::Interrupted) || matches!(err.raw_os_error(), Some(32) | Some(33))
}

/// `fs::read` with a bounded retry on transient sharing/lock violations, and
/// the OS error surfaced on stderr under `SIMPLE_FILE_IO_DEBUG=1`.
///
/// bug doc seed_file_read_bytes_nil_after_in_process_write_2026-11-12.md: the
/// seed returned nil for a file this process had just written while
/// `file_size` reported its full length; the extern mapped every `Err` to nil
/// without logging, so the failing syscall was invisible. Total wait is bounded
/// (~0.5 s) so a genuinely locked file still fails closed.
pub(crate) fn read_bytes_retrying(path: &str, who: &str) -> std::io::Result<Vec<u8>> {
    const MAX_ATTEMPTS: u32 = 10;
    let mut attempt = 0u32;
    loop {
        match fs::read(path) {
            Ok(bytes) => return Ok(bytes),
            Err(err) if attempt + 1 < MAX_ATTEMPTS && is_transient_read_error(&err) => {
                attempt += 1;
                std::thread::sleep(std::time::Duration::from_millis(5 * u64::from(attempt)));
            }
            Err(err) => {
                if std::env::var_os("SIMPLE_FILE_IO_DEBUG").is_some() {
                    eprintln!("{who}: read failed for {path:?} after {} attempt(s): {err}", attempt + 1);
                }
                return Err(err);
            }
        }
    }
}

/// Read file bytes through the mmap-named API in interpreter mode.
pub fn rt_file_mmap_read_bytes(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_file_mmap_read_bytes requires 1 argument"));
    }
    let path = extract_path(args, 0)?;
    match read_bytes_retrying(&path, "rt_file_mmap_read_bytes") {
        Ok(bytes) => Ok(Value::byte_array(bytes)),
        // Declared `[i64]?`: nil means mapping or read failure (C-runtime parity).
        Err(_) => Ok(Value::Nil),
    }
}

/// Identity function the optimizer must not see through.
///
/// B6 (compiler_bugs_for_crypto_2026-04-25.md): Cranelift can't fold or
/// branch-eliminate through an external call, so wrapping a value in
/// `rt_black_box(x)` keeps it opaque. Used by constant-time crypto code
/// (e.g., `ct_eq` final compare, ML-KEM rejection sampling, Curve25519
/// conditional swap) to prevent the compiler from rewriting an
/// XOR-accumulate loop into an early-exit branch on `diff != 0`.
pub fn rt_black_box(args: &[Value]) -> Result<Value, CompileError> {
    Ok(args.first().cloned().unwrap_or(Value::Nil))
}

/// Allocate a zero-filled `[u8]` of the given length in O(len) C-side.
///
/// B2 (compiler_bugs_for_crypto_2026-04-25.md): the interpreter's
/// `[u8].push` loop is quadratic on multi-MiB buffers. Crypto KAT loaders
/// call `rt_bytes_alloc(n)` instead of building byte buffers via
/// per-element push, sidestepping interpreter dispatch overhead.
pub fn rt_bytes_alloc(args: &[Value]) -> Result<Value, CompileError> {
    let len = match args.first() {
        Some(Value::Int(n)) if *n > 0 => usize::try_from(*n).ok(),
        Some(Value::UInt { value, .. }) if *value > 0 => usize::try_from(*value).ok(),
        _ => None,
    };
    let Some(len) = len else {
        return Ok(Value::byte_array(vec![]));
    };
    let mut bytes = Vec::new();
    if bytes.try_reserve_exact(len).is_err() {
        return Ok(Value::byte_array(vec![]));
    }
    bytes.resize(len, 0);
    Ok(Value::byte_array(bytes))
}

fn typed_alloc_len(args: &[Value]) -> Option<usize> {
    match args.first() {
        Some(Value::Int(n)) if *n > 0 => Some(*n as usize),
        _ => None,
    }
}

/// Allocate a zero-filled `[f64]` for interpreter-mode numeric buffers.
pub fn rt_f64_array_alloc(args: &[Value]) -> Result<Value, CompileError> {
    let Some(len) = typed_alloc_len(args) else {
        return Ok(Value::array(vec![]));
    };
    Ok(Value::array(vec![Value::Float(0.0); len]))
}

/// Allocate a zero-filled `[f32]` for interpreter-mode numeric buffers.
pub fn rt_f32_array_alloc(args: &[Value]) -> Result<Value, CompileError> {
    let Some(len) = typed_alloc_len(args) else {
        return Ok(Value::array(vec![]));
    };
    Ok(Value::array(vec![Value::Float32(0.0); len]))
}

/// Allocate a zero-filled `[i64]` for interpreter-mode numeric buffers.
pub fn rt_i64_array_alloc(args: &[Value]) -> Result<Value, CompileError> {
    let Some(len) = typed_alloc_len(args) else {
        return Ok(Value::array(vec![]));
    };
    Ok(Value::array(vec![Value::Int(0); len]))
}

/// Allocate a zero-filled `[i32]` for interpreter-mode numeric buffers.
pub fn rt_i32_array_alloc(args: &[Value]) -> Result<Value, CompileError> {
    let Some(len) = typed_alloc_len(args) else {
        return Ok(Value::array(vec![]));
    };
    Ok(Value::array(vec![Value::Int(0); len]))
}

/// Intern a text value and return a stable process-local numeric symbol id.
pub fn rt_intern_symbol(args: &[Value]) -> Result<Value, CompileError> {
    let value = match args.first() {
        Some(Value::Str(value)) => value.as_str(),
        _ => "",
    };
    let mut interner = SYMBOL_INTERNER.lock().map_err(|_| {
        CompileError::semantic_with_context(
            "rt_intern_symbol: interner lock poisoned".to_string(),
            ErrorContext::new().with_code(codes::INVALID_OPERATION),
        )
    })?;
    Ok(Value::Int(interner.intern(value)))
}

/// Parse SMF relocation entries from a raw byte buffer at native speed.
///
/// Signature (Simple side):
///   extern fn rt_smf_parse_relocs(data: [u8], sections_off: i64,
///                                  section_count: i64, smf_data_offset: i64) -> [i64]
///
/// Returns a flat [i64] array: 4 elements per reloc entry in order
///   [offset, symbol_index, reloc_type, addend, offset, symbol_index, ...]
///
/// Each reloc entry in the SMF Reloc section (type 5) is 24 bytes:
///   offset(8 LE) | sym_idx(4 LE) | type(1) | pad(3) | addend(8 LE)
///
/// Returns an empty array if no Reloc section is found or inputs are invalid.
/// This bypasses the O(N²) interpreter push loop for 100k+ entry tables.
pub fn rt_smf_parse_relocs(args: &[Value]) -> Result<Value, CompileError> {
    // Extract the [u8] data array
    if let Some(bytes) = args.first().and_then(Value::byte_array_view) {
        return parse_smf_relocs_from_bytes(args, bytes);
    }
    let data_vals = match args.first() {
        Some(Value::Array(a)) => a.as_ref().clone(),
        _ => return Ok(Value::byte_array(vec![])),
    };
    let data: Vec<u8> = data_vals
        .iter()
        .map(|v| match v {
            Value::Int(n) => *n as u8,
            _ => 0u8,
        })
        .collect();

    parse_smf_relocs_from_bytes(args, &data)
}

fn parse_smf_relocs_from_bytes(args: &[Value], data: &[u8]) -> Result<Value, CompileError> {
    let sections_off = match args.get(1) {
        Some(Value::Int(n)) => *n as usize,
        _ => return Ok(Value::byte_array(vec![])),
    };
    let section_count = match args.get(2) {
        Some(Value::Int(n)) => *n as usize,
        _ => return Ok(Value::array(vec![])),
    };
    let smf_data_offset = match args.get(3) {
        Some(Value::Int(n)) => *n as usize,
        _ => return Ok(Value::array(vec![])),
    };

    let section_entry_size: usize = 56;
    let reloc_entry_size: usize = 24;
    let data_len = data.len();

    let read_u64_le = |buf: &[u8], off: usize| -> u64 {
        if off + 8 > buf.len() {
            return 0;
        }
        u64::from_le_bytes([
            buf[off],
            buf[off + 1],
            buf[off + 2],
            buf[off + 3],
            buf[off + 4],
            buf[off + 5],
            buf[off + 6],
            buf[off + 7],
        ])
    };
    let read_u32_le = |buf: &[u8], off: usize| -> u32 {
        if off + 4 > buf.len() {
            return 0;
        }
        u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
    };

    for i in 0..section_count {
        let entry_off = sections_off + i * section_entry_size;
        let entry_end = entry_off + section_entry_size;
        if entry_end > data_len {
            continue;
        }
        let sec_type = data[entry_off] as u32;
        if sec_type != 5 {
            continue;
        }
        // Found RelTab section (type 5)
        let sec_offset_raw = read_u64_le(&data, entry_off + 8) as usize;
        let sec_offset = if smf_data_offset > 0 {
            smf_data_offset + sec_offset_raw
        } else {
            sec_offset_raw
        };
        let sec_size = read_u64_le(&data, entry_off + 16) as usize;
        if sec_offset + sec_size > data_len {
            return Ok(Value::array(vec![]));
        }
        let entry_count = sec_size / reloc_entry_size;
        // Pre-allocate: 4 i64 values per entry
        let mut result: Vec<Value> = Vec::with_capacity(entry_count * 4);
        for j in 0..entry_count {
            let e_off = sec_offset + j * reloc_entry_size;
            let r_offset = read_u64_le(&data, e_off) as i64;
            let r_sym_idx = read_u32_le(&data, e_off + 8) as i64;
            let r_type = data[e_off + 12] as i64;
            let r_addend = read_u64_le(&data, e_off + 16) as i64;
            result.push(Value::Int(r_offset));
            result.push(Value::Int(r_sym_idx));
            result.push(Value::Int(r_type));
            result.push(Value::Int(r_addend));
        }
        return Ok(Value::array(result));
    }
    Ok(Value::array(vec![]))
}

/// Parse SMF relocation entries by reading the file at a given path.
///
/// Signature (Simple side):
///   extern fn rt_smf_relocs_from_path(path: text, sections_off: i64,
///                                      section_count: i64, smf_data_offset: i64) -> [i64]
///
/// Returns a flat [i64] array: 4 elements per reloc entry in order
///   [offset, symbol_index, reloc_type, addend, ...]
///
/// This bypasses the O(N) Value→u8 conversion that makes rt_smf_parse_relocs
/// time out in interpreter mode for large (>1 MB) SMF files.
pub fn rt_smf_relocs_from_path(args: &[Value]) -> Result<Value, CompileError> {
    let path = match args.first() {
        Some(Value::Str(s)) => normalize_host_path(s.as_ref().clone()),
        _ => return Ok(Value::array(vec![])),
    };
    let sections_off = match args.get(1) {
        Some(Value::Int(n)) => *n as usize,
        _ => return Ok(Value::array(vec![])),
    };
    let section_count = match args.get(2) {
        Some(Value::Int(n)) => *n as usize,
        _ => return Ok(Value::array(vec![])),
    };
    let smf_data_offset = match args.get(3) {
        Some(Value::Int(n)) => *n as usize,
        _ => return Ok(Value::array(vec![])),
    };

    let data = match std::fs::read(&*path) {
        Ok(d) => d,
        Err(_) => return Ok(Value::array(vec![])),
    };

    let section_entry_size: usize = 56;
    let reloc_entry_size: usize = 24;
    let data_len = data.len();

    let read_u64_le = |buf: &[u8], off: usize| -> u64 {
        if off + 8 > buf.len() {
            return 0;
        }
        u64::from_le_bytes([
            buf[off],
            buf[off + 1],
            buf[off + 2],
            buf[off + 3],
            buf[off + 4],
            buf[off + 5],
            buf[off + 6],
            buf[off + 7],
        ])
    };
    let read_u32_le = |buf: &[u8], off: usize| -> u32 {
        if off + 4 > buf.len() {
            return 0;
        }
        u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
    };

    for i in 0..section_count {
        let entry_off = sections_off + i * section_entry_size;
        let entry_end = entry_off + section_entry_size;
        if entry_end > data_len {
            continue;
        }
        let sec_type = data[entry_off] as u32;
        if sec_type != 5 {
            continue;
        }
        // Found RelTab section (type 5)
        let sec_offset_raw = read_u64_le(&data, entry_off + 8) as usize;
        let sec_offset = if smf_data_offset > 0 {
            smf_data_offset + sec_offset_raw
        } else {
            sec_offset_raw
        };
        let sec_size = read_u64_le(&data, entry_off + 16) as usize;
        if sec_offset + sec_size > data_len {
            return Ok(Value::array(vec![]));
        }
        let entry_count = sec_size / reloc_entry_size;
        let mut result: Vec<Value> = Vec::with_capacity(entry_count * 4);
        for j in 0..entry_count {
            let e_off = sec_offset + j * reloc_entry_size;
            let r_offset = read_u64_le(&data, e_off) as i64;
            let r_sym_idx = read_u32_le(&data, e_off + 8) as i64;
            let r_type = data[e_off + 12] as i64;
            let r_addend = read_u64_le(&data, e_off + 16) as i64;
            result.push(Value::Int(r_offset));
            result.push(Value::Int(r_sym_idx));
            result.push(Value::Int(r_type));
            result.push(Value::Int(r_addend));
        }
        return Ok(Value::array(result));
    }
    Ok(Value::array(vec![]))
}

/// Create a byte array from a raw memory pointer
pub fn rt_bytes_from_raw(args: &[Value]) -> Result<Value, CompileError> {
    let ptr = match args.first() {
        Some(Value::Int(n)) => *n,
        _ => return Ok(Value::byte_array(vec![])),
    };
    let len = match args.get(1) {
        Some(Value::Int(n)) => *n,
        _ => return Ok(Value::byte_array(vec![])),
    };
    if ptr == 0 || len <= 0 {
        return Ok(Value::byte_array(vec![]));
    }
    let src = ptr as usize as *const u8;
    let slice = unsafe { std::slice::from_raw_parts(src, len as usize) };
    Ok(Value::byte_array(slice.to_vec()))
}

/// Create a [u32] array from a raw pointer to count little-endian u32 values.
/// One-call return-value marshalling for GPU framebuffer readbacks.
pub fn rt_u32s_from_raw(args: &[Value]) -> Result<Value, CompileError> {
    let ptr = match args.first() {
        Some(Value::Int(n)) => *n,
        _ => return Ok(Value::array(vec![])),
    };
    let count = match args.get(1) {
        Some(Value::Int(n)) => *n,
        _ => return Ok(Value::array(vec![])),
    };
    if ptr == 0 || count <= 0 {
        return Ok(Value::array(vec![]));
    }
    let src = ptr as usize as *const u32;
    let slice = unsafe { std::slice::from_raw_parts(src, count as usize) };
    let arr: Vec<Value> = slice.iter().map(|&v| Value::Int(v as i64)).collect();
    Ok(Value::array(arr))
}

/// Write a `[u32]` array into a raw host pointer as `count` little-endian u32
/// values, in one call. Inverse of `rt_u32s_from_raw`: one-call argument
/// marshalling for GPU framebuffer uploads (draw_image / blit packing).
///
/// Replaces the per-pixel `rt_ptr_write_i32` loop, which under the tree-walking
/// interpreter costs one FFI round-trip per pixel (~480K calls for one 800x600
/// frame — minutes of pure dispatch overhead). Here the whole array is copied
/// natively.
///
/// `rt_write_u32s_to_raw(ptr: i64, arr: [u32]) -> i64` — returns the number of
/// u32 values written, or 0 on error (null ptr / non-array arg). Each element
/// is masked to its low 32 bits and stored little-endian, matching the byte
/// layout the per-pixel `rt_ptr_write_i32(ptr, i*4, v)` loop produced.
pub fn rt_write_u32s_to_raw(args: &[Value]) -> Result<Value, CompileError> {
    let ptr = match args.first() {
        Some(Value::Int(n)) => *n,
        _ => return Ok(Value::Int(0)),
    };
    if ptr == 0 {
        return Ok(Value::Int(0));
    }
    let items: &[Value] = match args.get(1) {
        Some(Value::Array(arr)) => arr,
        Some(Value::FrozenArray(arr)) => arr,
        Some(Value::FixedSizeArray { data, .. }) => data,
        _ => return Ok(Value::Int(0)),
    };
    let dst = ptr as usize as *mut u8;
    let mut written: i64 = 0;
    for (i, v) in items.iter().enumerate() {
        let word: u32 = match v {
            Value::Int(n) => (*n as u64 & 0xFFFF_FFFF) as u32,
            Value::UInt { value, .. } => (*value & 0xFFFF_FFFF) as u32,
            _ => 0,
        };
        let bytes = word.to_le_bytes();
        unsafe {
            let base = dst.add(i * 4);
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), base, 4);
        }
        written += 1;
    }
    Ok(Value::Int(written))
}

/// Checked strided `[u32]` to packed-raw copy. This mirrors the native runtime
/// boundary and intentionally decodes interpreter Values instead of treating
/// their backing array as a four-byte pixel buffer.
pub fn rt_write_u32s_strided_to_raw(args: &[Value]) -> Result<Value, CompileError> {
    let int_at = |index: usize| match args.get(index) {
        Some(Value::Int(value)) => Some(*value),
        _ => None,
    };
    let (ptr, capacity, destination_row_bytes, source_stride, source_x, source_y, width, height) = match (
        int_at(0),
        int_at(1),
        int_at(2),
        int_at(4),
        int_at(5),
        int_at(6),
        int_at(7),
        int_at(8),
    ) {
        (Some(ptr), Some(capacity), Some(row_bytes), Some(stride), Some(x), Some(y), Some(width), Some(height)) => {
            (ptr, capacity, row_bytes, stride, x, y, width, height)
        }
        _ => return Ok(Value::Int(0)),
    };
    let items: &[Value] = match args.get(3) {
        Some(Value::Array(values)) => values,
        Some(Value::FrozenArray(values)) => values,
        Some(Value::FixedSizeArray { data, .. }) => data,
        _ => return Ok(Value::Int(0)),
    };
    if ptr <= 0
        || capacity < 0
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
        return Ok(Value::Int(0));
    }
    let row_bytes = match width.checked_mul(4) {
        Some(value) => value,
        None => return Ok(Value::Int(0)),
    };
    if row_bytes > capacity {
        return Ok(Value::Int(0));
    }
    let source_end_row = match source_y.checked_add(height) {
        Some(value) => value,
        None => return Ok(Value::Int(0)),
    };
    if source_end_row > items.len() as i64 / source_stride {
        return Ok(Value::Int(0));
    }
    let copied = match width.checked_mul(height) {
        Some(value) => value,
        None => return Ok(Value::Int(0)),
    };
    let last_row_bytes = match height
        .checked_sub(1)
        .and_then(|rows| rows.checked_mul(destination_row_bytes))
    {
        Some(value) => value,
        None => return Ok(Value::Int(0)),
    };
    if last_row_bytes > capacity - row_bytes {
        return Ok(Value::Int(0));
    }
    let destination = ptr as usize as *mut u8;
    for row in 0..height {
        let source_base = (source_y + row) * source_stride + source_x;
        let destination_base = row * destination_row_bytes;
        for col in 0..width {
            let word = match &items[(source_base + col) as usize] {
                Value::Int(value) => *value as u32,
                Value::UInt { value, .. } => *value as u32,
                _ => 0,
            };
            unsafe {
                std::ptr::copy_nonoverlapping(
                    word.to_le_bytes().as_ptr(),
                    destination.add((destination_base + col * 4) as usize),
                    4,
                )
            };
        }
    }
    Ok(Value::Int(copied))
}

/// Write bytes to file
///
/// Handles both `Value::Int(i)` (plain integer byte) and
/// `Value::UInt { value, width: 8 }` (u8-typed values from `as u8` casts in
/// compression/encoding code). Previously only matched `Int`, silently dropping
/// all UInt-tagged elements and producing truncated output (observed: single-byte
/// zstd frames). Fix: map both variants to their u8 representation.
pub fn rt_file_write_bytes(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    if let Some(bytes) = args.get(1).and_then(Value::byte_array_view) {
        return Ok(Value::Bool(fs::write(&path, bytes).is_ok()));
    }
    let bytes_arr = match args.get(1) {
        Some(Value::Array(arr)) => arr,
        Some(Value::FrozenArray(arr)) => arr,
        Some(Value::FixedSizeArray { data, .. }) => {
            let bytes: Vec<u8> = data
                .iter()
                .map(|v| match v {
                    Value::Int(i) => *i as u8,
                    Value::UInt { value, .. } => *value as u8,
                    _ => 0u8,
                })
                .collect();
            return match fs::write(&path, &bytes) {
                Ok(_) => Ok(Value::Bool(true)),
                Err(_) => Ok(Value::Bool(false)),
            };
        }
        _ => return Ok(Value::Bool(false)),
    };

    let bytes: Vec<u8> = bytes_arr
        .iter()
        .map(|v| match v {
            Value::Int(i) => *i as u8,
            Value::UInt { value, .. } => *value as u8,
            _ => 0u8,
        })
        .collect();

    match fs::write(&path, &bytes) {
        Ok(_) => Ok(Value::Bool(true)),
        Err(_) => Ok(Value::Bool(false)),
    }
}

pub fn rt_file_wrap_smf_dynlib(args: &[Value]) -> Result<Value, CompileError> {
    let input_path = extract_path(args, 0)?;
    let output_path = extract_path(args, 1)?;
    let arch_code = match args.get(2) {
        Some(Value::Int(n)) => (*n).clamp(0, 255) as u8,
        Some(Value::UInt { value, .. }) => (*value).min(255) as u8,
        _ => 0,
    };
    let mut out = match fs::read(&input_path) {
        Ok(bytes) if !bytes.is_empty() => bytes,
        _ => return Ok(Value::Bool(false)),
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
    out.push(arch_code);
    out.push(0);
    while out.len() < stub_len as usize + 128 {
        out.push(0);
    }
    Ok(Value::Bool(fs::write(&output_path, out).is_ok()))
}

pub fn rt_file_extract_smf_dynlib(args: &[Value]) -> Result<Value, CompileError> {
    let input_path = extract_path(args, 0)?;
    let output_path = extract_path(args, 1)?;
    let bytes = match fs::read(&input_path) {
        Ok(bytes) if bytes.len() >= 128 => bytes,
        _ => return Ok(Value::Bool(false)),
    };
    let header_offset = bytes.len() - 128;
    if bytes[header_offset..header_offset + 4] != [83, 77, 70, 0] {
        return Ok(Value::Bool(false));
    }
    let stub_size = u32::from_le_bytes([
        bytes[header_offset + 52],
        bytes[header_offset + 53],
        bytes[header_offset + 54],
        bytes[header_offset + 55],
    ]) as usize;
    if bytes[header_offset + 60] != 2 || stub_size == 0 || stub_size > header_offset {
        return Ok(Value::Bool(false));
    }
    let stub = &bytes[..stub_size];
    let has_elf = stub.len() >= 4 && stub[0..4] == [0x7F, 0x45, 0x4C, 0x46];
    let has_macho = stub.len() >= 4
        && ((stub[0] == 0xFE && stub[1] == 0xED && stub[2] == 0xFA && (stub[3] == 0xCE || stub[3] == 0xCF))
            || ((stub[0] == 0xCE || stub[0] == 0xCF) && stub[1] == 0xFA && stub[2] == 0xED && stub[3] == 0xFE)
            || (stub[0] == 0xCA && stub[1] == 0xFE && stub[2] == 0xBA && stub[3] == 0xBE)
            || (stub[0] == 0xBE && stub[1] == 0xBA && stub[2] == 0xFE && stub[3] == 0xCA));
    if !has_elf && !has_macho {
        return Ok(Value::Bool(false));
    }
    Ok(Value::Bool(fs::write(&output_path, stub).is_ok()))
}

/// Truncate (or zero-extend) file at `path` to exactly `size` bytes.
///
/// IF-13 wave-4d: the interpreter cannot build a multi-MiB byte buffer in
/// reasonable time. Disk-image bakes use this to write the structural prefix
/// (BPB+FATs+root dir+payload) and let the kernel zero-fill the remainder.
pub fn rt_file_truncate(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    // Handles both `Value::Int(n)` (plain integer) and `Value::UInt { value, .. }`
    // (u64-typed values from `u64` literals / `as u64` casts, as used by disk-image
    // builders). Previously only matched `Int`, so a boxed u64 size arg silently
    // fell through to `Bool(false)` with no error, no set_len -- see
    // doc/08_tracking/bug/disk_image_fat32_builder_defects.md #2.
    let size: u64 = match args.get(1) {
        Some(Value::Int(n)) => *n as u64,
        Some(Value::UInt { value, .. }) => *value,
        other => {
            return Err(CompileError::semantic(format!(
                "rt_file_truncate() expects (path: text, size: u64), got size arg {:?}",
                other
            )));
        }
    };
    // I/O failures (missing dir, permissions, disk full, ...) stay as `Bool(false)`
    // rather than a hard error: callers such as disk_image.spl's `build()` already
    // handle a `false` return with their own fallback/Err path. Only the arg-type
    // mismatch above (a genuine programming bug, not a runtime condition) hard-errors.
    let file = match OpenOptions::new().write(true).create(true).truncate(false).open(&path) {
        Ok(f) => f,
        Err(_) => return Ok(Value::Bool(false)),
    };
    match file.set_len(size) {
        Ok(_) => Ok(Value::Bool(true)),
        Err(_) => Ok(Value::Bool(false)),
    }
}

/// `rt_mmap(path, size, offset, readonly) -> addr`: map an existing file
/// via the linked runtime twin (`simple_runtime::value::rt_mmap`). 0 on any
/// failure (missing file, short file, capability denied).
pub fn rt_mmap(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let int_at = |idx: usize| match args.get(idx) {
        Some(Value::Int(n)) => Ok(*n),
        Some(Value::UInt { value, .. }) => Ok(*value as i64),
        Some(Value::Bool(b)) => Ok(*b as i64),
        other => Err(CompileError::semantic(format!(
            "rt_mmap() expects (path: text, size: i64, offset: i64, readonly: i64), got {:?}",
            other
        ))),
    };
    let (size, offset, readonly) = (int_at(1)?, int_at(2)?, int_at(3)?);
    let path_rv = simple_runtime::value::rt_string_new(path.as_ptr(), path.len() as u64);
    let addr = simple_runtime::value::rt_mmap(path_rv.to_raw() as i64, size, offset, readonly);
    Ok(Value::Int(addr))
}

/// `rt_mmap_create(path, size) -> addr`: create/truncate `path` to exactly
/// `size` bytes and map it read-write, via the linked runtime twin
/// (`simple_runtime::value::rt_mmap_create`). 0 on any failure.
pub fn rt_mmap_create(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let size = match args.get(1) {
        Some(Value::Int(n)) => *n,
        Some(Value::UInt { value, .. }) => *value as i64,
        other => {
            return Err(CompileError::semantic(format!(
                "rt_mmap_create() expects (path: text, size: i64), got size arg {:?}",
                other
            )))
        }
    };
    let path_rv = simple_runtime::value::rt_string_new(path.as_ptr(), path.len() as u64);
    let addr = simple_runtime::value::rt_mmap_create(path_rv.to_raw() as i64, size);
    Ok(Value::Int(addr))
}

fn mapping_extent(args: &[Value], symbol: &str) -> Result<(i64, i64), CompileError> {
    let int_at = |idx: usize| match args.get(idx) {
        Some(Value::Int(n)) => Ok(*n),
        Some(Value::UInt { value, .. }) => Ok(*value as i64),
        other => Err(CompileError::semantic(format!(
            "{symbol}() expects (addr: i64, size: i64), got {:?}",
            other
        ))),
    };
    Ok((int_at(0)?, int_at(1)?))
}

/// `rt_munmap(addr, size) -> bool`: release a view from `rt_mmap` / `rt_mmap_create`.
pub fn rt_munmap(args: &[Value]) -> Result<Value, CompileError> {
    let (addr, size) = mapping_extent(args, "rt_munmap")?;
    Ok(Value::Bool(simple_runtime::value::rt_munmap(addr, size)))
}

/// `rt_msync(addr, size) -> bool`: flush a writable view to its file.
pub fn rt_msync(args: &[Value]) -> Result<Value, CompileError> {
    let (addr, size) = mapping_extent(args, "rt_msync")?;
    Ok(Value::Bool(simple_runtime::value::rt_msync(addr, size)))
}

/// Move file (works across filesystems)
pub fn rt_file_move(args: &[Value]) -> Result<Value, CompileError> {
    let src = extract_path(args, 0)?;
    let dest = extract_path(args, 1)?;

    // Try rename first
    if fs::rename(&src, &dest).is_ok() {
        return Ok(Value::Bool(true));
    }

    // Fallback: copy + delete
    if fs::copy(&src, &dest).is_ok() && fs::remove_file(&src).is_ok() {
        return Ok(Value::Bool(true));
    }

    Ok(Value::Bool(false))
}

/// Path-argument guard mirroring the C runtime's `secure_copy_path`
/// (`src/runtime/runtime_secure_staging.c`): a path must be non-empty, shorter
/// than the runtime's 4096-byte buffer, and free of embedded NUL bytes. The C
/// lane rejects these before touching the filesystem and so must this one, or
/// the interpreter would accept inputs the native lane refuses.
fn secure_path_ok(value: &str) -> bool {
    !value.is_empty() && value.len() < 4096 && !value.as_bytes().contains(&0)
}

/// Create a fresh, private (0700) staging directory under `parent`.
///
/// Interpreter twin of the native `rt_secure_temp_dir`
/// (`src/runtime/runtime_secure_staging.c`, `runtime.c`, `runtime_native.c`).
/// The native lane uses `mkdtemp(3)` plus an explicit `chmod(0700)`; this lane
/// uses `tempfile`'s `mkdtemp`-equivalent and applies the same explicit
/// narrowing, so both lanes agree that the directory is unguessable, freshly
/// created (never pre-existing), and unreadable by other users.
///
/// Args: (parent, prefix). The prefix may not contain a path separator — that
/// would let a caller escape `parent`. Returns the new directory's path, or the
/// EMPTY STRING on any failure, which is the failure signal the native lane
/// uses (`rt_string_new(NULL, 0)`).
pub fn rt_secure_temp_dir(args: &[Value]) -> Result<Value, CompileError> {
    let parent = extract_path(args, 0)?;
    let prefix = extract_path(args, 1)?;
    let failed = || Ok(Value::text(String::new()));

    if !secure_path_ok(&parent) || !secure_path_ok(&prefix) || prefix.len() >= 128 {
        return failed();
    }
    // A separator in the prefix would escape `parent`; the C lane rejects both
    // separators regardless of host, so this one does too.
    if prefix.contains('/') || prefix.contains('\\') {
        return failed();
    }

    let Ok(dir) = tempfile::Builder::new()
        .prefix(&format!("{}-", prefix))
        .tempdir_in(&parent)
    else {
        return failed();
    };

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        // `mkdtemp` already creates at 0700, but the native lane chmods
        // explicitly rather than trusting the umask-independent default, and a
        // silent widening here would be exactly the class of defect this
        // extern exists to prevent. On failure the directory is removed so a
        // caller never receives a path to a too-permissive directory.
        if fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).is_err() {
            let _ = fs::remove_dir(dir.path());
            return failed();
        }
    }

    // The caller owns the directory's lifetime from here, exactly as with the
    // native lane; dropping the `TempDir` guard must not delete it.
    let path = dir.keep();
    Ok(Value::text(path.to_string_lossy().to_string()))
}

const SECURE_TEMP_DIR_PARENT_SLOT_BYTES: usize = 4096;

thread_local! {
    static SECURE_TEMP_DIR_PARENT_SLOT: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
    static SECURE_TEMP_DIR_PREFIX_SLOT: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Interpreter twin of `rt_secure_temp_dir_set_parent` (runtime_native.c):
/// slot the staging parent for the paired make. 1 = slotted, 0 = refused.
pub fn rt_secure_temp_dir_set_parent(args: &[Value]) -> Result<Value, CompileError> {
    let parent = extract_path(args, 0)?;
    // runtime_native.c copies the parent into a RT_TEXT_PATH_MAX (4096) byte
    // slot through rt_text_arg_to_path, refusing len >= the slot size.
    if !secure_path_ok(&parent) || parent.len() >= SECURE_TEMP_DIR_PARENT_SLOT_BYTES {
        return Ok(Value::Int(0));
    }
    SECURE_TEMP_DIR_PARENT_SLOT.with(|slot| *slot.borrow_mut() = Some(parent));
    Ok(Value::Int(1))
}

/// Interpreter twin of `rt_secure_temp_dir_set_prefix`: a non-empty leaf
/// prefix without separators that fits the C lane's 128-byte slot.
pub fn rt_secure_temp_dir_set_prefix(args: &[Value]) -> Result<Value, CompileError> {
    let prefix = extract_path(args, 0)?;
    if !secure_path_ok(&prefix) || prefix.len() >= 128 || prefix.contains('/') || prefix.contains('\\') {
        return Ok(Value::Int(0));
    }
    SECURE_TEMP_DIR_PREFIX_SLOT.with(|slot| *slot.borrow_mut() = Some(prefix));
    Ok(Value::Int(1))
}

/// Interpreter twin of `rt_secure_temp_dir_make`: consumes BOTH slots (as the
/// C lane does, success or refusal) and creates the directory through the
/// same handler as the two-argument `rt_secure_temp_dir`.
pub fn rt_secure_temp_dir_make(_args: &[Value]) -> Result<Value, CompileError> {
    let parent = SECURE_TEMP_DIR_PARENT_SLOT.with(|slot| slot.borrow_mut().take());
    let prefix = SECURE_TEMP_DIR_PREFIX_SLOT.with(|slot| slot.borrow_mut().take());
    match (parent, prefix) {
        (Some(parent), Some(prefix)) => rt_secure_temp_dir(&[Value::text(parent), Value::text(prefix)]),
        _ => Ok(Value::text(String::new())),
    }
}

/// Publish `staged` to `destination` atomically, REFUSING to replace an
/// existing destination.
///
/// Interpreter twin of the native `rt_file_publish_noreplace`. The no-replace
/// guarantee is the entire point of this extern: a plain rename would silently
/// clobber a destination another process had already published, so it is never
/// used on any lane. On Linux this is `renameat2(RENAME_NOREPLACE)`; where that
/// syscall is unavailable (older kernels return ENOSYS, some filesystems
/// EINVAL) it falls back to `link(2)` + `unlink(2)`, which PRESERVES the
/// guarantee because `link` fails with EEXIST rather than replacing.
///
/// Returns the native lane's status convention:
///   *  1 — published; `staged` no longer exists
///   *  0 — refused; `destination` already exists and is untouched
///   * -1 — error (bad arguments, missing staged file, unwritable directory)
pub fn rt_file_publish_noreplace(args: &[Value]) -> Result<Value, CompileError> {
    let staged = extract_path(args, 0)?;
    let destination = extract_path(args, 1)?;
    if !secure_path_ok(&staged) || !secure_path_ok(&destination) {
        return Ok(Value::Int(-1));
    }

    #[cfg(target_os = "linux")]
    {
        use std::ffi::CString;
        const RENAME_NOREPLACE: libc::c_uint = 1;
        // Built through CString so a path that cannot be represented as a
        // C string is an error rather than a silently truncated publish.
        if let (Ok(from), Ok(to)) = (CString::new(staged.as_str()), CString::new(destination.as_str())) {
            // `renameat2` is not exposed by every libc flavor this seed builds
            // against, so it is issued as a raw syscall exactly as the C
            // runtime does.
            let rc = unsafe {
                libc::syscall(
                    libc::SYS_renameat2,
                    libc::AT_FDCWD,
                    from.as_ptr(),
                    libc::AT_FDCWD,
                    to.as_ptr(),
                    RENAME_NOREPLACE,
                )
            };
            if rc == 0 {
                return Ok(Value::Int(1));
            }
            let err = std::io::Error::last_os_error();
            let raw = err.raw_os_error().unwrap_or(0);
            if raw == libc::EEXIST {
                return Ok(Value::Int(0));
            }
            // Anything other than "this kernel/filesystem lacks the syscall"
            // is a real error; only ENOSYS/EINVAL fall through to the link
            // fallback, matching the C lane.
            if raw != libc::ENOSYS && raw != libc::EINVAL {
                return Ok(Value::Int(-1));
            }
        } else {
            return Ok(Value::Int(-1));
        }
    }

    // Fallback (and the non-Linux path). `hard_link` refuses an existing
    // destination on every supported platform, so the no-replace guarantee
    // survives; `fs::rename` would NOT and must never be substituted here.
    match fs::hard_link(&staged, &destination) {
        Ok(()) => {
            let _ = fs::remove_file(&staged);
            Ok(Value::Int(1))
        }
        Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => Ok(Value::Int(0)),
        Err(_) => Ok(Value::Int(-1)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn msys_path_maps_drive_and_tmp() {
        let t = Some("C:\\Users\\u\\Temp\\");
        assert_eq!(msys_to_windows_path("/c/dev/x", t).as_deref(), Some("C:/dev/x"));
        assert_eq!(msys_to_windows_path("/d", t).as_deref(), Some("D:/"));
        assert_eq!(msys_to_windows_path("/tmp", t).as_deref(), Some("C:\\Users\\u\\Temp"));
        assert_eq!(msys_to_windows_path("/tmp/a/b", t).as_deref(), Some("C:\\Users\\u\\Temp/a/b"));
    }

    #[test]
    fn msys_path_leaves_other_paths_alone() {
        let t = Some("C:\\T");
        assert_eq!(msys_to_windows_path("C:\\dev\\x", t), None);
        assert_eq!(msys_to_windows_path("rel/x", t), None);
        assert_eq!(msys_to_windows_path("/usr/bin", t), None);
        assert_eq!(msys_to_windows_path("/tmpx/a", t), None);
        assert_eq!(msys_to_windows_path("/tmp/a", None), None);
        assert_eq!(msys_to_windows_path("//server/share", t), None);
    }

    /// TODO #1156 reproducer: rt_file_* externs registered outside file_io
    /// (rt_file_delete, rt_file_copy_create_excl_no_follow, ...) bypassed the
    /// central normaliser, so `/tmp/x` resolved to `C:\tmp\x` on Windows.
    #[cfg(windows)]
    #[test]
    fn non_file_io_rt_file_externs_map_msys_tmp() {
        let temp = std::env::var("TEMP").expect("TEMP");
        let name = format!("simple_pathnorm_{}", std::process::id());
        let native = std::path::Path::new(&temp).join(&name);
        std::fs::write(&native, b"x").unwrap();
        let msys = Value::Str(format!("/tmp/{}", name).into());
        let copy_name = format!("{}_copy", name);
        let msys_copy = Value::Str(format!("/tmp/{}", copy_name).into());
        let copied = super::super::bootstrap_runtime::rt_file_copy_create_excl_no_follow(&[
            msys.clone(),
            msys_copy.clone(),
        ])
        .unwrap();
        let copy_native = std::path::Path::new(&temp).join(&copy_name);
        let copy_exists = copy_native.exists();
        let deleted = super::super::native_sffi::rt_file_delete(&[msys]).unwrap();
        let _ = super::super::native_sffi::rt_file_delete(&[msys_copy]);
        let _ = std::fs::remove_file(&native);
        let _ = std::fs::remove_file(&copy_native);
        assert!(matches!(copied, Value::Bool(true)), "copy via /tmp failed");
        assert!(copy_exists, "copy did not land in %TEMP%");
        assert!(matches!(deleted, Value::Bool(true)), "delete via /tmp failed");
    }

    #[cfg(windows)]
    #[test]
    fn rt_file_publish_noreplace_maps_msys_tmp() {
        let temp = std::env::var("TEMP").expect("TEMP");
        let name = format!("simple_pathnorm_pub_{}", std::process::id());
        let staged = std::path::Path::new(&temp).join(&name);
        let dest_name = format!("{}_dest", name);
        let dest = std::path::Path::new(&temp).join(&dest_name);
        let _ = std::fs::remove_file(&dest);
        std::fs::write(&staged, b"x").unwrap();
        let rc = rt_file_publish_noreplace(&[
            Value::Str(format!("/tmp/{}", name).into()),
            Value::Str(format!("/tmp/{}", dest_name).into()),
        ])
        .unwrap();
        let landed = dest.exists();
        let _ = std::fs::remove_file(&staged);
        let _ = std::fs::remove_file(&dest);
        assert!(matches!(rc, Value::Int(1)), "publish via /tmp failed: {rc:?}");
        assert!(landed, "publish did not land in %TEMP%");
    }

    /// Replays seed_file_read_bytes_nil_after_in_process_write_2026-11-12: a
    /// file this process just wrote is briefly held with share mode 0 (what an
    /// on-access scanner does); the read must wait it out, not return nil.
    #[cfg(windows)]
    #[test]
    fn rt_file_read_bytes_waits_out_a_transient_sharing_violation() {
        let dir = tempfile::tempdir().expect("temp dir");
        let path = dir.path().join("fresh.bin");
        let payload: Vec<u8> = (0..36864u32).map(|i| (i % 251) as u8).collect();
        fs::write(&path, &payload).expect("write");
        let holder = OpenOptions::new()
            .read(true)
            .share_mode(0)
            .open(&path)
            .expect("exclusive holder");
        let releaser = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(60));
            drop(holder);
        });
        let got = rt_file_read_bytes(&[Value::text(path.to_string_lossy().to_string())]).expect("extern ok");
        releaser.join().expect("releaser");
        match got {
            Value::ByteArray(bytes) => assert_eq!(bytes.as_ref(), &payload),
            other => panic!("expected the written bytes, got {other:?}"),
        }
    }

    /// A missing file is not transient: exactly one attempt, nil, no hang.
    #[test]
    fn rt_file_read_bytes_missing_file_is_nil_without_retry() {
        let dir = tempfile::tempdir().expect("temp dir");
        let path = dir.path().join("absent.bin");
        let started = std::time::Instant::now();
        let got = rt_file_read_bytes(&[Value::text(path.to_string_lossy().to_string())]).expect("extern ok");
        assert!(matches!(got, Value::Nil));
        assert!(started.elapsed() < std::time::Duration::from_millis(200));
    }

    fn lock_test_path(dir: &tempfile::TempDir) -> (String, std::path::PathBuf) {
        let lock = dir.path().join("res.lock");
        let supplied = lock.to_string_lossy().to_string();
        (supplied, lock)
    }

    fn lock_arg(path: &str, timeout: i64) -> [Value; 2] {
        [Value::text(path.to_string()), Value::Int(timeout)]
    }

    /// A live holder must never be displaced, however old its lock file is.
    /// The supplied path is the locked file itself, matching the native owners.
    #[test]
    fn file_lock_does_not_steal_from_live_holder_even_when_old() {
        let dir = tempfile::tempdir().expect("temp dir");
        let (supplied, lock) = lock_test_path(&dir);
        let holder = OpenOptions::new()
            .write(true)
            .create(true)
            .open(&lock)
            .expect("holder open");
        holder.lock().expect("holder lock");
        holder
            .set_modified(std::time::SystemTime::now() - std::time::Duration::from_secs(3600))
            .expect("age lock file");
        // A positive-timeout waiter must time out, not steal.
        assert_eq!(rt_file_lock(&lock_arg(&supplied, 1)).unwrap(), Value::Int(-1));
        assert_eq!(rt_file_lock(&lock_arg(&supplied, 0)).unwrap(), Value::Int(-1));
        drop(holder);
        // Once the holder is gone, the lock is acquirable.
        let h = rt_file_lock(&lock_arg(&supplied, 0)).unwrap();
        assert!(matches!(h, Value::Int(n) if n > 0), "got {:?}", h);
        assert_eq!(rt_file_unlock(&[h]).unwrap(), Value::Bool(true));
    }

    /// Nonpositive timeouts try exactly once and return promptly when held.
    #[test]
    fn file_lock_nonpositive_timeouts_try_once() {
        let dir = tempfile::tempdir().expect("temp dir");
        let (supplied, lock) = lock_test_path(&dir);
        let holder = OpenOptions::new()
            .write(true)
            .create(true)
            .open(&lock)
            .expect("holder open");
        holder.lock().expect("holder lock");
        for timeout in [0, -1] {
            let start = std::time::Instant::now();
            assert_eq!(rt_file_lock(&lock_arg(&supplied, timeout)).unwrap(), Value::Int(-1));
            assert!(start.elapsed() < std::time::Duration::from_millis(400));
        }
    }

    /// A leftover lock file whose holder died (no OS lock) is not a held lock.
    #[test]
    fn file_lock_leftover_file_without_holder_is_acquirable() {
        let dir = tempfile::tempdir().expect("temp dir");
        let (supplied, lock) = lock_test_path(&dir);
        fs::write(&lock, b"99999999:ghost").expect("leftover");
        let h = rt_file_lock(&lock_arg(&supplied, 0)).unwrap();
        assert!(matches!(h, Value::Int(n) if n > 0), "got {:?}", h);
        assert_eq!(rt_file_unlock(&[h]).unwrap(), Value::Bool(true));
    }

    /// Holding a lock refuses same-process contention and keeps an empty lock file untouched.
    #[test]
    fn file_lock_contended_same_process_fails_and_preserves_empty_lock_file() {
        let dir = tempfile::tempdir().expect("temp dir");
        let (supplied, lock) = lock_test_path(&dir);
        fs::write(&lock, b"").expect("create empty lock file");
        let first = rt_file_lock(&lock_arg(&supplied, 0)).unwrap();
        assert!(matches!(first, Value::Int(n) if n > 0));
        assert_eq!(fs::read(&lock).expect("read lock file").len(), 0);
        let second = rt_file_lock(&lock_arg(&supplied, 0)).unwrap();
        assert_eq!(second, Value::Int(-1));
        assert_eq!(rt_file_unlock(&[first]).unwrap(), Value::Bool(true));
        assert_eq!(fs::read(&lock).expect("read lock file after unlock").len(), 0);
        let reacquired = rt_file_lock(&lock_arg(&supplied, 0)).unwrap();
        assert!(matches!(reacquired, Value::Int(n) if n > 0));
        assert_eq!(rt_file_unlock(&[reacquired]).unwrap(), Value::Bool(true));
    }

    #[cfg(unix)]
    #[test]
    fn process_exists_sees_the_current_process_without_proc() {
        let me = Value::Int(std::process::id() as i64);
        assert!(matches!(rt_process_exists(&[me]).unwrap(), Value::Bool(true)));
        assert!(matches!(rt_process_exists(&[Value::Int(0)]).unwrap(), Value::Bool(false)));
        assert!(matches!(rt_process_exists(&[Value::Int(-1)]).unwrap(), Value::Bool(false)));
    }

    #[test]
    fn fs_read_text_returns_exact_file_bytes_like_the_c_runtime() {
        let dir = tempfile::tempdir().expect("temp dir");
        let arg = |name: &str| Value::text(dir.path().join(name).to_string_lossy().to_string());

        fs::write(dir.path().join("crlf.txt"), b"a\r\nb\r\n").expect("write");
        assert_eq!(rt_fs_read_text(&[arg("crlf.txt")]).unwrap(), Value::text("a\r\nb\r\n"));

        fs::write(dir.path().join("utf8.txt"), "h\u{e9}\n").expect("write");
        assert_eq!(rt_fs_read_text(&[arg("utf8.txt")]).unwrap(), Value::text("h\u{e9}\n"));

        // Invalid UTF-8 (a lone 0xFF) stays byte-exact: 5 bytes, no U+FFFD.
        fs::write(dir.path().join("raw.bin"), b"a\r\nb\xff").expect("write");
        let raw = rt_fs_read_text(&[arg("raw.bin")]).unwrap();
        assert_eq!(raw.text_bytes_view(), Some(&b"a\r\nb\xff"[..]));

        fs::write(dir.path().join("empty.txt"), b"").expect("write");
        assert_eq!(rt_fs_read_text(&[arg("empty.txt")]).unwrap(), Value::text(""));

        assert_eq!(rt_fs_read_text(&[arg("missing.txt")]).unwrap(), Value::Nil);
    }

    /// A 1 GiB size cap (what SCV inventory passes per source file) must not
    /// allocate or zero-fill 1 GiB per call: the read is bounded by the bytes the
    /// file holds and returns the whole file even when one read() is short.
    #[test]
    fn read_text_at_checked_bounds_allocation_by_file_length() {
        let dir = tempfile::tempdir().expect("temp dir");
        let path = dir.path().join("src.spl");
        fs::write(&path, "fn main():
    0
").expect("write");
        let p = Value::text(path.to_string_lossy().to_string());
        let start = std::time::Instant::now();
        for _ in 0..40 {
            let v = rt_file_read_text_at_checked(&[p.clone(), Value::Int(0), Value::Int(1 << 30)]).unwrap();
            assert_eq!(v, Value::text("fn main():
    0
".to_string()));
            let tail = rt_file_read_text_at(&[p.clone(), Value::Int(3), Value::Int(1 << 30)]).unwrap();
            assert_eq!(tail, Value::text("main():
    0
".to_string()));
        }
        // Old behaviour zero-filled 80 x 1 GiB here (tens of seconds).
        assert!(start.elapsed() < std::time::Duration::from_secs(5), "took {:?}", start.elapsed());
        let past = rt_file_read_text_at_checked(&[p, Value::Int(999), Value::Int(1 << 30)]).unwrap();
        assert_eq!(past, Value::text(String::new()));
    }

    /// Interpreter twin of the cycle-170 split crossing
    /// (runtime_native.c rt_secure_temp_dir_set_parent/_set_prefix/_make):
    /// make consumes both slots, refuses when either is missing, and yields a
    /// fresh private directory per call.
    #[cfg(unix)]
    #[test]
    fn secure_temp_dir_split_crossing_slots_are_consumed_by_make() {
        use std::os::unix::fs::PermissionsExt;
        let parent = tempfile::tempdir().expect("parent temp dir");
        let parent_path = parent.path().to_string_lossy().to_string();
        let text = |s: &str| Value::text(s.to_string());
        let as_text = |v: Value| match v {
            Value::Str(s) => s.as_ref().clone(),
            other => panic!("expected text, got {other:?}"),
        };

        assert_eq!(as_text(rt_secure_temp_dir_make(&[]).unwrap()), "", "no slots set");
        assert_eq!(rt_secure_temp_dir_set_prefix(&[text("bad/prefix")]).unwrap(), Value::Int(0));
        assert_eq!(rt_secure_temp_dir_set_prefix(&[text("")]).unwrap(), Value::Int(0));
        let oversized = format!("/{}", "p".repeat(SECURE_TEMP_DIR_PARENT_SLOT_BYTES - 1));
        assert_eq!(rt_secure_temp_dir_set_parent(&[text(&oversized)]).unwrap(), Value::Int(0), "parent must fit the C slot");

        let mut made = Vec::new();
        for _ in 0..2 {
            assert_eq!(rt_secure_temp_dir_set_parent(&[text(&parent_path)]).unwrap(), Value::Int(1));
            assert_eq!(rt_secure_temp_dir_set_prefix(&[text("split")]).unwrap(), Value::Int(1));
            let path = as_text(rt_secure_temp_dir_make(&[]).unwrap());
            assert!(path.starts_with(&parent_path), "{path}");
            let meta = fs::metadata(&path).expect("made dir exists");
            assert!(meta.is_dir());
            assert_eq!(meta.permissions().mode() & 0o777, 0o700);
            made.push(path);
        }
        assert_ne!(made[0], made[1], "each make creates a fresh directory");
        assert_eq!(as_text(rt_secure_temp_dir_make(&[]).unwrap()), "", "make consumed both slots");

        assert_eq!(rt_secure_temp_dir_set_parent(&[text(&parent_path)]).unwrap(), Value::Int(1));
        assert_eq!(as_text(rt_secure_temp_dir_make(&[]).unwrap()), "", "missing prefix refuses");
        assert_eq!(rt_secure_temp_dir_set_prefix(&[text("split")]).unwrap(), Value::Int(1));
        assert_eq!(as_text(rt_secure_temp_dir_make(&[]).unwrap()), "", "a refused make cleared the parent");
    }

    /// The no-replace guarantee, exercised against the INTERPRETER lane.
    ///
    /// This is the check that a symbol-resolution test cannot stand in for: a
    /// registered extern that silently replaced the destination would resolve
    /// fine and still destroy a published artifact. The C lane has its own
    /// twin of this in `test/01_unit/runtime/secure_staging_runtime_test.c`.
    #[cfg(unix)]
    #[test]
    fn publish_noreplace_refuses_to_overwrite_and_temp_dir_is_private() {
        use std::os::unix::fs::PermissionsExt;

        let parent = tempfile::tempdir().expect("parent temp dir");
        let parent_path = parent.path().to_string_lossy().to_string();

        // --- rt_secure_temp_dir returns a fresh 0700 directory ---------------
        let staging = rt_secure_temp_dir(&[Value::text(parent_path.clone()), Value::text("stage".to_string())])
            .expect("secure_temp_dir call");
        let Value::Str(staging_path) = staging else {
            panic!("rt_secure_temp_dir must return text, got {:?}", staging);
        };
        let staging_path = staging_path.as_ref().clone();
        assert!(!staging_path.is_empty(), "empty string is the failure signal");
        let meta = fs::metadata(&staging_path).expect("staging dir exists");
        assert!(meta.is_dir(), "staging path must be a directory");
        assert_eq!(
            meta.permissions().mode() & 0o777,
            0o700,
            "staging dir must be private to the owner"
        );
        assert!(
            staging_path.starts_with(&parent_path),
            "staging dir must live under the requested parent"
        );

        // A prefix carrying a separator must be refused, not allowed to escape.
        assert_eq!(
            rt_secure_temp_dir(&[Value::text(parent_path.clone()), Value::text("../evil".to_string())]).unwrap(),
            Value::text(String::new())
        );

        // --- publish onto a free destination succeeds ------------------------
        let staged = format!("{}/module.o", staging_path);
        let destination = format!("{}/module.o", parent_path);
        fs::write(&staged, b"first").expect("write staged");
        assert_eq!(
            rt_file_publish_noreplace(&[Value::text(staged.clone()), Value::text(destination.clone())]).unwrap(),
            Value::Int(1),
            "publishing onto a free destination must report 1"
        );
        assert!(!Path::new(&staged).exists(), "staged file is consumed on publish");
        assert_eq!(fs::read(&destination).unwrap(), b"first");

        // --- THE GUARANTEE: a second publish must REFUSE, not replace --------
        fs::write(&staged, b"second").expect("write second staged");
        assert_eq!(
            rt_file_publish_noreplace(&[Value::text(staged.clone()), Value::text(destination.clone())]).unwrap(),
            Value::Int(0),
            "publishing onto an existing destination must refuse with 0"
        );
        assert_eq!(
            fs::read(&destination).unwrap(),
            b"first",
            "the existing destination must be byte-for-byte untouched"
        );
        assert!(
            Path::new(&staged).exists(),
            "a refused publish must leave the staged file in place"
        );

        // --- a missing staged file is an error, not a silent success ---------
        assert_eq!(
            rt_file_publish_noreplace(&[
                Value::text(format!("{}/absent.o", staging_path)),
                Value::text(format!("{}/absent-dest.o", parent_path)),
            ])
            .unwrap(),
            Value::Int(-1)
        );

        fs::remove_file(&staged).ok();
        fs::remove_dir_all(&staging_path).ok();
    }

    static FILE_EXISTS_PROBE_TEST_LOCK: Mutex<()> = Mutex::new(());

    #[test]
    fn file_read_text_distinguishes_empty_success_from_failure() {
        let path = std::env::temp_dir().join(format!("simple_file_read_text_empty_{}", std::process::id()));
        std::fs::write(&path, "").unwrap();
        let path_value = Value::text(path.to_string_lossy().to_string());

        assert_eq!(
            rt_file_read_text(std::slice::from_ref(&path_value)).unwrap(),
            Value::text(String::new())
        );
        std::fs::remove_file(&path).unwrap();
        assert_eq!(rt_file_read_text(&[path_value]).unwrap(), Value::Nil);
    }

    #[cfg(unix)]
    #[test]
    fn bounded_regular_read_rejects_symlinks_and_oversize_content() {
        use std::os::unix::fs::symlink;

        let root = tempfile::tempdir().unwrap();
        let target = root.path().join("secret.hex");
        let link = root.path().join("secret-link.hex");
        std::fs::write(&target, "0011").unwrap();
        symlink(&target, &link).unwrap();
        let target_value = Value::text(target.to_string_lossy().to_string());
        let link_value = Value::text(link.to_string_lossy().to_string());
        assert_eq!(
            rt_file_read_regular_no_follow_bounded(&[target_value.clone(), Value::Int(4)]).unwrap(),
            Value::text("0011")
        );
        assert_eq!(
            rt_file_read_regular_no_follow_bounded(&[target_value, Value::Int(3)]).unwrap(),
            Value::Nil
        );
        assert_eq!(
            rt_file_read_regular_no_follow_bounded(&[link_value, Value::Int(4)]).unwrap(),
            Value::Nil
        );
        assert_eq!(
            rt_file_fsync(&[Value::text(root.path().to_string_lossy().to_string())]).unwrap(),
            Value::Bool(true)
        );
    }

    #[test]
    fn file_size_matches_native_missing_file_sentinel() {
        let path = std::env::temp_dir().join(format!("simple_file_size_missing_{}", std::process::id()));
        let _ = std::fs::remove_file(&path);
        assert_eq!(
            rt_file_size(&[Value::text(path.to_string_lossy().to_string())]).unwrap(),
            Value::Int(-1)
        );
        assert!(rt_file_size(&[])
            .expect_err("file size must reject missing arguments")
            .to_string()
            .contains("requires 1 argument"));
    }

    #[test]
    fn file_hash_distinguishes_empty_file_digest_from_failure() {
        let path = std::env::temp_dir().join(format!("simple_file_hash_empty_{}", std::process::id()));
        std::fs::write(&path, "").unwrap();
        let path_value = Value::text(path.to_string_lossy().to_string());
        assert_eq!(
            rt_file_hash_sha256(std::slice::from_ref(&path_value)).unwrap(),
            Value::text("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855".to_string())
        );
        std::fs::remove_file(&path).unwrap();
        assert_eq!(rt_file_hash_sha256(&[path_value]).unwrap(), Value::Nil);
    }

    #[test]
    fn checked_offset_read_distinguishes_empty_success_from_failure() {
        let path = std::env::temp_dir().join(format!("simple_checked_offset_read_{}", std::process::id()));
        std::fs::write(&path, "abc").unwrap();
        let path_value = Value::text(path.to_string_lossy().to_string());

        assert_eq!(
            rt_file_read_text_at_checked(&[path_value.clone(), Value::Int(3), Value::Int(0)]).unwrap(),
            Value::text(String::new())
        );
        assert_eq!(
            rt_file_read_text_at_checked(&[path_value, Value::Int(-1), Value::Int(1)]).unwrap(),
            Value::Nil
        );
        let _ = std::fs::remove_file(path);
    }

    #[test]
    fn file_exists_probe_interpreter_packs_exact_facade_totals() {
        let _serial = FILE_EXISTS_PROBE_TEST_LOCK
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        assert_eq!(file_exists_probe_test_seed_generation(0), 0);
        let missing = std::env::temp_dir().join(format!(
            "simple_interpreter_failed_existence_probe_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_file(&missing);
        let args = [Value::text(missing.to_string_lossy().to_string())];

        let Value::Int(token) = rt_file_exists_probe_begin(&[]).unwrap() else {
            panic!("probe begin must return an integer token");
        };
        assert!(token > 0);
        assert_eq!(rt_file_exists(&args).unwrap(), Value::Bool(false));
        assert_eq!(rt_file_exists(&args).unwrap(), Value::Bool(false));
        let Value::Int(packed) = rt_file_exists_probe_end(&[Value::Int(token)]).unwrap() else {
            panic!("probe end must return packed integer evidence");
        };
        assert_eq!(packed >> 32, 2);
        assert_eq!(packed & 0xffff_ffff, 2);
        assert_eq!(rt_file_exists_probe_end(&[Value::Int(token)]).unwrap(), Value::Int(-2));
    }

    #[test]
    fn file_exists_probe_interpreter_fails_closed_at_generation_limit() {
        let _serial = FILE_EXISTS_PROBE_TEST_LOCK
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        assert_eq!(file_exists_probe_test_seed_generation(0x7fff_ffff_ffff_fffe), 0);
        assert_eq!(
            rt_file_exists_probe_begin(&[]).unwrap(),
            Value::Int(0x7fff_ffff_ffff_ffff)
        );
        assert_eq!(
            rt_file_exists_probe_end(&[Value::Int(0x7fff_ffff_ffff_ffff)]).unwrap(),
            Value::Int(0)
        );
        assert_eq!(rt_file_exists_probe_begin(&[]).unwrap(), Value::Int(-3));
        assert_eq!(file_exists_probe_test_seed_generation(0), 0);
    }

    #[test]
    fn file_exists_probe_interpreter_saturates_total_and_failed_together() {
        let _serial = FILE_EXISTS_PROBE_TEST_LOCK
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        assert_eq!(file_exists_probe_test_seed_generation(0), 0);
        let missing = std::env::temp_dir().join(format!(
            "simple_interpreter_failed_existence_probe_saturation_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_file(&missing);
        let args = [Value::text(missing.to_string_lossy().to_string())];
        let Value::Int(token) = rt_file_exists_probe_begin(&[]).unwrap() else {
            panic!("probe begin must return an integer token");
        };
        assert_eq!(file_exists_probe_test_seed_counters(0x7fff_fffe, 0x7fff_fffe), 0);
        assert_eq!(rt_file_exists(&args).unwrap(), Value::Bool(false));
        assert_eq!(rt_file_exists(&args).unwrap(), Value::Bool(false));
        let Value::Int(packed) = rt_file_exists_probe_end(&[Value::Int(token)]).unwrap() else {
            panic!("probe end must return packed integer evidence");
        };
        assert_eq!(packed >> 32, 0x7fff_ffff);
        assert_eq!(packed & 0xffff_ffff, 0x7fff_ffff);
    }

    #[test]
    fn bytes_alloc_uses_packed_storage_for_signed_and_unsigned_lengths() {
        for length in [Value::Int(4), Value::UInt { value: 4, width: 64 }] {
            let allocated = rt_bytes_alloc(&[length]).unwrap();
            let Value::ByteArray(bytes) = allocated else {
                panic!("rt_bytes_alloc must produce packed byte storage");
            };
            assert_eq!(bytes.as_slice(), &[0, 0, 0, 0]);
            assert!(
                bytes.capacity() <= 8,
                "small packed allocation must not box one Value per byte"
            );
        }
    }

    #[test]
    fn bytes_alloc_invalid_lengths_fail_closed() {
        for args in [
            vec![],
            vec![Value::Int(0)],
            vec![Value::Int(-1)],
            vec![Value::Bool(true)],
        ] {
            let allocated = rt_bytes_alloc(&args).unwrap();
            assert_eq!(allocated.byte_array_view(), Some([].as_slice()));
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn bytes_alloc_rss_stays_within_four_times_payload() {
        fn rss_bytes() -> u64 {
            std::fs::read_to_string("/proc/self/status")
                .unwrap()
                .lines()
                .find_map(|line| line.strip_prefix("VmRSS:"))
                .and_then(|value| value.split_whitespace().next())
                .and_then(|value| value.parse::<u64>().ok())
                .unwrap()
                * 1024
        }

        const LEN: usize = 8 * 1024 * 1024;
        let before = rss_bytes();
        let allocated = rt_bytes_alloc(&[Value::UInt {
            value: LEN as u64,
            width: 64,
        }])
        .unwrap();
        let after = rss_bytes();
        assert_eq!(allocated.byte_array_view().map(<[u8]>::len), Some(LEN));
        let delta = after.saturating_sub(before);
        assert!(
            delta <= (LEN as u64 * 4) + (4 * 1024 * 1024),
            "packed allocation RSS delta {delta} exceeds 4x payload plus measurement slack"
        );
        assert!(
            std::mem::size_of::<Value>() > 4,
            "boxed Value storage would not demonstrate the regression"
        );
    }

    // Regression coverage for the P2 interpreter-over-count bug
    // (doc/08_tracking/bug/dir_walk_native_runtime_parity_2026-07-16.md,
    // "## Interpreter over-count (P2)"): this and the symlink test below both
    // pin down that `rt_dir_walk` pushes only non-directory entries and
    // recurses into directories WITHOUT also pushing the directory itself.
    // Pre-fix (before a6822a52dee), the loop unconditionally pushed every
    // `read_dir` entry (files AND directories) and then separately recursed
    // into directories, double-counting every directory in the tree — for a
    // real tree with N subdirectories that inflates the count by exactly N
    // (observed: `src/app/cli`, 76 files + 4 subdirs = the reported 80).
    #[cfg(unix)]
    #[test]
    fn dir_walk_emits_links_once_without_following_directory_cycles() {
        use std::os::unix::fs::symlink;

        let dir = tempfile::tempdir().expect("tempdir");
        let root = dir.path();
        std::fs::write(root.join("regular.spl"), "").expect("regular file");
        std::fs::create_dir(root.join("nested")).expect("nested directory");
        std::fs::write(root.join("nested/child.spl"), "").expect("nested file");
        std::fs::create_dir(root.join("x.spl")).expect("directory with source suffix");
        symlink(root.join("regular.spl"), root.join("file-link.spl")).expect("file symlink");
        symlink(root, root.join("nested/back")).expect("cycle symlink");

        let result = rt_dir_walk(&[Value::text(root.to_string_lossy().to_string())]).expect("walk");
        let Value::Array(paths) = result else {
            panic!("dir walk did not return an array");
        };
        let mut relative: Vec<String> = paths
            .iter()
            .map(|path| match path {
                Value::Str(value) => std::path::Path::new(value.as_str())
                    .strip_prefix(root)
                    .expect("path under fixture")
                    .to_string_lossy()
                    .to_string(),
                other => panic!("non-text walk entry: {other:?}"),
            })
            .collect();
        relative.sort();
        assert_eq!(
            relative,
            vec![
                "file-link.spl".to_string(),
                "nested/back".to_string(),
                "nested/child.spl".to_string(),
                "regular.spl".to_string(),
            ]
        );
    }

    /// Symlink-free variant of the fixture above: N nested subdirectories with
    /// files inside must yield exactly the file count, never file_count + N.
    /// This is the literal shape of the `src/app/cli` ground-truth repro (0
    /// symlinks, 4 subdirectories, 76 files) that exposed the pre-fix bug.
    #[test]
    fn dir_walk_counts_files_only_not_directories_themselves() {
        let dir = tempfile::tempdir().expect("tempdir");
        let root = dir.path();
        std::fs::write(root.join("top.spl"), "").expect("top-level file");
        for name in ["a", "b", "c", "d"] {
            let sub = root.join(name);
            std::fs::create_dir(&sub).expect("subdir");
            std::fs::write(sub.join("child.spl"), "").expect("nested file");
        }

        let result = rt_dir_walk(&[Value::text(root.to_string_lossy().to_string())]).expect("walk");
        let Value::Array(paths) = result else {
            panic!("dir walk did not return an array");
        };
        // 1 top-level file + 4 subdirs * 1 file each = 5 files total; the 4
        // subdirectory paths themselves must NOT appear in the result.
        assert_eq!(
            paths.len(),
            5,
            "directories must be recursed-into, not counted as entries"
        );
    }

    #[test]
    fn write_text_at_creates_and_appends_without_rewrite() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("append.txt");
        let path = path.to_string_lossy().to_string();

        let first = rt_file_write_text_at(&[Value::text(path.clone()), Value::Int(0), Value::text("abc".to_string())])
            .expect("first write");
        let second = rt_file_write_text_at(&[Value::text(path.clone()), Value::Int(3), Value::text("def".to_string())])
            .expect("second write");

        assert_eq!(first, Value::Int(3));
        assert_eq!(second, Value::Int(3));
        assert_eq!(std::fs::read_to_string(path).expect("read"), "abcdef");
    }

    #[test]
    fn atomic_write_replaces_complete_content_and_fails_closed() {
        assert_eq!(atomic_write_parent(Path::new("state.txt")), Path::new("."));
        let dir = tempfile::tempdir().unwrap();
        let target = dir.path().join("state.txt");
        std::fs::write(&target, b"old").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&target, std::fs::Permissions::from_mode(0o4740)).unwrap();
        }
        let result = rt_file_atomic_write(&[
            Value::text(target.to_string_lossy().to_string()),
            Value::text("complete replacement".to_string()),
        ])
        .unwrap();

        assert_eq!(result, Value::Bool(true));
        assert_eq!(std::fs::read(&target).unwrap(), b"complete replacement");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                std::fs::metadata(&target).unwrap().permissions().mode() & 0o7777,
                0o4740
            );
        }

        let occupied = dir.path().join("occupied");
        std::fs::create_dir(&occupied).unwrap();
        let before = std::fs::read_dir(dir.path()).unwrap().count();
        let failed = rt_file_atomic_write(&[
            Value::text(occupied.to_string_lossy().to_string()),
            Value::text("must not replace a directory".to_string()),
        ])
        .unwrap();
        assert_eq!(failed, Value::Bool(false));
        assert!(occupied.is_dir());
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), before);
    }

    #[test]
    fn truncate_accepts_boxed_u64_size_arg() {
        // disk_image.spl (a `u64`-typed disk-image builder) calls
        // rt_file_truncate(path, size_mb * 1024u64 * 1024u64); the size arg
        // arrives as the boxed `Value::UInt { value, width: 64 }` form, not
        // `Value::Int`. Previously this silently fell through to
        // `Bool(false)` with no error and no set_len -- see
        // doc/08_tracking/bug/disk_image_fat32_builder_defects.md #2.
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("truncate_boxed.bin");
        std::fs::write(&path, b"abc").expect("seed write");
        let path = path.to_string_lossy().to_string();

        let ok = rt_file_truncate(&[Value::text(path.clone()), Value::UInt { value: 4096, width: 64 }])
            .expect("truncate with boxed u64 size");
        assert_eq!(ok, Value::Bool(true));
        assert_eq!(std::fs::metadata(&path).expect("metadata").len(), 4096);
    }

    #[test]
    fn truncate_accepts_plain_int_size_arg() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("truncate_int.bin");
        std::fs::write(&path, b"abc").expect("seed write");
        let path = path.to_string_lossy().to_string();

        let ok = rt_file_truncate(&[Value::text(path.clone()), Value::Int(2048)]).expect("truncate with int size");
        assert_eq!(ok, Value::Bool(true));
        assert_eq!(std::fs::metadata(&path).expect("metadata").len(), 2048);
    }

    #[test]
    fn truncate_errors_on_non_integer_size_arg() {
        // A genuinely bad arg (wrong type) should hard-error, not silently
        // return Bool(false).
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("truncate_bad.bin");
        std::fs::write(&path, b"abc").expect("seed write");
        let path = path.to_string_lossy().to_string();

        let result = rt_file_truncate(&[Value::text(path), Value::text("not-a-size".to_string())]);
        assert!(result.is_err());
    }

    #[test]
    fn fsync_reports_existing_and_missing_file() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("sync.txt");
        std::fs::write(&path, "durable").expect("write");
        let path = path.to_string_lossy().to_string();

        let ok = rt_file_fsync(&[Value::text(path)]).expect("fsync");
        assert_eq!(ok, Value::Bool(true));

        let missing = dir.path().join("missing.txt").to_string_lossy().to_string();
        let fail = rt_file_fsync(&[Value::text(missing)]).expect("missing fsync");
        assert_eq!(fail, Value::Bool(false));
    }

    #[test]
    fn mmap_named_text_and_bytes_match_read_contract() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("fixture.txt");
        std::fs::write(&path, "simple mmap").expect("write");
        let path = path.to_string_lossy().to_string();

        let text = rt_file_mmap_read_text(&[Value::text(path.clone())]).expect("mmap text");
        let bytes = rt_file_mmap_read_bytes(&[Value::text(path)]).expect("mmap bytes");

        assert_eq!(text, Value::text("simple mmap".to_string()));
        // rt_file_read_bytes (and its mmap-named alias) returns a bare
        // Value::Array on success, not an Option::Some-wrapped enum -- see
        // bug native_build_fresh_seed_optionwrap_landmine_2026-07-18.md.
        // Most `.spl` callers declare this extern as returning a plain
        // (non-optional) `[u8]` and use the result directly; an
        // Option-wrapped return left those call sites holding a boxed enum
        // where a raw array was expected.
        match bytes {
            Value::ByteArray(values) => assert_eq!(values.len(), 11),
            other => panic!("unexpected bytes value: {other:?}"),
        }

        let missing = dir.path().join("missing.bin").to_string_lossy().to_string();
        let missing_result = rt_file_mmap_read_bytes(&[Value::text(missing)]).expect("missing mmap input yields nil, not an abort");
        assert!(matches!(missing_result, Value::Nil), "declared [i64]? failure state is nil");

        let arity = rt_file_mmap_read_bytes(&[]).expect_err("mmap byte reader must reject missing arguments");
        assert!(arity.to_string().contains("requires 1 argument"));
    }

    // Regression coverage for the make_some/make_none latent bug flagged in
    // doc/08_tracking/bug/native_build_fresh_seed_optionwrap_landmine_2026-07-18.md
    // ("Not changed, flagged for awareness: rt_file_read_lines ... still
    // returns make_some(...)/make_none() -- the same Option-wrapping this fix
    // removed from its sibling") and fixed here alongside the identical
    // pattern on rt_current_dir. Every real .spl call site declares these
    // externs as returning a plain (non-optional) value and consumes the
    // result directly, so the interpreter must return a bare Value, never an
    // Option::Some/None-wrapped enum.
    #[test]
    fn read_lines_returns_bare_array_not_option_wrapped() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("lines.txt");
        std::fs::write(&path, "one\ntwo\nthree").expect("write");
        let path = path.to_string_lossy().to_string();

        let result = rt_file_read_lines(&[Value::text(path)]).expect("read lines");
        match result {
            Value::Array(lines) => {
                let text: Vec<String> = lines
                    .iter()
                    .map(|v| match v {
                        Value::Str(s) => s.as_ref().clone(),
                        other => panic!("non-text line: {other:?}"),
                    })
                    .collect();
                assert_eq!(text, vec!["one".to_string(), "two".to_string(), "three".to_string()]);
            }
            other => panic!("rt_file_read_lines must return a bare Value::Array, not {other:?}"),
        }
    }

    #[test]
    fn read_lines_returns_nil_not_option_none_on_missing_file() {
        let dir = tempfile::tempdir().expect("tempdir");
        let missing = dir.path().join("missing.txt").to_string_lossy().to_string();

        let result = rt_file_read_lines(&[Value::text(missing)]).expect("read lines on missing file");
        assert_eq!(
            result,
            Value::Nil,
            "rt_file_read_lines must return bare Value::Nil on failure, not Option::None"
        );
    }

    #[test]
    fn current_dir_returns_bare_text_not_option_wrapped() {
        let result = rt_current_dir(&[]).expect("current dir");
        match result {
            Value::Str(s) => assert!(!s.is_empty(), "current dir should not be empty in a real process"),
            other => panic!("rt_current_dir must return a bare Value::Str, not {other:?}"),
        }
    }

    #[cfg(unix)]
    #[test]
    fn regular_no_follow_rejects_symlink_directory_and_missing_path() {
        use std::os::unix::fs::symlink;

        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("target.txt");
        let link = dir.path().join("link.txt");
        std::fs::write(&target, b"same-bytes").expect("target");
        symlink(&target, &link).expect("symlink");

        let classify = |path: &Path| {
            rt_file_is_regular_no_follow(&[Value::text(path.to_string_lossy().to_string())]).expect("classify")
        };
        assert_eq!(classify(&target), Value::Bool(true));
        assert_eq!(classify(&link), Value::Bool(false));
        assert_eq!(classify(dir.path()), Value::Bool(false));
        assert_eq!(classify(&dir.path().join("missing")), Value::Bool(false));
    }
}

// ============================================================================
// Directory Operations
// ============================================================================

/// Check if directory exists
pub fn rt_dir_exists(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    Ok(Value::Bool(std::path::Path::new(&path).is_dir()))
}

/// Accept a directory only when its final component is not a symlink/reparse point.
pub fn rt_dir_is_real_no_follow(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let Ok(metadata) = fs::symlink_metadata(&path) else {
        return Ok(Value::Bool(false));
    };
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        if metadata.file_attributes() & 0x400 != 0 {
            return Ok(Value::Bool(false));
        }
    }
    Ok(Value::Bool(metadata.is_dir() && !metadata.file_type().is_symlink()))
}

/// Create directory
pub fn rt_dir_create(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let recursive = matches!(args.get(1), Some(Value::Bool(true)));
    let result = if recursive {
        fs::create_dir_all(&path)
    } else {
        fs::create_dir(&path)
    };
    match result {
        Ok(_) => Ok(Value::Bool(true)),
        Err(_) => Ok(Value::Bool(false)),
    }
}

/// List directory
pub fn rt_dir_list(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    match fs::read_dir(&path) {
        Ok(entries) => {
            let names: Vec<Value> = entries
                .flatten()
                .filter_map(|e| e.file_name().into_string().ok())
                .map(Value::text)
                .collect();
            Ok(Value::array(names))
        }
        Err(_) => Ok(Value::Nil),
    }
}

/// Remove directory
pub fn rt_dir_remove(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let recursive = matches!(args.get(1), Some(Value::Bool(true)));
    let result = if recursive {
        fs::remove_dir_all(&path)
    } else {
        fs::remove_dir(&path)
    };
    match result {
        Ok(_) => Ok(Value::Bool(true)),
        Err(_) => Ok(Value::Bool(false)),
    }
}

/// Find files (simplified)
pub fn rt_file_find(args: &[Value]) -> Result<Value, CompileError> {
    let dir = extract_path(args, 0)?;
    let pattern = extract_path(args, 1)?;

    fn matches_pattern(filename: &str, pattern: &str) -> bool {
        if pattern == "*" {
            return true;
        }
        if let Some(ext) = pattern.strip_prefix("*.") {
            return filename.ends_with(&format!(".{}", ext));
        }
        if let Some(prefix) = pattern.strip_suffix('*') {
            return filename.starts_with(prefix);
        }
        if let Some(suffix) = pattern.strip_prefix('*') {
            return filename.ends_with(suffix);
        }
        filename == pattern
    }

    match fs::read_dir(&dir) {
        Ok(entries) => {
            let matches: Vec<Value> = entries
                .flatten()
                .filter_map(|e| {
                    let name = e.file_name().into_string().ok()?;
                    if matches_pattern(&name, &pattern) {
                        Some(Value::text(e.path().to_string_lossy().to_string()))
                    } else {
                        None
                    }
                })
                .collect();
            Ok(Value::array(matches))
        }
        Err(_) => Ok(Value::array(vec![])),
    }
}

/// Glob directory
pub fn rt_dir_glob(args: &[Value]) -> Result<Value, CompileError> {
    rt_file_find(args)
}

/// Create directory with all parents
pub fn rt_dir_create_all(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    match fs::create_dir_all(&path) {
        Ok(_) => Ok(Value::Bool(true)),
        Err(_) => Ok(Value::Bool(false)),
    }
}

/// Walk directory recursively
pub fn rt_dir_walk(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;

    fn walk_recursive(dir: &Path, results: &mut Vec<Value>) {
        if let Ok(entries) = fs::read_dir(dir) {
            for entry in entries.flatten() {
                let path = entry.path();
                let Ok(file_type) = entry.file_type() else {
                    continue;
                };
                if file_type.is_dir() {
                    walk_recursive(&path, results);
                } else {
                    results.push(Value::text(path.to_string_lossy().to_string()));
                }
            }
        }
    }

    let mut results = Vec::new();
    walk_recursive(Path::new(&path), &mut results);
    Ok(Value::array(results))
}

/// Recursive file listing filtered by extension: `rt_list_dir_recursive(path, ext) -> [text]`.
///
/// Mirrors the only native definition, `src/runtime/runtime_core_io_exports.c`
/// (the symbol is in neither the JIT `RuntimeFuncSpec` table nor the Rust
/// runtime): `ext` may be `"spl"` or `".spl"`, an empty `ext` lists every file,
/// the suffix is matched on the entry name, directories are entered without
/// following symlinks (C uses `lstat`; symlinks are emitted as files when they
/// match), nesting is capped at 64 levels, and a missing or unreadable
/// directory yields an empty array. Live caller: `80.driver/project.spl`
/// (`list_dir_recursive(source_root, ".spl")`), which died in the interpreter
/// with "unknown extern function: rt_list_dir_recursive".
pub fn rt_list_dir_recursive(args: &[Value]) -> Result<Value, CompileError> {
    const MAX_DEPTH: usize = 64;

    let path = extract_path(args, 0)?;
    let ext = extract_content(args, 1)?;
    let suffix = if ext.is_empty() || ext.starts_with('.') { ext } else { format!(".{ext}") };

    fn walk(dir: &Path, suffix: &str, depth: usize, results: &mut Vec<Value>) {
        if depth > MAX_DEPTH {
            return;
        }
        let Ok(entries) = fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let Ok(file_type) = entry.file_type() else {
                continue;
            };
            let full = entry.path();
            if file_type.is_dir() {
                walk(&full, suffix, depth + 1, results);
            } else if entry.file_name().to_string_lossy().ends_with(suffix) {
                results.push(Value::text(full.to_string_lossy().to_string()));
            }
        }
    }

    let mut results = Vec::new();
    walk(Path::new(&path), &suffix, 0, &mut results);
    Ok(Value::array(results))
}

/// Get current directory.
///
/// Returns a bare `Value::Str` on success and an empty string on failure --
/// NOT an `Option::Some`/`None`-wrapped enum. The sole real `.spl` call site
/// (`src/compiler_rust/lib/std/src/infra/file_io.spl`, `current_dir()`)
/// declares this extern as returning a plain `text` and consumes the result
/// directly with no `Some(...)`/`None` unwrap; the sibling `rt_get_cwd`
/// below was added as a same-behavior workaround rather than fixing this
/// function at its root (see doc
/// rt_file_read_lines_current_dir_optionwrap_2026-07-18.md). Same
/// make_some/make_none latent bug already fixed for `rt_file_read_bytes`
/// (commit fec74762272) and `rt_file_read_lines` above.
pub fn rt_current_dir(_args: &[Value]) -> Result<Value, CompileError> {
    match std::env::current_dir() {
        Ok(cwd) => Ok(Value::text(cwd.to_string_lossy().to_string())),
        Err(_) => Ok(Value::text(String::new())),
    }
}

/// Get current directory (returns plain text, for spm compatibility)
pub fn rt_get_cwd(_args: &[Value]) -> Result<Value, CompileError> {
    match std::env::current_dir() {
        Ok(cwd) => Ok(Value::text(cwd.to_string_lossy().to_string())),
        Err(_) => Ok(Value::text(String::new())),
    }
}

/// Set current directory
pub fn rt_set_current_dir(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    match std::env::set_current_dir(&path) {
        Ok(_) => Ok(Value::Bool(true)),
        Err(_) => Ok(Value::Bool(false)),
    }
}

/// Protected paths list
const PROTECTED_PATHS: &[&str] = &[
    "/", "/home", "/usr", "/bin", "/sbin", "/etc", "/var", "/tmp", "/opt", "/lib", "/lib64", "/boot", "/dev", "/proc",
    "/sys", "/root",
];

fn is_protected_path(path: &Path) -> bool {
    let components: Vec<_> = path.components().collect();
    if components.len() <= 2 {
        return true;
    }

    let path_str = path.to_string_lossy();
    for protected in PROTECTED_PATHS {
        if path_str.as_ref() == *protected {
            return true;
        }
    }

    if let Some(home) = std::env::var_os("HOME") {
        if path == Path::new(&home) {
            return true;
        }
    }

    false
}

/// Remove directory recursively (with safety)
pub fn rt_dir_remove_all(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let path_obj = Path::new(&path);

    // Canonicalize first
    let canonical = match path_obj.canonicalize() {
        Ok(p) => p,
        Err(_) => return Ok(Value::Bool(false)),
    };

    if is_protected_path(&canonical) {
        eprintln!(
            "rt_dir_remove_all: Refusing to remove protected path: {}",
            canonical.display()
        );
        return Ok(Value::Bool(false));
    }

    match fs::remove_dir_all(&canonical) {
        Ok(_) => Ok(Value::Bool(true)),
        Err(_) => Ok(Value::Bool(false)),
    }
}

// ============================================================================
// File Descriptor Operations
// ============================================================================

/// Open file and return a real descriptor (-1 on error), mirroring the
/// runtime's `rt_file_open` (mode 0=ReadOnly, 1=ReadWrite, 2=WriteOnly, 3=ReadWrite+create).
pub fn rt_file_open(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let mode = match args.get(1) {
        Some(Value::Int(n)) => *n,
        _ => 0,
    };
    #[cfg(unix)]
    {
        use std::os::unix::io::IntoRawFd;
        let result = match mode {
            0 => OpenOptions::new().read(true).open(&path),
            1 => OpenOptions::new().read(true).write(true).open(&path),
            2 => OpenOptions::new().write(true).open(&path),
            3 => OpenOptions::new().read(true).write(true).create(true).open(&path),
            _ => return Ok(Value::Int(-1)),
        };
        match result {
            Ok(file) => Ok(Value::Int(i64::from(file.into_raw_fd()))),
            Err(_) => Ok(Value::Int(-1)),
        }
    }
    #[cfg(windows)]
    {
        // CRT descriptor from the runtime, the kind rt_fd_pread/pwrite resolve.
        let fd = unsafe {
            simple_runtime::value::sffi::file_io::descriptor::rt_file_open(path.as_ptr(), path.len() as u64, mode as i32)
        };
        Ok(Value::Int(i64::from(fd)))
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (path, mode);
        Ok(Value::Int(-1))
    }
}

/// Get file size
pub fn rt_file_get_size(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(-1))
}

/// Close a descriptor opened by `rt_file_open`; true when close(2) succeeded.
pub fn rt_file_close(args: &[Value]) -> Result<Value, CompileError> {
    let fd = match args.first() {
        Some(Value::Int(n)) if *n >= 0 && *n <= i64::from(i32::MAX) => *n as i32,
        _ => return Ok(Value::Bool(false)),
    };
    #[cfg(unix)]
    {
        Ok(Value::Bool(unsafe { libc::close(fd) } == 0))
    }
    #[cfg(windows)]
    {
        Ok(Value::Bool(simple_runtime::value::sffi::file_io::descriptor::rt_file_close(fd) != 0))
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = fd;
        Ok(Value::Bool(false))
    }
}

/// `EINVAL`, spelled literally rather than as `libc::EINVAL`.
///
/// The argument-validation failure below is on the SHARED path, not inside a
/// `#[cfg(unix)]` block, so it is compiled on Windows too -- where the `libc`
/// crate is not linked at all (`compiler/Cargo.toml` gates it to
/// `[target.'cfg(unix)'.dependencies]`). Same reasoning as the literal
/// `ENOSYS` returns in the `#[cfg(not(unix))]` branches further down.
///
/// The `const` assertion below is the proof that this changes nothing on unix:
/// it fails the build if the platform's `libc::EINVAL` is ever not 22.
const EINVAL: i32 = 22;
#[cfg(unix)]
const _: () = assert!(EINVAL == libc::EINVAL);

fn fd_positioned_args(name: &str, args: &[Value]) -> Result<Option<(i32, i64, i64, i64)>, CompileError> {
    if args.len() != 4 {
        return Err(CompileError::runtime(&format!(
            "{name} requires 4 arguments (fd, buffer, len, offset)"
        )));
    }
    let fd = args[0].as_int()?;
    let buffer = args[1].as_int()?;
    let len = args[2].as_int()?;
    let offset = args[3].as_int()?;
    if fd < 0 || fd > i64::from(i32::MAX) || buffer <= 0 || len < 0 || offset < 0 {
        return Ok(None);
    }
    Ok(Some((fd as i32, buffer, len, offset)))
}

/// Exact `pread(2)` into a caller-owned buffer address; bytes read or `-errno`.
pub fn rt_fd_pread(args: &[Value]) -> Result<Value, CompileError> {
    let Some((fd, buffer, len, offset)) = fd_positioned_args("rt_fd_pread", args)? else {
        return Ok(Value::Int(-i64::from(EINVAL)));
    };
    #[cfg(unix)]
    {
        let n = unsafe { libc::pread(fd, buffer as *mut libc::c_void, len as usize, offset as libc::off_t) };
        if n < 0 {
            let code = std::io::Error::last_os_error().raw_os_error().unwrap_or(libc::EIO);
            return Ok(Value::Int(-i64::from(code)));
        }
        Ok(Value::Int(n as i64))
    }
    #[cfg(windows)]
    {
        Ok(Value::Int(unsafe {
            simple_runtime::value::sffi::file_io::descriptor::windows_positioned::pread(fd, buffer as *mut u8, len, offset)
        }))
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (fd, buffer, len, offset);
        Ok(Value::Int(-38)) // ENOSYS
    }
}

/// Exact `pwrite(2)` from a caller-owned buffer address; bytes written or `-errno`.
pub fn rt_fd_pwrite(args: &[Value]) -> Result<Value, CompileError> {
    let Some((fd, buffer, len, offset)) = fd_positioned_args("rt_fd_pwrite", args)? else {
        return Ok(Value::Int(-i64::from(EINVAL)));
    };
    #[cfg(unix)]
    {
        let n = unsafe { libc::pwrite(fd, buffer as *const libc::c_void, len as usize, offset as libc::off_t) };
        if n < 0 {
            let code = std::io::Error::last_os_error().raw_os_error().unwrap_or(libc::EIO);
            return Ok(Value::Int(-i64::from(code)));
        }
        Ok(Value::Int(n as i64))
    }
    #[cfg(windows)]
    {
        Ok(Value::Int(unsafe {
            simple_runtime::value::sffi::file_io::descriptor::windows_positioned::pwrite(fd, buffer as *const u8, len, offset)
        }))
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (fd, buffer, len, offset);
        Ok(Value::Int(-38)) // ENOSYS
    }
}

// ============================================================================
// Path Operations
// ============================================================================

/// Get basename
pub fn rt_path_basename(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let basename = Path::new(&path).file_name().and_then(|s| s.to_str()).unwrap_or("");
    Ok(Value::text(basename.to_string()))
}

/// Final path component, with the runtime's '/'-only rules
pub fn rt_path_filename(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    Ok(Value::text(simple_runtime::value::path_component(&path, false).to_string()))
}

/// Extension of the final path component, without the dot
pub fn rt_path_extension(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    Ok(Value::text(simple_runtime::value::path_component(&path, true).to_string()))
}

/// Get dirname
pub fn rt_path_dirname(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let dirname = Path::new(&path).parent().and_then(|p| p.to_str()).unwrap_or("");
    Ok(Value::text(dirname.to_string()))
}

/// Get extension
pub fn rt_path_ext(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let ext = Path::new(&path).extension().and_then(|s| s.to_str()).unwrap_or("");
    Ok(Value::text(ext.to_string()))
}

/// Get absolute path. Resolves symlinks when the path exists; otherwise joins
/// it onto the cwd, matching the runtime's `rt_path_absolute`
/// (runtime/src/value/sffi/file_io/path.rs). Returns `Value::Nil` when the
/// path is relative, does not exist, and the cwd cannot be read: returning the
/// relative input would be a silent default. Simple externs under src/{lib,app,compiler,os} declare it `-> text?`.
pub fn rt_path_absolute(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let p = Path::new(&path);
    if let Ok(canonical) = p.canonicalize() {
        return Ok(Value::text(strip_verbatim_prefix(canonical.to_string_lossy().to_string())));
    }
    match absolute_against_cwd(p, std::env::current_dir) {
        Some(abs) => Ok(Value::text(abs.to_string_lossy().to_string())),
        None => Ok(Value::Nil),
    }
}

/// Make `p` absolute without touching the filesystem. `cwd` is only called for
/// a relative path; its failure yields `None` (never the relative input).
fn absolute_against_cwd(
    p: &Path,
    cwd: impl FnOnce() -> std::io::Result<std::path::PathBuf>,
) -> Option<std::path::PathBuf> {
    if p.is_absolute() {
        return Some(p.to_path_buf());
    }
    cwd().ok().map(|dir| dir.join(p))
}

/// Get path separator
pub fn rt_path_separator(_args: &[Value]) -> Result<Value, CompileError> {
    #[cfg(target_os = "windows")]
    return Ok(Value::text("\\".to_string()));
    #[cfg(not(target_os = "windows"))]
    Ok(Value::text("/".to_string()))
}

/// Get file stem
pub fn rt_path_stem(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let stem = Path::new(&path).file_stem().and_then(|s| s.to_str()).unwrap_or("");
    Ok(Value::text(stem.to_string()))
}

/// Get relative path
pub fn rt_path_relative(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let base = extract_path(args, 1)?;

    let path_obj = Path::new(&path);
    let base_obj = Path::new(&base);

    match path_obj.strip_prefix(base_obj) {
        Ok(relative) => Ok(Value::text(relative.to_string_lossy().to_string())),
        Err(_) => Ok(Value::text(path)),
    }
}

/// Join paths
pub fn rt_path_join(args: &[Value]) -> Result<Value, CompileError> {
    let path1 = extract_path(args, 0)?;
    let path2 = extract_path(args, 1)?;

    let joined = Path::new(&path1).join(&path2);
    Ok(Value::text(joined.to_string_lossy().to_string()))
}

/// Normalize path lexically, matching `simple_runtime::value::normalize_lexical_path`.
pub fn rt_path_normalize(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    Ok(Value::text(simple_runtime::value::normalize_lexical_path(&path)))
}

// ============================================================================
// File Locking
// ============================================================================

/// Acquire a file lock backed by an OS advisory lock on the supplied `path`
/// (flock on Unix, LockFileEx on Windows, via `File::try_lock`). This is the
/// same file the native C and Rust providers lock; no suffix is appended.
///
/// The OS releases the lock when the holder dies, so a crashed holder never
/// needs time-based "stale" detection and a live holder can never be displaced
/// no matter how long it holds the lock. The lock file itself is left in place
/// on unlock (deleting it would let a waiter lock an orphaned inode).
///
/// Nonpositive timeouts try exactly once; a positive timeout polls until the
/// deadline.
///
/// Callable from Simple as: `rt_file_lock(path, timeout_secs)`
///
/// Returns lock handle (>0) on success, -1 on failure
pub fn rt_file_lock(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let timeout_secs = match args.get(1) {
        Some(Value::Int(n)) => *n,
        _ => 10, // default 10 seconds
    };

    let lock_path = std::path::PathBuf::from(path);

    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(timeout_secs.max(0) as u64);
    let mut backoff_ms = 10u64;

    loop {
        let file = match OpenOptions::new().read(true).write(true).create(true).truncate(false).open(&lock_path) {
            Ok(f) => f,
            Err(_) => return Ok(Value::Int(-1)),
        };
        match file.try_lock() {
            Ok(()) => {
                // Leave the lock file's contents untouched (matching the native C
                // and Rust runtimes: e.g. `.publication.lock` must stay 0 bytes).
                let mut state = LOCK_HANDLES.lock().unwrap();
                let state = state.get_or_insert_with(LockState::new);
                let handle = state.next_id;
                state.next_id += 1;
                state.handles.insert(handle, file);
                return Ok(Value::Int(handle));
            }
            Err(_) => {
                drop(file);
                if std::time::Instant::now() >= deadline {
                    return Ok(Value::Int(-1));
                }
                std::thread::sleep(std::time::Duration::from_millis(backoff_ms));
                backoff_ms = (backoff_ms * 2).min(500);
            }
        }
    }
}

/// Release a file lock by handle
///
/// Callable from Simple as: `rt_file_unlock(handle)`
pub fn rt_file_unlock(args: &[Value]) -> Result<Value, CompileError> {
    let handle = match args.first() {
        Some(Value::Int(n)) => *n,
        _ => return Ok(Value::Bool(false)),
    };

    let mut state = LOCK_HANDLES.lock().unwrap();
    if let Some(state) = state.as_mut() {
        if state.handles.remove(&handle).is_some() {
            return Ok(Value::Bool(true));
        }
    }
    Ok(Value::Bool(false))
}

// ============================================================================
// System Info
// ============================================================================

/// Get current process PID
/// Windows kernel object identity (`CompareObjectHandles`); delegates to the
/// runtime twin. Non-integer handles fail closed as "not identical" (0).
pub fn rt_win_compare_object_handles(args: &[Value]) -> Result<Value, CompileError> {
    let (Some(Value::Int(first)), Some(Value::Int(second))) = (args.first(), args.get(1)) else {
        return Ok(Value::Int(0));
    };
    Ok(Value::Int(
        simple_runtime::value::sffi::rt_win_compare_object_handles(*first, *second) as i64,
    ))
}

/// Interpreter twin matching `simple_runtime::value::sffi::rt_windows_pty_owner_thread_guard_v1`.
pub fn rt_windows_pty_owner_thread_guard_v1(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(unsafe {
        simple_runtime::value::sffi::rt_windows_pty_owner_thread_guard_v1()
    }))
}

/// Interpreter twin matching `simple_runtime::value::sffi::rt_windows_pipe_file_mode_v1`.
pub fn rt_windows_pipe_file_mode_v1(args: &[Value]) -> Result<Value, CompileError> {
    let (
        Some(Value::Int(handle)),
        Some(Value::Int(storage)),
        Some(Value::Int(mode_out)),
        Some(Value::Int(operation)),
    ) = (args.first(), args.get(1), args.get(2), args.get(3))
    else {
        return Ok(Value::Int(-1));
    };
    Ok(Value::Int(unsafe {
        simple_runtime::value::sffi::rt_windows_pipe_file_mode_v1(*handle, *storage, *mode_out, *operation as i32)
    }))
}

/// Interpreter twins matching `runtime/src/value/sffi/file_io/workspace_storage_v1.rs`:
/// retain the explicit fail-closed `-95` / `""` capability-absent semantics.
pub fn rt_workspace_storage_fail_closed_int(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(-95))
}

pub fn rt_workspace_storage_fail_closed_text(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::text(String::new()))
}

pub fn rt_getpid(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(std::process::id() as i64))
}

pub fn rt_getppid(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(simple_runtime::value::rt_getppid()))
}

/// `rt_parent_watchdog_start(expected_ppid: i64, interval_ms: i64) -> i64`
pub fn rt_parent_watchdog_start(args: &[Value]) -> Result<Value, CompileError> {
    let int_at = |i: usize| -> Result<i64, CompileError> {
        match args.get(i) {
            Some(Value::Int(n)) => Ok(*n),
            _ => {
                let ctx = ErrorContext::new()
                    .with_code(codes::TYPE_MISMATCH)
                    .with_help("rt_parent_watchdog_start(expected_ppid: i64, interval_ms: i64)");
                Err(CompileError::semantic_with_context(
                    "rt_parent_watchdog_start expects two i64 arguments".to_string(),
                    ctx,
                ))
            }
        }
    };
    Ok(Value::Int(simple_runtime::value::rt_parent_watchdog_start(int_at(0)?, int_at(1)?)))
}

/// Host target architecture code for backend selection:
/// 0 = x86_64, 1 = aarch64, 2 = riscv64, -1 = other/unknown (matches
/// `runtime_native.c` and compiled `env_process.rs` so 32-bit hosts fall
/// through to `host_arch()`).
pub fn rt_get_host_target_code(_args: &[Value]) -> Result<Value, CompileError> {
    let code = match std::env::consts::ARCH {
        "x86_64" => 0,
        "aarch64" | "arm64" => 1,
        "riscv64" => 2,
        _ => -1,
    };
    Ok(Value::Int(code))
}

/// Check if a process with given PID exists
pub fn rt_process_exists(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::semantic(
            "rt_process_exists() expects 1 argument (pid: i64)",
        ));
    }

    let pid = match &args[0] {
        Value::Int(i) => *i,
        _ => return Err(CompileError::semantic("rt_process_exists() expects i64 argument")),
    };

    // kill(pid, 0), as the runtime's rt_process_exists does. `/proc/<pid>`
    // does not exist on macOS or the BSDs, so the old probe reported every
    // live process as absent there. EPERM means the process exists but
    // belongs to another user.
    #[cfg(unix)]
    {
        if pid <= 0 || pid > libc::pid_t::MAX as i64 {
            return Ok(Value::Bool(false));
        }
        let result = unsafe { libc::kill(pid as libc::pid_t, 0) };
        let exists =
            result == 0 || std::io::Error::last_os_error().raw_os_error() == Some(libc::EPERM);
        Ok(Value::Bool(exists))
    }

    #[cfg(windows)]
    {
        use windows_sys::Win32::Foundation::{CloseHandle, GetLastError, ERROR_ACCESS_DENIED, WAIT_TIMEOUT};
        use windows_sys::Win32::System::Threading::{
            OpenProcess, WaitForSingleObject, PROCESS_QUERY_LIMITED_INFORMATION, PROCESS_SYNCHRONIZE,
        };
        if pid <= 0 || pid > u32::MAX as i64 {
            return Ok(Value::Bool(false));
        }
        let exists = unsafe {
            let handle = OpenProcess(PROCESS_SYNCHRONIZE | PROCESS_QUERY_LIMITED_INFORMATION, 0, pid as u32);
            if handle.is_null() {
                // A live process we may not inspect still exists.
                GetLastError() == ERROR_ACCESS_DENIED
            } else {
                // Not the exit code: a process that exits with 259 would read
                // as STILL_ACTIVE forever.
                let alive = WaitForSingleObject(handle, 0) == WAIT_TIMEOUT;
                CloseHandle(handle);
                alive
            }
        };
        Ok(Value::Bool(exists))
    }

    #[cfg(not(any(unix, windows)))]
    {
        // Fallback for other hosts: assume the process might exist.
        Ok(Value::Bool(true))
    }
}

/// Get hostname
pub fn rt_hostname(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::text(get_hostname()))
}

fn get_hostname() -> String {
    // Try /etc/hostname on Linux
    if let Ok(h) = fs::read_to_string("/etc/hostname") {
        let trimmed = h.trim().to_string();
        if !trimmed.is_empty() {
            return trimmed;
        }
    }
    // Fallback to HOSTNAME env var
    std::env::var("HOSTNAME").unwrap_or_else(|_| "unknown".to_string())
}

/// Get number of CPU cores
pub fn rt_system_cpu_count(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(
        std::thread::available_parallelism()
            .map(|n| n.get() as i64)
            .unwrap_or(1),
    ))
}

/// Get monotonic time in milliseconds.
///
/// Backed by `std::time::Instant`, which is a genuinely monotonic clock: it
/// never jumps backwards on an NTP step or a manual wall-clock change. The
/// previous `SystemTime`/`UNIX_EPOCH` implementation was a WALL clock, so any
/// duration measured across a clock correction was wrong (and could be
/// negative), corrupting every latency measurement taken through this extern.
///
/// `Instant` has no absolute epoch, so the returned value is milliseconds on the
/// interpreter's shared nonzero monotonic scale (`interp_monotonic_nanos`). Only
/// DIFFERENCES between two readings are meaningful — which is all a monotonic
/// clock ever promised. Callers that need a wall-clock timestamp must use
/// `rt_time_now_ms` / `rt_time_now_unix_micros` instead.
pub fn rt_time_now_monotonic_ms(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(super::time::interp_monotonic_nanos() / 1_000_000))
}

// ========================================================================
// POSIX-style file I/O externs (matching C runtime signatures in runtime.c)
// ========================================================================

pub fn rt_mkdir(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        let mode = if args.len() > 1 {
            match &args[1] {
                Value::Int(m) => *m as u32,
                _ => 0o755,
            }
        } else {
            0o755
        };
        let mut builder = fs::DirBuilder::new();
        builder.mode(mode);
        match builder.create(&path) {
            Ok(_) => Ok(Value::Int(0)),
            Err(e) => Ok(Value::Int(-(errno_from_io_error(&e)))),
        }
    }
    #[cfg(not(unix))]
    {
        match fs::create_dir(&path) {
            Ok(_) => Ok(Value::Int(0)),
            Err(e) => Ok(Value::Int(-(errno_from_io_error(&e)))),
        }
    }
}

pub fn rt_remove(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let p = Path::new(&path);
    let result = if p.is_dir() {
        fs::remove_dir(p)
    } else {
        fs::remove_file(p)
    };
    match result {
        Ok(_) => Ok(Value::Int(0)),
        Err(e) => Ok(Value::Int(-(errno_from_io_error(&e)))),
    }
}

struct StatHandle {
    size: i64,
    mtime: i64,
    is_dir: bool,
    is_file: bool,
    is_symlink: bool,
    readonly: bool,
    created: i64,
}

static STAT_HANDLES: std::sync::Mutex<Vec<Option<StatHandle>>> = std::sync::Mutex::new(Vec::new());

fn stat_path_is_symlink(path: &str) -> bool {
    let meta = match fs::symlink_metadata(path) {
        Ok(meta) => meta,
        Err(_) => return false,
    };
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        return meta.file_attributes() & 0x400 != 0;
    }
    #[cfg(not(windows))]
    meta.file_type().is_symlink()
}

#[cfg(any(target_os = "macos", target_os = "freebsd", windows))]
fn stat_created_seconds(meta: &fs::Metadata) -> i64 {
    use std::time::UNIX_EPOCH;
    meta.created()
        .ok()
        .and_then(|time| time.duration_since(UNIX_EPOCH).ok())
        .map(|duration| duration.as_secs() as i64)
        .unwrap_or(0)
}

#[cfg(not(any(target_os = "macos", target_os = "freebsd", windows)))]
fn stat_created_seconds(_meta: &fs::Metadata) -> i64 {
    0
}

pub fn rt_stat_open(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let meta = match fs::metadata(&path) {
        Ok(m) => m,
        Err(_) => return Ok(Value::Int(0)),
    };
    let mtime = {
        use std::time::UNIX_EPOCH;
        meta.modified()
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map(|d| d.as_secs() as i64)
            .unwrap_or(0)
    };
    let handle = StatHandle {
        size: meta.len() as i64,
        mtime,
        is_dir: meta.is_dir(),
        is_file: meta.is_file(),
        is_symlink: stat_path_is_symlink(&path),
        readonly: meta.permissions().readonly(),
        created: stat_created_seconds(&meta),
    };
    let mut handles = STAT_HANDLES.lock().unwrap();
    for (i, slot) in handles.iter_mut().enumerate() {
        if slot.is_none() {
            *slot = Some(handle);
            return Ok(Value::Int((i + 1) as i64));
        }
    }
    handles.push(Some(handle));
    Ok(Value::Int(handles.len() as i64))
}

pub fn rt_file_stat_size(args: &[Value]) -> Result<Value, CompileError> {
    let h = if let Value::Int(v) = &args[0] {
        (*v - 1) as usize
    } else {
        return Ok(Value::Int(0));
    };
    let handles = STAT_HANDLES.lock().unwrap();
    Ok(Value::Int(
        handles.get(h).and_then(|s| s.as_ref()).map(|s| s.size).unwrap_or(0),
    ))
}

pub fn rt_file_stat_mtime(args: &[Value]) -> Result<Value, CompileError> {
    let h = if let Value::Int(v) = &args[0] {
        (*v - 1) as usize
    } else {
        return Ok(Value::Int(0));
    };
    let handles = STAT_HANDLES.lock().unwrap();
    Ok(Value::Int(
        handles.get(h).and_then(|s| s.as_ref()).map(|s| s.mtime).unwrap_or(0),
    ))
}

pub fn rt_file_stat_is_dir(args: &[Value]) -> Result<Value, CompileError> {
    let h = if let Value::Int(v) = &args[0] {
        (*v - 1) as usize
    } else {
        return Ok(Value::Bool(false));
    };
    let handles = STAT_HANDLES.lock().unwrap();
    Ok(Value::Bool(
        handles
            .get(h)
            .and_then(|s| s.as_ref())
            .map(|s| s.is_dir)
            .unwrap_or(false),
    ))
}

pub fn rt_file_stat_is_file(args: &[Value]) -> Result<Value, CompileError> {
    let h = if let Value::Int(v) = &args[0] {
        (*v - 1) as usize
    } else {
        return Ok(Value::Bool(false));
    };
    let handles = STAT_HANDLES.lock().unwrap();
    Ok(Value::Bool(
        handles
            .get(h)
            .and_then(|s| s.as_ref())
            .map(|s| s.is_file)
            .unwrap_or(false),
    ))
}

pub fn rt_file_stat_is_symlink(args: &[Value]) -> Result<Value, CompileError> {
    let h = if let Value::Int(v) = &args[0] {
        (*v - 1) as usize
    } else {
        return Ok(Value::Bool(false));
    };
    let handles = STAT_HANDLES.lock().unwrap();
    Ok(Value::Bool(
        handles
            .get(h)
            .and_then(|s| s.as_ref())
            .map(|s| s.is_symlink)
            .unwrap_or(false),
    ))
}

pub fn rt_file_is_regular_no_follow(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let regular = fs::symlink_metadata(path)
        .map(|metadata| metadata.file_type().is_file())
        .unwrap_or(false);
    Ok(Value::Bool(regular))
}

#[cfg(unix)]
pub(super) fn safe_artifact_open_root(root: &str) -> Option<i32> {
    if !root.starts_with('/') || root.len() > 4095 || root.contains("//") || (root != "/" && root.ends_with('/')) {
        return None;
    }
    let components: Vec<&str> = root.split('/').skip(1).filter(|part| !part.is_empty()).collect();
    if components
        .iter()
        .any(|part| *part == "." || *part == ".." || part.len() > 255 || part.as_bytes().contains(&0))
    {
        return None;
    }
    let slash = CString::new("/").ok()?;
    let mut current = unsafe {
        libc::open(
            slash.as_ptr(),
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
        )
    };
    if current < 0 {
        return None;
    }
    for component in components {
        let component = match CString::new(component.as_bytes()) {
            Ok(value) => value,
            Err(_) => {
                unsafe { libc::close(current) };
                return None;
            }
        };
        let mut retries = 0;
        let next = loop {
            let fd = unsafe {
                libc::openat(
                    current,
                    component.as_ptr(),
                    libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                )
            };
            if fd >= 0 || std::io::Error::last_os_error().raw_os_error() != Some(libc::EINTR) || retries >= 31 {
                break fd;
            }
            retries += 1;
        };
        if next < 0 || unsafe { libc::close(current) } != 0 {
            if next >= 0 {
                unsafe { libc::close(next) };
            }
            return None;
        }
        current = next;
    }
    Some(current)
}

#[cfg(target_os = "linux")]
#[repr(C)]
struct SafeArtifactOpenHow {
    flags: u64,
    mode: u64,
    resolve: u64,
}

#[cfg(target_os = "linux")]
fn safe_artifact_open_beneath(root_fd: i32, relative: &str, flags: i32, mode: u32) -> i32 {
    let Ok(relative) = CString::new(relative.as_bytes()) else {
        return -1;
    };
    let how = SafeArtifactOpenHow {
        flags: flags as u64,
        mode: mode as u64,
        resolve: 0x01 | 0x02 | 0x04 | 0x08,
    };
    let mut retries = 0;
    loop {
        let fd = unsafe {
            libc::syscall(
                libc::SYS_openat2,
                root_fd,
                relative.as_ptr(),
                &how,
                std::mem::size_of::<SafeArtifactOpenHow>(),
            ) as i32
        };
        if fd >= 0 || std::io::Error::last_os_error().raw_os_error() != Some(libc::EINTR) || retries >= 31 {
            return fd;
        }
        retries += 1;
    }
}

pub fn rt_hosted_safe_artifact_root_open_v1(args: &[Value]) -> Result<Value, CompileError> {
    let root = extract_path(args, 0)?;
    #[cfg(target_os = "linux")]
    let handle = safe_artifact_open_root(&root).map(i64::from).unwrap_or(-1);
    #[cfg(not(target_os = "linux"))]
    let handle = {
        let _ = root;
        -1
    };
    Ok(Value::Int(handle))
}

pub fn rt_hosted_safe_artifact_root_close_v1(args: &[Value]) -> Result<Value, CompileError> {
    let handle = args.first().map(Value::as_int).transpose()?.unwrap_or(-1);
    #[cfg(target_os = "linux")]
    let closed = handle >= 0 && handle <= i32::MAX as i64 && unsafe { libc::close(handle as i32) } == 0;
    #[cfg(not(target_os = "linux"))]
    let closed = false;
    Ok(Value::Bool(closed))
}

/// Descriptor-bound bounded read for the Pure Simple hosted-artifact owner.
/// Nil is the sole fail-closed provider result; an empty array is valid.
pub fn rt_hosted_safe_artifact_read_v1(args: &[Value]) -> Result<Value, CompileError> {
    let root_handle = args.first().map(Value::as_int).transpose()?.unwrap_or(-1);
    let relative = extract_path(args, 1)?;
    let max_bytes = match args.get(2) {
        Some(value) => value.as_int()?,
        None => -1,
    };
    if max_bytes < 0 || max_bytes > 16_777_216 {
        return Ok(Value::Nil);
    }
    #[cfg(not(unix))]
    {
        let _ = (root_handle, relative);
        return Ok(Value::Nil);
    }
    #[cfg(unix)]
    {
        if root_handle < 0 || root_handle > i32::MAX as i64 {
            return Ok(Value::Nil);
        }
        let root_fd = root_handle as i32;
        let mut root_identity: libc::stat = unsafe { std::mem::zeroed() };
        if unsafe { libc::fstat(root_fd, &mut root_identity) } != 0 {
            return Ok(Value::Nil);
        }
        #[cfg(target_os = "linux")]
        let fd = safe_artifact_open_beneath(root_fd, &relative, libc::O_RDONLY | libc::O_CLOEXEC, 0);
        #[cfg(not(target_os = "linux"))]
        let fd = -1;
        let mut ok = fd >= 0;
        let mut before: libc::stat = unsafe { std::mem::zeroed() };
        if ok {
            ok = unsafe { libc::fstat(fd, &mut before) } == 0
        }
        if ok {
            ok = before.st_dev == root_identity.st_dev
                && (before.st_mode & libc::S_IFMT) == libc::S_IFREG
                && before.st_size >= 0
                && before.st_size <= max_bytes
        }
        let wanted = if ok { before.st_size as usize } else { 0 };
        let mut bytes = vec![0u8; wanted];
        let mut used = 0usize;
        let mut retries = 0;
        while ok && used < wanted {
            let count = unsafe { libc::read(fd, bytes[used..].as_mut_ptr().cast(), wanted - used) };
            if count > 0 {
                used += count as usize;
                retries = 0;
                continue;
            }
            if count < 0 && std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR) && retries < 31 {
                retries += 1;
                continue;
            }
            ok = false;
        }
        let mut after: libc::stat = unsafe { std::mem::zeroed() };
        if ok {
            ok = unsafe { libc::fstat(fd, &mut after) } == 0
        }
        if ok {
            ok = before.st_dev == after.st_dev
                && before.st_ino == after.st_ino
                && before.st_mode == after.st_mode
                && before.st_size == after.st_size
                && before.st_mtime == after.st_mtime
                && before.st_ctime == after.st_ctime;
            // The `libc` crate exposes the sub-second stamps under the same
            // `st_{m,c}time_nsec` names on Apple targets as on Linux/Android --
            // Apple's native `st_mtimespec`/`st_ctimespec` `timespec` fields are
            // flattened by the crate and are NOT reachable by those names.
            #[cfg(any(target_os = "linux", target_os = "android", target_os = "macos", target_os = "ios"))]
            {
                ok = ok && before.st_mtime_nsec == after.st_mtime_nsec && before.st_ctime_nsec == after.st_ctime_nsec;
            }
        }
        if fd >= 0 && unsafe { libc::close(fd) } != 0 {
            ok = false
        }
        if ok {
            Ok(Value::byte_array(bytes))
        } else {
            bytes.fill(0);
            Ok(Value::Nil)
        }
    }
}

/// Unnamed private staging plus absent-destination publication.  Status:
/// 0 durable success, -2 already exists, -3 unsupported, -4 published but the
/// directory/close durability fence failed, -1 all other fail-closed errors.
pub fn rt_hosted_safe_artifact_publish_v1(args: &[Value]) -> Result<Value, CompileError> {
    let root_handle = args.first().map(Value::as_int).transpose()?.unwrap_or(-1);
    let relative = extract_path(args, 1)?;
    let Some(payload) = args.get(2).and_then(Value::byte_array_view) else {
        return Ok(Value::Int(-1));
    };
    let max_bytes = match args.get(3) {
        Some(value) => value.as_int()?,
        None => -1,
    };
    if max_bytes < 0 || max_bytes > 16_777_216 || payload.len() > max_bytes as usize {
        return Ok(Value::Int(-1));
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (root_handle, relative, payload);
        return Ok(Value::Int(-3));
    }
    #[cfg(target_os = "linux")]
    {
        if root_handle < 0 || root_handle > i32::MAX as i64 {
            return Ok(Value::Int(-1));
        }
        let root_fd = root_handle as i32;
        let (parent_path, leaf_text) = match relative.rsplit_once('/') {
            Some((parent, leaf)) if !parent.is_empty() && !leaf.is_empty() => (parent, leaf),
            None => (".", relative.as_str()),
            _ => return Ok(Value::Int(-1)),
        };
        let Ok(leaf) = CString::new(leaf_text.as_bytes()) else {
            return Ok(Value::Int(-1));
        };
        let parent_fd = safe_artifact_open_beneath(
            root_fd,
            parent_path,
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
            0,
        );
        if parent_fd < 0 {
            return Ok(Value::Int(-1));
        }
        let mut root_identity: libc::stat = unsafe { std::mem::zeroed() };
        let mut parent_identity: libc::stat = unsafe { std::mem::zeroed() };
        if unsafe { libc::fstat(root_fd, &mut root_identity) } != 0
            || unsafe { libc::fstat(parent_fd, &mut parent_identity) } != 0
            || root_identity.st_dev != parent_identity.st_dev
        {
            unsafe {
                libc::close(parent_fd);
            }
            return Ok(Value::Int(-1));
        }
        let dot = CString::new(".").expect("literal has no NUL");
        let fd = unsafe {
            libc::openat(
                parent_fd,
                dot.as_ptr(),
                libc::O_TMPFILE | libc::O_WRONLY | libc::O_CLOEXEC,
                0o600,
            )
        };
        let mut status = if fd < 0 { -3 } else { -1 };
        let mut published = false;
        let mut used = 0usize;
        let mut retries = 0;
        while fd >= 0 && used < payload.len() {
            let written = unsafe { libc::write(fd, payload[used..].as_ptr().cast(), payload.len() - used) };
            if written > 0 {
                used += written as usize;
                retries = 0;
                continue;
            }
            if written < 0 && std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR) && retries < 31 {
                retries += 1;
                continue;
            }
            break;
        }
        let mut identity: libc::stat = unsafe { std::mem::zeroed() };
        if fd >= 0
            && used == payload.len()
            && unsafe { libc::fdatasync(fd) } == 0
            && unsafe { libc::fsync(fd) } == 0
            && unsafe { libc::fstat(fd, &mut identity) } == 0
            && identity.st_dev == root_identity.st_dev
            && (identity.st_mode & libc::S_IFMT) == libc::S_IFREG
            && identity.st_size == payload.len() as i64
        {
            let empty = CString::new("").expect("literal has no NUL");
            if unsafe { libc::linkat(fd, empty.as_ptr(), parent_fd, leaf.as_ptr(), libc::AT_EMPTY_PATH) } == 0 {
                status = if unsafe { libc::fsync(parent_fd) } == 0 { 0 } else { -4 };
                published = true;
            } else if std::io::Error::last_os_error().raw_os_error() == Some(libc::EEXIST) {
                status = -2;
            }
        }
        if fd >= 0 && unsafe { libc::close(fd) } != 0 {
            status = if published { -4 } else { -5 }
        }
        if unsafe { libc::close(parent_fd) } != 0 {
            status = if published { -4 } else { -5 }
        }
        Ok(Value::Int(status))
    }
}

/// No-shell stat(2)-backed char-device probe. Mirrors the C runtime's
/// `rt_file_is_char_device` (src/runtime/runtime.c) for the interpreter path.
/// Symlinks are followed (fs::metadata, not symlink_metadata) so a path that
/// resolves to a character device reports true regardless of intermediate
/// symlinks -- see doc/08_tracking/bug/
/// vulkan_detect_virtio_gpu_device_is_existence_check_not_device_probe_2026-08-07.md.
pub fn rt_file_is_char_device(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::FileTypeExt;
        let is_char = fs::metadata(path)
            .map(|metadata| metadata.file_type().is_char_device())
            .unwrap_or(false);
        Ok(Value::Bool(is_char))
    }
    #[cfg(not(unix))]
    {
        let _ = path;
        Ok(Value::Bool(false))
    }
}

pub fn rt_file_stat_readonly(args: &[Value]) -> Result<Value, CompileError> {
    let h = if let Value::Int(v) = &args[0] {
        (*v - 1) as usize
    } else {
        return Ok(Value::Bool(false));
    };
    let handles = STAT_HANDLES.lock().unwrap();
    Ok(Value::Bool(
        handles
            .get(h)
            .and_then(|s| s.as_ref())
            .map(|s| s.readonly)
            .unwrap_or(false),
    ))
}

pub fn rt_file_stat_created(args: &[Value]) -> Result<Value, CompileError> {
    let h = if let Value::Int(v) = &args[0] {
        (*v - 1) as usize
    } else {
        return Ok(Value::Int(0));
    };
    let handles = STAT_HANDLES.lock().unwrap();
    Ok(Value::Int(
        handles.get(h).and_then(|s| s.as_ref()).map(|s| s.created).unwrap_or(0),
    ))
}

pub fn rt_file_stat_free(args: &[Value]) -> Result<Value, CompileError> {
    let h = if let Value::Int(v) = &args[0] {
        (*v - 1) as usize
    } else {
        return Ok(Value::Int(0));
    };
    let mut handles = STAT_HANDLES.lock().unwrap();
    if h < handles.len() {
        handles[h] = None;
    }
    Ok(Value::Int(0))
}

struct DirListing {
    entries: Vec<String>,
}

static DIR_HANDLES: std::sync::Mutex<Vec<Option<DirListing>>> = std::sync::Mutex::new(Vec::new());

pub fn rt_readdir(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let entries: Vec<String> = match fs::read_dir(&path) {
        Ok(rd) => rd.flatten().filter_map(|e| e.file_name().into_string().ok()).collect(),
        Err(_) => return Ok(Value::Int(0)),
    };
    let listing = DirListing { entries };
    let mut handles = DIR_HANDLES.lock().unwrap();
    for (i, slot) in handles.iter_mut().enumerate() {
        if slot.is_none() {
            *slot = Some(listing);
            return Ok(Value::Int((i + 1) as i64));
        }
    }
    handles.push(Some(listing));
    Ok(Value::Int(handles.len() as i64))
}

pub fn rt_readdir_count(args: &[Value]) -> Result<Value, CompileError> {
    let h = if let Value::Int(v) = &args[0] {
        (*v - 1) as usize
    } else {
        return Ok(Value::Int(0));
    };
    let handles = DIR_HANDLES.lock().unwrap();
    Ok(Value::Int(
        handles
            .get(h)
            .and_then(|s| s.as_ref())
            .map(|s| s.entries.len() as i64)
            .unwrap_or(0),
    ))
}

pub fn rt_readdir_entry(args: &[Value]) -> Result<Value, CompileError> {
    let h = if let Value::Int(v) = &args[0] {
        (*v - 1) as usize
    } else {
        return Ok(Value::text(String::new()));
    };
    let idx = if let Value::Int(v) = &args[1] {
        *v as usize
    } else {
        return Ok(Value::text(String::new()));
    };
    let handles = DIR_HANDLES.lock().unwrap();
    let entry = handles
        .get(h)
        .and_then(|s| s.as_ref())
        .and_then(|s| s.entries.get(idx))
        .cloned()
        .unwrap_or_default();
    Ok(Value::text(entry))
}

pub fn rt_readdir_free(args: &[Value]) -> Result<Value, CompileError> {
    let h = if let Value::Int(v) = &args[0] {
        (*v - 1) as usize
    } else {
        return Ok(Value::Int(0));
    };
    let mut handles = DIR_HANDLES.lock().unwrap();
    if h < handles.len() {
        handles[h] = None;
    }
    Ok(Value::Int(0))
}

fn errno_from_io_error(e: &std::io::Error) -> i64 {
    match e.kind() {
        std::io::ErrorKind::NotFound => 2,
        std::io::ErrorKind::PermissionDenied => 13,
        std::io::ErrorKind::AlreadyExists => 17,
        _ => 5, // EIO
    }
}

// Owned locking never enters the legacy reentrant path cache above. The exact
// canonical native generation owner is shared with compiled/JIT callers.
pub fn rt_file_lock_owned_acquire_v2(args: &[Value]) -> Result<Value, CompileError> {
    let path = extract_path(args, 0)?;
    let timeout = match args.get(1) { Some(Value::Int(n)) => *n, _ => return Ok(Value::Int(0)) };
    let bytes = path.as_bytes();
    Ok(Value::Int(unsafe {
        simple_runtime::value::sffi::file_lock_owned_v2::rt_file_lock_owned_acquire_v2(
            bytes.as_ptr(), bytes.len() as u64, timeout)
    }))
}
pub fn rt_file_lock_owned_state_v2(args: &[Value]) -> Result<Value, CompileError> {
    let token = match args.first() { Some(Value::Int(n)) => *n, _ => return Ok(Value::Int(0)) };
    Ok(Value::Int(unsafe {
        simple_runtime::value::sffi::file_lock_owned_v2::rt_file_lock_owned_state_v2(token)
    }))
}
pub fn rt_file_lock_owned_release_v2(args: &[Value]) -> Result<Value, CompileError> {
    let token = match args.first() { Some(Value::Int(n)) => *n, _ => return Ok(Value::Int(0)) };
    Ok(Value::Int(unsafe {
        simple_runtime::value::sffi::file_lock_owned_v2::rt_file_lock_owned_release_v2(token)
    }))
}

pub fn rt_file_open_under_root_read_v1(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 { return Ok(Value::Int(-1)); }
    let values: Option<Vec<i64>> = args.iter().map(|arg| if let Value::Int(value) = arg { Some(*value) } else { None }).collect();
    let Some(values) = values else { return Ok(Value::Int(-1)); };
    let result = unsafe { simple_runtime::value::rt_file_open_under_root_read_v1(
        values[0] as *const u8, values[1], values[2] as *const u8, values[3]) };
    Ok(Value::Int(result))
}

pub fn rt_fd_stat_snapshot_v1(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Ok(Value::Int(-22));
    }
    let (Some(Value::Int(descriptor)), Some(Value::Int(out_addr)), Some(Value::Int(out_bytes))) =
        (args.first(), args.get(1), args.get(2))
    else {
        return Ok(Value::Int(-22));
    };
    if *out_addr < 0 || (*out_addr != 0 && (*out_addr as usize) % std::mem::align_of::<u64>() != 0) {
        return Ok(Value::Int(-22));
    }
    Ok(Value::Int(
        simple_runtime::fd_stat_v1::rt_fd_stat_snapshot_v1(*descriptor, *out_addr, *out_bytes),
    ))
}

unsafe extern "C" {
    #[link_name = "rt_shared_parse_cell_read_v1"]
    fn c_rt_shared_parse_cell_read_v1(
        path_ptr: *const u8,
        path_len: u64,
        maximum: i64,
    ) -> simple_runtime::RuntimeValue;
}

/// Bounded, same-handle, no-follow host read for immutable shared parse cells,
/// delegating directly to the canonical C owner in `runtime_secure_staging.c`
/// (`runtime_shared_parse_cell_private.h`).
pub fn rt_shared_parse_cell_read_v1(args: &[Value]) -> Result<Value, CompileError> {
    let path = match args.first() {
        Some(Value::Str(s)) => s.as_ref().clone(),
        _ => {
            return Err(CompileError::runtime(
                "rt_shared_parse_cell_read_v1: argument 0 must be text",
            ));
        }
    };
    let maximum = match args.get(1) {
        Some(Value::Int(v)) => *v,
        _ => {
            return Err(CompileError::runtime(
                "rt_shared_parse_cell_read_v1: argument 1 must be an integer",
            ));
        }
    };
    let handle = unsafe { c_rt_shared_parse_cell_read_v1(path.as_ptr(), path.len() as u64, maximum) };
    let len = simple_runtime::value::rt_string_len(handle);
    if len <= 0 {
        let _ = simple_runtime::value::rt_string_free(handle);
        return Ok(Value::text(String::new()));
    }
    let data = simple_runtime::value::rt_string_data(handle);
    if data.is_null() {
        let _ = simple_runtime::value::rt_string_free(handle);
        return Ok(Value::text(String::new()));
    }
    let bytes = unsafe { std::slice::from_raw_parts(data, len as usize) };
    let out = String::from_utf8_lossy(bytes).into_owned();
    let _ = simple_runtime::value::rt_string_free(handle);
    Ok(Value::text(out))
}

#[cfg(all(test, unix))]
mod fd_stat_snapshot_interp_tests {
    use super::*;
    use std::io::Write;
    use std::os::unix::io::AsRawFd;

    #[test]
    fn rt_fd_stat_snapshot_v1_populates_regular_file_words_and_rejects_bad_inputs() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("spool-part.bin");
        let mut file = std::fs::File::create(&target).expect("create file");
        file.write_all(b"0123456789abcdef01234567").expect("write 24 bytes");
        file.sync_all().expect("sync");
        let fd = file.as_raw_fd() as i64;

        let mut words = [0u64; 10];
        let ptr = words.as_mut_ptr() as usize as i64;

        let ok = rt_fd_stat_snapshot_v1(&[Value::Int(fd), Value::Int(ptr), Value::Int(80)])
            .expect("call ok")
            .as_int()
            .expect("int status");
        assert_eq!(ok, 0);
        assert!(words[0] != 0 || words[1] != 0, "expected non-zero dev/ino identity");
        assert_eq!(words[3], 24, "expected exact 24-byte size");
        assert_eq!(words[9], 1, "expected RT_FD_STAT_KIND_V1_REGULAR == 1");

        let bad_fd = rt_fd_stat_snapshot_v1(&[Value::Int(-1), Value::Int(ptr), Value::Int(80)])
            .expect("bad fd call")
            .as_int()
            .expect("int status");
        assert!(bad_fd < 0, "negative descriptor must fail closed");

        let bad_len = rt_fd_stat_snapshot_v1(&[Value::Int(fd), Value::Int(ptr), Value::Int(79)])
            .expect("bad len call")
            .as_int()
            .expect("int status");
        assert_eq!(bad_len, -22);

        let unaligned = rt_fd_stat_snapshot_v1(&[Value::Int(fd), Value::Int(ptr + 1), Value::Int(80)])
            .expect("unaligned call")
            .as_int()
            .expect("int status");
        assert_eq!(unaligned, -22);
    }

    #[test]
    fn rt_shared_parse_cell_read_v1_reads_regular_and_rejects_oversized_and_symlink() {
        let dir = tempfile::tempdir().expect("tempdir");
        let cell = dir.path().join("cell.spc");
        std::fs::write(&cell, "hello-cell\n").expect("write cell");
        let cell_str = cell.to_string_lossy().to_string();

        assert_eq!(
            rt_shared_parse_cell_read_v1(&[Value::text(cell_str.clone()), Value::Int(1024)]).unwrap(),
            Value::text("hello-cell\n".to_string())
        );
        assert_eq!(
            rt_shared_parse_cell_read_v1(&[Value::text(cell_str), Value::Int(4)]).unwrap(),
            Value::text(String::new())
        );
        assert_eq!(
            rt_shared_parse_cell_read_v1(&[
                Value::text(dir.path().join("missing.spc").to_string_lossy().to_string()),
                Value::Int(1024),
            ])
            .unwrap(),
            Value::text(String::new())
        );
        let link = dir.path().join("cell-link.spc");
        std::os::unix::fs::symlink(&cell, &link).expect("symlink");
        assert_eq!(
            rt_shared_parse_cell_read_v1(&[
                Value::text(link.to_string_lossy().to_string()),
                Value::Int(1024),
            ])
            .unwrap(),
            Value::text(String::new())
        );
        assert!(rt_shared_parse_cell_read_v1(&[Value::Int(1), Value::Int(64)]).is_err());
        assert!(rt_shared_parse_cell_read_v1(&[Value::text("a".to_string()), Value::text("b".to_string())]).is_err());
    }
}

#[cfg(all(test, unix))]
mod mem_snapshot_eexist_tests {
    use super::*;

    #[test]
    fn rt_mem_snapshot_open_returns_minus_two_on_eexist_and_minus_one_on_other_errors() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("snapshot.log");
        let path_str = target.to_string_lossy().to_string();

        let first = rt_mem_snapshot_open(&[Value::text(path_str.clone())])
            .expect("first open ok")
            .as_int()
            .expect("int handle");
        assert!(first >= 0, "expected valid handle, got {first}");
        let closed = rt_mem_snapshot_close(&[Value::Int(first)])
            .expect("close ok")
            .as_int()
            .expect("int close");
        assert_eq!(closed, 1);

        let dup = rt_mem_snapshot_open(&[Value::text(path_str)])
            .expect("second open ok")
            .as_int()
            .expect("int code");
        assert_eq!(dup, -2, "existing snapshot file must return -2 (EEXIST)");

        let missing = dir.path().join("missing_dir").join("snapshot.log");
        let missing_code = rt_mem_snapshot_open(&[Value::text(missing.to_string_lossy().to_string())])
            .expect("missing parent ok")
            .as_int()
            .expect("int code");
        assert_eq!(missing_code, -1, "non-EEXIST failure must return -1");
    }
}
