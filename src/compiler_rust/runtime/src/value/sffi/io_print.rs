//! Print and input SFFI functions with capture support.
//!
//! Provides print(), println(), eprint(), eprintln() and input() functionality
//! for Simple programs. Supports capture mode for testing and embedding.
//!
//! ## Features
//!
//! - **Print to stdout**: rt_print_str(), rt_println_str()
//! - **Print to stderr**: rt_eprint_str(), rt_eprintln_str()
//! - **Value printing**: rt_print_value(), rt_println_value(), etc.
//! - **Input from stdin**: rt_read_stdin_line_sffi()
//! - **Capture Support**: Respects I/O capture mode (see io_capture module)
//!
//! ## Usage Pattern
//!
//! ```ignore
//! // Print a string
//! let msg = b"Hello, world!";
//! unsafe { rt_println_str(msg.as_ptr(), msg.len() as u64); }
//!
//! // Print a RuntimeValue
//! let val = RuntimeValue::from_int(42);
//! rt_println_value(val);
//!
//! // Read from stdin
//! let input = rt_read_stdin_line_sffi();
//! ```
//!
//! ## Capture Mode
//!
//! When I/O capture is enabled (via rt_capture_stdout_start()), print functions
//! append to the capture buffer instead of writing to stdout/stderr.

use super::io_capture::{
    append_stderr, append_stdout, is_stderr_capturing, is_stdout_capturing, read_stdin_line_internal,
    rt_read_stdin_char,
};
use crate::value::collections::RuntimeString;
use crate::value::core::RuntimeValue;
use crate::value::heap::{get_typed_ptr, with_typed_ptr, HeapObjectType};
use crate::value::tags;
use std::io::{Read, Write};

const STDIN_READ_MAX_BYTES_V1: usize = 16 * 1024 * 1024;

fn stdin_read_bytes_v1<R: Read>(reader: &mut R, size: i64) -> Vec<u8> {
    if size <= 0 {
        return Vec::new();
    }
    let requested = (size as u64).min(STDIN_READ_MAX_BYTES_V1 as u64) as usize;
    let mut bytes = Vec::new();
    crate::oom::reserve("stdin read", &mut bytes, requested);
    bytes.resize(requested, 0);
    loop {
        match reader.read(&mut bytes) {
            Ok(count) => {
                bytes.truncate(count);
                return bytes;
            }
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => return Vec::new(),
        }
    }
}

fn stdin_read_all_bytes_v1<R: Read>(reader: &mut R) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut chunk = [0u8; 64 * 1024];
    loop {
        if bytes.capacity() - bytes.len() < chunk.len() {
            // Doubling, as Vec would grow; out of memory stops.
            let grow = bytes.len().max(chunk.len());
            crate::oom::reserve("stdin read", &mut bytes, grow);
        }
        match reader.read(&mut chunk) {
            Ok(0) => return bytes,
            Ok(count) => bytes.extend_from_slice(&chunk[..count]),
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => return bytes,
        }
    }
}

fn term_write_bytes_v1<W: Write>(writer: &mut W, bytes: &[u8]) -> i64 {
    let mut written = 0;
    while written < bytes.len() {
        match writer.write(&bytes[written..]) {
            Ok(0) => break,
            Ok(count) => written += count,
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
    written as i64
}

fn term_flush_status_v1<W: Write>(writer: &mut W) -> i32 {
    match writer.flush() {
        Ok(()) => 0,
        Err(_) => -1,
    }
}

/// Read one possibly partial binary stdin chunk, capped at 16 MiB.
#[no_mangle]
pub extern "C" fn rt_stdin_read(size: i64) -> RuntimeValue {
    let bytes = if size <= 0 {
        Vec::new()
    } else {
        stdin_read_bytes_v1(&mut std::io::stdin().lock(), size)
    };
    // The shared Rust allocator copies into an owned packed-byte array before
    // this temporary Vec is dropped; no C allocation or raw free is involved.
    unsafe { super::file_io::file_ops::bytes_to_runtime_array(&bytes) }
}

/// Wait up to `timeout_ms` (clamped to 0..=60000) for stdin to become
/// readable, then perform ONE partial read of up to `size` bytes (16 MiB cap).
/// Returns an empty array on timeout, EOF, or error. Non-Unix hosts refuse
/// (empty array) — their console provider has no Unix fd 0 contract.
#[no_mangle]
pub extern "C" fn rt_stdin_read_timeout_v1(size: i64, timeout_ms: i64) -> RuntimeValue {
    let bytes = stdin_read_timeout_bytes_v1(size, timeout_ms);
    unsafe { super::file_io::file_ops::bytes_to_runtime_array(&bytes) }
}

/// Shared poll-then-read helper (also used by the interpreter lane).
pub fn stdin_read_timeout_bytes_v1(size: i64, timeout_ms: i64) -> Vec<u8> {
    if size <= 0 {
        return Vec::new();
    }
    #[cfg(unix)]
    {
        let size = size.min(16 * 1024 * 1024) as usize;
        let timeout = timeout_ms.clamp(0, 60_000) as libc::c_int;
        let mut pfd = libc::pollfd { fd: 0, events: libc::POLLIN, revents: 0 };
        let ready = loop {
            let rc = unsafe { libc::poll(&mut pfd, 1, timeout) };
            if rc < 0 && std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR) {
                continue;
            }
            break rc;
        };
        if ready <= 0 || pfd.revents & (libc::POLLIN | libc::POLLHUP) == 0 {
            return Vec::new();
        }
        let mut buf = vec![0u8; size];
        let n = loop {
            let n = unsafe { libc::read(0, buf.as_mut_ptr() as *mut libc::c_void, size) };
            if n < 0 && std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR) {
                continue;
            }
            break n;
        };
        buf.truncate(if n > 0 { n as usize } else { 0 });
        buf
    }
    #[cfg(not(unix))]
    {
        let _ = timeout_ms;
        Vec::new()
    }
}

/// Read binary stdin to EOF, retaining the prefix on read or growth failure.
#[no_mangle]
pub extern "C" fn rt_stdin_read_all() -> RuntimeValue {
    let bytes = stdin_read_all_bytes_v1(&mut std::io::stdin().lock());
    unsafe { super::file_io::file_ops::bytes_to_runtime_array(&bytes) }
}

/// Write typed text through the existing Rust stdout/capture cohort.
#[no_mangle]
pub extern "C" fn rt_term_write(value: RuntimeValue) -> i64 {
    // Copy while the registry lock prevents a concurrent free. Release that
    // lock before capture or potentially blocking stdout I/O.
    let Some(text) = with_typed_ptr::<RuntimeString, _>(value, HeapObjectType::String, |text| {
        std::str::from_utf8(unsafe { (*text).as_bytes() }).ok().map(str::to_owned)
    }).flatten() else {
        return 0;
    };
    if is_stdout_capturing() {
        append_stdout(&text);
        text.len() as i64
    } else {
        term_write_bytes_v1(&mut std::io::stdout().lock(), text.as_bytes())
    }
}

/// Flush the Rust stdout owner, preserving its success/failure status.
#[no_mangle]
pub extern "C" fn rt_term_flush() -> i32 {
    term_flush_status_v1(&mut std::io::stdout().lock())
}

#[derive(Clone, Copy)]
struct FormatSpec {
    fill: char,
    align: Option<char>,
    sign: Option<char>,
    alt_form: bool,
    zero_pad: bool,
    width: Option<usize>,
    precision: Option<usize>,
    type_code: Option<char>,
}

impl Default for FormatSpec {
    fn default() -> Self {
        Self {
            fill: ' ',
            align: None,
            sign: None,
            alt_form: false,
            zero_pad: false,
            width: None,
            precision: None,
            type_code: None,
        }
    }
}

// ============================================================================
// Print SFFI Functions (with capture support)
// ============================================================================

/// Print a string to stdout (with optional capture).
/// If capture mode is enabled, appends to capture buffer instead of printing.
///
/// # Safety
/// ptr must be a valid pointer to len bytes of UTF-8 data.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_print_str(ptr: *const u8, len: u64) {
    if ptr.is_null() {
        return;
    }
    let slice = std::slice::from_raw_parts(ptr, len as usize);
    if is_stdout_capturing() {
        append_stdout(&String::from_utf8_lossy(slice));
    } else {
        // Raw bytes: the terminal reassembles multi-byte chars split across calls.
        let mut out = std::io::stdout().lock();
        let mut r = out.write_all(slice);
        if matches!(&r, Err(e) if e.kind() == std::io::ErrorKind::InvalidData) {
            // Windows consoles reject non-UTF-8 bytes; print U+FFFD instead of dropping text.
            r = out.write_all(String::from_utf8_lossy(slice).as_bytes());
        }
        if let Err(e) = r {
            if e.kind() == std::io::ErrorKind::BrokenPipe {
                std::process::exit(0);
            }
        }
        let _ = out.flush();
    }
}

/// Print a string to stdout with newline (with optional capture).
///
/// # Safety
/// ptr must be a valid pointer to len bytes of UTF-8 data.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_println_str(ptr: *const u8, len: u64) {
    rt_print_str(ptr, len);
    if is_stdout_capturing() {
        append_stdout("\n");
    } else {
        let mut out = std::io::stdout().lock();
        if let Err(e) = writeln!(out) {
            if e.kind() == std::io::ErrorKind::BrokenPipe {
                std::process::exit(0);
            }
        }
    }
}

/// Print a string to stderr (with optional capture).
///
/// # Safety
/// ptr must be a valid pointer to len bytes of UTF-8 data.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_eprint_str(ptr: *const u8, len: u64) {
    if ptr.is_null() {
        return;
    }
    let slice = std::slice::from_raw_parts(ptr, len as usize);
    if is_stderr_capturing() {
        append_stderr(&String::from_utf8_lossy(slice));
    } else {
        // Raw bytes: the terminal reassembles multi-byte chars split across calls.
        let mut err = std::io::stderr().lock();
        let mut r = err.write_all(slice);
        if matches!(&r, Err(e) if e.kind() == std::io::ErrorKind::InvalidData) {
            // Windows consoles reject non-UTF-8 bytes; print U+FFFD instead of dropping text.
            r = err.write_all(String::from_utf8_lossy(slice).as_bytes());
        }
        if let Err(e) = r {
            if e.kind() == std::io::ErrorKind::BrokenPipe {
                std::process::exit(0);
            }
        }
        let _ = err.flush();
    }
}

/// Legacy alias used by source-level `extern fn stderr_write(data: text) -> i64`.
///
/// Accepts a RuntimeValue string handle encoded as a raw u64/i64 payload.
#[no_mangle]
pub extern "C" fn stderr_write(data: i64) -> i64 {
    let s = value_to_display_string(RuntimeValue::from_raw(data as u64));
    unsafe {
        rt_eprint_str(s.as_ptr(), s.len() as u64);
    }
    0
}

/// Legacy alias used by source-level `extern fn stdout_write(data: text) -> i64`.
///
/// Accepts a RuntimeValue string handle encoded as a raw u64/i64 payload.
#[no_mangle]
pub extern "C" fn stdout_write(data: i64) -> i64 {
    let s = value_to_display_string(RuntimeValue::from_raw(data as u64));
    unsafe {
        rt_print_str(s.as_ptr(), s.len() as u64);
    }
    0
}

/// Legacy alias used by source-level `extern fn print_raw(data: text)`.
#[no_mangle]
pub extern "C" fn print_raw(data: i64) -> i64 {
    stdout_write(data)
}

/// Runtime-prefixed stdout alias used by native-built entry closures.
#[no_mangle]
pub extern "C" fn rt_stdout_write(data: i64) -> i64 {
    stdout_write(data)
}

/// Runtime-prefixed stderr alias used by native-built entry closures.
#[no_mangle]
pub extern "C" fn rt_stderr_write(data: i64) -> i64 {
    stderr_write(data)
}

/// Runtime-prefixed stdout flush alias used by native-built entry closures.
#[no_mangle]
pub extern "C" fn rt_stdout_flush() -> i64 {
    let _ = std::io::stdout().flush();
    0
}

/// Runtime-prefixed stderr flush alias used by native-built entry closures.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_stderr_flush() -> i64 {
    let _ = std::io::stderr().flush();
    0
}

/// Legacy alias used by source-level `extern fn stderr_flush() -> i64`.
#[no_mangle]
pub extern "C" fn stderr_flush() -> i64 {
    rt_stderr_flush()
}

/// Print a string to stderr with newline (with optional capture).
///
/// # Safety
/// ptr must be a valid pointer to len bytes of UTF-8 data.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_eprintln_str(ptr: *const u8, len: u64) {
    rt_eprint_str(ptr, len);
    if is_stderr_capturing() {
        append_stderr("\n");
    } else {
        let mut err = std::io::stderr().lock();
        if let Err(e) = writeln!(err) {
            if e.kind() == std::io::ErrorKind::BrokenPipe {
                std::process::exit(0);
            }
        }
    }
}

/// Print a RuntimeValue to stdout (converts to display string first).
/// Nil values are silently skipped to prevent stdout pollution
/// (e.g., MCP JSON-RPC servers, binary protocol output).
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_print_value(v: RuntimeValue) {
    if v.is_nil() {
        return;
    }
    let s = value_to_display_string(v);
    unsafe {
        rt_print_str(s.as_ptr(), s.len() as u64);
    }
}

/// Codegen alias for `rt_print_value`: the compiler emits `rt_print` for the `print`
/// builtin. The AOT loader rewrites this name; the Cranelift JIT registers by exact
/// name, so expose `rt_print` as a real exported symbol forwarding to `rt_print_value`.
#[export_name = "rt_print"]
pub extern "C" fn rt_print_alias(v: RuntimeValue) {
    rt_print_value(v);
}

/// Print a RuntimeValue to stdout with newline.
/// Nil values print just a newline (matching `print` with no args behavior).
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_println_value(v: RuntimeValue) {
    if v.is_nil() {
        unsafe {
            rt_println_str(b"".as_ptr(), 0);
        }
        return;
    }
    let s = value_to_display_string(v);
    unsafe {
        rt_println_str(s.as_ptr(), s.len() as u64);
    }
}

/// Codegen alias for `rt_println_value`: the compiler emits `rt_println` for the
/// `println` builtin. The AOT loader rewrites this name; the Cranelift JIT registers by
/// exact name, so expose `rt_println` as a real exported symbol forwarding to
/// `rt_println_value`.
#[export_name = "rt_println"]
pub extern "C" fn rt_println_alias(v: RuntimeValue) {
    rt_println_value(v);
}

/// Word-order alias for `rt_print_value`: pure-Simple modules declare the
/// runtime print import as `extern fn rt_value_print(value)` (note the word
/// order) — see src/compiler/70.backend/backend/interpreter_calls.spl,
/// src/compiler/70.backend/sffi_minimal.spl, and src/lib/nogc_sync_mut/{ffi,sffi}/runtime.spl.
/// The runtime only ever exported `rt_print_value`, so `rt_value_print` was an
/// undefined symbol. native-build links with `--unresolved-symbols=ignore-all`,
/// so the undefined import resolved to address 0 and any stage4 print via the
/// interpreter round-trip (`rt_value_int` -> `rt_value_print`) jumped to 0x0 and
/// SIGSEGV'd. Exporting the alias makes the symbol resolve to the real printer (#93).
#[export_name = "rt_value_print"]
pub extern "C" fn rt_value_print_alias(v: RuntimeValue) {
    rt_print_value(v);
}

/// Word-order alias for `rt_println_value` (see `rt_value_print` above, #93).
#[export_name = "rt_value_println"]
pub extern "C" fn rt_value_println_alias(v: RuntimeValue) {
    rt_println_value(v);
}

/// Print a RuntimeValue to stderr.
/// Nil values are silently skipped.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_eprint_value(v: RuntimeValue) {
    if v.is_nil() {
        return;
    }
    let s = value_to_display_string(v);
    unsafe {
        rt_eprint_str(s.as_ptr(), s.len() as u64);
    }
}

/// Print a RuntimeValue to stderr with newline.
/// Nil values print just a newline.
#[no_mangle]
pub extern "C" fn rt_eprintln_value(v: RuntimeValue) {
    if v.is_nil() {
        unsafe {
            rt_eprintln_str(b"".as_ptr(), 0);
        }
        return;
    }
    let s = value_to_display_string(v);
    unsafe {
        rt_eprintln_str(s.as_ptr(), s.len() as u64);
    }
}

// ----------------------------------------------------------------------------
// sffi/diag.spl externs (std.nogc_sync_mut.sffi.diag)
//
// C twins: src/runtime/runtime_native.c. Until 2026-10-11 these had no native
// definition in either lane; see
// doc/08_tracking/bug/stage2_link_undefined_diag_externs_2026-10-11.md.
// ----------------------------------------------------------------------------

/// `extern fn rt_print_err(msg: text)`: msg to stderr, no trailing newline.
#[no_mangle]
pub extern "C" fn rt_print_err(msg: RuntimeValue) {
    rt_eprint_value(msg);
}

/// `extern fn rt_debug_exit_success()`: "run finished OK, terminate now".
/// Baremetal x86 writes 0 to the QEMU isa-debug-exit port; a hosted process
/// has no such port, so the equivalent is a flushed, clean exit(0).
#[no_mangle]
pub extern "C" fn rt_debug_exit_success() {
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();
    std::process::exit(0);
}

/// `extern fn rt_perf_dump_sdn() -> text`: SDN dump of `rt_perf_region_*`
/// stats. No native lane has a perf-region recorder (only the interpreter
/// does, `interpreter_extern/time.rs`), so no region can have been recorded:
/// return the empty table, byte-identical to the interpreter's empty output.
#[no_mangle]
pub extern "C" fn rt_perf_dump_sdn() -> RuntimeValue {
    const EMPTY: &[u8] = b"perf_regions:\n  []\n";
    crate::value::collections::rt_string_new(EMPTY.as_ptr(), EMPTY.len() as u64)
}

#[inline]
fn format_u64_to_runtime_string(mut n: u64) -> RuntimeValue {
    let mut buf = [0u8; 24];
    let mut i = buf.len();
    if n == 0 {
        i -= 1;
        buf[i] = b'0';
    } else {
        while n > 0 {
            i -= 1;
            buf[i] = b'0' + (n % 10) as u8;
            n /= 10;
        }
    }
    let slice = &buf[i..];
    unsafe { crate::value::collections::rt_string_new(slice.as_ptr(), slice.len() as u64) }
}

#[inline]
fn format_i64_to_runtime_string(n: i64) -> RuntimeValue {
    if n >= 0 {
        return format_u64_to_runtime_string(n as u64);
    }
    let mut buf = [0u8; 24];
    let mut i = buf.len();
    let mut mag = n.wrapping_neg() as u64;
    while mag > 0 {
        i -= 1;
        buf[i] = b'0' + (mag % 10) as u8;
        mag /= 10;
    }
    i -= 1;
    buf[i] = b'-';
    let slice = &buf[i..];
    unsafe { crate::value::collections::rt_string_new(slice.as_ptr(), slice.len() as u64) }
}

/// Convert a RuntimeValue to a string RuntimeValue.
/// This is used for f-string interpolation in native compiled code.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_value_to_string(v: RuntimeValue) -> RuntimeValue {
    if let Some(text) = crate::value::objects::render_registered_struct(v) {
        return unsafe { crate::value::collections::rt_string_new(text.as_ptr(), text.len() as u64) };
    }
    if v.tag() == tags::TAG_INT {
        return format_i64_to_runtime_string(v.as_int());
    }
    if v.heap_type() == Some(crate::value::heap::HeapObjectType::String) {
        return v;
    }
    let s = value_to_display_string(v);
    let bytes = s.as_bytes();
    unsafe { crate::value::collections::rt_string_new(bytes.as_ptr(), bytes.len() as u64) }
}

/// Convert a raw native `u64` payload to a string RuntimeValue.
///
/// Native codegen keeps `u64` scalars as raw 64-bit integers. Values with any
/// high bits set cannot be losslessly boxed into the 61-bit tagged-int
/// RuntimeValue representation, so callers must route unsigned stringification
/// through this helper instead of `rt_value_to_string`.
#[no_mangle]
pub extern "C" fn rt_raw_u64_to_string(raw: i64) -> RuntimeValue {
    format_u64_to_runtime_string(raw as u64)
}

/// Convert a raw native signed `i64` payload to a string RuntimeValue.
///
/// Symmetric to `rt_raw_u64_to_string`: `RuntimeValue::from_int`/`as_int` only
/// round-trip a signed 61-bit payload (`(value << 3) | TAG_INT`), so any i64
/// outside `[-2^60, 2^60)` silently loses its top bits when boxed the normal
/// way (e.g. i64::MAX `9223372036854775807` boxes to `-1`, `2^62` boxes to
/// `0`). Callers stringifying a raw i64-typed scalar (print/println/etc. args)
/// must route through this helper instead of boxing + `rt_value_to_string` so
/// large-magnitude signed literals/values print correctly in compiled code.
#[no_mangle]
pub extern "C" fn rt_raw_i64_to_string(raw: i64) -> RuntimeValue {
    format_i64_to_runtime_string(raw)
}

/// Render an `f32` scalar (passed widened in a `double` slot) as its SHORTEST
/// round-trip `f32` text: `0.1f32` -> `"0.1"`, not the widened double's
/// `"0.10000000149011612"` (TODO 889). Twin of the C runtime's
/// `rt_raw_f32_to_string` (`src/runtime/runtime_native.c`): Rust's `{}` for
/// `f32` is shortest-round-trip and never scientific, and the `.0` rule is the
/// same one `format_float_display` applies to `f64`.
#[no_mangle]
pub extern "C" fn rt_raw_f32_to_string(v: f64) -> RuntimeValue {
    let s = (v as f32).to_string();
    let s = if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit() || b == b'-') {
        s + ".0"
    } else {
        s
    };
    let bytes = s.as_bytes();
    unsafe { crate::value::collections::rt_string_new(bytes.as_ptr(), bytes.len() as u64) }
}

/// Convert a flat (non-boxed) `i64?`/`u64?` optional payload to a string
/// RuntimeValue for print/println/etc.
///
/// Optional primitives (`i64?`, `bool?`, `f64?`, ...) lower to
/// `HirType::Pointer { inner }` and are represented at runtime as a RAW,
/// UNTAGGED payload carrying either the bare inner value or the nil sentinel
/// (`RuntimeValue::NIL` == 3) -- never a tagged `RuntimeValue` (no `(v<<3)|
/// TAG_INT`). Generic print (`rt_println_value`) assumes every argument is
/// already a validly-tagged `RuntimeValue` and misreads these raw low bits as
/// tag bits (payload 1 prints as "nil", 2 as "0.0", 4 as "<value:0x4>", ...).
/// This helper special-cases the flat-optional print path the same way
/// `rt_raw_i64_to_string` already special-cases raw (non-optional) i64/u64
/// scalars. Present renders as `Option::Some(v)`, nil as `Option::None`
/// (seed optional semantics = pure Simple; bug
/// parse_family_strips_option_jit_native_2026-08-02). NOTE: a genuine payload equal to the nil sentinel (3) is
/// indistinguishable from real nil at this representation -- documented
/// limitation, not fixed here; see
/// doc/08_tracking/bug/interp_index_of_digit_leading_literal_2026-07-22.md.
/// Render a TAGGED flat-optional RuntimeValue (`i64?`/`f64?`/`bool?` reaching
/// string interpolation) as `Option::None` / `Option::Some(v)`, matching the
/// interpreter (seed optional semantics = pure Simple). Bug:
/// doc/08_tracking/bug/parse_family_strips_option_jit_native_2026-08-02.md
#[no_mangle]
pub extern "C" fn rt_opt_value_to_string(v: RuntimeValue) -> RuntimeValue {
    // Array get/at returns a boxed Option. Flat payloads already carry
    // their own tag. Only the canonical Option wrapper may be removed.
    let s = if crate::value::objects::rt_is_none(v) {
        "Option::None".to_string()
    } else if let Some(p) = get_typed_ptr::<crate::value::objects::RuntimeEnum>(v, HeapObjectType::Enum)
        .filter(|p| unsafe {
            (**p).enum_id == crate::value::objects::OPTION_ENUM_ID
                && ((**p).header.reserved & crate::value::objects::RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0
        })
    {
        let payload = unsafe { (*p).payload };
        format!("Option::Some({})", format_float_display(f64::from_bits(payload.to_raw())))
    } else {
        let payload = crate::value::objects::rt_unwrap_or_self(v);
        format!("Option::Some({})", value_to_display_string(payload))
    };
    unsafe { crate::value::collections::rt_string_new(s.as_ptr(), s.len() as u64) }
}

/// `n.to_hex()`: lowercase two's-complement hex, no prefix -- same text as the
/// interpreter's `format!("{:x}", n)`. C twin: `runtime_native.c`.
/// doc/08_tracking/bug/jit_primitive_method_parity_gaps_2026-11-13.md
#[no_mangle]
pub extern "C" fn rt_i64_to_hex(raw: i64) -> RuntimeValue {
    let s = format!("{raw:x}");
    unsafe { crate::value::collections::rt_string_new(s.as_ptr(), s.len() as u64) }
}

/// Flat (raw, non-tagged) `i64?` payload renderer; see the doc block above
/// `rt_opt_value_to_string`. Its `#[no_mangle]` had been detached onto the
/// wrong item, so the symbol was mangled and the JIT could not resolve it.
#[no_mangle]
pub extern "C" fn rt_opt_i64_to_string(raw: i64) -> RuntimeValue {
    if raw == RuntimeValue::NIL.0 as i64 {
        let s = "Option::None";
        return unsafe { crate::value::collections::rt_string_new(s.as_ptr(), s.len() as u64) };
    }
    let s = format!("Option::Some({raw})");
    unsafe { crate::value::collections::rt_string_new(s.as_ptr(), s.len() as u64) }
}

/// Convert a flat (non-boxed) `bool?` optional payload to a string
/// RuntimeValue. See `rt_opt_i64_to_string` for the representation rationale;
/// the flat payload here is a raw 0/1 (or the nil sentinel), not a tagged
/// bool RuntimeValue.
#[no_mangle]
pub extern "C" fn rt_opt_bool_to_string(raw: i64) -> RuntimeValue {
    let s = if raw == RuntimeValue::NIL.0 as i64 {
        "Option::None"
    } else if raw != 0 {
        "Option::Some(true)"
    } else {
        "Option::Some(false)"
    };
    unsafe { crate::value::collections::rt_string_new(s.as_ptr(), s.len() as u64) }
}

/// Convert a flat (non-boxed) `f64?`/`f32?` optional payload to a string
/// RuntimeValue. See `rt_opt_i64_to_string` for the flat-optional
/// representation rationale.
///
/// The flat payload is the f64 bit pattern reinterpreted as i64 (or the nil
/// sentinel, which is not a valid f64 bit pattern that collides with a
/// legitimate value in practice at this raw-int comparison stage -- checked
/// before the bitcast). A typed float optional also escapes its inline
/// `(tag, bits)` pair (`mir/float_option_inline.rs`) to this sink in the
/// one-word forms `rt_option_float_bits` decodes: the Option enum holding the
/// raw IEEE bits (explicit typed `Some(x)`), the Option enum holding a boxed
/// float (generic / untyped producers), or the flat boxed float (`return x`
/// into an `f64?` slot). Bitcasting those words printed the heap address as a
/// denormal (`Some(0.1)` -> `Option::Some(4.9e-324...)`) and a `None` enum as
/// a bogus `Some`. Enum words route through the exact decoder; the raw-bits
/// and flat-boxed-float words keep their verbatim-bit paths below.
/// seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27
#[no_mangle]
pub extern "C" fn rt_opt_f64_to_string(raw: i64) -> RuntimeValue {
    if raw == RuntimeValue::NIL.0 as i64 {
        let s = "Option::None";
        return unsafe { crate::value::collections::rt_string_new(s.as_ptr(), s.len() as u64) };
    }
    let v = RuntimeValue::from_raw(raw as u64);
    let bits = if let Some(p) = get_typed_ptr::<crate::value::objects::RuntimeEnum>(v, HeapObjectType::Enum) {
        if unsafe { (*p).enum_id } != crate::value::objects::OPTION_ENUM_ID {
            // Not reachable through the f64?/f32?-typed call sites; keep the
            // verbatim-bit behavior for any stray non-Option enum word.
            raw
        } else if crate::value::objects::rt_is_none(v) {
            let s = "Option::None";
            return unsafe { crate::value::collections::rt_string_new(s.as_ptr(), s.len() as u64) };
        } else {
            crate::value::objects::rt_option_float_bits(v)
        }
    } else if v.as_heap_float_ptr().is_some() {
        // Flat boxed-float form: the word is a heap float pointer, not the
        // payload bits.
        v.as_float().to_bits() as i64
    } else {
        raw
    };
    let f = f64::from_bits(bits as u64);
    let s = format!("Option::Some({})", format_float_display(f));
    unsafe { crate::value::collections::rt_string_new(s.as_ptr(), s.len() as u64) }
}

/// Render a TAGGED flat-optional float (`f64?`/`f32?` reaching string
/// interpolation) as `Option::None` / `Option::Some(v)`, matching the
/// interpreter. `rt_opt_value_to_string` must stay type-erased: an `i64?`/
/// `bool?` Some payload is a tagged `RuntimeValue` while a typed float Some
/// payload is the RAW IEEE bits, and the two are indistinguishable at the
/// word level (a raw `1.0` aliases TAG_INT, a raw `0.1` aliases TAG_FLOAT).
/// This typed counterpart is the float sink mirroring
/// `rt_opt_f64_to_string`: callers (the print/interpolation lowering, which
/// knows the inner type) route only `f32?`/`f64?`-typed words here, and the
/// same three one-word forms decode exactly through `rt_option_float_bits`.
/// seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27
#[no_mangle]
pub extern "C" fn rt_opt_f64_value_to_string(v: RuntimeValue) -> RuntimeValue {
    let s = if crate::value::objects::rt_is_none(v) {
        "Option::None".to_string()
    } else {
        let is_float_option_word = v.as_heap_float_ptr().is_some()
            || matches!(
                get_typed_ptr::<crate::value::objects::RuntimeEnum>(v, HeapObjectType::Enum),
                Some(p) if unsafe { (*p).enum_id } == crate::value::objects::OPTION_ENUM_ID
            );
        if is_float_option_word {
            let f = f64::from_bits(crate::value::objects::rt_option_float_bits(v) as u64);
            format!("Option::Some({})", format_float_display(f))
        } else {
            // Misrouted non-float word: keep the generic tagged display.
            format!("Option::Some({})", value_to_display_string(v))
        }
    };
    unsafe { crate::value::collections::rt_string_new(s.as_ptr(), s.len() as u64) }
}

/// Format a RuntimeValue using a format specifier string.
/// The format spec follows Python conventions: [[fill]align][sign][#][0][width][grouping][.precision][type]
///
/// Supported format types:
/// - `f`/`F`: Fixed-point float (e.g., `.2f` -> "3.14")
/// - `d`: Decimal integer (e.g., `05d` -> "00042")
/// - `e`/`E`: Scientific notation (e.g., `.3e` -> "3.142e+00")
/// - `%`: Percentage (e.g., `.1%` -> "73.2%")
/// - `x`/`X`: Hex integer (e.g., `x` -> "2a", `X` -> "2A")
/// - `o`: Octal integer (e.g., `o` -> "52")
/// - `b`: Binary integer (e.g., `b` -> "101010")
/// - `s` or none: String (default)
/// - Alignment: `<` left, `>` right, `^` center, with optional fill char
/// - `0` prefix: Zero-pad (shorthand for `0>Nd`)
///
/// Arguments:
///   v:        the value to format
///   fmt_ptr:  pointer to format spec string bytes
///   fmt_len:  length of the format spec string
#[no_mangle]
pub extern "C" fn rt_value_format_string(v: RuntimeValue, fmt_ptr: *const u8, fmt_len: u64) -> RuntimeValue {
    let spec = unsafe {
        if fmt_ptr.is_null() {
            ""
        } else {
            crate::value::collections::utf8_valid_prefix(std::slice::from_raw_parts(fmt_ptr, fmt_len as usize))
        }
    };
    let s = format_runtime_value(v, spec);
    if s.is_empty() {
        return unsafe { crate::value::collections::rt_string_new(std::ptr::null(), 0) };
    }
    unsafe { crate::value::collections::rt_string_new(s.as_ptr(), s.len() as u64) }
}

/// Levels of structs, classes and the enums inside them that a text shows.
const MAX_VALUE_STRUCT_DISPLAY_DEPTH: usize = 32;

thread_local! {
    static DISPLAY_VISITED: std::cell::RefCell<Vec<usize>> = const { std::cell::RefCell::new(Vec::new()) };
}

struct DisplayVisitGuard;

impl Drop for DisplayVisitGuard {
    fn drop(&mut self) {
        DISPLAY_VISITED.with(|v| {
            v.borrow_mut().pop();
        });
    }
}

pub(crate) fn value_to_display_string(v: RuntimeValue) -> String {
    value_to_display_string_inner(v)
}

pub(crate) fn try_display_value_struct(v: RuntimeValue) -> Option<String> {
    display_value_struct_inner(v)
}

fn display_value_struct_inner(v: RuntimeValue) -> Option<String> {
    use crate::value::value_struct_layout::{
        decode_struct_char_slot, lookup_struct_display_layout, read_struct_i64, read_struct_u32, read_struct_u64,
        struct_field_valid, ValueStructFieldKind,
    };
    let (base, _, layout) = lookup_struct_display_layout(v)?;
    let (cycle, too_deep) = DISPLAY_VISITED.with(|cell| {
        let mut visited = cell.borrow_mut();
        let cycle = visited.contains(&base);
        let too_deep = visited.len() >= MAX_VALUE_STRUCT_DISPLAY_DEPTH;
        if !cycle && !too_deep {
            visited.push(base);
        }
        (cycle, too_deep)
    });
    if cycle {
        return Some(format!("{}(...)", layout.display_name));
    }
    if too_deep {
        return Some("...".to_string());
    }
    let _visit_guard = DisplayVisitGuard;
    let mut parts = Vec::with_capacity(layout.fields.len());
    for field in &layout.fields {
        let rendered = if !struct_field_valid(v, field) {
            "<invalid>".to_string()
        } else {
            unsafe {
                match field.kind {
                    ValueStructFieldKind::I64 => read_struct_i64(base, field.byte_offset).to_string(),
                    ValueStructFieldKind::U64 => read_struct_u64(base, field.byte_offset).to_string(),
                    ValueStructFieldKind::Bool => {
                        if read_struct_i64(base, field.byte_offset) != 0 {
                            "true".to_string()
                        } else {
                            "false".to_string()
                        }
                    }
                    ValueStructFieldKind::Char => {
                        decode_struct_char_slot(read_struct_u64(base, field.byte_offset))
                            .map(|c| c.to_string())
                            .unwrap_or_default()
                    }
                    ValueStructFieldKind::F64 => {
                        format_float_display(f64::from_bits(read_struct_u64(base, field.byte_offset)))
                    }
                    ValueStructFieldKind::F32 => {
                        let s = f32::from_bits(read_struct_u32(base, field.byte_offset)).to_string();
                        if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit() || b == b'-') {
                            format!("{s}.0")
                        } else {
                            s
                        }
                    }
                    ValueStructFieldKind::Tagged => {
                        let rv = RuntimeValue::from_raw(read_struct_u64(base, field.byte_offset));
                        value_to_display_string_inner(rv)
                    }
                    ValueStructFieldKind::OptionalTagged => {
                        let rv = RuntimeValue::from_raw(read_struct_u64(base, field.byte_offset));
                        if rv.is_nil() {
                            "Option::None".to_string()
                        } else {
                            value_to_display_string_inner(rv)
                        }
                    }
                }
            }
        };
        parts.push(format!("{}: {}", field.name, rendered));
    }
    Some(format!("{}({})", layout.display_name, parts.join(", ")))
}

fn value_to_display_string_inner(v: RuntimeValue) -> String {
    if let Some(rendered) = crate::value::objects::render_registered_struct(v) {
        return rendered;
    }
    match v.tag() {
        tags::TAG_SPECIAL => match v.payload() {
            tags::SPECIAL_NIL => "nil".to_string(),
            tags::SPECIAL_TRUE => "true".to_string(),
            tags::SPECIAL_FALSE => "false".to_string(),
            tags::SPECIAL_ERROR => "error".to_string(),
            _ if v.is_char() => v.as_char().map(|c| c.to_string()).unwrap_or_default(),
            p => format!("<special:{p}>"),
        },
        tags::TAG_INT => v.as_int().to_string(),
        tags::TAG_FLOAT => format_float_display(v.as_float()),
        tags::TAG_HEAP => {
            if let Some(rendered) = display_value_struct_inner(v) {
                return rendered;
            }
            heap_value_to_display_string(v)
        }
        _ => format!("<value:0x{:x}>", v.to_raw()),
    }
}

fn heap_value_to_display_string(v: RuntimeValue) -> String {
    let ptr = v.as_heap_ptr();
    if ptr.is_null() {
        return "nil".to_string();
    }
    let Some(object_type) = v.heap_type() else {
        return format!("<invalid-heap:0x{:x}>", v.to_raw());
    };
    match object_type {
        // Heap-boxed full-width unsigned integer: display as the integer it is,
        // not a pointer.
        HeapObjectType::UInt => v
            .as_heap_u64()
            .map_or_else(|| v.as_int().to_string(), |value| value.to_string()),
        // Wide SIGNED int: render with i64 semantics, never u64 -- a negative
        // wide value printed through the UInt arm would come out as a huge
        // positive number.
        HeapObjectType::Int => v
            .as_heap_i64()
            .map_or_else(|| v.as_int().to_string(), |value| value.to_string()),
        HeapObjectType::String => {
            let Some(s) = get_typed_ptr::<RuntimeString>(v, HeapObjectType::String) else {
                return format!("<invalid-heap:0x{:x}>", v.to_raw());
            };
            unsafe { String::from_utf8_lossy((*s).as_bytes()).into_owned() }
        }
        HeapObjectType::Array => {
            // Match the interpreter's `Value::Array` display format exactly
            // (see `to_display_string` in
            // src/compiler_rust/compiler/src/value_impl.rs): `[elem, elem, ...]`
            // with `, ` separators and each element rendered via the same
            // recursive display rule (strings unquoted). `rt_array_len`/
            // `rt_array_get` already normalize the byte-packed / u64-packed /
            // boxed representations to a single tagged `RuntimeValue` per
            // element, so no separate packing logic is needed here.
            let len = crate::value::collections::rt_array_len(v);
            if len <= 0 {
                "[]".to_string()
            } else {
                let mut parts = Vec::with_capacity(len as usize);
                for i in 0..len {
                    let elem = crate::value::collections::rt_array_get(v, i);
                    parts.push(value_to_display_string(elem));
                }
                format!("[{}]", parts.join(", "))
            }
        }
        HeapObjectType::Dict => {
            // Match the interpreter's `Value::Dict`/`Value::FrozenDict` display
            // format exactly (see `to_display_string` and `dict_entries_ordered`
            // in src/compiler_rust/compiler/src/value_impl.rs): entries are
            // rendered `key: value` with `, ` separators, wrapped in `{}`, keys
            // bare (unquoted -- `to_key_string()` on a text/int/bool/float/nil
            // key is the same bare rendering `value_to_display_string` already
            // produces for those types), in INSERTION order -- the order
            // `rt_dict_keys`/`rt_dict_values` already return
            // (doc/07_guide/language/dict_iteration_order.md).
            let keys_arr = crate::value::dict::rt_dict_keys(v);
            let values_arr = crate::value::dict::rt_dict_values(v);
            let len = crate::value::collections::rt_array_len(keys_arr);
            if len <= 0 {
                "{}".to_string()
            } else {
                let mut parts: Vec<(String, String)> = Vec::with_capacity(len as usize);
                for i in 0..len {
                    let k = crate::value::collections::rt_array_get(keys_arr, i);
                    let val = crate::value::collections::rt_array_get(values_arr, i);
                    parts.push((value_to_display_string(k), value_to_display_string(val)));
                }
                let rendered: Vec<String> = parts.into_iter().map(|(k, val)| format!("{k}: {val}")).collect();
                format!("{{{}}}", rendered.join(", "))
            }
        }
        HeapObjectType::Tuple => {
            // Match the interpreter's tuple display format exactly (see
            // `to_display_string` in src/compiler_rust/compiler/src/value_impl.rs):
            // `(elem, elem, ...)` with `, ` separators, each element rendered via
            // the same recursive display rule. Mirrors the `Array` arm above,
            // using `rt_tuple_len`/`rt_tuple_get` instead of the array accessors.
            let len = crate::value::collections::rt_tuple_len(v);
            if len <= 0 {
                "()".to_string()
            } else {
                let mut parts = Vec::with_capacity(len as usize);
                for i in 0..len {
                    let elem = crate::value::collections::rt_tuple_get(v, i as u64);
                    parts.push(value_to_display_string(elem));
                }
                format!("({})", parts.join(", "))
            }
        }
        HeapObjectType::Object => format!("<object@{ptr:p}>"),
        HeapObjectType::Closure => format!("<closure@{ptr:p}>"),
        HeapObjectType::Enum => {
            let fallback = || format!("<enum@{ptr:p}>");
            let Some((enum_id, discriminant, payload, reserved)) =
                with_typed_ptr::<crate::value::objects::RuntimeEnum, _>(v, HeapObjectType::Enum, |e| unsafe {
                    ((*e).enum_id, (*e).discriminant, (*e).payload, (*e).header.reserved)
                })
            else {
                return fallback();
            };
            // Inside a struct or class a user enum is a level of its own, as in
            // the interpreter and in native code; `Option` and `Result` are not.
            let is_result = crate::value::objects::is_result_enum_id(enum_id)
                && (enum_id == crate::value::objects::RESULT_ENUM_ID
                    || crate::value::objects::enum_display_name(enum_id, discriminant).is_none());
            let mut _level = None;
            if enum_id != crate::value::objects::OPTION_ENUM_ID && !is_result {
                let too_deep = DISPLAY_VISITED.with(|cell| {
                    let mut visited = cell.borrow_mut();
                    if visited.len() >= MAX_VALUE_STRUCT_DISPLAY_DEPTH {
                        return true;
                    }
                    if !visited.is_empty() {
                        visited.push(ptr as usize);
                        _level = Some(DisplayVisitGuard);
                    }
                    false
                });
                if too_deep {
                    return "...".to_string();
                }
            }
            // The compiler-generated render function, when registered, renders
            // the variant with its payload; a non-text result falls back.
            if let Some(render) = crate::value::objects::enum_renderer(enum_id) {
                let rendered = RuntimeValue::from_raw(render(v.to_raw() as i64) as u64);
                if let Some(s) = get_typed_ptr::<RuntimeString>(rendered, HeapObjectType::String) {
                    return unsafe { String::from_utf8_lossy((*s).as_bytes()).into_owned() };
                }
            }
            if enum_id == crate::value::objects::OPTION_ENUM_ID {
                if crate::value::objects::rt_is_none(v)
                    || discriminant == 2371748697
                    || (reserved & crate::value::objects::RT_ENUM_FLAG_NONE_VARIANT) != 0
                {
                    return "Option::None".to_string();
                }
                if (reserved & crate::value::objects::RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0
                    || crate::value::objects::enum_payload_is_raw_f64(enum_id, discriminant)
                {
                    return format!("Option::Some({})", format_float_display(f64::from_bits(payload.to_raw())));
                }
                return format!("Option::Some({})", value_to_display_string(payload));
            }
            if is_result {
                let is_err = discriminant == 1
                    || discriminant == 4200179024
                    || discriminant == crate::value::objects::hash_variant_discriminant("Err");
                let variant = if is_err { "Result::Err" } else { "Result::Ok" };
                if (reserved & crate::value::objects::RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0
                    || crate::value::objects::enum_payload_is_raw_f64(enum_id, discriminant)
                {
                    return format!("{variant}({})", format_float_display(f64::from_bits(payload.to_raw())));
                }
                return format!("{variant}({})", value_to_display_string(payload));
            }
            let Some((name, arity)) = crate::value::objects::enum_display_name(enum_id, discriminant) else {
                return fallback();
            };
            if arity == 0 {
                name.to_string()
            } else if arity == 1 {
                if (reserved & crate::value::objects::RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0
                    || crate::value::objects::enum_payload_is_raw_f64(enum_id, discriminant)
                {
                    format!("{name}({})", format_float_display(f64::from_bits(payload.to_raw())))
                } else {
                    format!("{name}({})", value_to_display_string(payload))
                }
            } else {
                let len = crate::value::collections::rt_array_len(payload).max(0);
                let parts: Vec<String> = (0..len)
                    .map(|i| value_to_display_string(crate::value::collections::rt_array_get(payload, i)))
                    .collect();
                format!("{name}({})", parts.join(", "))
            }
        }
        HeapObjectType::Float => match v.as_heap_float_ptr() {
            Some(fp) => format_float_display(unsafe { (*fp).value }),
            None => format!("<heap@{ptr:p}>"),
        },
        HeapObjectType::UInt => v
            .as_heap_u64()
            .map_or_else(|| format!("<heap@{ptr:p}>"), |value| value.to_string()),
        HeapObjectType::Int => v
            .as_heap_i64()
            .map_or_else(|| format!("<heap@{ptr:p}>"), |value| value.to_string()),
        HeapObjectType::Unit => {
            let mut cur = v;
            for _ in 0..32 {
                if let Some((_, inner)) = cur.as_heap_unit() {
                    cur = inner;
                } else {
                    return value_to_display_string(cur);
                }
            }
            "<unit>".to_string()
        }
        _ => format!("<heap@{ptr:p}>"),
    }
}

/// Render an `f64` for display.
///
/// **Rule: the shortest decimal string that parses back to the exact same
/// `f64`, with `.0` forced onto anything that came out integer-looking.**
/// Rust's `{}` for `f64` is already a shortest-round-trip renderer and never
/// falls back to scientific notation, so it supplies the round-trip half of the
/// rule; the `.0` keeps a float recognisable as a float (`1.0` -> `"1.0"`, not
/// `"1"`). Non-finite values render as letters (`inf`, `-inf`, `NaN`), never
/// look integer-like, and pass through untouched.
///
/// This is deliberately identical to the interpreter's
/// `crate::value::format_f64_display` in the compiler crate and to the native
/// runtime's `rt_raw_f64_to_string` (`src/runtime/runtime_native.c`), so all
/// three lanes agree -- see
/// `doc/08_tracking/bug/f64_integral_to_text_drops_fraction_2026-07-25.md`.
///
/// Replaces a fixed-precision search (`{:.1}`..`{:.17}`, first that
/// round-trips, else `{:.17}`). That search was wrong twice over: it could not
/// reach a small enough magnitude, so `1e-300` fell through to the `{:.17}`
/// fallback and rendered as `"0.00000000000000000"` -- a string that parses
/// back to `0.0`, silently losing the entire value -- and at the top end it
/// emitted a double's full 300-digit binary expansion instead of the short
/// form.
fn format_float_display(value: f64) -> String {
    let s = value.to_string();
    if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit() || b == b'-') {
        s + ".0"
    } else {
        s
    }
}

fn format_runtime_value(v: RuntimeValue, spec: &str) -> String {
    let fs = parse_format_spec(spec);
    let raw = match fs.type_code {
        Some('f') | Some('F') => format_fixed(v, fs),
        Some('e') => format_scientific(v, fs, false),
        Some('E') => format_scientific(v, fs, true),
        Some('d') => format_decimal(v, fs),
        Some('x') => format_int_radix(v, fs, 16, false),
        Some('X') => format_int_radix(v, fs, 16, true),
        Some('o') => format_int_radix(v, fs, 8, false),
        Some('b') => format_int_radix(v, fs, 2, false),
        Some('%') => format_percent(v, fs),
        // A float with a precision and no type code is fixed point: `.2` ==
        // `.2f`, as the stdlib's `"{ms:.2} ms"` call sites expect. The C twin
        // (`rt_value_format_string`, runtime_native.c) applies the same rule.
        None if fs.precision.is_some() && v.is_float() => format_fixed(v, fs),
        _ => {
            let mut text = value_to_display_string(v);
            if matches!(fs.type_code, None | Some('s')) {
                if let Some(mut precision) = fs.precision {
                    // Byte precision (interpreter and C twin agree); back off
                    // to a char boundary so a UTF-8 text cannot panic here.
                    while precision < text.len() && !text.is_char_boundary(precision) {
                        precision -= 1;
                    }
                    text.truncate(precision);
                }
            }
            text
        }
    };
    apply_alignment(&raw, fs)
}

fn parse_format_spec(spec: &str) -> FormatSpec {
    let chars: Vec<char> = spec.chars().collect();
    let mut fs = FormatSpec::default();
    let mut pos = 0;

    if chars.len() >= 2 && matches!(chars[1], '<' | '>' | '^' | '=') {
        fs.fill = chars[0];
        fs.align = Some(chars[1]);
        pos = 2;
    } else if chars.first().is_some_and(|c| matches!(c, '<' | '>' | '^' | '=')) {
        fs.align = Some(chars[0]);
        pos = 1;
    }
    if chars.get(pos).is_some_and(|c| matches!(c, '+' | '-' | ' ')) {
        fs.sign = Some(chars[pos]);
        pos += 1;
    }
    if chars.get(pos) == Some(&'#') {
        fs.alt_form = true;
        pos += 1;
    }
    if chars.get(pos) == Some(&'0') {
        fs.zero_pad = true;
        pos += 1;
    }
    if chars.get(pos).is_some_and(|c| c.is_ascii_digit()) {
        let mut width = 0usize;
        while chars.get(pos).is_some_and(|c| c.is_ascii_digit()) {
            width = width * 10 + chars[pos].to_digit(10).unwrap() as usize;
            pos += 1;
        }
        fs.width = Some(width);
    }
    if chars.get(pos).is_some_and(|c| matches!(c, ',' | '_')) {
        pos += 1;
    }
    if chars.get(pos) == Some(&'.') {
        pos += 1;
        let mut precision = 0usize;
        while chars.get(pos).is_some_and(|c| c.is_ascii_digit()) {
            precision = precision * 10 + chars[pos].to_digit(10).unwrap() as usize;
            pos += 1;
        }
        fs.precision = Some(precision);
    }
    if let Some(&type_code) = chars.get(pos) {
        fs.type_code = Some(type_code);
    }
    fs
}

fn format_fixed(v: RuntimeValue, fs: FormatSpec) -> String {
    let f = if v.is_float() {
        v.as_float()
    } else if v.is_int() {
        v.as_int() as f64
    } else {
        0.0
    };
    if f.is_nan() {
        return "NaN".to_string();
    }
    let precision = fs.precision.unwrap_or(6);
    let magnitude = format!("{:.precision$}", f.abs());
    // Sign bit, not `f >= 0.0`: -0.0 keeps its sign ("-0.0"), as C printf and
    // the interpreter print it.
    format_sign(&magnitude, !f.is_sign_negative(), fs)
}

fn format_scientific(v: RuntimeValue, fs: FormatSpec, upper: bool) -> String {
    let f = if v.is_float() {
        v.as_float()
    } else if v.is_int() {
        v.as_int() as f64
    } else {
        0.0
    };
    let precision = fs.precision.unwrap_or(6);
    if upper {
        format!("{f:.precision$E}")
    } else {
        format!("{f:.precision$e}")
    }
}

fn format_decimal(v: RuntimeValue, fs: FormatSpec) -> String {
    let i = if v.is_int() {
        v.as_int()
    } else if v.is_float() {
        v.as_float() as i64
    } else {
        0
    };
    format_sign(&i.abs().to_string(), i >= 0, fs)
}

fn format_int_radix(v: RuntimeValue, fs: FormatSpec, radix: u32, upper: bool) -> String {
    let i = if v.is_int() { v.as_int() as u64 } else { 0 };
    let digits = match (radix, upper) {
        (16, true) => format!("{i:X}"),
        (16, false) => format!("{i:x}"),
        (8, _) => format!("{i:o}"),
        (2, _) => format!("{i:b}"),
        _ => i.to_string(),
    };
    if !fs.alt_form {
        return digits;
    }
    let prefix = match (radix, upper) {
        (16, true) => "0X",
        (16, false) => "0x",
        (8, _) => "0o",
        (2, _) => "0b",
        _ => "",
    };
    format!("{prefix}{digits}")
}

fn format_percent(v: RuntimeValue, fs: FormatSpec) -> String {
    let f = if v.is_float() {
        v.as_float()
    } else if v.is_int() {
        v.as_int() as f64
    } else {
        0.0
    };
    let precision = fs.precision.unwrap_or(6);
    format!("{:.precision$}%", f * 100.0)
}

fn format_sign(magnitude: &str, is_positive: bool, fs: FormatSpec) -> String {
    if !is_positive {
        format!("-{magnitude}")
    } else if fs.sign == Some('+') {
        format!("+{magnitude}")
    } else if fs.sign == Some(' ') {
        format!(" {magnitude}")
    } else {
        magnitude.to_string()
    }
}

fn apply_alignment(s: &str, fs: FormatSpec) -> String {
    let Some(width) = fs.width else {
        return s.to_string();
    };
    let len = s.len();
    if len >= width {
        return s.to_string();
    }
    let padding = width - len;
    let fill = if fs.zero_pad && fs.align.is_none() {
        '0'
    } else {
        fs.fill
    };
    let align = fs.align.unwrap_or(if fs.zero_pad { '>' } else { '<' });

    match align {
        '>' => {
            if fill == '0' && matches!(s.as_bytes().first(), Some(b'+' | b'-' | b' ')) {
                format!("{}{}{}", &s[..1], fill.to_string().repeat(padding), &s[1..])
            } else {
                format!("{}{}", fill.to_string().repeat(padding), s)
            }
        }
        '<' => format!("{}{}", s, fill.to_string().repeat(padding)),
        '^' => {
            let left = padding / 2;
            let right = padding - left;
            format!(
                "{}{}{}",
                fill.to_string().repeat(left),
                s,
                fill.to_string().repeat(right)
            )
        }
        '=' => {
            if matches!(s.as_bytes().first(), Some(b'+' | b'-' | b' ')) {
                format!("{}{}{}", &s[..1], fill.to_string().repeat(padding), &s[1..])
            } else {
                format!("{}{}", fill.to_string().repeat(padding), s)
            }
        }
        _ => s.to_string(),
    }
}

// ============================================================================
// Stdin Input Functions
// ============================================================================

use std::io::{self, BufRead};

/// Read a line from stdin (checks mock first, then real stdin)
#[export_name = "rt_read_stdin_line"]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_read_stdin_line_sffi() -> RuntimeValue {
    // First try mock stdin for testing
    if let Some(line) = read_stdin_line_internal() {
        let bytes = line.as_bytes();
        return unsafe { crate::value::collections::rt_string_new(bytes.as_ptr(), bytes.len() as u64) };
    }

    // Fall back to real stdin
    let stdin = io::stdin();
    let mut line = String::new();

    match stdin.lock().read_line(&mut line) {
        Ok(_) => {
            // Remove trailing newline
            if line.ends_with('\n') {
                line.pop();
                if line.ends_with('\r') {
                    line.pop();
                }
            }
            let bytes = line.as_bytes();
            unsafe { crate::value::collections::rt_string_new(bytes.as_ptr(), bytes.len() as u64) }
        }
        Err(_) => RuntimeValue::NIL,
    }
}

/// C-ABI alias expected by stdlib `extern fn rt_stdin_read_line() -> text?`.
#[no_mangle]
pub extern "C" fn rt_stdin_read_line() -> RuntimeValue {
    rt_read_stdin_line_sffi()
}

/// Legacy alias used by source-level `extern fn stdin_read_char() -> text`.
#[no_mangle]
pub extern "C" fn stdin_read_char() -> RuntimeValue {
    if let Some(ch) = rt_read_stdin_char() {
        let mut buf = [0u8; 4];
        let encoded = ch.encode_utf8(&mut buf);
        return unsafe { crate::value::collections::rt_string_new(encoded.as_ptr(), encoded.len() as u64) };
    }

    let stdin = io::stdin();
    let mut reader = stdin.lock();
    let mut buf = [0u8; 1];
    match std::io::Read::read(&mut reader, &mut buf) {
        Ok(0) => unsafe { crate::value::collections::rt_string_new(std::ptr::null(), 0) },
        Ok(_) => unsafe { crate::value::collections::rt_string_new(buf.as_ptr(), 1) },
        Err(_) => unsafe { crate::value::collections::rt_string_new(std::ptr::null(), 0) },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn enum_values_display_as_enum_variant_names() {
        use crate::value::objects::{register_enum_display_name, rt_enum_new};
        register_enum_display_name(910_001, 0, "Color", "Red", 0);
        register_enum_display_name(910_001, 1, "pkg.Color", "Pair", 1);
        let unit = rt_enum_new(910_001, 0, RuntimeValue::NIL);
        assert_eq!(value_to_display_string(unit), "Color::Red");
        let payload = rt_enum_new(910_001, 1, RuntimeValue::from_int(7));
        assert_eq!(value_to_display_string(payload), "Color::Pair(7)");
        // Unregistered ids keep the address fallback.
        let unknown = rt_enum_new(910_002, 0, RuntimeValue::NIL);
        assert!(value_to_display_string(unknown).starts_with("<enum@"));
    }

    #[test]
    fn enum_raw_f64_payload_displays_losslessly() {
        use crate::value::objects::{register_enum_display_name, rt_enum_new, rt_enum_register_raw_f64_payload};
        register_enum_display_name(910_003, 0, "Shape", "Circle", 1);
        register_enum_display_name(910_003, 1, "Shape", "Count", 1);
        rt_enum_register_raw_f64_payload(910_003, 0);
        let circle = rt_enum_new(910_003, 0, RuntimeValue::from_raw(1.5f64.to_bits()));
        assert_eq!(value_to_display_string(circle), "Shape::Circle(1.5)");
        let precise = rt_enum_new(910_003, 0, RuntimeValue::from_raw(0.1f64.to_bits()));
        assert_eq!(value_to_display_string(precise), "Shape::Circle(0.1)");
        let count = rt_enum_new(910_003, 1, RuntimeValue::from_int(42));
        assert_eq!(value_to_display_string(count), "Shape::Count(42)");
    }

    extern "C" fn render_shape_for_test(handle: i64) -> i64 {
        let v = RuntimeValue::from_raw(handle as u64);
        let text = if crate::value::objects::rt_enum_discriminant(v) == 1 {
            "Shape::Dot".to_string()
        } else {
            format!("Shape::Circle({})", value_to_display_string(crate::value::objects::rt_enum_payload(v)))
        };
        unsafe { crate::value::collections::rt_string_new(text.as_ptr(), text.len() as u64) }.to_raw() as i64
    }

    extern "C" fn render_wrong_for_test(_handle: i64) -> i64 {
        let text = "WRONG";
        unsafe { crate::value::collections::rt_string_new(text.as_ptr(), text.len() as u64) }.to_raw() as i64
    }

    #[test]
    fn enum_values_display_through_registered_renderer() {
        use crate::value::objects::{register_enum_display_name, rt_enum_new, rt_enum_register_renderer};
        let circle = rt_enum_new(910_101, 0, RuntimeValue::from_int(2));
        let dot = rt_enum_new(910_101, 1, RuntimeValue::NIL);
        assert!(value_to_display_string(circle).starts_with("<enum@"));
        rt_enum_register_renderer(910_101, render_shape_for_test as usize as i64);
        assert_eq!(value_to_display_string(circle), "Shape::Circle(2)");
        assert_eq!(value_to_display_string(dot), "Shape::Dot");
        // Write-once: the first registration wins.
        rt_enum_register_renderer(910_101, render_wrong_for_test as usize as i64);
        assert_eq!(value_to_display_string(dot), "Shape::Dot");
        // The renderer takes precedence over a registered name; null is ignored.
        register_enum_display_name(910_102, 0, "Mark", "On", 0);
        rt_enum_register_renderer(910_102, 0);
        assert_eq!(value_to_display_string(rt_enum_new(910_102, 0, RuntimeValue::NIL)), "Mark::On");
    }

    extern "C" {
        fn rt_alloc(size: i64) -> *mut u8;
        fn rt_free(ptr: *mut u8);
        fn rt_struct_alloc_typed(size: i64, type_id: i64) -> *mut u8;
    }

    extern "C" fn render_record_for_test(word: i64, _depth: i64) -> i64 {
        // SAFETY: the test registers blocks of two words.
        let fields = unsafe { std::slice::from_raw_parts(word as *const i64, 2) };
        let text = format!("R(id: {}, w: {})", fields[0], fields[1]);
        unsafe { crate::value::collections::rt_string_new(text.as_ptr(), text.len() as u64) }.to_raw() as i64
    }

    extern "C" fn render_cycle_for_test(word: i64, _depth: i64) -> i64 {
        let inner = value_to_display_string(RuntimeValue::from_raw(word as u64));
        let text = format!("C({inner})");
        unsafe { crate::value::collections::rt_string_new(text.as_ptr(), text.len() as u64) }.to_raw() as i64
    }

    extern "C" fn render_non_text_for_test(_word: i64, _depth: i64) -> i64 {
        0
    }

    extern "C" fn render_wrong_record_for_test(word: i64, _depth: i64) -> i64 {
        render_wrong_for_test(word)
    }

    /// Rust twin of src/runtime/test/struct_any_renderer_selfcheck.c.
    #[test]
    fn records_display_through_registered_renderer() {
        use crate::value::objects::rt_struct_register_any_renderer;
        let block = unsafe { rt_alloc(16) } as *mut i64;
        unsafe {
            *block = 1;
            *block.add(1) = 10;
        }
        let raw = RuntimeValue::from_raw(block as u64);
        let tagged = RuntimeValue::from_raw(block as u64 | tags::TAG_HEAP);
        let want = "R(id: 1, w: 10)";
        assert_ne!(value_to_display_string(raw), want);
        rt_struct_register_any_renderer(block as i64, 0x1234_5678_9ABC, 0);
        assert_ne!(value_to_display_string(raw), want);
        rt_struct_register_any_renderer(block as i64, 0x1234_5678_9ABC, render_record_for_test as usize as i64);
        assert_eq!(value_to_display_string(raw), want);
        assert_eq!(value_to_display_string(tagged), want);
        assert_eq!(value_to_display_string(rt_value_to_string(raw)), want);
        // Write-once: the first registration wins.
        rt_struct_register_any_renderer(block as i64, 0x1234_5678_9ABC, render_wrong_record_for_test as usize as i64);
        assert_eq!(value_to_display_string(raw), want);
        assert_eq!(value_to_display_string(RuntimeValue::from_int(1_000_000)), "1000000");
        unsafe { rt_free(block as *mut u8) };
        assert_ne!(value_to_display_string(raw), want);

        // One type number, two render ids: each block keeps its own function,
        // and a block that was not registered is not guessed.
        let flags = 0x9100_0000_0000_0777u64 as i64;
        let blocks = [0, 1, 2].map(|_| unsafe { rt_struct_alloc_typed(16, flags) } as *mut i64);
        unsafe {
            *blocks[0] = 3;
            *blocks[0].add(1) = 4;
        }
        rt_struct_register_any_renderer(blocks[0] as i64, 0xA001, render_record_for_test as usize as i64);
        rt_struct_register_any_renderer(blocks[1] as i64, 0xA002, render_wrong_record_for_test as usize as i64);
        let shown = blocks.map(|b| value_to_display_string(RuntimeValue::from_raw(b as u64)));
        assert_eq!(shown[0], "R(id: 3, w: 4)");
        assert_eq!(shown[1], "WRONG");
        assert!(!shown[2].starts_with("R(") && shown[2] != "WRONG", "{}", shown[2]);
        for block in blocks {
            unsafe { rt_free(block as *mut u8) };
        }

        let cycle = unsafe { rt_alloc(16) };
        rt_struct_register_any_renderer(cycle as i64, 0x77_7777, render_cycle_for_test as usize as i64);
        let text = value_to_display_string(RuntimeValue::from_raw(cycle as u64));
        assert!(text.contains("<record>"), "{text}");
        unsafe { rt_free(cycle) };

        let bad = unsafe { rt_alloc(16) };
        rt_struct_register_any_renderer(bad as i64, 0x88_8888, render_non_text_for_test as usize as i64);
        assert_eq!(value_to_display_string(RuntimeValue::from_raw(bad as u64)), (bad as i64 >> 3).to_string());
        unsafe { rt_free(bad) };
    }
    use crate::value::sffi::io_capture::{
        rt_capture_stdout_start, rt_capture_stdout_stop, rt_capture_stderr_start, rt_capture_stderr_stop, rt_set_stdin,
    };

    struct StdioTestReader {
        steps: std::collections::VecDeque<Result<Vec<u8>, std::io::ErrorKind>>,
        calls: usize,
        maximum_request: usize,
    }

    impl StdioTestReader {
        fn new(steps: Vec<Result<Vec<u8>, std::io::ErrorKind>>) -> Self {
            Self { steps: steps.into(), calls: 0, maximum_request: 0 }
        }
    }

    impl Read for StdioTestReader {
        fn read(&mut self, buffer: &mut [u8]) -> std::io::Result<usize> {
            self.calls += 1;
            self.maximum_request = self.maximum_request.max(buffer.len());
            match self.steps.pop_front().unwrap_or_else(|| Ok(Vec::new())) {
                Ok(bytes) => {
                    assert!(bytes.len() <= buffer.len(), "invalid injected Read step");
                    buffer[..bytes.len()].copy_from_slice(&bytes);
                    Ok(bytes.len())
                }
                Err(kind) => Err(kind.into()),
            }
        }
    }

    struct StdioTestWriter {
        steps: std::collections::VecDeque<Result<usize, std::io::ErrorKind>>,
        bytes: Vec<u8>,
        calls: usize,
        flush_calls: usize,
        flush_error: Option<std::io::ErrorKind>,
    }

    impl StdioTestWriter {
        fn new(steps: Vec<Result<usize, std::io::ErrorKind>>) -> Self {
            Self { steps: steps.into(), bytes: Vec::new(), calls: 0, flush_calls: 0, flush_error: None }
        }
    }

    impl Write for StdioTestWriter {
        fn write(&mut self, buffer: &[u8]) -> std::io::Result<usize> {
            self.calls += 1;
            match self.steps.pop_front().unwrap_or(Ok(buffer.len())) {
                Ok(count) => {
                    assert!(count <= buffer.len(), "invalid injected Write step");
                    self.bytes.extend_from_slice(&buffer[..count]);
                    Ok(count)
                }
                Err(kind) => Err(kind.into()),
            }
        }

        fn flush(&mut self) -> std::io::Result<()> {
            self.flush_calls += 1;
            match self.flush_error.take() {
                Some(kind) => Err(kind.into()),
                None => Ok(()),
            }
        }
    }

    #[test]
    fn nativeall_stdio_physical_abi() {
        let _: extern "C" fn(i64) -> RuntimeValue = rt_stdin_read;
        let _: extern "C" fn() -> RuntimeValue = rt_stdin_read_all;
        let _: extern "C" fn(RuntimeValue) -> i64 = rt_term_write;
        let _: extern "C" fn() -> i32 = rt_term_flush;
        assert_eq!(std::mem::size_of::<RuntimeValue>(), 8);
        assert_eq!(std::mem::align_of::<RuntimeValue>(), std::mem::align_of::<u64>());
    }

    #[test]
    fn nativeall_stdio_read_once_size_cap_and_nonpositive() {
        for size in [i64::MIN, -1, 0] {
            let mut reader = StdioTestReader::new(Vec::new());
            assert!(stdin_read_bytes_v1(&mut reader, size).is_empty());
            assert_eq!(reader.calls, 0);
        }
        let mut reader = StdioTestReader::new(Vec::new());
        assert!(stdin_read_bytes_v1(&mut reader, i64::MAX).is_empty());
        assert_eq!(reader.calls, 1);
        assert_eq!(reader.maximum_request, 16 * 1024 * 1024);
    }

    #[test]
    fn nativeall_stdio_read_once_partial_and_interrupted() {
        use std::io::ErrorKind;
        let mut reader = StdioTestReader::new(vec![
            Err(ErrorKind::Interrupted), Ok(vec![0xff, 0, b'\r']), Ok(vec![b'\n']),
        ]);
        let bytes = stdin_read_bytes_v1(&mut reader, 8);
        assert_eq!(bytes, [0xff, 0, b'\r']);
        assert_eq!(reader.calls, 2, "one successful partial read must stop");
        assert_eq!(reader.steps.len(), 1);
        let owned = unsafe { super::super::file_io::file_ops::bytes_to_runtime_array(&bytes) };
        drop(bytes);
        assert_eq!(crate::value::collections::byte_array_bytes(owned), Some(vec![0xff, 0, b'\r']));
        crate::value::collections::rt_array_free(owned);
        let mut failed = StdioTestReader::new(vec![Err(ErrorKind::BrokenPipe)]);
        assert!(stdin_read_bytes_v1(&mut failed, 8).is_empty());
        assert_eq!(failed.calls, 1);
    }

    #[test]
    fn nativeall_stdio_read_all_retains_prefix_after_error() {
        use std::io::ErrorKind;
        let mut reader = StdioTestReader::new(vec![
            Ok(vec![b'a', b'b']), Err(ErrorKind::Interrupted),
            Ok(vec![0, 0xff]), Err(ErrorKind::BrokenPipe),
        ]);
        assert_eq!(stdin_read_all_bytes_v1(&mut reader), [b'a', b'b', 0, 0xff]);
        assert_eq!(reader.calls, 4);
        let mut eof = std::io::Cursor::new(vec![0xff, b'\r', b'\n', 0x1a]);
        assert_eq!(stdin_read_all_bytes_v1(&mut eof), [0xff, b'\r', b'\n', 0x1a]);
    }

    #[test]
    fn nativeall_stdio_read_all_exceeds_single_read_cap() {
        let length = 16 * 1024 * 1024 + 7;
        let mut reader = std::io::repeat(0xa5).take(length as u64);
        let bytes = stdin_read_all_bytes_v1(&mut reader);
        assert_eq!(bytes.len(), length);
        assert!(bytes.iter().all(|byte| *byte == 0xa5));
    }

    #[test]
    fn nativeall_stdio_write_counts_partial_and_interrupted() {
        use std::io::ErrorKind;
        let mut writer = StdioTestWriter::new(vec![
            Err(ErrorKind::Interrupted), Ok(2), Ok(1), Err(ErrorKind::BrokenPipe),
        ]);
        assert_eq!(term_write_bytes_v1(&mut writer, "é\0\r\n".as_bytes()), 3);
        assert_eq!(writer.bytes, "é\0".as_bytes());
        assert_eq!(writer.calls, 4);
    }

    #[test]
    fn nativeall_stdio_write_zero_and_flush_status() {
        let mut writer = StdioTestWriter::new(vec![Ok(0)]);
        assert_eq!(term_write_bytes_v1(&mut writer, b"unwritten"), 0);
        assert_eq!(writer.calls, 1);
        assert!(writer.bytes.is_empty());
        let mut cursor = std::io::Cursor::new(Vec::new());
        assert_eq!(term_write_bytes_v1(&mut cursor, "é\0\r\n".as_bytes()), 5);
        assert_eq!(cursor.into_inner(), "é\0\r\n".as_bytes());
        writer.flush_error = Some(std::io::ErrorKind::Interrupted);
        assert_eq!(term_flush_status_v1(&mut writer), -1);
        assert_eq!(writer.flush_calls, 1, "flush errors must not be hidden or retried");
        assert_eq!(term_flush_status_v1(&mut writer), 0);
        assert_eq!(writer.flush_calls, 2);
    }

    #[test]
    fn nativeall_stdio_terminal_capture_and_invalid_text() {
        let bytes = "é\0\r\n".as_bytes();
        let text = crate::value::collections::rt_string_new(bytes.as_ptr(), bytes.len() as u64);
        rt_capture_stdout_start();
        let written = rt_term_write(text);
        let nil = rt_term_write(RuntimeValue::NIL);
        let integer = rt_term_write(RuntimeValue::from_int(7));
        let forged = rt_term_write(RuntimeValue::from_raw(0x1001));
        let array_value = crate::value::collections::rt_byte_array_new(0);
        let array = rt_term_write(array_value);
        let captured = rt_capture_stdout_stop();
        assert_eq!(written, 5, "count UTF-8 bytes, including NUL, not characters");
        assert_eq!((nil, integer, forged, array), (0, 0, 0, 0));
        assert_eq!(captured.as_bytes(), bytes);
        crate::value::collections::rt_array_free(array_value);
        assert_eq!(crate::value::collections::rt_string_free(text), 1);
    }

    #[test]
    fn nativeall_stdio_binary_pipe() {
        const CHILD_ENV: &str = "SIMPLE_NATIVEALL_STDIO_PIPE_CHILD_V1";
        const FRAME: &[u8] = b"\x02nativeall-stdio:\xc3\xa9\0\r\n\x03";
        if let Some(mode) = std::env::var_os(CHILD_ENV) {
            assert_eq!(mode, "1");
            let owned_bytes = |value| {
                let bytes = crate::value::collections::byte_array_bytes(value);
                crate::value::collections::rt_array_free(value);
                bytes
            };
            assert_eq!(owned_bytes(rt_stdin_read(0)), Some(Vec::new()));
            assert_eq!(owned_bytes(rt_stdin_read(-1)), Some(Vec::new()));
            assert_eq!(owned_bytes(rt_stdin_read(1)), Some(vec![0xff]));
            assert_eq!(super::super::env_process::rt_stdin_read_byte(), b'\r' as i64);
            assert_eq!(owned_bytes(rt_stdin_read_all()), Some(vec![b'\n', 0x1a, 0, 0xc3, 0xa9, 0xfe]));
            assert_eq!(owned_bytes(rt_stdin_read(1)), Some(Vec::new()));
            assert_eq!(owned_bytes(rt_stdin_read_all()), Some(Vec::new()));
            assert_eq!(super::super::env_process::rt_stdin_read_byte(), -1);
            let text = crate::value::collections::rt_string_new(FRAME.as_ptr(), FRAME.len() as u64);
            assert_eq!(rt_term_write(text), FRAME.len() as i64);
            assert_eq!(rt_term_flush(), 0);
            assert_eq!(crate::value::collections::rt_string_free(text), 1);
        } else {
            use std::process::{Command, Stdio};
            let mut child = Command::new(std::env::current_exe().expect("current Rust test binary"))
                .args(["--exact", "value::sffi::io_print::tests::nativeall_stdio_binary_pipe", "--nocapture", "--test-threads=1"])
                .env(CHILD_ENV, "1")
                .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped())
                .spawn().expect("start real binary-pipe child");
            {
                let mut stdin = child.stdin.take().expect("piped child stdin");
                stdin.write_all(&[0xff, b'\r', b'\n', 0x1a, 0, 0xc3, 0xa9, 0xfe])
                    .expect("write exact binary stdin bytes");
            }
            let output = child.wait_with_output().expect("wait for real binary-pipe child");
            assert!(output.status.success(), "child failed: {}", String::from_utf8_lossy(&output.stderr));
            assert!(output.stderr.is_empty(), "unexpected child stderr: {:?}", output.stderr);
            assert_eq!(output.stdout.windows(FRAME.len()).filter(|window| *window == FRAME).count(), 1,
                "stdout must contain the exact UTF-8/NUL/CRLF frame once: {:?}", output.stdout);
        }
    }

    #[test]
    fn test_print_str_basic() {
        rt_capture_stdout_start();
        let msg = b"Hello, world!";
        unsafe {
            rt_print_str(msg.as_ptr(), msg.len() as u64);
        }
        let output = rt_capture_stdout_stop();
        assert_eq!(output, "Hello, world!");
    }

    #[test]
    fn test_println_str_basic() {
        rt_capture_stdout_start();
        let msg = b"Hello";
        unsafe {
            rt_println_str(msg.as_ptr(), msg.len() as u64);
        }
        let output = rt_capture_stdout_stop();
        assert_eq!(output, "Hello\n");
    }

    #[test]
    fn test_eprint_str_basic() {
        rt_capture_stderr_start();
        let msg = b"Error message";
        unsafe {
            rt_eprint_str(msg.as_ptr(), msg.len() as u64);
        }
        let output = rt_capture_stderr_stop();
        assert_eq!(output, "Error message");
    }

    #[test]
    fn test_eprintln_str_basic() {
        rt_capture_stderr_start();
        let msg = b"Error";
        unsafe {
            rt_eprintln_str(msg.as_ptr(), msg.len() as u64);
        }
        let output = rt_capture_stderr_stop();
        assert_eq!(output, "Error\n");
    }

    #[test]
    fn test_print_str_null() {
        rt_capture_stdout_start();
        unsafe {
            rt_print_str(std::ptr::null(), 0);
        }
        let output = rt_capture_stdout_stop();
        assert_eq!(output, ""); // Should not crash
    }

    #[test]
    fn test_print_value_int() {
        rt_capture_stdout_start();
        rt_print_value(RuntimeValue::from_int(42));
        let output = rt_capture_stdout_stop();
        assert_eq!(output, "42");
    }

    #[test]
    fn test_print_value_float() {
        rt_capture_stdout_start();
        rt_print_value(RuntimeValue::from_float(3.25));
        let output = rt_capture_stdout_stop();
        // Float to string conversion may have precision issues
        assert!(output.starts_with("3.25") || output == "3.139999999999997");
    }

    #[test]
    fn test_print_value_bool() {
        rt_capture_stdout_start();
        rt_print_value(RuntimeValue::from_bool(true));
        unsafe {
            rt_print_str(b" ".as_ptr(), 1);
        }
        rt_print_value(RuntimeValue::from_bool(false));
        let output = rt_capture_stdout_stop();
        assert_eq!(output, "true false");
    }

    #[test]
    fn test_print_value_nil() {
        rt_capture_stdout_start();
        rt_print_value(RuntimeValue::NIL);
        let output = rt_capture_stdout_stop();
        // Nil values are silently skipped to prevent stdout pollution
        assert_eq!(output, "");
    }

    #[test]
    fn test_println_value() {
        rt_capture_stdout_start();
        rt_println_value(RuntimeValue::from_int(42));
        let output = rt_capture_stdout_stop();
        assert_eq!(output, "42\n");
    }

    #[test]
    fn test_eprint_value() {
        rt_capture_stderr_start();
        rt_eprint_value(RuntimeValue::from_int(99));
        let output = rt_capture_stderr_stop();
        assert_eq!(output, "99");
    }

    #[test]
    fn test_eprintln_value() {
        rt_capture_stderr_start();
        rt_eprintln_value(RuntimeValue::from_int(99));
        let output = rt_capture_stderr_stop();
        assert_eq!(output, "99\n");
    }

    #[test]
    fn test_value_to_display_string() {
        assert_eq!(value_to_display_string(RuntimeValue::NIL), "nil");
        assert_eq!(value_to_display_string(RuntimeValue::from_int(42)), "42");
        // Float to string conversion may have precision issues
        let float_str = value_to_display_string(RuntimeValue::from_float(3.25));
        assert!(float_str.starts_with("3.25") || float_str == "3.139999999999997");
        assert_eq!(value_to_display_string(RuntimeValue::from_bool(true)), "true");
        assert_eq!(value_to_display_string(RuntimeValue::from_bool(false)), "false");
    }

    #[test]
    fn test_value_to_display_string_rejects_forged_heap_value() {
        let forged_heap = RuntimeValue::from_raw(0x1001);
        let text = value_to_display_string(forged_heap);

        assert!(text.starts_with("<invalid-heap:0x"));
    }

    #[test]
    fn test_print_value_rejects_forged_heap_value() {
        let forged_heap = RuntimeValue::from_raw(0x1001);

        rt_capture_stdout_start();
        rt_print_value(forged_heap);
        let output = rt_capture_stdout_stop();

        assert!(output.starts_with("<invalid-heap:0x"));
    }

    #[test]
    fn test_raw_u64_to_string_preserves_high_bit_patterns() {
        let top_bit = rt_raw_u64_to_string(i64::MIN);
        let all_bits = rt_raw_u64_to_string(-1);
        let marker = rt_raw_u64_to_string(0xCAFEBABEDEADBEEFu64 as i64);

        let top_bit_text = value_to_display_string(top_bit);
        let all_bits_text = value_to_display_string(all_bits);
        let marker_text = value_to_display_string(marker);

        assert_eq!(top_bit_text, "9223372036854775808");
        assert_eq!(all_bits_text, "18446744073709551615");
        assert_eq!(marker_text, "14627333968688430831");
    }

    #[test]
    fn test_raw_i64_to_string_preserves_values_outside_61bit_box_range() {
        // Regression: stress-suite finding f02
        // (doc/08_tracking/bug/stress_f02_i64_boxing_truncation_2026-07-17.md).
        // RuntimeValue::from_int/as_int only round-trip a signed 61-bit
        // payload; boxing i64::MAX the normal way silently truncates to -1,
        // and 2^62 truncates to 0. rt_raw_i64_to_string must bypass that.
        let i64_max = rt_raw_i64_to_string(i64::MAX);
        let i64_min = rt_raw_i64_to_string(i64::MIN);
        let two_pow_62 = rt_raw_i64_to_string(1i64 << 62);
        let small = rt_raw_i64_to_string(42);
        let neg_small = rt_raw_i64_to_string(-7);

        assert_eq!(value_to_display_string(i64_max), "9223372036854775807");
        assert_eq!(value_to_display_string(i64_min), "-9223372036854775808");
        assert_eq!(value_to_display_string(two_pow_62), "4611686018427387904");
        assert_eq!(value_to_display_string(small), "42");
        assert_eq!(value_to_display_string(neg_small), "-7");
    }

    #[test]
    fn test_read_stdin_line_mock() {
        rt_set_stdin("test input\n");
        let result = rt_read_stdin_line_sffi();

        // Result should be a string RuntimeValue
        assert!(result.is_heap());

        // Convert to Rust string to verify
        let ptr = result.as_heap_ptr() as *const RuntimeString;
        unsafe {
            let data = (ptr.add(1)) as *const u8;
            let slice = std::slice::from_raw_parts(data, (*ptr).len as usize);
            let s = String::from_utf8_lossy(slice);
            assert_eq!(s, "test input");
        }
    }

    #[test]
    fn test_read_stdin_line_multiple() {
        rt_set_stdin("line1\nline2\n");

        let result1 = rt_read_stdin_line_sffi();
        let ptr1 = result1.as_heap_ptr() as *const RuntimeString;
        unsafe {
            let data = (ptr1.add(1)) as *const u8;
            let slice = std::slice::from_raw_parts(data, (*ptr1).len as usize);
            assert_eq!(String::from_utf8_lossy(slice), "line1");
        }

        let result2 = rt_read_stdin_line_sffi();
        let ptr2 = result2.as_heap_ptr() as *const RuntimeString;
        unsafe {
            let data = (ptr2.add(1)) as *const u8;
            let slice = std::slice::from_raw_parts(data, (*ptr2).len as usize);
            assert_eq!(String::from_utf8_lossy(slice), "line2");
        }
    }

    // =========================================================================
    // Format specifier tests (C-backed via rt_value_format_string)
    // =========================================================================

    fn format_value_with_spec(v: RuntimeValue, spec: &str) -> String {
        let result = unsafe { rt_value_format_string(v, spec.as_ptr(), spec.len() as u64) };
        let ptr = result.as_heap_ptr();
        if ptr.is_null() {
            return String::new();
        }
        unsafe {
            let s = &*(ptr as *const crate::value::collections::RuntimeString);
            String::from_utf8_lossy(s.as_bytes()).into_owned()
        }
    }

    #[test]
    fn test_format_float_precision() {
        let v = RuntimeValue::from_float(3.14159);
        let result = format_value_with_spec(v, ".2f");
        assert_eq!(result, "3.14");
    }

    #[test]
    fn test_format_zero_padded_int() {
        let v = RuntimeValue::from_int(42);
        let result = format_value_with_spec(v, "05d");
        assert_eq!(result, "00042");
    }

    #[test]
    fn test_format_hex_lower() {
        let v = RuntimeValue::from_int(42);
        let result = format_value_with_spec(v, "x");
        assert_eq!(result, "2a");
    }

    #[test]
    fn test_format_hex_upper() {
        let v = RuntimeValue::from_int(42);
        let result = format_value_with_spec(v, "X");
        assert_eq!(result, "2A");
    }

    #[test]
    fn test_format_octal() {
        let v = RuntimeValue::from_int(42);
        let result = format_value_with_spec(v, "o");
        assert_eq!(result, "52");
    }

    #[test]
    fn test_format_binary() {
        let v = RuntimeValue::from_int(42);
        let result = format_value_with_spec(v, "b");
        assert_eq!(result, "101010");
    }

    #[test]
    fn test_format_int_as_float() {
        let v = RuntimeValue::from_int(42);
        let result = format_value_with_spec(v, ".2f");
        assert_eq!(result, "42.00");
    }

    #[test]
    fn test_format_empty_spec() {
        let v = RuntimeValue::from_int(42);
        let result = format_value_with_spec(v, "");
        assert_eq!(result, "42");
    }
}
