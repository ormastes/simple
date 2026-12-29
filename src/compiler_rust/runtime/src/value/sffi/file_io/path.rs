//! Path Manipulation Operations
//!
//! This module provides path manipulation utilities including:
//! - Basename: Get filename from path
//! - Dirname: Get directory from path
//! - Extension: Get file extension
//! - Stem: Get filename without extension
//! - Absolute: Convert to absolute path
//! - Relative: Compute relative path
//! - Separator: Get platform-specific path separator

use crate::value::collections::{rt_string_new, RuntimeString};
use crate::value::heap::{with_typed_ptr, HeapObjectType};
use crate::value::RuntimeValue;
use std::path::Path;

/// Final path component, or its extension without the dot. Only '/' separates
/// paths and trailing slashes are trimmed. The seed interpreter's
/// `rt_path_filename` / `rt_path_extension` use it too.
pub fn path_component(path: &str, extension: bool) -> &str {
    let trimmed = path.trim_end_matches('/');
    let name = &trimmed[trimmed.rfind('/').map_or(0, |slash| slash + 1)..];
    if !extension {
        return name;
    }
    match name.rfind('.') {
        None | Some(0) => "",
        Some(dot) => &name[dot + 1..],
    }
}

// Copy the selected counted-byte suffix while the managed string is guarded.
// No pointer into the input survives this function or crosses result allocation.
fn copy_path_component(path: RuntimeValue, extension: bool) -> Option<Vec<u8>> {
    with_typed_ptr::<RuntimeString, _>(path, HeapObjectType::String, |ptr| unsafe {
        let len = usize::try_from((*ptr).len).ok()?;
        if len > isize::MAX as usize {
            return None;
        }
        let bytes = (*ptr).as_bytes();
        let component = path_component(std::str::from_utf8(bytes).ok()?, extension).as_bytes();
        let mut owned = Vec::new();
        crate::oom::reserve("path", &mut owned, component.len());
        owned.extend_from_slice(component);
        Some(owned)
    })?
}

fn managed_path_component(path: RuntimeValue, extension: bool) -> RuntimeValue {
    match copy_path_component(path, extension) {
        Some(bytes) => rt_string_new(bytes.as_ptr(), bytes.len() as u64),
        None => rt_string_new(b"".as_ptr(), 0),
    }
}

/// Return the final counted path component, trimming trailing forward slashes.
/// Backslashes and embedded NUL bytes are ordinary bytes on every platform.
#[no_mangle]
pub extern "C" fn rt_path_filename(path: RuntimeValue) -> RuntimeValue {
    managed_path_component(path, false)
}

/// Return the final component's extension without its dot, or empty text.
/// A leading dot alone does not begin an extension; only '/' separates paths.
#[no_mangle]
pub extern "C" fn rt_path_extension(path: RuntimeValue) -> RuntimeValue {
    managed_path_component(path, true)
}

/// Normalize a path lexically (no filesystem access): converts `\` to `/`,
/// collapses duplicate separators, removes `.` segments, folds `..` against
/// preceding non-`..` segments, and preserves a Windows drive prefix (`C:`).
/// Mirrors `src/runtime/runtime_core_io_exports.c::rt_path_normalize`.
pub fn normalize_lexical_path(input: &str) -> String {
    if input.is_empty() {
        return ".".to_string();
    }
    let bytes = input.as_bytes();
    let mut out = String::with_capacity(input.len());
    let mut i = 0usize;

    if bytes.len() >= 2 && bytes[1] == b':' && bytes[0].is_ascii_alphabetic() {
        out.push(bytes[0] as char);
        out.push(':');
        i = 2;
    }

    let mut rooted = false;
    if i < bytes.len() && (bytes[i] == b'/' || bytes[i] == b'\\') {
        out.push('/');
        rooted = true;
        while i < bytes.len() && (bytes[i] == b'/' || bytes[i] == b'\\') {
            i += 1;
        }
    }
    let body_start = out.len();

    while i < bytes.len() {
        let seg_start = i;
        while i < bytes.len() && bytes[i] != b'/' && bytes[i] != b'\\' {
            i += 1;
        }
        let seg = &input[seg_start..i];
        while i < bytes.len() && (bytes[i] == b'/' || bytes[i] == b'\\') {
            i += 1;
        }

        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            if out.len() > body_start {
                let tail = &out[body_start..];
                let trimmed = tail.strip_suffix('/').unwrap_or(tail);
                let prev_seg = trimmed.rsplit('/').next().unwrap_or("");
                if prev_seg != ".." {
                    let pop_start = out.len() - tail.len()
                        + trimmed.rfind('/').map_or(0, |pos| pos + 1);
                    out.truncate(pop_start);
                    if out.len() > body_start && out.ends_with('/') {
                        out.pop();
                    }
                    continue;
                }
            } else if rooted {
                continue;
            }
        }
        if out.len() > body_start && !out.ends_with('/') {
            out.push('/');
        }
        out.push_str(seg);
    }

    if out.len() > body_start && out.ends_with('/') {
        out.pop();
    }
    if out.is_empty() {
        ".".to_string()
    } else {
        out
    }
}

/// Lexical path normalization SFFI export taking a boxed `RuntimeValue` text
/// and returning a new `RuntimeValue` text.
#[no_mangle]
pub extern "C" fn rt_path_normalize(path: RuntimeValue) -> RuntimeValue {
    let normalized = with_typed_ptr::<RuntimeString, _>(path, HeapObjectType::String, |ptr| unsafe {
        let len = usize::try_from((*ptr).len).ok()?;
        if len > isize::MAX as usize {
            return None;
        }
        let s = std::str::from_utf8((*ptr).as_bytes()).ok()?;
        Some(normalize_lexical_path(s))
    })
    .flatten();
    match normalized {
        Some(s) => rt_string_new(s.as_ptr(), s.len() as u64),
        None => rt_string_new(b"".as_ptr(), 0),
    }
}

#[cfg(test)]
#[path = "path_component_tests.rs"]
mod path_component_tests;

/// Helper function for path operations that return strings
/// Handles null checks, UTF-8 conversion, and result wrapping
unsafe fn path_string_helper<F>(path_ptr: *const u8, path_len: u64, operation: F) -> RuntimeValue
where
    F: FnOnce(&Path) -> &str,
{
    if path_ptr.is_null() {
        return rt_string_new(b"".as_ptr(), 0);
    }

    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return rt_string_new(b"".as_ptr(), 0),
    };

    let path = Path::new(path_str);
    let result = operation(path);

    rt_string_new(result.as_ptr(), result.len() as u64)
}

/// Get basename (filename) from path
/// Returns the final component of the path
#[no_mangle]
pub unsafe extern "C" fn rt_path_basename(path_ptr: *const u8, path_len: u64) -> RuntimeValue {
    path_string_helper(path_ptr, path_len, |path| {
        path.file_name().and_then(|s| s.to_str()).unwrap_or("")
    })
}

/// Get dirname (directory) from path
/// Returns the directory component of the path
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_path_dirname(path_ptr: *const u8, path_len: u64) -> RuntimeValue {
    path_string_helper(path_ptr, path_len, |path| {
        path.parent().and_then(|p| p.to_str()).unwrap_or("")
    })
}

#[no_mangle]
pub unsafe extern "C" fn rt_path_parent(path_ptr: *const u8, path_len: u64) -> RuntimeValue {
    rt_path_dirname(path_ptr, path_len)
}

/// Get file extension from path
/// Returns the extension without the leading dot
#[no_mangle]
pub unsafe extern "C" fn rt_path_ext(path_ptr: *const u8, path_len: u64) -> RuntimeValue {
    path_string_helper(path_ptr, path_len, |path| {
        path.extension().and_then(|s| s.to_str()).unwrap_or("")
    })
}

/// Strip Windows' extended-length prefix from a canonicalized path.
///
/// `Path::canonicalize` on Windows ALWAYS returns the verbatim form, while
/// the non-existing-path fallback below returns a plain one. So
/// `rt_path_absolute` answered in two different shapes depending on whether
/// the path happened to exist, and every comparison between two of its
/// results was unreliable -- `starts_with`, equality, and relative-path
/// arithmetic alike.
///
/// Measured on Windows: `path_absolute(".")` came back as
/// `//?/C:/Users/...` after the caller's separator normalisation, which is
/// neither a prefix of nor equal to the same directory named any other way.
/// That broke the SCV snapshot's cache-root ownership guard.
///
/// The prefix is a Win32 affordance for exceeding MAX_PATH, not part of the
/// path's identity, so it is stripped here rather than at each of the many
/// comparison sites. The UNC spelling maps back to a leading double
/// separator. Built from the separator's code point because backslash
/// literals do not survive this repository's tooling reliably.
#[cfg(windows)]
pub(crate) fn strip_verbatim_prefix(path: String) -> String {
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
pub(crate) fn strip_verbatim_prefix(path: String) -> String {
    path
}

/// Convert path to absolute path.
/// Returns the canonicalized path when it exists, otherwise the path joined
/// onto the cwd. Returns `RuntimeValue::NIL` when the path is relative, does
/// not exist, and the cwd cannot be read (never the relative input). Simple
/// declares it `-> text?`.
#[no_mangle]
pub unsafe extern "C" fn rt_path_absolute(path_ptr: *const u8, path_len: u64) -> RuntimeValue {
    if path_ptr.is_null() {
        return rt_string_new(b"".as_ptr(), 0);
    }

    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return rt_string_new(b"".as_ptr(), 0),
    };

    let path = Path::new(path_str);

    // Try to canonicalize (resolve symlinks and make absolute)
    // If that fails, try to make it absolute without resolving symlinks
    let absolute = if let Ok(canonical) = path.canonicalize() {
        strip_verbatim_prefix(canonical.to_str().unwrap_or(path_str).to_string())
    } else {
        match absolute_against_cwd(path, std::env::current_dir) {
            Some(abs_path) => abs_path.to_str().unwrap_or(path_str).to_string(),
            None => return RuntimeValue::NIL,
        }
    };

    rt_string_new(absolute.as_ptr(), absolute.len() as u64)
}

/// Make `p` absolute without touching the filesystem. `cwd` is only called for
/// a relative path; its failure yields `None` (never the relative input).
pub(crate) fn absolute_against_cwd(
    p: &Path,
    cwd: impl FnOnce() -> std::io::Result<std::path::PathBuf>,
) -> Option<std::path::PathBuf> {
    if p.is_absolute() {
        return Some(p.to_path_buf());
    }
    cwd().ok().map(|dir| dir.join(p))
}

#[cfg(test)]
mod rt_path_absolute_tests {
    use super::*;

    #[test]
    fn path_absolute_cwd_failure_is_none() {
        let got = absolute_against_cwd(Path::new("rel/child.spl"), || {
            Err(std::io::Error::new(std::io::ErrorKind::NotFound, "cwd gone"))
        });
        assert_eq!(got, None);
    }

    #[test]
    fn path_absolute_missing_path_is_absolute_text() {
        let raw = b"no_such_dir_xyz/child.spl";
        let v = unsafe { rt_path_absolute(raw.as_ptr(), raw.len() as u64) };
        assert!(v != RuntimeValue::NIL, "missing path with a live cwd must not be nil");
    }
}

/// Get platform-specific path separator
/// Returns "/" on Unix, "\\" on Windows
#[no_mangle]
pub extern "C" fn rt_path_separator() -> RuntimeValue {
    #[cfg(target_os = "windows")]
    const SEPARATOR: &[u8] = b"\\";
    #[cfg(not(target_os = "windows"))]
    const SEPARATOR: &[u8] = b"/";

    unsafe { rt_string_new(SEPARATOR.as_ptr(), SEPARATOR.len() as u64) }
}

/// Get file stem (filename without extension)
/// For "file.txt" returns "file", for "archive.tar.gz" returns "archive.tar"
#[no_mangle]
pub unsafe extern "C" fn rt_path_stem(path_ptr: *const u8, path_len: u64) -> RuntimeValue {
    path_string_helper(path_ptr, path_len, |path| {
        path.file_stem().and_then(|s| s.to_str()).unwrap_or("")
    })
}

/// Compute relative path from base to target
/// For target="/a/b/c" and base="/a", returns "b/c"
#[no_mangle]
pub unsafe extern "C" fn rt_path_relative(
    path_ptr: *const u8,
    path_len: u64,
    base_ptr: *const u8,
    base_len: u64,
) -> RuntimeValue {
    if path_ptr.is_null() || base_ptr.is_null() {
        return rt_string_new(b"".as_ptr(), 0);
    }

    let path_bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
    let path_str = match std::str::from_utf8(path_bytes) {
        Ok(s) => s,
        Err(_) => return rt_string_new(b"".as_ptr(), 0),
    };

    let base_bytes = std::slice::from_raw_parts(base_ptr, base_len as usize);
    let base_str = match std::str::from_utf8(base_bytes) {
        Ok(s) => s,
        Err(_) => return rt_string_new(b"".as_ptr(), 0),
    };

    let path = Path::new(path_str);
    let base = Path::new(base_str);

    // Try to strip the base prefix
    match path.strip_prefix(base) {
        Ok(relative) => {
            let rel_str = relative.to_string_lossy();
            let bytes = rel_str.as_bytes();
            rt_string_new(bytes.as_ptr(), bytes.len() as u64)
        }
        Err(_) => {
            // Paths don't share a common prefix - return original path
            rt_string_new(path_str.as_ptr(), path_str.len() as u64)
        }
    }
}

/// Join two paths together
#[no_mangle]
pub unsafe extern "C" fn rt_path_join(
    path1_ptr: *const u8,
    path1_len: u64,
    path2_ptr: *const u8,
    path2_len: u64,
) -> RuntimeValue {
    if path1_ptr.is_null() {
        return rt_string_new(b"".as_ptr(), 0);
    }

    let path1_bytes = std::slice::from_raw_parts(path1_ptr, path1_len as usize);
    let path1_str = match std::str::from_utf8(path1_bytes) {
        Ok(s) => s,
        Err(_) => return rt_string_new(b"".as_ptr(), 0),
    };

    if path2_ptr.is_null() || path2_len == 0 {
        return rt_string_new(path1_str.as_ptr(), path1_str.len() as u64);
    }

    let path2_bytes = std::slice::from_raw_parts(path2_ptr, path2_len as usize);
    let path2_str = match std::str::from_utf8(path2_bytes) {
        Ok(s) => s,
        Err(_) => return rt_string_new(path1_str.as_ptr(), path1_str.len() as u64),
    };

    let joined = Path::new(path1_str).join(path2_str);
    let joined_str = joined.to_string_lossy();
    let bytes = joined_str.as_bytes();
    rt_string_new(bytes.as_ptr(), bytes.len() as u64)
}

/// Byte-level path-separator/root helpers, ported from the C lane
/// (`src/runtime/runtime_native.c` `rt_path_parent_is_separator_for` /
/// `_is_separator` / `_is_separator_for_test` / `_ascii_equal` /
/// `_windows_root_len`) so this primitive has an implementation in both
/// lanes, per the dual-implementation directive. `rt_path_parent` above uses
/// `std::path::Path` instead and does not call these; they are kept as
/// direct byte-for-byte translations of the C originals so the two lanes
/// cannot silently diverge on the semantics that name records.
#[allow(dead_code)]
fn rt_path_parent_is_separator_for(byte: u8, windows: i32) -> i32 {
    (byte == b'/' || (windows != 0 && byte == b'\\')) as i32
}

#[allow(dead_code)]
fn rt_path_parent_is_separator(byte: u8) -> i32 {
    #[cfg(windows)]
    {
        rt_path_parent_is_separator_for(byte, 1)
    }
    #[cfg(not(windows))]
    {
        // A backslash is an ordinary filename byte on POSIX.
        rt_path_parent_is_separator_for(byte, 0)
    }
}

#[allow(dead_code)]
fn rt_path_parent_is_separator_for_test(byte: u8, windows: i32) -> i32 {
    rt_path_parent_is_separator_for(byte, if windows != 0 { 1 } else { 0 })
}

#[allow(dead_code)]
fn rt_path_parent_ascii_equal(byte: u8, upper: u8) -> i32 {
    (byte == upper || byte == upper.wrapping_add(b'a' - b'A')) as i32
}

/// Number of bytes in a Windows root, including its final separator when one
/// exists. `path` must be valid for `len` bytes.
#[allow(dead_code)]
unsafe fn rt_path_parent_windows_root_len(path: *const u8, len: i64) -> i64 {
    if path.is_null() || len <= 0 {
        return 0;
    }
    let p = std::slice::from_raw_parts(path, len as usize);
    let l = len as usize;
    // This helper computes a WINDOWS root specifically, so its separator
    // check is pinned to windows=1 regardless of host platform — matching
    // the C original, which only ever exists inside `#if defined(_WIN32)`
    // (where `rt_path_parent_is_separator` is itself always the windows=1
    // form). Using the host-cfg'd `rt_path_parent_is_separator` here would
    // make this function answer differently depending on which platform
    // ran `cargo check`, which is not what either lane observably does.
    let is_sep = |b: u8| rt_path_parent_is_separator_for(b, 1) != 0;

    if l >= 3 && p[1] == b':' && is_sep(p[2]) {
        return 3;
    }

    let mut unc_start: i64 = -1;
    if l >= 2 && is_sep(p[0]) && is_sep(p[1]) {
        unc_start = 2;
        if l >= 8
            && p[2] == b'?'
            && is_sep(p[3])
            && rt_path_parent_ascii_equal(p[4], b'U') != 0
            && rt_path_parent_ascii_equal(p[5], b'N') != 0
            && rt_path_parent_ascii_equal(p[6], b'C') != 0
            && is_sep(p[7])
        {
            unc_start = 8;
        } else if l >= 7 && p[2] == b'?' && is_sep(p[3]) && p[5] == b':' && is_sep(p[6]) {
            return 7;
        }
    }

    if unc_start >= 0 {
        let mut i = unc_start as usize;
        while i < l && !is_sep(p[i]) {
            i += 1;
        }
        if i >= l {
            return len;
        }
        i += 1;
        while i < l && !is_sep(p[i]) {
            i += 1;
        }
        return if i < l { (i + 1) as i64 } else { i as i64 };
    }

    if is_sep(p[0]) {
        1
    } else {
        0
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::collections::{rt_string_data, rt_string_len};

    // Helper to create string pointer for SFFI
    fn str_to_ptr(s: &str) -> (*const u8, u64) {
        (s.as_ptr(), s.len() as u64)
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
    fn test_path_basename() {
        unsafe {
            let (ptr, len) = str_to_ptr("/path/to/file.txt");
            let result = rt_path_basename(ptr, len);
            let basename = extract_string(result);
            assert_eq!(basename, "file.txt");
        }
    }

    #[test]
    fn test_path_dirname() {
        unsafe {
            let (ptr, len) = str_to_ptr("/path/to/file.txt");
            let result = rt_path_dirname(ptr, len);
            let dirname = extract_string(result);
            assert_eq!(dirname, "/path/to");
        }
    }

    #[test]
    fn test_path_parent_alias() {
        unsafe {
            let (ptr, len) = str_to_ptr("/path/to/file.txt");
            assert_eq!(extract_string(rt_path_parent(ptr, len)), "/path/to");
        }
    }

    #[test]
    fn test_path_ext() {
        unsafe {
            let (ptr, len) = str_to_ptr("file.txt");
            let result = rt_path_ext(ptr, len);
            let ext = extract_string(result);
            assert_eq!(ext, "txt");

            // Test file with no extension
            let (ptr2, len2) = str_to_ptr("README");
            let result2 = rt_path_ext(ptr2, len2);
            let ext2 = extract_string(result2);
            assert_eq!(ext2, "");

            // Test file with multiple dots
            let (ptr3, len3) = str_to_ptr("archive.tar.gz");
            let result3 = rt_path_ext(ptr3, len3);
            let ext3 = extract_string(result3);
            assert_eq!(ext3, "gz");
        }
    }

    #[test]
    fn test_path_separator() {
        unsafe {
            let result = rt_path_separator();
            let sep = extract_string(result);
            #[cfg(target_os = "windows")]
            assert_eq!(sep, "\\");
            #[cfg(not(target_os = "windows"))]
            assert_eq!(sep, "/");
        }
    }

    #[test]
    fn test_path_basename_edge_cases() {
        unsafe {
            // Root path - file_name() returns None
            let (ptr, len) = str_to_ptr("/");
            let result = rt_path_basename(ptr, len);
            let basename = extract_string(result);
            assert_eq!(basename, "");

            // Current directory - file_name() returns None
            let (ptr2, len2) = str_to_ptr(".");
            let result2 = rt_path_basename(ptr2, len2);
            let basename2 = extract_string(result2);
            assert_eq!(basename2, "");

            // Parent directory - file_name() returns None
            let (ptr3, len3) = str_to_ptr("..");
            let result3 = rt_path_basename(ptr3, len3);
            let basename3 = extract_string(result3);
            assert_eq!(basename3, "");
        }
    }

    #[test]
    fn test_path_dirname_edge_cases() {
        unsafe {
            // Root path
            let (ptr, len) = str_to_ptr("/");
            let result = rt_path_dirname(ptr, len);
            let dirname = extract_string(result);
            assert_eq!(dirname, "");

            // Relative path with no directory
            let (ptr2, len2) = str_to_ptr("file.txt");
            let result2 = rt_path_dirname(ptr2, len2);
            let dirname2 = extract_string(result2);
            assert_eq!(dirname2, "");
        }
    }

    #[test]
    fn test_path_stem() {
        unsafe {
            // Simple file
            let (ptr, len) = str_to_ptr("file.txt");
            let result = rt_path_stem(ptr, len);
            let stem = extract_string(result);
            assert_eq!(stem, "file");

            // File with multiple dots
            let (ptr2, len2) = str_to_ptr("archive.tar.gz");
            let result2 = rt_path_stem(ptr2, len2);
            let stem2 = extract_string(result2);
            assert_eq!(stem2, "archive.tar");

            // No extension
            let (ptr3, len3) = str_to_ptr("README");
            let result3 = rt_path_stem(ptr3, len3);
            let stem3 = extract_string(result3);
            assert_eq!(stem3, "README");

            // Hidden file
            let (ptr4, len4) = str_to_ptr(".gitignore");
            let result4 = rt_path_stem(ptr4, len4);
            let stem4 = extract_string(result4);
            assert_eq!(stem4, ".gitignore");

            // Full path
            let (ptr5, len5) = str_to_ptr("/path/to/file.txt");
            let result5 = rt_path_stem(ptr5, len5);
            let stem5 = extract_string(result5);
            assert_eq!(stem5, "file");
        }
    }

    #[test]
    fn test_path_relative() {
        unsafe {
            // Simple relative path
            let (path_ptr, path_len) = str_to_ptr("/a/b/c/file.txt");
            let (base_ptr, base_len) = str_to_ptr("/a/b");
            let result = rt_path_relative(path_ptr, path_len, base_ptr, base_len);
            let relative = extract_string(result);
            assert_eq!(relative, "c/file.txt");

            // Same path
            let (path_ptr2, path_len2) = str_to_ptr("/a/b");
            let (base_ptr2, base_len2) = str_to_ptr("/a/b");
            let result2 = rt_path_relative(path_ptr2, path_len2, base_ptr2, base_len2);
            let relative2 = extract_string(result2);
            assert_eq!(relative2, "");

            // No common prefix - returns original
            let (path_ptr3, path_len3) = str_to_ptr("/x/y/z");
            let (base_ptr3, base_len3) = str_to_ptr("/a/b");
            let result3 = rt_path_relative(path_ptr3, path_len3, base_ptr3, base_len3);
            let relative3 = extract_string(result3);
            assert_eq!(relative3, "/x/y/z");
        }
    }

    #[test]
    fn test_path_join() {
        unsafe {
            // Simple join
            let (p1_ptr, p1_len) = str_to_ptr("/home/user");
            let (p2_ptr, p2_len) = str_to_ptr("file.txt");
            let result = rt_path_join(p1_ptr, p1_len, p2_ptr, p2_len);
            let joined = extract_string(result).replace('\\', "/");
            assert_eq!(joined, "/home/user/file.txt");

            // Join with nested path
            let (p3_ptr, p3_len) = str_to_ptr("/home");
            let (p4_ptr, p4_len) = str_to_ptr("user/docs");
            let result2 = rt_path_join(p3_ptr, p3_len, p4_ptr, p4_len);
            let joined2 = extract_string(result2).replace('\\', "/");
            assert_eq!(joined2, "/home/user/docs");

            // Second path is absolute (replaces first)
            let (p5_ptr, p5_len) = str_to_ptr("/home/user");
            let (p6_ptr, p6_len) = str_to_ptr("/etc/config");
            let result3 = rt_path_join(p5_ptr, p5_len, p6_ptr, p6_len);
            let joined3 = extract_string(result3);
            assert_eq!(joined3, "/etc/config");
        }
    }

    #[test]
    fn path_parent_separator_helpers_match_c_semantics() {
        assert_eq!(rt_path_parent_is_separator_for(b'/', 0), 1);
        assert_eq!(rt_path_parent_is_separator_for(b'\\', 0), 0);
        assert_eq!(rt_path_parent_is_separator_for(b'\\', 1), 1);
        assert_eq!(rt_path_parent_is_separator_for(b'a', 1), 0);

        assert_eq!(rt_path_parent_is_separator_for_test(b'\\', 1), 1);
        assert_eq!(rt_path_parent_is_separator_for_test(b'\\', 0), 0);

        assert_eq!(rt_path_parent_ascii_equal(b'U', b'U'), 1);
        assert_eq!(rt_path_parent_ascii_equal(b'u', b'U'), 1);
        assert_eq!(rt_path_parent_ascii_equal(b'x', b'U'), 0);
    }

    #[test]
    fn path_parent_windows_root_len_matches_c_semantics() {
        unsafe {
            // "C:\" -> 3
            let p = b"C:\\rest";
            assert_eq!(rt_path_parent_windows_root_len(p.as_ptr(), p.len() as i64), 3);

            // "\\\\?\\UNC\\server\\share\\x" -> up through the share, plus sep
            let p = b"\\\\?\\UNC\\server\\share\\x";
            let got = rt_path_parent_windows_root_len(p.as_ptr(), p.len() as i64);
            assert_eq!(&p[..got as usize], b"\\\\?\\UNC\\server\\share\\");

            // "\\\\?\\C:\\rest" -> 7
            let p = b"\\\\?\\C:\\rest";
            assert_eq!(rt_path_parent_windows_root_len(p.as_ptr(), p.len() as i64), 7);

            // A bare leading separator with no drive/UNC shape -> 1
            let p = b"\\rest";
            assert_eq!(rt_path_parent_windows_root_len(p.as_ptr(), p.len() as i64), 1);

            // No separator at all -> 0
            let p = b"rest";
            assert_eq!(rt_path_parent_windows_root_len(p.as_ptr(), p.len() as i64), 0);

            // Null/empty -> 0
            assert_eq!(rt_path_parent_windows_root_len(std::ptr::null(), 0), 0);
        }
    }
}

/// Runnable proof that `rt_path_absolute` answers in ONE shape on Windows.
///
/// The defect was not the prefix itself but the inconsistency: an existing
/// path went through `canonicalize` and came back verbatim-prefixed, a
/// non-existing one went through the `current_dir` fallback and came back
/// plain. Comparing two results of the same function was therefore unsound,
/// which is what broke the SCV cache-root ownership guard. This asserts the
/// two shapes agree, not merely that a prefix is absent.
#[cfg(all(test, windows))]
mod verbatim_prefix_tests {
    use super::*;

    fn absolute_of(path: &str) -> String {
        let value = unsafe { rt_path_absolute(path.as_ptr(), path.len() as u64) };
        let len = unsafe { crate::value::collections::rt_string_len(value) };
        let data = unsafe { crate::value::collections::rt_string_data(value) };
        assert!(len >= 0 && !data.is_null(), "rt_path_absolute returned nil");
        let bytes = unsafe { std::slice::from_raw_parts(data, len as usize) };
        String::from_utf8_lossy(bytes).into_owned()
    }

    #[test]
    fn existing_and_missing_paths_agree_on_shape() {
        let sep = char::from(92u8);
        let verbatim: String = [sep, sep, '?', sep].iter().collect();

        let dir = std::env::temp_dir();
        let existing = absolute_of(dir.to_str().unwrap());
        assert!(
            !existing.starts_with(&verbatim),
            "existing path kept the verbatim prefix: {existing}"
        );

        let missing_path = dir.join("simple-verbatim-probe-does-not-exist");
        let missing = absolute_of(missing_path.to_str().unwrap());
        assert!(
            !missing.starts_with(&verbatim),
            "missing path gained a verbatim prefix: {missing}"
        );

        // The real contract: a missing child of an existing directory must
        // still be recognisable as living under it.
        assert!(
            missing.starts_with(existing.trim_end_matches(sep)),
            "shapes disagree: existing={existing} missing={missing}"
        );
    }

    #[test]
    fn rt_path_normalize_lexical_cases() {
        let norm = |s: &str| {
            let bytes = s.as_bytes();
            let input = crate::value::collections::rt_string_new(bytes.as_ptr(), bytes.len() as u64);
            let out = super::rt_path_normalize(input);
            let len = unsafe { crate::value::collections::rt_string_len(out) };
            let ptr = unsafe { crate::value::collections::rt_string_data(out) };
            let slice = unsafe { std::slice::from_raw_parts(ptr, len as usize) };
            std::str::from_utf8(slice).unwrap().to_string()
        };
        assert_eq!(norm(""), ".");
        assert_eq!(norm("a/./b/../c"), "a/c");
        assert_eq!(norm("/../../a"), "/a");
        assert_eq!(norm("../a/b"), "../a/b");
        assert_eq!(norm(r"\\server\share\x"), "/server/share/x");
        assert_eq!(norm(r"C:\a\b\.."), "C:/a");
        assert_eq!(norm(r"C:\"), "C:/");
        assert_eq!(norm("a/b/"), "a/b");
    }
}

