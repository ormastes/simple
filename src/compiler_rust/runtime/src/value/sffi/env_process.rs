//! Environment & Process SFFI functions for Simple runtime.
//!
//! This module provides environment, process execution, and platform detection:
//! - Coverage & instrumentation probes (decision, condition, path)
//! - Process control (exit)
//! - Environment variables (get, set, cwd)
//! - Process execution (run, spawn, execute)
//! - Platform detection (OS name)

use crate::coverage::{rt_coverage_condition_probe, rt_coverage_decision_probe, rt_coverage_path_probe};
use crate::value::collections::{
    rt_array_get, rt_array_len, rt_string_data, rt_string_len, rt_string_new, rt_tuple_free, rt_tuple_get,
    rt_tuple_len, rt_tuple_new, rt_tuple_set,
};
use crate::value::heap::{get_typed_ptr, HeapObjectType};
use crate::value::{RuntimeString, RuntimeValue};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Once, OnceLock, RwLock};

// ============================================================================
// Environment-crossing diagnostic counter
// ============================================================================
//
// Diagnostic counter for bug flat_ast_bridge_phase3_snapshot_throughput_
// 2026-08-31 (acceptance #3 evidence): when SIMPLE_FLATBRIDGE_ENV_COUNT=1,
// every rt_env_get / rt_env_get_i64 crossing is counted so a spec can prove
// zero getter crossings while the flat-AST arena bridge scope is active.
// This is the single choke point for every lane (interpreted hybrid calls,
// Cranelift JIT, LLVM native): the compiler may also route the name through
// its interpreter-extern registry, but that wrapper funnels into these
// functions, so counting here counts each crossing exactly once.
// Disabled by default; the enabled flag is latched once per process and the
// hot-path cost when disabled is one relaxed atomic load.
static ENV_GET_COUNTER_ENABLED: AtomicBool = AtomicBool::new(false);
static ENV_GET_COUNTER: AtomicU64 = AtomicU64::new(0);
static ENV_GET_COUNTER_INIT: Once = Once::new();

fn env_get_counter_note_call() {
    ENV_GET_COUNTER_INIT.call_once(|| {
        let enabled = std::env::var_os("SIMPLE_FLATBRIDGE_ENV_COUNT")
            .map(|v| v.to_string_lossy() == "1")
            .unwrap_or(false);
        ENV_GET_COUNTER_ENABLED.store(enabled, Ordering::Relaxed);
    });
    if ENV_GET_COUNTER_ENABLED.load(Ordering::Relaxed) {
        ENV_GET_COUNTER.fetch_add(1, Ordering::Relaxed);
    }
}

/// Current crossing count (diagnostic; see `env_get_counter_note_call`).
pub fn env_get_crossing_count() -> u64 {
    ENV_GET_COUNTER.load(Ordering::Relaxed)
}

/// Reset the crossing count (diagnostic; see `env_get_counter_note_call`).
pub fn env_get_crossing_count_reset() {
    ENV_GET_COUNTER.store(0, Ordering::Relaxed);
}

#[cfg(windows)]
#[path = "process_bytes_windows.rs"]
mod process_bytes_windows;

#[path = "process_environment_v1.rs"]
mod process_environment_v1;
pub use process_environment_v1::{rt_process_run_bounded_environment_tuple_v1, rt_process_run_bounded_admitted_tuple_v1, rt_process_run_bounded_observed_tuple_v1, rt_process_spawn_async_environment_v1, rt_process_spawn_async_env_v1, rt_windows_pty_owner_thread_guard_v1, rt_windows_pipe_file_mode_v1};

fn lexer_source_cache() -> &'static RwLock<String> {
    static CACHE: OnceLock<RwLock<String>> = OnceLock::new();
    CACHE.get_or_init(|| RwLock::new(String::new()))
}

unsafe fn ptr_bytes<'a>(ptr: *const u8, len: u64, max_len: usize) -> Option<&'a [u8]> {
    if ptr.is_null() || len == 0 || len as usize > max_len {
        return None;
    }
    Some(std::slice::from_raw_parts(ptr, len as usize))
}

unsafe fn ptr_string(ptr: *const u8, len: u64, max_len: usize) -> Option<String> {
    let bytes = ptr_bytes(ptr, len, max_len)?;
    Some(String::from_utf8_lossy(bytes).into_owned())
}

unsafe fn ptr_string_value(ptr: *const u8, len: u64, max_len: usize) -> Option<String> {
    if len == 0 {
        return Some(String::new());
    }
    ptr_string(ptr, len, max_len)
}

fn clear_simple_child_stack_env(command: &mut std::process::Command) {
    command.env_remove("_SIMPLE_STACK_SET");
}

/// Resolve a POSIX absolute interpreter path (`/bin/sh`, `/bin/bash`,
/// `/usr/bin/env`, ...) to something `std::process::Command` can actually
/// spawn on Windows.
///
/// PROVED 2026-08-09: `process_run("/bin/sh", ["-c", "echo hi"])` returns
/// exit code -1 (spawn failure) on Windows even when a real `sh.exe` is on
/// PATH (git-bash / MSYS2) — `Command::new("/bin/sh")` on Windows treats the
/// leading `/` as "root of the current drive" (`C:\bin\sh`), which does not
/// exist, and Windows `CreateProcess` does NOT fall back to a PATH search
/// once a path separator is present in the given string. `process_run("sh",
/// ...)` (bare name, no separator) DOES fall back to PATH search and
/// resolves correctly. Dozens of `test/**/*_spec.spl` files across this repo
/// call `process_run("/bin/sh", ...)`, written against Linux/macOS where
/// `/bin/sh` is a real path — this makes that portable instead of requiring
/// every caller to special-case Windows.
///
/// Only rewrites well-known POSIX interpreter paths, and only on Windows,
/// and only when the literal path does not already exist on disk (so an
/// actual `/bin/sh` — e.g. under WSL invoked some other way, or a future
/// Windows with a real POSIX subsystem path — is never second-guessed).
/// Every other command string (including relative and Windows-native paths)
/// passes through completely unchanged.
fn resolve_command_path(cmd: &str) -> &str {
    #[cfg(windows)]
    {
        if std::path::Path::new(cmd).exists() {
            return cmd;
        }
        match cmd {
            "/bin/sh" | "/usr/bin/sh" => return "sh",
            "/bin/bash" | "/usr/bin/bash" => return "bash",
            "/bin/env" | "/usr/bin/env" => return "env",
            _ => {}
        }
    }
    cmd
}

/// Parse a `#!` first line into interpreter argv. `/usr/bin/env [-S] NAME`
/// collapses to `NAME` so the interpreter is found by PATH search.
fn shebang_interpreter_argv(first_line: &str) -> Option<Vec<String>> {
    let rest = first_line.strip_prefix("#!")?;
    let mut words: Vec<String> = rest.split_whitespace().map(|w| w.to_string()).collect();
    if words.is_empty() {
        return None;
    }
    if matches!(words[0].as_str(), "/usr/bin/env" | "/bin/env" | "env") {
        words.remove(0);
        if words.first().map(|w| w == "-S").unwrap_or(false) {
            words.remove(0);
        }
        if words.is_empty() {
            return None;
        }
    }
    Some(words)
}

/// Build the `Command` for a user-supplied command string. On Windows a file
/// carrying a `#!` line is not a PE image, so `CreateProcess` fails (exit -1,
/// no output); re-route it as `<interpreter> [opts] <script>`. POSIX `execve`
/// already honours shebangs, so non-Windows hosts are unchanged.
fn script_command(cmd: &str) -> std::process::Command {
    #[cfg(windows)]
    {
        if let Some(argv) = windows_script_interpreter(cmd) {
            let mut command = std::process::Command::new(resolve_command_path(&argv[0]));
            command.args(&argv[1..]);
            command.arg(cmd);
            return command;
        }
    }
    std::process::Command::new(resolve_command_path(cmd))
}

#[cfg(windows)]
fn windows_script_interpreter(cmd: &str) -> Option<Vec<String>> {
    use std::io::Read;
    let path = std::path::Path::new(cmd);
    if !path.is_file() {
        return None;
    }
    let mut head = [0u8; 256];
    let n = std::fs::File::open(path).ok()?.read(&mut head).ok()?;
    if n < 2 || &head[..2] != b"#!" {
        return None;
    }
    let line = head[..n].split(|b| *b == b'\n').next()?;
    shebang_interpreter_argv(std::str::from_utf8(line).ok()?)
}

#[cfg(unix)]
fn configure_timeout_child_process_group(command: &mut std::process::Command) {
    use std::os::unix::process::CommandExt;

    // Timeout cleanup kills the whole child process group. Make that
    // invariant true for /bin/sh -> sshpass -> ssh style pipelines.
    // Express the group through spawn attributes rather than a pre_exec hook.
    // The hook forces fork on FreeBSD, transiently duplicating a large
    // interpreter's RSS in the process-tree budget before exec. This keeps
    // the same group-leader/timeout cleanup contract and permits posix_spawn.
    command.process_group(0);
}

#[cfg(not(unix))]
fn configure_timeout_child_process_group(_command: &mut std::process::Command) {}

/// A capturing child together with the host handle that lets a timeout take
/// down its whole process tree, not only the leader.
struct CaptureChild {
    child: std::process::Child,
    #[cfg(windows)]
    job: process_bytes_windows::CaptureJob,
}

/// The ONE spawn path for every timeout-capable capture owner
/// (`rt_process_run_timeout`, `rt_process_run_with_limits`,
/// `rt_process_run_bounded`, `rt_process_run_bounded_bytes`): stdin closed,
/// stdout/stderr piped, and the tree-kill primitive of the host attached.
///
/// - unix (Linux, macOS, FreeBSD): the child leads a new process group, so the
///   deadline SIGKILLs `-pid` and reaches every descendant.
/// - Windows: the child starts suspended inside a Job object with
///   KILL_ON_JOB_CLOSE and is only resumed once admitted, so terminating the
///   job reaches every descendant. (Rust twin of the C owner's
///   `win_process_run_capture`, runtime_process.c.)
/// - any other host: no tree-kill primitive exists here; refuse explicitly
///   rather than spawn a child the timeout could not clean up.
fn spawn_capture_child(command: &mut std::process::Command) -> std::io::Result<CaptureChild> {
    use std::process::Stdio;

    command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    #[cfg(unix)]
    {
        configure_timeout_child_process_group(command);
        Ok(CaptureChild { child: command.spawn()? })
    }
    #[cfg(windows)]
    {
        let (child, job) = process_bytes_windows::spawn(command)?;
        Ok(CaptureChild { child, job })
    }
    #[cfg(not(any(unix, windows)))]
    {
        Err(std::io::Error::new(
            std::io::ErrorKind::Unsupported,
            "process capture with timeout cleanup is not supported on this host",
        ))
    }
}

impl CaptureChild {
    /// Wait for the child (killing its tree at the deadline) while capturing
    /// at most `max_output_bytes` per stream; see
    /// [`finish_child_output_bounded_mode`] for the result contract.
    fn finish(
        self,
        timeout_ms: i64,
        max_output_bytes: usize,
        raw_prefix: bool,
    ) -> std::io::Result<(Vec<u8>, Vec<u8>, i64, bool)> {
        #[cfg(windows)]
        {
            let CaptureChild { child, job } = self;
            finish_child_output_bounded_mode(child, timeout_ms, max_output_bytes, raw_prefix, Some(&job))
        }
        #[cfg(not(windows))]
        {
            finish_child_output_bounded_mode(self.child, timeout_ms, max_output_bytes, raw_prefix)
        }
    }
}

const SSH_USERAUTH_PASSWORD_ONLY_FAILURE_PAYLOAD: &[u8; 14] = &[
    51, 0x00, 0x00, 0x00, 0x08, b'p', b'a', b's', b's', b'w', b'o', b'r', b'd', 0x00,
];

unsafe fn runtime_byte_array(bytes: &[u8]) -> RuntimeValue {
    use crate::value::collections::{rt_array_new, rt_array_push};

    let array = rt_array_new(bytes.len() as u64);
    for &byte in bytes {
        assert!(rt_array_push(array, RuntimeValue::from_int(byte as i64)));
    }
    array
}

#[no_mangle]
pub unsafe extern "C" fn rt_ssh_userauth_password_only_failure_payload() -> RuntimeValue {
    runtime_byte_array(SSH_USERAUTH_PASSWORD_ONLY_FAILURE_PAYLOAD)
}

// ============================================================================
// Code Coverage & Instrumentation Probes
// ============================================================================

/// Record a decision point for coverage tracking
/// Called when a boolean decision is made (if, while, etc.)
///
/// This is a simplified probe interface used by codegen. It delegates to
/// the full coverage system with placeholder file/line info.
#[no_mangle]
pub extern "C" fn rt_decision_probe(decision_id: u64, result: bool) {
    // Delegate to the full coverage system
    // Using empty file and 0 line/column since codegen doesn't have source info
    unsafe {
        rt_coverage_decision_probe(decision_id as u32, result, std::ptr::null(), 0, 0);
    }
}

/// Record a condition evaluation for MC/DC coverage
/// Called for each condition in a compound boolean expression
///
/// This is a simplified probe interface used by codegen. It delegates to
/// the full coverage system with placeholder file/line info.
#[no_mangle]
pub extern "C" fn rt_condition_probe(decision_id: u64, condition_id: u32, result: bool) {
    // Delegate to the full coverage system
    unsafe {
        rt_coverage_condition_probe(decision_id as u32, condition_id, result, std::ptr::null(), 0, 0);
    }
}

/// Record execution of a code path/block for path coverage
///
/// This delegates to the full path coverage system.
#[no_mangle]
pub extern "C" fn rt_path_probe(path_id: u64, block_id: u32) {
    // Delegate to the coverage system
    rt_coverage_path_probe(path_id as u32, block_id);
}

// ============================================================================
// Process Control
// ============================================================================

/// Exit the process with the given exit code
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_exit(code: i32) -> ! {
    std::process::exit(code)
}

/// Codegen alias for `rt_exit`: the compiler emits the Simple-facing `sys_exit` builtin
/// name. The AOT loader rewrites it, but the Cranelift JIT registers symbols by exact
/// name, so expose `sys_exit` as a real exported symbol forwarding here.
#[export_name = "sys_exit"]
pub extern "C" fn sys_exit_alias(code: i64) -> ! {
    rt_exit(code as i32)
}

// ============================================================================
// Environment Variables
// ============================================================================

/// Get environment variable value
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_env_get(name_ptr: *const u8, name_len: u64) -> RuntimeValue {
    env_get_counter_note_call();
    let Some(name) = ptr_string(name_ptr, name_len, 4095) else {
        return RuntimeValue::NIL;
    };
    let Ok(value) = std::env::var(name) else {
        return RuntimeValue::NIL;
    };
    rt_string_new(value.as_ptr(), value.len() as u64)
}

#[no_mangle]
pub unsafe extern "C" fn rt_lexer_source_set(source_ptr: *const u8, source_len: u64) -> bool {
    let Some(source) = ptr_string_value(source_ptr, source_len, 64 * 1024 * 1024) else {
        return false;
    };
    let Ok(mut cached) = lexer_source_cache().write() else {
        return false;
    };
    *cached = source;
    true
}

#[no_mangle]
pub extern "C" fn rt_lexer_source_slice(start: i64, end: i64) -> RuntimeValue {
    if start < 0 || end < start {
        return RuntimeValue::NIL;
    }
    let Ok(cached) = lexer_source_cache().read() else {
        return RuntimeValue::NIL;
    };
    let start = start as usize;
    let end = end as usize;
    let bounds = if cached.is_ascii() {
        Some((start, end))
    } else {
        let char_to_byte = |index: usize| {
            if index == cached.chars().count() {
                Some(cached.len())
            } else {
                cached.char_indices().nth(index).map(|(offset, _)| offset)
            }
        };
        char_to_byte(start).zip(char_to_byte(end))
    };
    let Some((start, end)) = bounds else {
        return RuntimeValue::NIL;
    };
    let Some(slice) = cached.get(start..end) else {
        return RuntimeValue::NIL;
    };
    rt_string_new(slice.as_ptr(), slice.len() as u64)
}

/// Get environment variable parsed as i64, or return the supplied default.
#[no_mangle]
pub unsafe extern "C" fn rt_env_get_i64(name_ptr: *const u8, name_len: u64, default_value: i64) -> i64 {
    env_get_counter_note_call();
    let Some(name) = ptr_string(name_ptr, name_len, 4095) else {
        return default_value;
    };
    std::env::var(name)
        .ok()
        .and_then(|value| value.parse::<i64>().ok())
        .unwrap_or(default_value)
}

/// Alias for rt_env_get for backwards compatibility
#[no_mangle]
pub unsafe extern "C" fn rt_get_env(name_ptr: *const u8, name_len: u64) -> RuntimeValue {
    rt_env_get(name_ptr, name_len)
}

/// Raw pointer/length ABI twin of [`rt_env_get`] for the low-level sffi tier
/// (`src/compiler/70.backend/sffi_minimal.spl`). Distinct name so the raw
/// `(ptr, len) -> i64?` view never shares a name with the typed
/// `(text) -> text?` view: the seed keys extern return types by bare name.
#[no_mangle]
pub unsafe extern "C" fn rt_env_get_raw(name_ptr: *const u8, name_len: u64) -> RuntimeValue {
    rt_env_get(name_ptr, name_len)
}

/// Set environment variable
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_env_set(name_ptr: *const u8, name_len: u64, value_ptr: *const u8, value_len: u64) -> bool {
    let Some(name) = ptr_string(name_ptr, name_len, 4095) else {
        return false;
    };
    let Some(value) = ptr_string_value(value_ptr, value_len, 65535) else {
        return false;
    };
    if name.is_empty()
        || name.as_bytes().iter().any(|byte| *byte == b'\0' || *byte == b'=')
        || value.as_bytes().contains(&b'\0')
    {
        return false;
    }
    std::env::set_var(name, value);
    true
}

/// Alias for rt_env_set for backwards compatibility
#[no_mangle]
pub unsafe extern "C" fn rt_set_env(name_ptr: *const u8, name_len: u64, value_ptr: *const u8, value_len: u64) {
    let _ = rt_env_set(name_ptr, name_len, value_ptr, value_len);
}

/// Get current working directory
#[no_mangle]
pub unsafe extern "C" fn rt_env_cwd() -> RuntimeValue {
    let Ok(cwd) = std::env::current_dir() else {
        return RuntimeValue::NIL;
    };
    let Some(text) = cwd.to_str() else {
        return RuntimeValue::NIL;
    };
    rt_string_new(text.as_ptr(), text.len() as u64)
}

/// Get all environment variables as array of (key, value) tuples
#[no_mangle]
pub unsafe extern "C" fn rt_env_vars() -> RuntimeValue {
    rt_env_all()
}

/// Get all environment variables as List<(text, text)>
/// Alias for rt_env_vars with better name
#[no_mangle]
pub unsafe extern "C" fn rt_env_all() -> RuntimeValue {
    use crate::value::collections::rt_array_new;

    // First, count environment variables to allocate proper capacity
    let env_count = std::env::vars().count() as u64;

    // Allocate array with sufficient capacity
    let array = rt_array_new(env_count);

    // Iterate through all environment variables
    for (key, value) in std::env::vars() {
        // Create strings for key and value
        let key_bytes = key.as_bytes();
        let key_str = rt_string_new(key_bytes.as_ptr(), key_bytes.len() as u64);

        let value_bytes = value.as_bytes();
        let value_str = rt_string_new(value_bytes.as_ptr(), value_bytes.len() as u64);

        // Create tuple (key, value)
        let tuple = rt_tuple_new(2);
        rt_tuple_set(tuple, 0, key_str);
        rt_tuple_set(tuple, 1, value_str);

        // Add tuple to array
        let pushed = crate::value::collections::rt_array_push(array, tuple);
        debug_assert!(pushed, "Failed to push to array - capacity issue");
    }

    array
}

/// Check if environment variable exists
#[no_mangle]
pub unsafe extern "C" fn rt_env_exists(name_ptr: *const u8, name_len: u64) -> bool {
    let Some(name) = ptr_string(name_ptr, name_len, 4095) else {
        return false;
    };
    std::env::var_os(name).is_some()
}

/// Remove environment variable
#[no_mangle]
pub unsafe extern "C" fn rt_env_remove(name_ptr: *const u8, name_len: u64) -> bool {
    let Some(name) = ptr_string(name_ptr, name_len, 4095) else {
        return false;
    };
    std::env::remove_var(name);
    true
}

/// Get home directory path
#[no_mangle]
pub unsafe extern "C" fn rt_env_home() -> RuntimeValue {
    let home = std::env::var("HOME").or_else(|_| std::env::var("USERPROFILE")).ok();
    match home {
        Some(value) => rt_string_new(value.as_ptr(), value.len() as u64),
        None => RuntimeValue::NIL,
    }
}

/// Get temp directory path
#[no_mangle]
pub unsafe extern "C" fn rt_env_temp() -> RuntimeValue {
    let temp = std::env::var("TMPDIR")
        .or_else(|_| std::env::var("TMP"))
        .or_else(|_| std::env::var("TEMP"))
        .unwrap_or_else(|_| {
            // Canonical internal path form is MinGW/MSYS style, never a
            // native `C:\...` literal: code holds `/c/Temp` and converts at
            // the spawn / native-API boundary (see
            // `simple_common::platform::path::to_native_arg`).
            if cfg!(windows) {
                "/c/Temp".to_string()
            } else {
                "/tmp".to_string()
            }
        });
    rt_string_new(temp.as_ptr(), temp.len() as u64)
}

// ============================================================================
// Process Execution
// ============================================================================

/// Helper to extract string from RuntimeValue
unsafe fn extract_string(val: RuntimeValue) -> Option<String> {
    let str_obj = get_typed_ptr::<RuntimeString>(val, HeapObjectType::String)?;
    let data = (str_obj.add(1)) as *const u8;
    let slice = std::slice::from_raw_parts(data, (*str_obj).len as usize);
    Some(String::from_utf8_lossy(slice).into_owned())
}

thread_local! {
    static LAST_NATIVE_SHELL_EXIT_CODE: std::cell::Cell<i64> = const { std::cell::Cell::new(0) };
}

fn native_shell_command(script: &str) -> std::process::Command {
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        let mut command = std::process::Command::new("cmd.exe");
        // cmd does not decode CRT backslash-escaped quotes. Match the C
        // Windows command-line owner: quoted payloads pass verbatim through
        // /S, while quote-free strings retain cmd's existing heuristics.
        if script.contains('"') {
            command.arg("/S").arg("/C").raw_arg(format!("\"{script}\""));
        } else {
            command.arg("/C").arg(script);
        }
        command
    }
    #[cfg(not(windows))]
    {
        let mut command = std::process::Command::new("/bin/sh");
        command.arg("-c").arg(script);
        command
    }
}

unsafe fn capture_native_shell(cmd: RuntimeValue) -> Option<std::process::Output> {
    let script = extract_string(cmd)?;
    let mut command = native_shell_command(&script);
    clear_simple_child_stack_env(&mut command);
    command.stdin(std::process::Stdio::null()).output().ok()
}

/// Legacy scalar shell status is thread-local and initially zero.
#[no_mangle]
pub extern "C" fn rt_shell_exit_code() -> i64 {
    LAST_NATIVE_SHELL_EXIT_CODE.with(|status| status.get())
}

/// Execute the platform shell and record only this scalar call's status.
#[no_mangle]
pub unsafe extern "C" fn rt_shell_exec(cmd: RuntimeValue) -> RuntimeValue {
    let Some(script) = extract_string(cmd) else {
        LAST_NATIVE_SHELL_EXIT_CODE.with(|status| status.set(-1));
        return RuntimeValue::NIL;
    };
    let mut command = native_shell_command(&script);
    clear_simple_child_stack_env(&mut command);
    match command.stdin(std::process::Stdio::inherit()).stderr(std::process::Stdio::inherit()).output() {
        Ok(output) => {
            LAST_NATIVE_SHELL_EXIT_CODE.with(|status| status.set(output.status.code().map(i64::from).unwrap_or(-1)));
            rt_string_new(output.stdout.as_ptr(), output.stdout.len() as u64)
        }
        Err(_) => {
            LAST_NATIVE_SHELL_EXIT_CODE.with(|status| status.set(-1));
            RuntimeValue::NIL
        }
    }
}

/// Atomic stdout/stderr/status capture leaves the scalar shell slot unchanged.
#[no_mangle]
pub unsafe extern "C" fn rt_shell_exec_tuple(cmd: RuntimeValue) -> RuntimeValue {
    let tuple = rt_tuple_new(3);
    let (stdout, stderr, status) = match capture_native_shell(cmd) {
        Some(output) => (output.stdout, output.stderr, output.status.code().map(i64::from).unwrap_or(-1)),
        None => (Vec::new(), Vec::new(), -1),
    };
    rt_tuple_set(tuple, 0, rt_string_new(stdout.as_ptr(), stdout.len() as u64));
    rt_tuple_set(tuple, 1, rt_string_new(stderr.as_ptr(), stderr.len() as u64));
    rt_tuple_set(tuple, 2, RuntimeValue::from_int(status));
    tuple
}

fn spawn_bounded_output_reader<R>(reader: Option<R>, max_bytes: usize, raw_prefix: bool) -> std::sync::mpsc::Receiver<Vec<u8>>
where
    R: std::io::Read + Send + 'static,
{
    let (sender, receiver) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        use std::io::Read;

        let head_limit = if raw_prefix { max_bytes } else { max_bytes / 2 + max_bytes % 2 };
        let tail_limit = if raw_prefix { 0 } else { max_bytes / 2 };
        // Cap the up-front reservation: an unlimited (-1) bound makes the
        // limits ~usize::MAX / 2, which with_capacity would abort on.
        let mut head = Vec::with_capacity(head_limit.min(64 * 1024));
        let mut tail = Vec::with_capacity(tail_limit.min(64 * 1024));
        let mut total = 0_u64;
        let mut chunk = [0_u8; 8192];
        if let Some(mut pipe) = reader {
            while let Ok(count) = pipe.read(&mut chunk) {
                if count == 0 {
                    break;
                }
                total = total.saturating_add(count as u64);
                let head_count = (head_limit - head.len()).min(count);
                head.extend_from_slice(&chunk[..head_count]);
                let remainder = &chunk[head_count..count];
                if tail_limit == 0 || remainder.is_empty() {
                    continue;
                }
                if remainder.len() >= tail_limit {
                    tail.clear();
                    tail.extend_from_slice(&remainder[remainder.len() - tail_limit..]);
                } else {
                    let excess = tail.len().saturating_add(remainder.len()).saturating_sub(tail_limit);
                    if excess > 0 {
                        tail.drain(..excess);
                    }
                    tail.extend_from_slice(remainder);
                }
            }
        }

        let retained = head.len().saturating_add(tail.len()) as u64;
        if !raw_prefix && total > retained {
            let marker = format!("\n[output truncated: {} bytes omitted]\n", total - retained);
            head.extend_from_slice(marker.as_bytes());
        }
        head.extend_from_slice(&tail);
        let _ = sender.send(head);
    });
    receiver
}

fn finish_child_output_bounded(
    started: CaptureChild,
    timeout_ms: i64,
    max_output_bytes: usize,
) -> std::io::Result<(Vec<u8>, Vec<u8>, i64, bool)> {
    started.finish(timeout_ms, max_output_bytes, false)
}

fn finish_child_output_bounded_mode(
    mut child: std::process::Child,
    timeout_ms: i64,
    max_output_bytes: usize,
    raw_prefix: bool,
    #[cfg(windows)] job: Option<&process_bytes_windows::CaptureJob>,
) -> std::io::Result<(Vec<u8>, Vec<u8>, i64, bool)> {
    use std::sync::mpsc::TryRecvError;
    use std::time::{Duration, Instant};

    crate::child_peak_rss::reset();
    let child_pid = child.id();
    let stdout = spawn_bounded_output_reader(child.stdout.take(), max_output_bytes, raw_prefix);
    let stderr = spawn_bounded_output_reader(child.stderr.take(), max_output_bytes, raw_prefix);
    #[cfg(windows)]
    let mut tree_stopped = false;
    let deadline = (timeout_ms > 0).then(|| Instant::now() + Duration::from_millis(timeout_ms as u64));
    let mut status = None;
    let mut stdout_bytes = None;
    let mut stderr_bytes = None;
    // Poll interval backs off from 100 us to the old fixed 10 ms. A fixed
    // 10 ms sleep made every short child (`true`, `git --version`) pay ~10 ms
    // of pure latency: 100 bounded children took 1.1-1.3 s vs 0.22 s from sh
    // (doc/08_tracking/bug/process_run_bounded_spawn_overhead_2026-11-27.md).
    let mut pause = Duration::from_micros(100);

    loop {
        if status.is_none() {
            match crate::child_peak_rss::reap(&mut child, true) {
                Ok(child_status) => status = child_status,
                Err(error) => {
                    #[cfg(windows)]
                    if let Some(job) = job { let _ = job.terminate(); }
                    #[cfg(unix)]
                    {
                        if unsafe { libc::kill(-(child_pid as i32), libc::SIGKILL) } != 0 {
                            let _ = child.kill();
                        }
                    }
                    #[cfg(not(unix))]
                    let _ = child.kill();
                    let _ = child.wait();
                    if stdout_bytes.is_none() {
                        let _ = stdout.recv_timeout(Duration::from_millis(100));
                    }
                    if stderr_bytes.is_none() {
                        let _ = stderr.recv_timeout(Duration::from_millis(100));
                    }
                    return Err(error);
                }
            }
        }
        #[cfg(windows)]
        if status.is_some() && !tree_stopped {
            if let Some(job) = job { job.terminate()?; }
            tree_stopped = true;
        }
        if stdout_bytes.is_none() {
            match stdout.try_recv() {
                Ok(bytes) => stdout_bytes = Some(bytes),
                Err(TryRecvError::Disconnected) => stdout_bytes = Some(Vec::new()),
                Err(TryRecvError::Empty) => {}
            }
        }
        if stderr_bytes.is_none() {
            match stderr.try_recv() {
                Ok(bytes) => stderr_bytes = Some(bytes),
                Err(TryRecvError::Disconnected) => stderr_bytes = Some(Vec::new()),
                Err(TryRecvError::Empty) => {}
            }
        }
        if status.is_some() && stdout_bytes.is_some() && stderr_bytes.is_some() {
            return Ok((
                stdout_bytes.take().unwrap_or_default(),
                stderr_bytes.take().unwrap_or_default(),
                status.take().and_then(|status| status.code()).unwrap_or(-1) as i64,
                false,
            ));
        }
        if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
            #[cfg(windows)]
            if let Some(job) = job { job.terminate()?; }
            #[cfg(unix)]
            {
                let group_kill_rc = unsafe { libc::kill(-(child_pid as i32), libc::SIGKILL) };
                if group_kill_rc != 0 && status.is_none() {
                    let _ = child.kill();
                }
            }
            #[cfg(not(unix))]
            if status.is_none() {
                let _ = child.kill();
            }
            if status.is_none() {
                let _ = crate::child_peak_rss::reap(&mut child, false);
            }
            // Prefer the process-group close, but bound the drain in case an
            // escaped descendant still retains an inherited pipe.
            let receive_missing = |bytes: Option<Vec<u8>>, receiver: &std::sync::mpsc::Receiver<Vec<u8>>| {
                bytes.unwrap_or_else(|| receiver.recv_timeout(Duration::from_millis(100)).unwrap_or_default())
            };
            return Ok((
                receive_missing(stdout_bytes, &stdout),
                receive_missing(stderr_bytes, &stderr),
                -1,
                true,
            ));
        }
        std::thread::sleep(pause);
        pause = (pause * 2).min(Duration::from_millis(10));
    }
}

/// Unbounded capture with the legacy timeout contract: output is never
/// truncated, and a deadline surfaces as `ErrorKind::TimedOut` so the callers'
/// `("", "TIMEOUT", -1)` result stays unchanged. A thin wrapper over the single
/// tree-killing wait path, so the deadline reaches the whole child tree on
/// every host (it used to kill only the leader: no process group here on unix,
/// no Job on Windows).
fn finish_child_output(started: CaptureChild, timeout_ms: i64) -> std::io::Result<(Vec<u8>, Vec<u8>, i64)> {
    let (stdout, stderr, exit_code, timed_out) = started.finish(timeout_ms, usize::MAX, false)?;
    if timed_out {
        return Err(std::io::Error::new(std::io::ErrorKind::TimedOut, "TIMEOUT"));
    }
    Ok((stdout, stderr, exit_code))
}

const RT_PROCESS_RUN_OUTPUT_LIMIT: usize = 256 * 1024 * 1024;
const RT_PROCESS_RUN_OUTPUT_LIMIT_MSG: &str = "process output is larger than the limit";

fn spawn_limited_output_reader<R>(
    reader: Option<R>,
    max_bytes: usize,
    overflow: std::sync::Arc<std::sync::atomic::AtomicBool>,
) -> std::sync::mpsc::Receiver<Vec<u8>>
where
    R: std::io::Read + Send + 'static,
{
    let (sender, receiver) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        use std::io::Read;
        use std::sync::atomic::Ordering;

        let mut buf = Vec::new();
        let mut chunk = [0_u8; 8192];
        if let Some(mut pipe) = reader {
            while !overflow.load(Ordering::Acquire) {
                match pipe.read(&mut chunk) {
                    Ok(0) => break,
                    Ok(count) => {
                        if buf.len().saturating_add(count) > max_bytes {
                            overflow.store(true, Ordering::Release);
                            buf.clear();
                            drop(pipe);
                            let _ = sender.send(Vec::new());
                            return;
                        }
                        buf.extend_from_slice(&chunk[..count]);
                    }
                    Err(err) if err.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(_) => break,
                }
            }
        }
        let _ = sender.send(buf);
    });
    receiver
}

fn finish_child_output_with_limit(
    started: CaptureChild,
    max_output_bytes: usize,
) -> std::io::Result<(Vec<u8>, Vec<u8>, i64, bool)> {
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::mpsc::TryRecvError;
    use std::sync::Arc;
    use std::time::Duration;

    crate::child_peak_rss::reset();
    #[cfg(windows)]
    let CaptureChild { mut child, job } = started;
    #[cfg(not(windows))]
    let CaptureChild { mut child } = started;

    let child_pid = child.id();
    let overflow = Arc::new(AtomicBool::new(false));
    let stdout = spawn_limited_output_reader(child.stdout.take(), max_output_bytes, Arc::clone(&overflow));
    let stderr = spawn_limited_output_reader(child.stderr.take(), max_output_bytes, Arc::clone(&overflow));
    let mut status = None;
    let mut stdout_bytes = None;
    let mut stderr_bytes = None;
    let mut pause = Duration::from_micros(100);

    loop {
        if overflow.load(Ordering::Acquire) {
            #[cfg(windows)]
            let _ = job.terminate();
            #[cfg(unix)]
            {
                if unsafe { libc::kill(-(child_pid as i32), libc::SIGKILL) } != 0 && status.is_none() {
                    let _ = child.kill();
                }
            }
            #[cfg(not(unix))]
            if status.is_none() {
                let _ = child.kill();
            }
            if status.is_none() {
                let _ = crate::child_peak_rss::reap(&mut child, false);
            }
            if stdout_bytes.is_none() {
                let _ = stdout.recv_timeout(Duration::from_millis(100));
            }
            if stderr_bytes.is_none() {
                let _ = stderr.recv_timeout(Duration::from_millis(100));
            }
            return Ok((
                Vec::new(),
                RT_PROCESS_RUN_OUTPUT_LIMIT_MSG.as_bytes().to_vec(),
                -1,
                true,
            ));
        }

        if status.is_none() {
            match crate::child_peak_rss::reap(&mut child, true) {
                Ok(child_status) => status = child_status,
                Err(error) => {
                    #[cfg(windows)]
                    let _ = job.terminate();
                    #[cfg(unix)]
                    {
                        if unsafe { libc::kill(-(child_pid as i32), libc::SIGKILL) } != 0 {
                            let _ = child.kill();
                        }
                    }
                    #[cfg(not(unix))]
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(error);
                }
            }
        }
        if stdout_bytes.is_none() {
            match stdout.try_recv() {
                Ok(bytes) => stdout_bytes = Some(bytes),
                Err(TryRecvError::Disconnected) => stdout_bytes = Some(Vec::new()),
                Err(TryRecvError::Empty) => {}
            }
        }
        if stderr_bytes.is_none() {
            match stderr.try_recv() {
                Ok(bytes) => stderr_bytes = Some(bytes),
                Err(TryRecvError::Disconnected) => stderr_bytes = Some(Vec::new()),
                Err(TryRecvError::Empty) => {}
            }
        }
        if status.is_some() && stdout_bytes.is_some() && stderr_bytes.is_some() {
            if overflow.load(Ordering::Acquire) {
                continue;
            }
            #[cfg(windows)]
            let _ = job.terminate();
            return Ok((
                stdout_bytes.take().unwrap_or_default(),
                stderr_bytes.take().unwrap_or_default(),
                status.take().and_then(|s| s.code()).unwrap_or(-1) as i64,
                false,
            ));
        }
        std::thread::sleep(pause);
        pause = (pause * 2).min(Duration::from_millis(10));
    }
}

/// Execute a command and capture output
/// Returns tuple (stdout: String, stderr: String, exit_code: Int)
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_process_run(cmd_ptr: *const u8, cmd_len: u64, args: RuntimeValue) -> RuntimeValue {
    crate::value::sffi::file_io::file_ops::invalidate_all_read_caches();

    if cmd_ptr.is_null() {
        // Return tuple: ("", "", -1)
        let empty_str = rt_string_new(b"".as_ptr(), 0);
        let tuple = rt_tuple_new(3);
        rt_tuple_set(tuple, 0, empty_str);
        rt_tuple_set(tuple, 1, empty_str);
        rt_tuple_set(tuple, 2, RuntimeValue::from_int(-1));
        return tuple;
    }

    let cmd_bytes = std::slice::from_raw_parts(cmd_ptr, cmd_len as usize);
    let cmd_str = match std::str::from_utf8(cmd_bytes) {
        Ok(s) => s,
        Err(_) => {
            let empty_str = rt_string_new(b"".as_ptr(), 0);
            let tuple = rt_tuple_new(3);
            rt_tuple_set(tuple, 0, empty_str);
            rt_tuple_set(tuple, 1, empty_str);
            rt_tuple_set(tuple, 2, RuntimeValue::from_int(-1));
            return tuple;
        }
    };

    // Build command with arguments
    let mut command = script_command(cmd_str);
    clear_simple_child_stack_env(&mut command);

    // Extract args from List[String]
    let args_len = rt_array_len(args);
    if args_len > 0 {
        for i in 0..args_len {
            let arg_val = rt_array_get(args, i);
            let Some(arg_str) = extract_string(arg_val) else {
                let empty_str = rt_string_new(b"".as_ptr(), 0);
                let tuple = rt_tuple_new(3);
                rt_tuple_set(tuple, 0, empty_str);
                rt_tuple_set(tuple, 1, empty_str);
                rt_tuple_set(tuple, 2, RuntimeValue::from_int(-1));
                return tuple;
            };
            command.arg(arg_str);
        }
    }

    // Spawn with piped stdio, null stdin, and host tree-kill group/job, then
    // drain both streams under RT_PROCESS_RUN_OUTPUT_LIMIT so runaway output
    // kills and reaps the child instead of OOM-stopping the caller.
    let child = match spawn_capture_child(&mut command) {
        Ok(c) => c,
        Err(_) => {
            let empty_str = rt_string_new(b"".as_ptr(), 0);
            let tuple = rt_tuple_new(3);
            rt_tuple_set(tuple, 0, empty_str);
            rt_tuple_set(tuple, 1, empty_str);
            rt_tuple_set(tuple, 2, RuntimeValue::from_int(-1));
            return tuple;
        }
    };

    match finish_child_output_with_limit(child, RT_PROCESS_RUN_OUTPUT_LIMIT) {
        Ok((stdout_bytes, stderr_bytes, exit_code, _overflow)) => {
            let stdout = String::from_utf8_lossy(&stdout_bytes).to_string();
            let stderr = String::from_utf8_lossy(&stderr_bytes).to_string();

            let stdout_val = rt_string_new(stdout.as_ptr(), stdout.len() as u64);
            let stderr_val = rt_string_new(stderr.as_ptr(), stderr.len() as u64);

            let tuple = rt_tuple_new(3);
            rt_tuple_set(tuple, 0, stdout_val);
            rt_tuple_set(tuple, 1, stderr_val);
            rt_tuple_set(tuple, 2, RuntimeValue::from_int(exit_code));
            tuple
        }
        Err(_) => {
            let empty_str = rt_string_new(b"".as_ptr(), 0);
            let tuple = rt_tuple_new(3);
            rt_tuple_set(tuple, 0, empty_str);
            rt_tuple_set(tuple, 1, empty_str);
            rt_tuple_set(tuple, 2, RuntimeValue::from_int(-1));
            tuple
        }
    }
}

/// Execute a foreground command with the caller's stdio attached.
#[no_mangle]
pub unsafe extern "C" fn rt_process_run_inherit(cmd_ptr: *const u8, cmd_len: u64, args: RuntimeValue) -> i64 {
    use std::process::{Command, Stdio};

    if cmd_ptr.is_null() {
        return -1;
    }
    let cmd_bytes = std::slice::from_raw_parts(cmd_ptr, cmd_len as usize);
    let cmd_str = match std::str::from_utf8(cmd_bytes) {
        Ok(value) => value,
        Err(_) => return -1,
    };
    let mut command = script_command(cmd_str);
    clear_simple_child_stack_env(&mut command);
    for i in 0..rt_array_len(args) {
        if let Some(arg) = extract_string(rt_array_get(args, i)) {
            command.arg(arg);
        }
    }
    command
        .stdin(Stdio::inherit())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit());
    match command.status() {
        Ok(status) => status.code().unwrap_or(-1) as i64,
        Err(_) => -1,
    }
}

/// Spawn a process without waiting
/// Returns process ID or -1 on error
#[no_mangle]
pub unsafe extern "C" fn rt_process_spawn(cmd_ptr: *const u8, cmd_len: u64, args: RuntimeValue) -> i64 {
    use std::process::Command;

    if cmd_ptr.is_null() {
        return -1;
    }

    let cmd_bytes = std::slice::from_raw_parts(cmd_ptr, cmd_len as usize);
    let cmd_str = match std::str::from_utf8(cmd_bytes) {
        Ok(s) => s,
        Err(_) => return -1,
    };

    // Build command with arguments
    let mut command = script_command(cmd_str);
    clear_simple_child_stack_env(&mut command);
    configure_timeout_child_process_group(&mut command);

    // Extract args from List[String]
    let args_len = rt_array_len(args);
    if args_len > 0 {
        for i in 0..args_len {
            let arg_val = rt_array_get(args, i);
            let Some(arg_str) = extract_string(arg_val) else {
                return -1;
            };
            command.arg(arg_str);
        }
    }

    // Spawn process
    match command.spawn() {
        Ok(child) => child.id() as i64,
        Err(_) => -1,
    }
}

// ============================================================================
// Async Process Management (spawn, check, wait, kill)
// ============================================================================

use std::collections::HashMap;
use std::sync::Mutex;

lazy_static::lazy_static! {
    /// Global registry of spawned child processes, keyed by PID.
    static ref SPAWNED_CHILDREN: Mutex<HashMap<i64, std::process::Child>> = Mutex::new(HashMap::new());
}

fn publish_spawned_child(registry: &Mutex<HashMap<i64, std::process::Child>>, mut child: std::process::Child) -> i64 {
    let pid = child.id() as i64;
    match registry.lock() {
        Ok(mut children) => {
            children.insert(pid, child);
            pid
        }
        Err(_) => {
            // A positive PID is an ownership receipt. Never publish one when
            // the runtime cannot retain the Child needed by wait/kill.
            let _ = child.kill();
            let _ = child.wait();
            -1
        }
    }
}

/// Native two-word text/array facade. Keep the seed's split ptr/len ABI separate.
/// Runtime strings are length-delimited (not necessarily NUL-terminated); only
/// an already-raw native text pointer uses the C-string fallback.
/// The caller borrows command/argv through this call; raw text must point to
/// valid NUL-terminated storage. Known non-string heap values are rejected.
#[no_mangle]
pub unsafe extern "C" fn rt_process_spawn_async_value(cmd: RuntimeValue, args: RuntimeValue) -> i64 {
    if rt_array_len(args) < 0 {
        return -1;
    }
    let len = rt_string_len(cmd);
    if len >= 0 {
        return rt_process_spawn_async(rt_string_data(cmd), len as u64, args);
    }
    if cmd.heap_type().is_some() {
        return -1;
    }
    let ptr = cmd.to_raw() as usize as *const std::ffi::c_char;
    if (ptr as usize) < 0x10000 {
        return -1;
    }
    let command = std::ffi::CStr::from_ptr(ptr).to_bytes();
    rt_process_spawn_async(command.as_ptr(), command.len() as u64, args)
}

/// Spawn a process asynchronously without waiting.
/// Returns process ID (pid) or -1 on error.
/// The child is stored internally so it can be waited on or killed later.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_process_spawn_async(cmd_ptr: *const u8, cmd_len: u64, args: RuntimeValue) -> i64 {
    use std::process::{Command, Stdio};

    if cmd_ptr.is_null() {
        return -1;
    }

    let cmd_bytes = std::slice::from_raw_parts(cmd_ptr, cmd_len as usize);
    let cmd_str = match std::str::from_utf8(cmd_bytes) {
        Ok(s) => s,
        Err(_) => return -1,
    };

    let mut command = script_command(cmd_str);
    clear_simple_child_stack_env(&mut command);

    // Extract args from List[String]
    let args_len = rt_array_len(args);
    if args_len > 0 {
        for i in 0..args_len {
            let arg_val = rt_array_get(args, i);
            let Some(arg_str) = extract_string(arg_val) else {
                return -1;
            };
            command.arg(arg_str);
        }
    }

    command.stdin(Stdio::null());
    command.stdout(Stdio::inherit());
    command.stderr(Stdio::inherit());

    match command.spawn() {
        Ok(child) => publish_spawned_child(&SPAWNED_CHILDREN, child),
        Err(_) => -1,
    }
}

#[no_mangle]
pub unsafe extern "C" fn rt_process_spawn_guarded(cmd_ptr: *const u8, cmd_len: u64, args: RuntimeValue) -> i64 {
    use std::process::{Command, Stdio};
    #[cfg(unix)]
    use std::os::unix::process::CommandExt;

    if cmd_ptr.is_null() {
        return -1;
    }
    let cmd_bytes = std::slice::from_raw_parts(cmd_ptr, cmd_len as usize);
    let cmd_str = match std::str::from_utf8(cmd_bytes) {
        Ok(s) => s,
        Err(_) => return -1,
    };
    #[cfg(target_os = "linux")]
    let mut command = {
        let mut shell = Command::new("/bin/sh");
        shell
            .arg("-c")
            .arg("child=; stop(){ [ -z \"$child\" ] || { kill -TERM -- \"-$child\" 2>/dev/null || true; sleep 0.1; kill -KILL -- \"-$child\" 2>/dev/null || true; }; }; die(){ sig=$1; stop; trap - \"$sig\"; kill \"-$sig\" \"$$\"; exit 143; }; trap 'die 1' HUP; trap 'die 2' INT; trap 'die 15' TERM; setsid /bin/sh -c 'sleep 3600 & exec \"$@\"' simple-guard-grp \"$@\" & child=$!; wait \"$child\"; code=$?; stop; if [ \"$code\" -gt 128 ]; then sig=$((code-128)); trap - \"$sig\"; kill \"-$sig\" \"$$\"; fi; exit \"$code\"")
            .arg("simple-guard")
            .arg(cmd_str);
        shell
    };
    #[cfg(not(target_os = "linux"))]
    let mut command = script_command(cmd_str);
    clear_simple_child_stack_env(&mut command);
    let args_len = rt_array_len(args);
    for i in 0..args_len {
        let Some(arg_str) = extract_string(rt_array_get(args, i)) else {
            return -1;
        };
        command.arg(arg_str);
    }
    command
        .stdin(Stdio::null())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit());
    #[cfg(unix)]
    let expected_parent = libc::getpid();
    #[cfg(unix)]
    command.pre_exec(move || {
        if libc::setpgid(0, 0) != 0 {
            return Err(std::io::Error::last_os_error());
        }
        #[cfg(target_os = "linux")]
        {
            if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGTERM) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            if libc::getppid() != expected_parent {
                return Err(std::io::Error::from_raw_os_error(libc::ECHILD));
            }
        }
        Ok(())
    });
    match command.spawn() {
        Ok(child) => publish_spawned_child(&SPAWNED_CHILDREN, child),
        Err(error) => {
            if std::env::var_os("SIMPLE_PROCESS_DEBUG").is_some() {
                eprintln!("rt_process_spawn_guarded: {error}");
            }
            -1
        }
    }
}

/// Second lane (rt-dual-implementation ratchet) of the C `rt_mcp_parent`
/// static helper in `src/runtime/runtime_process.c`: the parent directory of
/// a path, or `None` at a root that cannot be truncated further (mirrors the
/// C helper's `strrchr` refusing an already-root path).
#[cfg(not(windows))]
fn rt_mcp_parent(path: &std::path::Path) -> Option<std::path::PathBuf> {
    let parent = path.parent()?;
    if parent.as_os_str().is_empty() {
        None
    } else {
        Some(parent.to_path_buf())
    }
}

/// Second lane of the C `rt_mcp_regular` static helper: true when `path`
/// exists and is a regular file (not a directory).
#[cfg(not(windows))]
fn rt_mcp_regular(path: &std::path::Path) -> bool {
    path.metadata().map(|meta| meta.is_file()).unwrap_or(false)
}

/// Second lane of the C `rt_mcp_wrapper` static helper: locate the
/// `simple_mcp_server` wrapper two directories above the current executable
/// (the installed-package layout), falling back to beside the executable
/// (the dev-checkout layout).
#[cfg(not(windows))]
fn rt_mcp_wrapper() -> Option<std::path::PathBuf> {
    let current_exe = std::env::current_exe().ok()?;
    let exe_dir = current_exe.parent()?.to_path_buf();
    let bin_dir = rt_mcp_parent(&exe_dir)
        .and_then(|parent| rt_mcp_parent(&parent))
        .unwrap_or_else(|| exe_dir.clone());
    let bin_wrapper = bin_dir.join("simple_mcp_server");
    Some(if rt_mcp_regular(&bin_wrapper) {
        bin_wrapper
    } else {
        exe_dir.join("simple_mcp_server")
    })
}

/// Second lane of the C `rt_mcp_parent_w` static helper: the parent
/// directory of a Windows path, refusing to truncate past a root (mirrors
/// the C helper's drive-letter/UNC-root handling).
#[cfg(windows)]
fn rt_mcp_parent_w(path: &std::path::Path) -> Option<std::path::PathBuf> {
    let parent = path.parent()?;
    if parent.as_os_str().is_empty() {
        None
    } else {
        Some(parent.to_path_buf())
    }
}

/// Second lane of the C `rt_mcp_regular_w` static helper: true when `path`
/// exists and is a regular file (not a directory), via `GetFileAttributesW`.
#[cfg(windows)]
fn rt_mcp_regular_w(path: &std::path::Path) -> bool {
    use std::os::windows::ffi::OsStrExt;
    use windows::core::PCWSTR;
    use windows::Win32::Storage::FileSystem::{
        GetFileAttributesW, FILE_ATTRIBUTE_DIRECTORY, INVALID_FILE_ATTRIBUTES,
    };
    let mut wide: Vec<u16> = path.as_os_str().encode_wide().collect();
    wide.push(0);
    let attrs = unsafe { GetFileAttributesW(PCWSTR(wide.as_ptr())) };
    attrs != INVALID_FILE_ATTRIBUTES && (attrs & FILE_ATTRIBUTE_DIRECTORY.0) == 0
}

/// Second lane of the C `rt_mcp_wrapper_w` static helper: locate the
/// `simple_mcp_server.cmd` wrapper two directories above the current
/// executable, falling back to beside the executable.
#[cfg(windows)]
fn rt_mcp_wrapper_w() -> Option<std::path::PathBuf> {
    let current_exe = std::env::current_exe().ok()?;
    let exe_dir = current_exe.parent()?.to_path_buf();
    let bin_dir = rt_mcp_parent_w(&exe_dir)
        .and_then(|parent| rt_mcp_parent_w(&parent))
        .unwrap_or_else(|| exe_dir.clone());
    let bin_wrapper = bin_dir.join("simple_mcp_server.cmd");
    Some(if rt_mcp_regular_w(&bin_wrapper) {
        bin_wrapper
    } else {
        exe_dir.join("simple_mcp_server.cmd")
    })
}

/// Second lane of the C `rt_mcp_environment_w` static helper: the child
/// environment with `_SIMPLE_STACK_SET` cleared and `_SIMPLE_MCP_WRAPPER_PATH`
/// pointing at the resolved wrapper. The C lane hand-builds a sorted
/// `GetEnvironmentStringsW` block for `CreateProcessW`; the Rust lane
/// returns the equivalent (name, value) pairs for
/// `std::process::Command::envs`, which the Rust spawn path already uses.
#[cfg(windows)]
#[allow(dead_code)]
fn rt_mcp_environment_w(wrapper: &std::path::Path) -> Vec<(std::ffi::OsString, std::ffi::OsString)> {
    let mut vars: Vec<(std::ffi::OsString, std::ffi::OsString)> = std::env::vars_os()
        .filter(|(name, _)| {
            let name = name.to_string_lossy();
            !name.eq_ignore_ascii_case("_SIMPLE_STACK_SET")
                && !name.eq_ignore_ascii_case("_SIMPLE_MCP_WRAPPER_PATH")
        })
        .collect();
    vars.push((
        std::ffi::OsString::from("_SIMPLE_MCP_WRAPPER_PATH"),
        wrapper.as_os_str().to_owned(),
    ));
    vars
}

/// Second lane of the C `rt_mcp_duplicate_std` static helper: duplicate one
/// of the current process's standard handles so a spawned child can inherit
/// it explicitly via an attribute list, matching the C lane's
/// `DuplicateHandle(..., DUPLICATE_SAME_ACCESS)` contract.
#[cfg(windows)]
#[allow(dead_code)]
fn rt_mcp_duplicate_std(
    which: windows::Win32::System::Console::STD_HANDLE,
) -> Option<windows::Win32::Foundation::HANDLE> {
    use windows::Win32::Foundation::{DuplicateHandle, DUPLICATE_SAME_ACCESS};
    use windows::Win32::System::Console::GetStdHandle;
    use windows::Win32::System::Threading::GetCurrentProcess;
    unsafe {
        let source = GetStdHandle(which).ok()?;
        if source.is_invalid() {
            return None;
        }
        let mut duplicate = windows::Win32::Foundation::HANDLE::default();
        let current = GetCurrentProcess();
        DuplicateHandle(current, source, current, &mut duplicate, 0, true, DUPLICATE_SAME_ACCESS).ok()?;
        Some(duplicate)
    }
}

/// Spawn a child that transparently inherits the current process stdio.
#[no_mangle]
pub extern "C" fn rt_process_spawn_inherit() -> i64 {
    use std::process::{Command, Stdio};
    #[cfg(not(windows))]
    let wrapper = match rt_mcp_wrapper() {
        Some(path) => path,
        None => {
            eprintln!("failed to resolve current executable for MCP: no simple_mcp_server wrapper found");
            return -1;
        }
    };
    #[cfg(windows)]
    let wrapper = match rt_mcp_wrapper_w() {
        Some(path) => path,
        None => {
            eprintln!("failed to resolve current executable for MCP: no simple_mcp_server.cmd wrapper found");
            return -1;
        }
    };
    #[cfg(windows)]
    let mut command = {
        let mut command = Command::new("cmd.exe");
        command.arg("/c").arg(&wrapper);
        command
    };
    #[cfg(not(windows))]
    let mut command = Command::new(&wrapper);
    clear_simple_child_stack_env(&mut command);
    command.stdin(Stdio::inherit());
    command.stdout(Stdio::inherit());
    command.stderr(Stdio::inherit());
    match command.spawn() {
        Ok(child) => publish_spawned_child(&SPAWNED_CHILDREN, child),
        Err(err) => {
            eprintln!("failed to spawn inherited-stdio process '{}': {err}", wrapper.display());
            -1
        }
    }
}

/// Check if a process is still running. A child spawned by this process is
/// answered by try_wait; any other pid falls back to an OS liveness probe,
/// matching the interpreter and the C runtime (runtime_process.c).
#[no_mangle]
pub extern "C" fn rt_process_is_running(pid: i64) -> bool {
    if let Ok(mut map) = SPAWNED_CHILDREN.lock() {
        if let Some(child) = map.get_mut(&pid) {
            match child.try_wait() {
                Ok(None) => true,     // Still running
                Ok(Some(_)) => false, // Already exited
                Err(_) => false,
            }
        } else {
            process_exists_os(pid)
        }
    } else {
        false
    }
}

fn process_exists_os(pid: i64) -> bool {
    if pid <= 0 {
        return false;
    }

    #[cfg(unix)]
    {
        if pid > libc::pid_t::MAX as i64 {
            return false;
        }
        let result = unsafe { libc::kill(pid as libc::pid_t, 0) };
        return result == 0 || std::io::Error::last_os_error().raw_os_error() == Some(libc::EPERM);
    }

    #[cfg(windows)]
    {
        use windows::Win32::Foundation::{CloseHandle, ERROR_ACCESS_DENIED};
        use windows::Win32::System::Threading::{OpenProcess, PROCESS_QUERY_LIMITED_INFORMATION};

        if pid > u32::MAX as i64 {
            return false;
        }
        return unsafe {
            match OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, false, pid as u32) {
                Ok(handle) => {
                    let _ = CloseHandle(handle);
                    true
                }
                Err(error) => error.code() == windows::core::HRESULT::from_win32(ERROR_ACCESS_DENIED.0),
            }
        };
    }

    #[cfg(not(any(unix, windows)))]
    {
        false
    }
}

#[no_mangle]
pub extern "C" fn rt_process_exists(pid: i64) -> bool {
    process_exists_os(pid)
}

/// Exit status as the caller's `rt_process_wait` contract wants it: the code for
/// a normal exit, `-(128 + signo)` for a signal death, `-1` only when neither is
/// available. `ExitStatus::code()` returns `None` for a signal death, so the
/// long-standing `code().unwrap_or(-1)` discarded WTERMSIG and rendered every
/// signal death as a bare -1 -- which the caller shows as 255 and the bootstrap
/// then reported as "worker was KILLED ... signal number discarded by an older
/// runtime". That was indistinguishable from an OOM, a SIGSEGV and a failed
/// wait, and cost four investigations on one Stage-3 crash. `runtime_process.c`
/// was fixed on 2026-09-05; this is the same rule for its Rust twins.
/// See doc/08_tracking/bug/stage3_worker_reaped_silently_in_hir_typecheck_2026-09-05.md
fn wait_status_to_code(status: std::process::ExitStatus) -> i64 {
    if let Some(code) = status.code() {
        return code as i64;
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(signo) = status.signal() {
            return -(128 + signo as i64);
        }
    }
    -1
}

/// Wait for a previously spawned async process to finish.
/// If timeout_ms <= 0, waits indefinitely.
/// If timeout_ms > 0, polls in a loop up to the timeout.
/// Returns exit code, -2 on timeout, or -1 on error.
/// Removes the child from the registry on success.
#[no_mangle]
pub extern "C" fn rt_process_wait(pid: i64, timeout_ms: i64) -> i64 {
    // Reap via child_peak_rss::reap so rt_process_last_child_peak_rss_kib
    // reports this child's own peak RSS (supervised builder R5).
    crate::child_peak_rss::reset();
    if timeout_ms <= 0 {
        // Wait indefinitely
        if let Ok(mut map) = SPAWNED_CHILDREN.lock() {
            if let Some(mut child) = map.remove(&pid) {
                match crate::child_peak_rss::reap(&mut child, false) {
                    Ok(Some(status)) => wait_status_to_code(status),
                    _ => -1,
                }
            } else {
                -1
            }
        } else {
            -1
        }
    } else {
        // Poll with timeout
        let deadline = std::time::Instant::now() + std::time::Duration::from_millis(timeout_ms as u64);
        loop {
            if let Ok(mut map) = SPAWNED_CHILDREN.lock() {
                if let Some(child) = map.get_mut(&pid) {
                    match crate::child_peak_rss::reap(child, true) {
                        Ok(Some(status)) => {
                            // Process exited, remove from map
                            map.remove(&pid);
                            return wait_status_to_code(status);
                        }
                        Ok(None) => {
                            // Still running, check timeout
                            if std::time::Instant::now() >= deadline {
                                return -2; // Timeout; child remains tracked.
                            }
                        }
                        Err(_) => {
                            map.remove(&pid);
                            return -1;
                        }
                    }
                } else {
                    return -1; // Not found
                }
            } else {
                return -1; // Lock failed
            }
            // Sleep briefly before next poll
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
    }
}

/// Kill a previously spawned async process.
/// Returns true if the process was found and killed successfully.
/// Removes the child from the registry.
#[no_mangle]
pub extern "C" fn rt_process_kill(pid: i64) -> bool {
    if let Ok(mut map) = SPAWNED_CHILDREN.lock() {
        if let Some(mut child) = map.remove(&pid) {
            let killed = child.kill().is_ok();
            let reaped = child.wait().is_ok();
            killed && reaped
        } else {
            false
        }
    } else {
        false
    }
}

/// Execute a command and return just the exit code
/// Returns exit code or -1 on error
#[no_mangle]
pub unsafe extern "C" fn rt_process_execute(cmd_ptr: *const u8, cmd_len: u64, args: RuntimeValue) -> i32 {
    use std::process::Command;

    if cmd_ptr.is_null() {
        return -1;
    }

    let cmd_bytes = std::slice::from_raw_parts(cmd_ptr, cmd_len as usize);
    let cmd_str = match std::str::from_utf8(cmd_bytes) {
        Ok(s) => s,
        Err(_) => return -1,
    };

    // Build command with arguments
    let mut command = script_command(cmd_str);
    clear_simple_child_stack_env(&mut command);

    // Extract args from List[String]
    let args_len = rt_array_len(args);
    if args_len > 0 {
        for i in 0..args_len {
            let arg_val = rt_array_get(args, i);
            if let Some(arg_str) = extract_string(arg_val) {
                command.arg(arg_str);
            }
        }
    }

    // Execute command
    match command.status() {
        Ok(status) => status.code().unwrap_or(-1),
        Err(_) => -1,
    }
}

/// Execute a command with timeout and capture output
/// Returns tuple (stdout: String, stderr: String, exit_code: Int)
/// exit_code = -1 on timeout or spawn failure
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_process_run_timeout(
    cmd_ptr: *const u8,
    cmd_len: u64,
    args: RuntimeValue,
    timeout_ms: i64,
) -> RuntimeValue {
    use std::process::Command;
    // A subprocess may rewrite files this process has cached; clear the read
    // caches so reads after it reflect on-disk state (stamp checks can be fooled
    // by a same-length rewrite in the same mtime tick).
    crate::value::sffi::file_io::file_ops::invalidate_all_read_caches();

    if cmd_ptr.is_null() {
        let empty_str = rt_string_new(b"".as_ptr(), 0);
        let tuple = rt_tuple_new(3);
        rt_tuple_set(tuple, 0, empty_str);
        rt_tuple_set(tuple, 1, empty_str);
        rt_tuple_set(tuple, 2, RuntimeValue::from_int(-1));
        return tuple;
    }

    let cmd_bytes = std::slice::from_raw_parts(cmd_ptr, cmd_len as usize);
    let cmd_str = match std::str::from_utf8(cmd_bytes) {
        Ok(s) => s,
        Err(_) => {
            let empty_str = rt_string_new(b"".as_ptr(), 0);
            let tuple = rt_tuple_new(3);
            rt_tuple_set(tuple, 0, empty_str);
            rt_tuple_set(tuple, 1, empty_str);
            rt_tuple_set(tuple, 2, RuntimeValue::from_int(-1));
            return tuple;
        }
    };

    let mut command = script_command(cmd_str);
    clear_simple_child_stack_env(&mut command);

    let args_len = rt_array_len(args);
    if args_len > 0 {
        for i in 0..args_len {
            let arg_val = rt_array_get(args, i);
            if let Some(arg_str) = extract_string(arg_val) {
                command.arg(arg_str);
            }
        }
    }

    let child = match spawn_capture_child(&mut command) {
        Ok(c) => c,
        Err(_) => {
            let empty_str = rt_string_new(b"".as_ptr(), 0);
            let tuple = rt_tuple_new(3);
            rt_tuple_set(tuple, 0, empty_str);
            rt_tuple_set(tuple, 1, empty_str);
            rt_tuple_set(tuple, 2, RuntimeValue::from_int(-1));
            return tuple;
        }
    };

    match finish_child_output(child, timeout_ms) {
        Ok((stdout_bytes, stderr_bytes, exit_code)) => {
            let stdout = String::from_utf8_lossy(&stdout_bytes).to_string();
            let stderr = String::from_utf8_lossy(&stderr_bytes).to_string();

            let stdout_val = rt_string_new(stdout.as_ptr(), stdout.len() as u64);
            let stderr_val = rt_string_new(stderr.as_ptr(), stderr.len() as u64);

            let tuple = rt_tuple_new(3);
            rt_tuple_set(tuple, 0, stdout_val);
            rt_tuple_set(tuple, 1, stderr_val);
            rt_tuple_set(tuple, 2, RuntimeValue::from_int(exit_code));
            tuple
        }
        Err(err) if err.kind() == std::io::ErrorKind::TimedOut => {
            let timeout_msg = b"TIMEOUT";
            let timeout_str = rt_string_new(timeout_msg.as_ptr(), timeout_msg.len() as u64);
            let empty_str = rt_string_new(b"".as_ptr(), 0);
            let tuple = rt_tuple_new(3);
            rt_tuple_set(tuple, 0, empty_str);
            rt_tuple_set(tuple, 1, timeout_str);
            rt_tuple_set(tuple, 2, RuntimeValue::from_int(-1));
            tuple
        }
        Err(_) => {
            let empty_str = rt_string_new(b"".as_ptr(), 0);
            let tuple = rt_tuple_new(3);
            rt_tuple_set(tuple, 0, empty_str);
            rt_tuple_set(tuple, 1, empty_str);
            rt_tuple_set(tuple, 2, RuntimeValue::from_int(-1));
            tuple
        }
    }
}

/// Execute a command while bounding captured stdout and stderr independently.
/// Retains the beginning and end of truncated streams and kills the child process
/// group on timeout so descendants cannot keep the capture pipes open.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_process_run_bounded(
    cmd_ptr: *const u8,
    cmd_len: u64,
    args: RuntimeValue,
    timeout_ms: i64,
    max_output_bytes: i64,
) -> RuntimeValue {
    use std::process::Command;
    crate::value::sffi::file_io::file_ops::invalidate_all_read_caches();

    let make_tuple = |stdout: &[u8], stderr: &[u8], exit_code: i64| {
        let stdout = String::from_utf8_lossy(stdout);
        let stderr = String::from_utf8_lossy(stderr);
        let tuple = rt_tuple_new(3);
        rt_tuple_set(tuple, 0, rt_string_new(stdout.as_ptr(), stdout.len() as u64));
        rt_tuple_set(tuple, 1, rt_string_new(stderr.as_ptr(), stderr.len() as u64));
        rt_tuple_set(tuple, 2, RuntimeValue::from_int(exit_code));
        tuple
    };
    // -1 means unlimited output, matching the C runtime's Windows owner
    // (runtime_process.c win_process_run_capture). The std Windows
    // process_run path passes -1; rejecting it made every spawn exit -1.
    let max_output_bytes = if max_output_bytes == -1 {
        usize::MAX
    } else {
        let Ok(max_output_bytes) = usize::try_from(max_output_bytes) else {
            return make_tuple(b"", b"", -1);
        };
        max_output_bytes
    };
    let Some(cmd_str) = ptr_string(cmd_ptr, cmd_len, 1024 * 1024) else {
        return make_tuple(b"", b"", -1);
    };

    let mut command = script_command(&cmd_str);
    clear_simple_child_stack_env(&mut command);
    for index in 0..rt_array_len(args) {
        if let Some(arg) = extract_string(rt_array_get(args, index)) {
            command.arg(arg);
        }
    }
    let child = match spawn_capture_child(&mut command) {
        Ok(child) => child,
        // Name the spawn failure like the C owner (runtime_process.c) does.
        // An empty stderr made callers report "failed (-1): " with no cause,
        // e.g. the workaround refresh's Git probe under a hermetic env.
        Err(error) => {
            let reason = format!("process spawn failed: {cmd_str}: {error}");
            return make_tuple(b"", reason.as_bytes(), -1);
        }
    };

    match finish_child_output_bounded(child, timeout_ms, max_output_bytes) {
        Ok((stdout, mut stderr, exit_code, timed_out)) => {
            if timed_out {
                stderr.extend_from_slice(b"\nTIMEOUT\n");
            }
            make_tuple(&stdout, &stderr, exit_code)
        }
        Err(_) => make_tuple(b"", b"", -1),
    }
}

/// Raw bounded prefix capture. Bytes remain arrays until the Simple text
/// boundary performs strict admission; no RuntimeString contains invalid UTF-8.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_process_run_bounded_bytes(
    cmd_ptr: *const u8,
    cmd_len: u64,
    args: RuntimeValue,
    timeout_ms: i64,
    max_output_bytes: i64,
) -> RuntimeValue {
    use std::process::Command;
    let make_tuple = |stdout: &[u8], stderr: &[u8], status: i64| {
        let tuple = rt_tuple_new(3);
        rt_tuple_set(tuple, 0, runtime_byte_array(stdout));
        rt_tuple_set(tuple, 1, runtime_byte_array(stderr));
        rt_tuple_set(tuple, 2, RuntimeValue::from_int(status));
        tuple
    };
    if timeout_ms < 0 || !(0..=16_777_216).contains(&max_output_bytes) {
        return make_tuple(b"", b"", -1);
    }
    let Some(cmd) = ptr_bytes(cmd_ptr, cmd_len, 1024 * 1024)
        .and_then(|bytes| std::str::from_utf8(bytes).ok())
        .filter(|text| !text.contains('\0')) else { return make_tuple(b"", b"", -1); };
    let count = rt_array_len(args);
    if count > 65536 { return make_tuple(b"", b"", -1); }
    let mut command = Command::new(cmd);
    let mut total = 0usize;
    for index in 0..count {
        let value = rt_array_get(args, index);
        let len = rt_string_len(value) as usize;
        let ptr = rt_string_data(value);
        if ptr.is_null() || len > 16_777_216usize.saturating_sub(total) {
            return make_tuple(b"", b"", -1);
        }
        let bytes = std::slice::from_raw_parts(ptr, len);
        let Ok(arg) = std::str::from_utf8(bytes) else { return make_tuple(b"", b"", -1); };
        if arg.contains('\0') { return make_tuple(b"", b"", -1); }
        total += len;
        command.arg(arg);
    }
    clear_simple_child_stack_env(&mut command);
    let child = match spawn_capture_child(&mut command) {
        Ok(child) => child,
        Err(_) => return make_tuple(b"", b"", -1),
    };
    match child.finish(timeout_ms, max_output_bytes as usize, true) {
        Ok((stdout, stderr, status, _)) => make_tuple(&stdout, &stderr, status),
        Err(_) => make_tuple(b"", b"", -1),
    }
}

// ============================================================================
// Resource-Limited Process Execution
// ============================================================================

/// Execute a command with resource limits and timeout.
/// Uses setrlimit (Linux/macOS) to enforce memory, CPU, fd, and process limits.
/// Returns tuple (stdout: String, stderr: String, exit_code: Int)
///
/// Parameters:
/// - cmd_ptr/cmd_len: command to execute
/// - args: List<String> arguments
/// - timeout_ms: wall-clock timeout in milliseconds (0 = no timeout)
/// - memory_bytes: RLIMIT_AS limit in bytes (0 = no limit)
/// - cpu_seconds: RLIMIT_CPU limit in seconds (0 = no limit)
/// - max_fds: RLIMIT_NOFILE limit (0 = no limit)
/// - max_procs: RLIMIT_NPROC limit (0 = no limit)
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_process_run_with_limits(
    cmd_ptr: *const u8,
    cmd_len: u64,
    args: RuntimeValue,
    timeout_ms: i64,
    memory_bytes: i64,
    cpu_seconds: i64,
    max_fds: i64,
    max_procs: i64,
) -> RuntimeValue {
    use std::process::Command;
    crate::value::sffi::file_io::file_ops::invalidate_all_read_caches();

    let make_failure_tuple = |reason: &str| -> RuntimeValue {
        let tuple = rt_tuple_new(3);
        rt_tuple_set(tuple, 0, rt_string_new(b"".as_ptr(), 0));
        rt_tuple_set(tuple, 1, rt_string_new(reason.as_ptr(), reason.len() as u64));
        rt_tuple_set(tuple, 2, RuntimeValue::from_int(-1));
        tuple
    };
    let make_error_tuple = || make_failure_tuple("");

    if cmd_ptr.is_null() {
        return make_error_tuple();
    }

    let cmd_bytes = std::slice::from_raw_parts(cmd_ptr, cmd_len as usize);
    let cmd_str = match std::str::from_utf8(cmd_bytes) {
        Ok(s) => s,
        Err(_) => return make_error_tuple(),
    };

    // Only unix hosts have rlimits. Anywhere else a requested limit must be
    // refused up front: running the child unlimited and reporting its exit
    // status as success would silently drop the caller's sandbox. (Windows
    // Job limits would be the native equivalent; `max_fds` has none.)
    #[cfg(not(unix))]
    {
        let requested: Vec<&str> =
            [(memory_bytes, "memory_bytes"), (cpu_seconds, "cpu_seconds"), (max_fds, "max_fds"), (max_procs, "max_procs")]
                .iter()
                .filter(|(value, _)| *value > 0)
                .map(|(_, name)| *name)
                .collect();
        if !requested.is_empty() {
            let reason =
                format!("rt_process_run_with_limits: process limits are not supported on this host: {}", requested.join(", "));
            return make_failure_tuple(&reason);
        }
    }

    let mut command = script_command(cmd_str);
    clear_simple_child_stack_env(&mut command);

    // Extract args from List<String>
    let args_len = rt_array_len(args);
    if args_len > 0 {
        for i in 0..args_len {
            let arg_val = rt_array_get(args, i);
            if let Some(arg_str) = extract_string(arg_val) {
                command.arg(arg_str);
            }
        }
    }

    // Apply resource limits via pre_exec on Unix
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;

        let mem = memory_bytes;
        let cpu = cpu_seconds;
        let fds = max_fds;
        let procs = max_procs;

        command.pre_exec(move || {
            // Helper to call setrlimit
            #[cfg(target_os = "linux")]
            fn set_limit(resource: libc::__rlimit_resource_t, value: u64) -> std::io::Result<()> {
                // 32-bit targets have a 32-bit rlim_t: saturate to RLIM_INFINITY rather than truncate.
                let value = libc::rlim_t::try_from(value).unwrap_or(libc::RLIM_INFINITY);
                let rlim = libc::rlimit {
                    rlim_cur: value,
                    rlim_max: value,
                };
                let ret = unsafe { libc::setrlimit(resource, &rlim) };
                if ret != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            }
            #[cfg(not(target_os = "linux"))]
            fn set_limit(resource: libc::c_int, value: u64) -> std::io::Result<()> {
                let rlim = libc::rlimit {
                    rlim_cur: value as libc::rlim_t,
                    rlim_max: value as libc::rlim_t,
                };
                let ret = unsafe { libc::setrlimit(resource, &rlim) };
                if ret != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            }

            if mem > 0 {
                set_limit(libc::RLIMIT_AS, mem as u64)?;
            }
            if cpu > 0 {
                set_limit(libc::RLIMIT_CPU, cpu as u64)?;
            }
            if fds > 0 {
                set_limit(libc::RLIMIT_NOFILE, fds as u64)?;
            }
            if procs > 0 {
                set_limit(libc::RLIMIT_NPROC, procs as u64)?;
            }
            Ok(())
        });
    }

    let child = match spawn_capture_child(&mut command) {
        Ok(c) => c,
        Err(_) => return make_error_tuple(),
    };

    match finish_child_output(child, timeout_ms) {
        Ok((stdout_bytes, stderr_bytes, exit_code)) => {
            let stdout = String::from_utf8_lossy(&stdout_bytes).to_string();
            let stderr = String::from_utf8_lossy(&stderr_bytes).to_string();

            let stdout_val = rt_string_new(stdout.as_ptr(), stdout.len() as u64);
            let stderr_val = rt_string_new(stderr.as_ptr(), stderr.len() as u64);

            let tuple = rt_tuple_new(3);
            rt_tuple_set(tuple, 0, stdout_val);
            rt_tuple_set(tuple, 1, stderr_val);
            rt_tuple_set(tuple, 2, RuntimeValue::from_int(exit_code));
            tuple
        }
        Err(err) if err.kind() == std::io::ErrorKind::TimedOut => {
            let timeout_msg = b"TIMEOUT";
            let timeout_str = rt_string_new(timeout_msg.as_ptr(), timeout_msg.len() as u64);
            let empty_str = rt_string_new(b"".as_ptr(), 0);
            let tuple = rt_tuple_new(3);
            rt_tuple_set(tuple, 0, empty_str);
            rt_tuple_set(tuple, 1, timeout_str);
            rt_tuple_set(tuple, 2, RuntimeValue::from_int(-1));
            tuple
        }
        Err(_) => make_error_tuple(),
    }
}

// ============================================================================
// Platform Detection
// ============================================================================

/// Get platform name
/// Returns "windows", "macos", "linux", "freebsd", "illumos", "solaris", "openbsd", "netbsd", or
/// "unknown".
///
/// This table MUST stay identical to the C runtime's `rt_platform_name`
/// (src/runtime/runtime_native.c) and the pure-Simple owner
/// (src/runtime/simple_core/core_process.spl): the same program built with
/// the seed/JIT and with the native runtime must agree on its host. "unix"
/// was removed as a catch-all because the C owner never emits it; an
/// unsupported host now reports the explicit sentinel "unknown" on every
/// owner (std.nogc_sync_mut.rt_path_prims.host_os() has no shell fallback).
#[no_mangle]
pub extern "C" fn rt_platform_name() -> RuntimeValue {
    let name = platform_name_for_target_os(std::env::consts::OS);
    rt_string_new(name.as_ptr(), name.len() as u64)
}

/// Native target evidence for package variant matching. Do not consult process
/// environment variables or guess a Linux libc from an OS name.
#[no_mangle]
pub extern "C" fn rt_package_host_evidence() -> RuntimeValue {
    let arch = match std::env::consts::ARCH {
        "x86_64" => "x86_64", "aarch64" => "aarch64", "x86" => "i686", "riscv64" => "riscv64", "riscv32" => "riscv32",
        _ => return rt_string_new(b"".as_ptr(), 0),
    };
    let platform = if cfg!(all(target_os = "windows", target_env = "msvc")) { "pc-windows-msvc" }
        else if cfg!(all(target_os = "windows", target_env = "gnu")) { "pc-windows-gnu" }
        else if cfg!(target_os = "macos") { "apple-darwin" }
        else if cfg!(target_os = "freebsd") { "unknown-freebsd" }
        else if cfg!(all(target_os = "linux", target_env = "gnu")) { "unknown-linux-gnu" }
        else if cfg!(all(target_os = "linux", target_env = "musl")) { "unknown-linux-musl" }
        else { return rt_string_new(b"".as_ptr(), 0); };
    #[cfg(all(target_os = "linux", target_env = "musl"))]
    let (libc, version) = ("musl", String::from("-"));
    #[cfg(not(any(all(target_os = "linux", target_env = "gnu"), all(target_os = "linux", target_env = "musl"))))]
    let (libc, version) = ("-", String::from("-"));
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    let (libc, version) = {
        let pointer = unsafe { libc::gnu_get_libc_version() };
        if pointer.is_null() { return rt_string_new(b"".as_ptr(), 0); }
        let Ok(version) = unsafe { std::ffi::CStr::from_ptr(pointer) }.to_str() else {
            return rt_string_new(b"".as_ptr(), 0);
        };
        ("glibc", version.to_owned())
    };
    let evidence = format!("{arch}-{platform}|{arch}|{libc}|{version}");
    rt_string_new(evidence.as_ptr(), evidence.len() as u64)
}

#[cfg(test)]
mod package_host_evidence_tests {
    use super::*;

    #[test]
    fn evidence_uses_the_compiled_target_and_real_libc_version() {
        let value = rt_package_host_evidence();
        let pointer = rt_string_data(value);
        let length = rt_string_len(value);
        assert!(length >= 0);
        if length == 0 {
            // Unknown ABI/libc is unsupported, never guessed from OS alone.
            assert!(!cfg!(any(all(target_os = "windows", any(target_env = "msvc", target_env = "gnu")),
                target_os = "macos", target_os = "freebsd",
                all(target_os = "linux", any(target_env = "gnu", target_env = "musl")))) ||
                !matches!(std::env::consts::ARCH, "x86_64" | "aarch64" | "x86" | "riscv64" | "riscv32"));
            return;
        }
        assert!(!pointer.is_null());
        let text = std::str::from_utf8(unsafe { std::slice::from_raw_parts(pointer, length as usize) }).unwrap();
        let fields: Vec<_> = text.split('|').collect();
        assert_eq!(fields.len(), 4);
        let arch = if std::env::consts::ARCH == "x86" { "i686" } else { std::env::consts::ARCH };
        assert_eq!(fields[1], arch);
        assert!(fields[0].starts_with(&format!("{arch}-")));
        #[cfg(all(target_os = "windows", target_env = "msvc"))]
        assert_eq!(fields[0], format!("{arch}-pc-windows-msvc"));
        #[cfg(all(target_os = "linux", target_env = "gnu"))]
        {
            assert_eq!(fields[2], "glibc");
            let native = unsafe { std::ffi::CStr::from_ptr(libc::gnu_get_libc_version()) }.to_str().unwrap();
            assert_eq!(fields[3], native);
        }
        #[cfg(all(target_os = "linux", target_env = "musl"))]
        assert_eq!(&fields[2..], &["musl", "-"]);
        #[cfg(not(any(all(target_os = "linux", target_env = "gnu"), all(target_os = "linux", target_env = "musl"))))]
        assert_eq!(&fields[2..], &["-", "-"]);
    }
}

/// Pure mapping from a Rust `target_os` spelling to the runtime's platform
/// name. Kept separate from the `#[no_mangle]` entry point so the test can
/// pin every row of the table regardless of the host it runs on.
fn platform_name_for_target_os(target_os: &str) -> &'static str {
    match target_os {
        "windows" => "windows",
        "macos" => "macos",
        "linux" => "linux",
        "freebsd" => "freebsd",
        "illumos" => "illumos",
        "solaris" => "solaris",
        "openbsd" => "openbsd",
        "netbsd" => "netbsd",
        _ => "unknown",
    }
}

/// Host target architecture code: 0=x86_64, 1=aarch64, 2=riscv64, -1=other.
/// Declared and called from .spl (cfg_platform, backend_selector, sffi/system)
/// but was never implemented — callers crashed on a null indirect call.
#[no_mangle]
pub extern "C" fn rt_get_host_target_code() -> i64 {
    if cfg!(target_arch = "x86_64") {
        0
    } else if cfg!(target_arch = "aarch64") {
        1
    } else if cfg!(target_arch = "riscv64") {
        2
    } else {
        -1
    }
}

/// Read an x86 extended-control register after the caller has proved OSXSAVE.
#[no_mangle]
pub extern "C" fn rt_xgetbv(index: i32) -> i64 {
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: the Simple capability probe checks CPUID.OSXSAVE before calling.
        unsafe { std::arch::x86_64::_xgetbv(index as u32) as i64 }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        let _ = index;
        0
    }
}

/// Raw CPUID leaf/subleaf registers. `#[repr(C)]` and the field ORDER match the
/// C twin's `RtCpuidResult` in `src/runtime/runtime_native.c` exactly, because
/// the same Simple declaration
/// (`src/compiler/30.types/simd_capabilities.spl`, `-> (i32, i32, i32, i32)`)
/// is linked against whichever lane the build selected.
#[repr(C)]
pub struct RtCpuidResult {
    pub a: i32,
    pub b: i32,
    pub c: i32,
    pub d: i32,
}

/// Raw CPUID. A non-x86 host reports all-zero — the C twin's behaviour — so a
/// caller's feature bits read as "absent" instead of as uninitialised memory.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_cpuid(leaf: i32, subleaf: i32) -> RtCpuidResult {
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: __cpuid_count is unconditionally available on x86_64, and an
        // unsupported leaf returns zeros rather than faulting.
        let r = unsafe { std::arch::x86_64::__cpuid_count(leaf as u32, subleaf as u32) };
        RtCpuidResult {
            a: r.eax as i32,
            b: r.ebx as i32,
            c: r.ecx as i32,
            d: r.edx as i32,
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        let _ = (leaf, subleaf);
        RtCpuidResult {
            a: 0,
            b: 0,
            c: 0,
            d: 0,
        }
    }
}

/// Simple's tuple ABI is one runtime handle, not the platform C aggregate ABI.
#[no_mangle]
pub extern "C" fn rt_cpuid_tuple(leaf: i32, subleaf: i32) -> RuntimeValue {
    let regs = rt_cpuid(leaf, subleaf);
    let tuple = rt_tuple_new(4);
    if tuple.is_nil() {
        return tuple;
    }
    for (index, value) in [regs.a, regs.b, regs.c, regs.d].into_iter().enumerate() {
        rt_tuple_set(tuple, index as u64, RuntimeValue::from_int(value as i64));
    }
    tuple
}

/// Copy `words` into a raw word block: the pure-Simple native lanes destructure
/// a tuple result by loading words 0/8/16/... instead of calling rt_tuple_get.
///
/// The block comes from the tracked C allocator (`rt_alloc`, runtime_memory.c),
/// exactly like the C twins (`rt_process_result_to_tuple`,
/// `rt_cpuid_tuple_block`): a transient raw scope reclaims it at scope end, and
/// a consumer may `rt_free` it. A `Box` here was invisible to both. Null when
/// the allocator refuses, as in C; consumers already treat 0 as "no result".
///
/// `ptrmap` is the block's pointer map (src/runtime/rt_ptrmap.h): bit i set =
/// word i may hold a reference, clear = word i is a plain number that the
/// transient walk must not take for a block pointer. `u64::MAX` = unmapped.
fn raw_result_block(words: &[i64], ptrmap: u64) -> *mut i64 {
    let bytes = (words.len() * std::mem::size_of::<i64>()) as u64;
    let block = crate::value::sffi::memory::rt_alloc_ptrmap(bytes, ptrmap) as *mut i64;
    if block.is_null() {
        return std::ptr::null_mut();
    }
    // rt_alloc returns a fresh, 8-byte aligned (calloc) region of `bytes`.
    unsafe { std::ptr::copy_nonoverlapping(words.as_ptr(), block, words.len()) };
    block
}

/// Raw 4-word CPUID block (C twin: `rt_cpuid_tuple_block`, runtime_native.c).
#[no_mangle]
pub extern "C" fn rt_cpuid_tuple_block(leaf: i32, subleaf: i32) -> *mut i64 {
    let regs = rt_cpuid(leaf, subleaf);
    // Four register values: no word is a reference.
    raw_result_block(&[regs.a as i64, regs.b as i64, regs.c as i64, regs.d as i64], 0)
}

/// Raw 3-word block (stdout bytes, stderr bytes, untagged status) for
/// `rt_process_run_bounded_bytes` (C twin: `rt_process_run_bounded_bytes_tuple`).
///
/// # Safety
/// Same contract as [`rt_process_run_bounded_bytes`].
#[no_mangle]
pub unsafe extern "C" fn rt_process_run_bounded_bytes_tuple(
    cmd_ptr: *const u8,
    cmd_len: u64,
    args: RuntimeValue,
    timeout_ms: i64,
    max_output_bytes: i64,
) -> *mut i64 {
    process_result_block(rt_process_run_bounded_bytes(cmd_ptr, cmd_len, args, timeout_ms, max_output_bytes))
}

/// Raw 3-word block (stdout, stderr, untagged status) for unbounded capture.
/// The command has an explicit byte extent; arguments and payloads stay in
/// the Rust runtime. The native consumer owns only the returned raw block.
///
/// # Safety
/// Same contract as [`rt_process_run`].
#[no_mangle]
pub unsafe extern "C" fn rt_process_run_tuple(
    cmd_ptr: *const u8,
    cmd_len: u64,
    args: RuntimeValue,
) -> *mut i64 {
    process_result_block(rt_process_run(cmd_ptr, cmd_len, args))
}

/// Raw 3-word block (stdout, stderr, untagged status) for
/// `rt_process_run_bounded` (C twin: `rt_process_run_bounded_tuple`).
///
/// # Safety
/// Same contract as [`rt_process_run_bounded`].
#[no_mangle]
pub unsafe extern "C" fn rt_process_run_bounded_tuple(
    cmd_ptr: *const u8,
    cmd_len: u64,
    args: RuntimeValue,
    timeout_ms: i64,
    max_output_bytes: i64,
) -> *mut i64 {
    process_result_block(rt_process_run_bounded(cmd_ptr, cmd_len, args, timeout_ms, max_output_bytes))
}

/// Raw 3-word block (stdout, stderr, untagged status) for
/// `rt_process_run_timeout` (C twin: `rt_process_run_timeout_tuple`).
///
/// # Safety
/// Same contract as [`rt_process_run_timeout`].
#[no_mangle]
pub unsafe extern "C" fn rt_process_run_timeout_tuple(
    cmd_ptr: *const u8,
    cmd_len: u64,
    args: RuntimeValue,
    timeout_ms: i64,
) -> *mut i64 {
    process_result_block(rt_process_run_timeout(cmd_ptr, cmd_len, args, timeout_ms))
}

/// Raw 3-word block (stdout, stderr, untagged status) for `rt_process_run_with_limits`
/// (C twin: `rt_process_run_with_limits_tuple`).
#[no_mangle]
pub unsafe extern "C" fn rt_process_run_with_limits_tuple(
    cmd_ptr: *const u8,
    cmd_len: u64,
    args: RuntimeValue,
    timeout_ms: i64,
    memory_bytes: i64,
    cpu_seconds: i64,
    max_fds: i64,
    max_procs: i64,
) -> *mut i64 {
    process_result_block(rt_process_run_with_limits(
        cmd_ptr,
        cmd_len,
        args,
        timeout_ms,
        memory_bytes,
        cpu_seconds,
        max_fds,
        max_procs,
    ))
}

/// Repack a (stdout, stderr, status) result tuple: slots 0/1 keep their
/// runtime values, slot 2 is untagged (C twin: `rt_process_result_to_tuple`).
fn process_result_block(tuple: RuntimeValue) -> *mut i64 {
    let block = raw_result_block(&[
        rt_tuple_get(tuple, 0).to_raw() as i64,
        rt_tuple_get(tuple, 1).to_raw() as i64,
        rt_tuple_get(tuple, 2).as_int(),
    ], u64::MAX);
    // The owner tuple is ours: every caller hands over a fresh result and
    // nothing else reads it once the slots are copied out (the two payload
    // slots stay alive through block[0]/block[1]). Free the shallow owner
    // here, as the C twin frees its result array (#5342); before this, each
    // bounded spawn leaked one registered tuple. A NIL tuple is a no-op.
    rt_tuple_free(tuple);
    block
}

/// 1 when this runtime was built for x86_64, else 0 (C twin: `rt_cpu_is_x86_64`).
#[no_mangle]
pub extern "C" fn rt_cpu_is_x86_64() -> i32 {
    if cfg!(target_arch = "x86_64") {
        1
    } else {
        0
    }
}

/// 1 when this runtime was built for aarch64, else 0 (C twin: `rt_cpu_is_aarch64`).
#[no_mangle]
pub extern "C" fn rt_cpu_is_aarch64() -> i32 {
    if cfg!(target_arch = "aarch64") {
        1
    } else {
        0
    }
}

/// 1 when this runtime was built for 64-bit RISC-V, else 0
/// (C twin: `rt_cpu_is_riscv64`).
#[no_mangle]
pub extern "C" fn rt_cpu_is_riscv64() -> i32 {
    if cfg!(target_arch = "riscv64") {
        1
    } else {
        0
    }
}

/// Read a Linux auxiliary-vector entry; unsupported hosts report zero.
#[no_mangle]
pub extern "C" fn rt_getauxval(key: i64) -> i64 {
    #[cfg(target_os = "linux")]
    {
        // SAFETY: getauxval accepts any key and returns zero when it is absent.
        unsafe { libc::getauxval(key as libc::c_ulong) as i64 }
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = key;
        0
    }
}

/// Report whether this runtime is executing on Darwin arm64.
#[no_mangle]
pub extern "C" fn rt_is_darwin_arm64() -> bool {
    cfg!(all(target_os = "macos", target_arch = "aarch64"))
}

/// Read a 32-bit Darwin sysctl value by Simple string name.
#[no_mangle]
pub extern "C" fn rt_sysctlbyname_i32(name: RuntimeValue) -> i32 {
    #[cfg(target_os = "macos")]
    {
        let len = rt_string_len(name);
        let data = rt_string_data(name);
        if data.is_null() || len <= 0 || len >= 128 {
            return 0;
        }

        let mut key = [0u8; 128];
        // SAFETY: len was bounded to the local buffer and data is non-null.
        unsafe { std::ptr::copy_nonoverlapping(data, key.as_mut_ptr(), len as usize) };
        let mut value = 0i32;
        let mut value_len = std::mem::size_of::<i32>();
        // SAFETY: key is NUL-terminated and both output pointers reference valid storage.
        let rc = unsafe {
            libc::sysctlbyname(
                key.as_ptr().cast(),
                (&mut value as *mut i32).cast(),
                &mut value_len,
                std::ptr::null_mut(),
                0,
            )
        };
        if rc == 0 && value_len == std::mem::size_of::<i32>() {
            value
        } else {
            0
        }
    }
    #[cfg(not(target_os = "macos"))]
    {
        let _ = name;
        0
    }
}

/// Bytes of one RISC-V vector register, 0 without the V extension. On Linux the
/// kernel says whether it is there, so a build without V measures it too.
#[no_mangle]
pub extern "C" fn rt_riscv_read_vlenb() -> i32 {
    #[cfg(all(target_arch = "riscv64", any(target_feature = "v", target_os = "linux")))]
    {
        if !cfg!(target_feature = "v") && !rt_riscv_has_v_ext() {
            return 0;
        }
        let value: usize;
        // SAFETY: V is there, by the target or by AT_HWCAP. 0xc22 is vlenb; the
        // assembler knows the name only when V is enabled.
        unsafe { core::arch::asm!("csrr {value}, 0xc22", value = out(reg) value) };
        i32::try_from(value).unwrap_or(0)
    }
    #[cfg(not(all(target_arch = "riscv64", any(target_feature = "v", target_os = "linux"))))]
    {
        0
    }
}

/// Measure the running thread's SVE vector length in bytes with `rdvl`.
/// Fail-closed: `rdvl` runs only after AT_HWCAP reports SVE; 0 otherwise.
/// Twin of `rt_sve_vl_bytes_measured` in `src/runtime/rt_sve_vl.h`.
#[no_mangle]
pub extern "C" fn rt_sve_read_vl_bytes() -> i32 {
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        const AT_HWCAP: libc::c_ulong = 16;
        const HWCAP_SVE: libc::c_ulong = 1 << 22;
        // SAFETY: getauxval accepts AT_HWCAP and returns zero when unavailable.
        if unsafe { libc::getauxval(AT_HWCAP) } & HWCAP_SVE == 0 {
            return 0;
        }
        let bytes: u64;
        // SAFETY: executed only when the kernel reports SVE for this process.
        unsafe { core::arch::asm!(".arch_extension sve", "rdvl {bytes}, #1", bytes = out(reg) bytes) };
        if (16..=256).contains(&bytes) && bytes % 16 == 0 {
            bytes as i32
        } else {
            0
        }
    }
    #[cfg(not(all(target_os = "linux", target_arch = "aarch64")))]
    {
        0
    }
}

/// Report the Linux RISC-V V-extension bit from AT_HWCAP.
#[no_mangle]
pub extern "C" fn rt_riscv_has_v_ext() -> bool {
    #[cfg(all(target_os = "linux", target_arch = "riscv64"))]
    {
        const AT_HWCAP: libc::c_ulong = 16;
        const RISCV_HWCAP_V: libc::c_ulong = 1 << (b'V' - b'A');
        // SAFETY: getauxval accepts AT_HWCAP and returns zero when unavailable.
        unsafe { libc::getauxval(AT_HWCAP) & RISCV_HWCAP_V != 0 }
    }
    #[cfg(not(all(target_os = "linux", target_arch = "riscv64")))]
    {
        false
    }
}

/// One key of the Linux `riscv_hwprobe` syscall, over all online CPUs. 0 when
/// the kernel has no such syscall (before 6.4) or does not know the key.
#[no_mangle]
pub extern "C" fn rt_riscv_hwprobe(key: i64) -> i64 {
    #[cfg(all(target_os = "linux", target_arch = "riscv64"))]
    {
        const NR_RISCV_HWPROBE: libc::c_long = 258;
        #[repr(C)]
        struct Pair {
            key: i64,
            value: u64,
        }
        let mut pair = Pair { key, value: 0 };
        // SAFETY: the kernel writes only the one pair passed; a zero-sized null
        // CPU set selects all online CPUs.
        let rc = unsafe {
            libc::syscall(
                NR_RISCV_HWPROBE,
                &mut pair as *mut Pair,
                1usize,
                0usize,
                std::ptr::null_mut::<libc::c_void>(),
                0u32,
            )
        };
        if rc == 0 && pair.key == key {
            pair.value as i64
        } else {
            0
        }
    }
    #[cfg(not(all(target_os = "linux", target_arch = "riscv64")))]
    {
        let _ = key;
        0
    }
}

/// CUDA SM discovery remains unavailable until a provider owns the query.
#[no_mangle]
pub extern "C" fn rt_cuda_sm_version(device: i32) -> i32 {
    let _ = device;
    0
}

/// Enable ANSI virtual terminal processing on Windows console.
/// No-op on non-Windows platforms.
/// Callable from Simple as: `rt_term_enable_ansi()`
#[no_mangle]
pub extern "C" fn rt_term_enable_ansi() -> RuntimeValue {
    #[cfg(windows)]
    {
        use std::os::windows::io::AsRawHandle;

        extern "system" {
            fn GetConsoleMode(handle: isize, mode: *mut u32) -> i32;
            fn SetConsoleMode(handle: isize, mode: u32) -> i32;
        }

        const ENABLE_VIRTUAL_TERMINAL_PROCESSING: u32 = 0x0004;

        let handle = std::io::stdout().as_raw_handle() as isize;
        unsafe {
            let mut mode: u32 = 0;
            if GetConsoleMode(handle, &mut mode) != 0 {
                SetConsoleMode(handle, mode | ENABLE_VIRTUAL_TERMINAL_PROCESSING);
            }
        }
    }
    RuntimeValue::from_bool(true)
}

/// Get terminal size as (columns, rows) tuple.
/// Returns (80, 24) as fallback if detection fails.
#[no_mangle]
pub extern "C" fn rt_term_get_size() -> RuntimeValue {
    let mut cols: i32 = 80;
    let mut rows: i32 = 24;
    fill_terminal_size(&mut cols, &mut rows);
    let (c, r) = (RuntimeValue::from_int(cols as i64), RuntimeValue::from_int(rows as i64));
    // Twin of rt_terminal_size_tuple (runtime_terminal.c): a size poll must not
    // birth a never-freed tuple per call. The thread's last permanent tuple is
    // reused while it is still a registered 2-tuple, not an rc root, and holds
    // this size; a scope/session-owned tuple is reclaimed by its owner, so it
    // is returned but never cached.
    let cached = TERMINAL_SIZE_CACHED.with(|slot| slot.get());
    if cached != 0 {
        let t = RuntimeValue(cached);
        if rt_tuple_len(t) == 2
            && crate::value::rt_rc_count(t) < 0
            && rt_tuple_get(t, 0).to_raw() == c.to_raw()
            && rt_tuple_get(t, 1).to_raw() == r.to_raw()
        {
            return t;
        }
    }
    let permanent = super::super::collections::rt_allocation_owner_identity_v1() == 0;
    let tuple = rt_tuple_new(2);
    rt_tuple_set(tuple, 0, c);
    rt_tuple_set(tuple, 1, r);
    TERMINAL_SIZE_CACHED.with(|slot| slot.set(if permanent { tuple.to_raw() } else { 0 }));
    tuple
}

thread_local! {
    static TERMINAL_SIZE_CACHED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[no_mangle]
pub extern "C" fn rt_terminal_get_size() -> RuntimeValue {
    rt_term_get_size()
}

// Saved termios state for stdin (fd 0), captured by rt_terminal_enable_raw_mode
// and restored by rt_terminal_disable_raw_mode. Previously these two externs
// were no-op stubs that always returned true without touching the terminal at
// all, so callers (e.g. the office Calc TUI) never actually left canonical
// mode: input stayed line-buffered/echoed even though byte-at-a-time reads
// via rt_stdin_read_byte worked fine. See
// doc/08_tracking/bug/raw_mode_extern_registry_2026-07-03.md.
#[cfg(unix)]
static SAVED_TERMIOS: std::sync::OnceLock<std::sync::Mutex<Option<nix::sys::termios::Termios>>> =
    std::sync::OnceLock::new();

#[cfg(unix)]
extern "C" fn restore_terminal_at_exit() {
    use nix::sys::termios::{tcsetattr, SetArg};
    use std::os::fd::BorrowedFd;
    let fd = unsafe { BorrowedFd::borrow_raw(0) };
    let slot = SAVED_TERMIOS.get_or_init(|| std::sync::Mutex::new(None));
    if let Ok(mut guard) = slot.lock() {
        if let Some(orig) = guard.take() {
            let _ = tcsetattr(fd, SetArg::TCSANOW, &orig);
        }
    }
}

#[no_mangle]
pub extern "C" fn rt_terminal_enable_raw_mode() -> bool {
    #[cfg(unix)]
    {
        use nix::sys::termios::{cfmakeraw, tcgetattr, tcsetattr, SetArg};
        use std::os::fd::BorrowedFd;
        let fd = unsafe { BorrowedFd::borrow_raw(0) };
        let orig = match tcgetattr(fd) {
            Ok(t) => t,
            Err(_) => return false,
        };
        let mut raw = orig.clone();
        cfmakeraw(&mut raw);
        if tcsetattr(fd, SetArg::TCSANOW, &raw).is_err() {
            return false;
        }
        let slot = SAVED_TERMIOS.get_or_init(|| std::sync::Mutex::new(None));
        if let Ok(mut guard) = slot.lock() {
            *guard = Some(orig);
        }
        static INSTALL_EXIT_RESTORE: std::sync::Once = std::sync::Once::new();
        INSTALL_EXIT_RESTORE.call_once(|| unsafe {
            libc::atexit(restore_terminal_at_exit);
        });
        true
    }
    #[cfg(not(unix))]
    {
        true
    }
}

#[no_mangle]
pub extern "C" fn rt_terminal_is_tty() -> bool {
    use std::io::IsTerminal;
    std::io::stdin().is_terminal()
}

#[no_mangle]
pub extern "C" fn rt_terminal_stdout_is_tty() -> bool {
    use std::io::IsTerminal;
    std::io::stdout().is_terminal()
}

#[no_mangle]
pub extern "C" fn rt_terminal_disable_raw_mode() -> bool {
    #[cfg(unix)]
    {
        use nix::sys::termios::{tcsetattr, SetArg};
        use std::os::fd::BorrowedFd;
        let fd = unsafe { BorrowedFd::borrow_raw(0) };
        let slot = SAVED_TERMIOS.get_or_init(|| std::sync::Mutex::new(None));
        let saved = match slot.lock() {
            Ok(mut guard) => guard.take(),
            Err(_) => None,
        };
        match saved {
            Some(orig) => tcsetattr(fd, SetArg::TCSANOW, &orig).is_ok(),
            None => true,
        }
    }
    #[cfg(not(unix))]
    {
        true
    }
}

#[no_mangle]
pub extern "C" fn rt_stdin_read_byte() -> i64 {
    use std::io::Read;
    let mut byte = [0u8; 1];
    match std::io::stdin().read(&mut byte) {
        Ok(1) => byte[0] as i64,
        _ => -1,
    }
}

#[cfg(unix)]
fn fill_terminal_size(cols: &mut i32, rows: &mut i32) {
    let mut ws = libc::winsize {
        ws_row: 0,
        ws_col: 0,
        ws_xpixel: 0,
        ws_ypixel: 0,
    };
    let rc = unsafe { libc::ioctl(libc::STDOUT_FILENO, libc::TIOCGWINSZ, &mut ws) };
    if rc == 0 && ws.ws_col > 0 && ws.ws_row > 0 {
        *cols = ws.ws_col as i32;
        *rows = ws.ws_row as i32;
    }
}

#[cfg(not(unix))]
fn fill_terminal_size(_cols: &mut i32, _rows: &mut i32) {}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::collections::{rt_array_new, rt_array_push, rt_string_data, rt_string_len, rt_tuple_get};
    // windows_rt_process_run_cannot_exec_shebang_script_fixtures_2026-09-02:
    // CreateProcess only launches PE images, so a `#!` script must be
    // re-routed through its interpreter on Windows.
    #[test]
    fn shebang_argv_parses_plain_interpreter() {
        assert_eq!(shebang_interpreter_argv("#!/bin/sh"), Some(vec!["/bin/sh".to_string()]));
        assert_eq!(shebang_interpreter_argv("#! /bin/bash -e\r"), Some(vec!["/bin/bash".to_string(), "-e".to_string()]));
    }

    #[test]
    fn shebang_argv_collapses_env_indirection() {
        assert_eq!(shebang_interpreter_argv("#!/usr/bin/env sh"), Some(vec!["sh".to_string()]));
        assert_eq!(shebang_interpreter_argv("#!/usr/bin/env -S bash -eu"), Some(vec!["bash".to_string(), "-eu".to_string()]));
        assert_eq!(shebang_interpreter_argv("#!/bin/env python3"), Some(vec!["python3".to_string()]));
    }

    #[test]
    fn shebang_argv_rejects_non_shebang_lines() {
        assert_eq!(shebang_interpreter_argv("echo hi"), None);
        assert_eq!(shebang_interpreter_argv("#!"), None);
        assert_eq!(shebang_interpreter_argv("#!   "), None);
        assert_eq!(shebang_interpreter_argv("#!/usr/bin/env"), None);
        assert_eq!(shebang_interpreter_argv("MZ\u{90}"), None);
    }

    #[cfg(windows)]
    #[test]
    fn windows_shebang_script_runs_through_interpreter() {
        let dir = std::env::temp_dir().join(format!("spl_shebang_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for (name, line) in [("plain.shs", "#!/bin/sh"), ("env.shs", "#!/usr/bin/env sh")] {
            let script = dir.join(name);
            std::fs::write(&script, format!("{}\necho shebang-ok \"$1\"\nexit 7\n", line)).unwrap();
            let out = script_command(script.to_str().unwrap()).arg("arg1").output().unwrap();
            assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "shebang-ok arg1", "{}", name);
            assert_eq!(out.status.code(), Some(7), "{}", name);
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(windows)]
    #[test]
    fn windows_pe_and_bare_names_are_not_rerouted() {
        let out = script_command("cmd").args(["/c", "echo pe-ok"]).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "pe-ok");
        let out = script_command("/bin/sh").args(["-c", "echo sh-ok"]).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "sh-ok");
    }


    #[cfg(unix)]
    #[test]
    fn spawned_child_publication_failure_reaps_child_and_returns_error() {
        let registry = Mutex::new(HashMap::new());
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _guard = registry.lock().unwrap();
            panic!("poison process registry");
        }));
        let child = std::process::Command::new("/bin/sh")
            .args(["-c", "sleep 30"])
            .spawn()
            .expect("spawn sabotage child");
        let pid = child.id() as libc::pid_t;

        assert_eq!(publish_spawned_child(&registry, child), -1);
        assert_eq!(
            unsafe { libc::kill(pid, 0) },
            -1,
            "child must be reaped before failure is returned"
        );
    }

    #[test]
    fn async_spawn_rejects_non_text_arguments() {
        unsafe {
            let args = rt_array_new(1);
            rt_array_push(args, RuntimeValue::from_int(7));
            let command = if cfg!(windows) { "cmd.exe" } else { "/bin/true" };
            assert_eq!(rt_process_spawn_async(command.as_ptr(), command.len() as u64, args), -1);
        }
    }

    #[test]
    fn async_spawn_value_rejects_invalid_values() {
        unsafe {
            let args = rt_array_new(0);
            let name: &[u8] = if cfg!(windows) { b"cmd.exe" } else { b"/bin/true" };
            let command = rt_string_new(name.as_ptr(), name.len() as u64);
            assert_eq!(rt_process_spawn_async_value(RuntimeValue::NIL, args), -1);
            assert_eq!(rt_process_spawn_async_value(args, args), -1);
            assert_eq!(rt_process_spawn_async_value(command, command), -1);
            rt_array_push(args, RuntimeValue::from_int(7));
            assert_eq!(rt_process_spawn_async_value(command, args), -1);
        }
    }

    // Helper to create string pointer for SFFI
    fn str_to_ptr(s: &str) -> (*const u8, u64) {
        (s.as_ptr(), s.len() as u64)
    }

    // Helper to extract string from RuntimeValue
    unsafe fn extract_string_test(val: RuntimeValue) -> String {
        if val.is_nil() {
            return String::new();
        }
        let len = rt_string_len(val);
        let ptr = rt_string_data(val);
        let slice = std::slice::from_raw_parts(ptr, len as usize);
        String::from_utf8_lossy(slice).to_string()
    }

    unsafe fn runtime_string_is_utf8(val: RuntimeValue) -> bool {
        let len = rt_string_len(val);
        let ptr = rt_string_data(val);
        std::str::from_utf8(std::slice::from_raw_parts(ptr, len as usize)).is_ok()
    }

    unsafe fn runtime_args(args: &[&str]) -> RuntimeValue {
        let array = rt_array_new(args.len() as u64);
        for arg in args {
            let value = rt_string_new(arg.as_ptr(), arg.len() as u64);
            assert!(rt_array_push(array, value));
        }
        array
    }

    #[test]
    fn test_coverage_probes() {
        // Coverage probes are stubs and should not panic
        rt_decision_probe(1, true);
        rt_condition_probe(1, 0, false);
        rt_path_probe(1, 0);
    }

    #[test]
    fn test_process_run_timeout_drains_large_stderr() {
        unsafe {
            let cmd = "/bin/sh";
            let args = runtime_args(&["-c", "python3 - <<'PY'\nimport sys\nsys.stderr.write('x' * 200000)\nPY"]);
            let result = rt_process_run_timeout(cmd.as_ptr(), cmd.len() as u64, args, 5_000);
            let stderr = extract_string_test(rt_tuple_get(result, 1));
            let exit_code = rt_tuple_get(result, 2).as_int();

            assert_eq!(exit_code, 0);
            assert!(stderr.len() >= 200000);
            assert_ne!(stderr, "TIMEOUT");
        }
    }

    #[test]
    fn test_process_run_bounded_retains_head_and_tail() {
        unsafe {
            let cmd = "/bin/sh";
            let args = runtime_args(&[
                "-c",
                "python3 - <<'PY'\nimport sys\nsys.stdout.write('HEAD' + 'x' * 200000 + 'TAIL')\nsys.stderr.write('ERRHEAD' + 'y' * 200000 + 'ERRTAIL')\nPY",
            ]);
            let result = rt_process_run_bounded(cmd.as_ptr(), cmd.len() as u64, args, 5_000, 1024);
            let stdout = extract_string_test(rt_tuple_get(result, 0));
            let stderr = extract_string_test(rt_tuple_get(result, 1));

            assert_eq!(rt_tuple_get(result, 2).as_int(), 0);
            assert!(stdout.starts_with("HEAD"));
            assert!(stdout.ends_with("TAIL"));
            assert!(stdout.contains("[output truncated: 198984 bytes omitted]"));
            assert!(stderr.starts_with("ERRHEAD"));
            assert!(stderr.ends_with("ERRTAIL"));
            assert!(stderr.contains("[output truncated: 198990 bytes omitted]"));
        }
    }

    /// The wait loop must not add a fixed poll quantum to a child that has
    /// already exited: the reader threads start inside the loop, so the first
    /// poll always misses and the old loop always slept a full 10 ms.
    /// doc/08_tracking/bug/process_run_bounded_spawn_overhead_2026-11-27.md
    #[test]
    fn bounded_wait_adds_no_fixed_poll_quantum() {
        let mut samples = Vec::new();
        for _ in 0..9 {
            #[cfg(unix)]
            let mut cmd = std::process::Command::new("true");
            #[cfg(windows)]
            let mut cmd = {
                let mut c = std::process::Command::new("cmd");
                c.args(["/c", "exit", "0"]);
                c
            };
            let child = cmd
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .unwrap();
            // Let it exit, so only the wait loop's own latency is timed.
            std::thread::sleep(std::time::Duration::from_millis(300));
            let t0 = std::time::Instant::now();
            let (_, _, code, timed_out) = finish_child_output_bounded_mode(
                child,
                10_000,
                4096,
                false,
                #[cfg(windows)]
                None,
            )
            .unwrap();
            samples.push(t0.elapsed());
            assert_eq!((code, timed_out), (0, false));
        }
        samples.sort();
        let median = samples[samples.len() / 2];
        eprintln!("[perf] bounded wait latency median={median:?} all={samples:?}");
        // The fixed-quantum loop can never finish under 10 ms (measured min
        // 10.4 ms), so ONE fast sample proves the quantum is gone; using the
        // minimum keeps the check stable on an oversubscribed host.
        assert!(samples[0] < std::time::Duration::from_millis(9), "min {:?} all={samples:?}", samples[0]);
    }

    #[test]
    fn test_process_run_bounded_minus_one_is_unlimited() {
        unsafe {
            let (cmd, args) = if cfg!(windows) {
                ("cmd", runtime_args(&["/c", "echo hi& exit 3"]))
            } else {
                ("/bin/sh", runtime_args(&["-c", "echo hi; exit 3"]))
            };
            let result = rt_process_run_bounded(cmd.as_ptr(), cmd.len() as u64, args, 0, -1);

            assert_eq!(rt_tuple_get(result, 2).as_int(), 3);
            assert!(extract_string_test(rt_tuple_get(result, 0)).starts_with("hi"));
        }
    }

    #[cfg(unix)]
    #[test]
    fn test_process_run_bounded_timeout_kills_pipe_holding_descendant() {
        unsafe {
            let cmd = "/bin/sh";
            let args = runtime_args(&[
                "-c",
                "python3 - <<'PY'\nimport sys\nsys.stdout.write('OUTHEAD' + 'x' * 200000 + 'OUTTAIL')\nsys.stderr.write('ERRHEAD' + 'y' * 200000 + 'ERRTAIL')\nPY\nsleep 30 &",
            ]);
            let started = std::time::Instant::now();
            let result = rt_process_run_bounded(cmd.as_ptr(), cmd.len() as u64, args, 100, 1024);

            assert_eq!(rt_tuple_get(result, 2).as_int(), -1);
            let stdout = extract_string_test(rt_tuple_get(result, 0));
            let stderr = extract_string_test(rt_tuple_get(result, 1));
            assert!(stdout.starts_with("OUTHEAD"));
            assert!(stdout.contains("[output truncated:"));
            assert!(stdout.ends_with("OUTTAIL"));
            assert!(stderr.starts_with("ERRHEAD"));
            assert!(stderr.contains("[output truncated:"));
            assert!(stderr.contains("ERRTAIL"));
            assert!(stderr.ends_with("TIMEOUT\n"));
            assert!(started.elapsed() < std::time::Duration::from_secs(3));
        }
    }

    #[cfg(unix)]
    #[test]
    fn test_process_run_bounded_timeout_preserves_stream_received_early() {
        unsafe {
            let cmd = "/bin/sh";
            let args = runtime_args(&[
                "-c",
                "python3 - <<'PY'\nimport sys\nsys.stdout.write('a' * 511 + 'é' + 'x' * 2000 + 'TAIL')\nPY\nexec 1>&-; python3 -c 'import os,time; os.setsid(); time.sleep(2)' &",
            ]);
            let started = std::time::Instant::now();
            let result = rt_process_run_bounded(cmd.as_ptr(), cmd.len() as u64, args, 500, 1024);

            assert_eq!(rt_tuple_get(result, 2).as_int(), -1);
            let stdout_value = rt_tuple_get(result, 0);
            let stdout = extract_string_test(stdout_value);
            assert!(runtime_string_is_utf8(stdout_value));
            assert!(stdout.contains('\u{fffd}'));
            assert!(stdout.ends_with("TAIL"));
            assert!(extract_string_test(rt_tuple_get(result, 1)).ends_with("TIMEOUT\n"));
            assert!(started.elapsed() < std::time::Duration::from_millis(1500));
        }
    }

    /// Shell + argv that print `hi` and exit 0 on every seed host.
    fn echo_hi_command() -> (&'static str, Vec<&'static str>) {
        if cfg!(windows) {
            ("cmd", vec!["/c", "echo hi"])
        } else {
            ("/bin/sh", vec!["-c", "echo hi"])
        }
    }

    #[test]
    fn unbounded_tuple_facade_preserves_both_streams_and_raw_status() {
        let (cmd, args) = if cfg!(windows) {
            ("cmd.exe", vec!["/d", "/c", "(echo capture-out)&(echo capture-err 1>&2)&exit /b 7"])
        } else {
            ("/bin/sh", vec!["-c", "printf capture-out; printf capture-err >&2; exit 7"])
        };
        unsafe {
            let block = rt_process_run_tuple(cmd.as_ptr(), cmd.len() as u64, runtime_args(&args));
            assert!(!block.is_null());
            let stdout = extract_string_test(RuntimeValue::from_raw(*block as u64));
            let stderr = extract_string_test(RuntimeValue::from_raw(*block.add(1) as u64));
            let status = *block.add(2);
            crate::value::sffi::memory::rt_free(block as *mut u8);
            assert!(stdout.contains("capture-out"), "stdout={stdout:?}");
            assert!(stderr.contains("capture-err"), "stderr={stderr:?}");
            assert_eq!(status, 7, "status must be an untagged signed word");
        }
    }

    #[test]
    fn unbounded_tuple_facade_preserves_empty_output_and_spawn_failure() {
        let (cmd, args) = if cfg!(windows) {
            ("cmd.exe", vec!["/d", "/c", "exit /b 0"])
        } else {
            ("/bin/sh", vec!["-c", ":"])
        };
        unsafe {
            let block = rt_process_run_tuple(cmd.as_ptr(), cmd.len() as u64, runtime_args(&args));
            assert!(!block.is_null());
            let stdout = extract_string_test(RuntimeValue::from_raw(*block as u64));
            let stderr = extract_string_test(RuntimeValue::from_raw(*block.add(1) as u64));
            let status = *block.add(2);
            crate::value::sffi::memory::rt_free(block as *mut u8);
            assert_eq!((stdout.as_str(), stderr.as_str(), status), ("", "", 0));

            let missing = "__simple_missing_process_capture_command_20261106__";
            let block = rt_process_run_tuple(missing.as_ptr(), missing.len() as u64, runtime_args(&[]));
            assert!(!block.is_null());
            let status = *block.add(2);
            crate::value::sffi::memory::rt_free(block as *mut u8);
            assert_eq!(status, -1);
        }
    }

    #[test]
    fn unbounded_tuple_block_release_removes_transient_scope_entry() {
        extern "C" {
            fn rt_transient_raw_scope_begin() -> i32;
            fn rt_transient_raw_scope_end() -> i32;
            fn rt_transient_raw_words(value: i64, words: *mut *const usize, canonical_ptr: *mut usize) -> i64;
        }
        // Run this owner-scope test with --test-threads=1. It owns its scope
        // and must never end a scope belonging to a caller.
        assert_eq!(unsafe { rt_transient_raw_scope_begin() }, 1);
        let (cmd, args) = echo_hi_command();
        unsafe {
            let block = rt_process_run_tuple(cmd.as_ptr(), cmd.len() as u64, runtime_args(&args));
            if block.is_null() {
                assert_eq!(rt_transient_raw_scope_end(), 1);
                panic!("capture allocation returned no block");
            }
            let scoped_words_before = rt_transient_raw_words(block as i64, std::ptr::null_mut(), std::ptr::null_mut());
            let stdout = RuntimeValue::from_raw(*block as u64);
            crate::value::sffi::memory::rt_free(block as *mut u8);
            let scoped_words_after = rt_transient_raw_words(block as i64, std::ptr::null_mut(), std::ptr::null_mut());
            let ended = rt_transient_raw_scope_end();
            assert_eq!(scoped_words_before, 3, "live raw result block has exactly three words");
            assert_eq!(scoped_words_after, -1, "scope teardown must have no stale block entry to free");
            assert_eq!(ended, 1, "scope exit must not free the released block again");
            assert!(extract_string_test(stdout).starts_with("hi"), "raw block release must not free payload strings");
        }
    }

    /// Rust twin of C fix #5342 (`rt_process_result_to_tuple` frees its owner
    /// array): the raw-block facade must release the owner tuple it copies out
    /// of. Checked directly (the tuple is unregistered once the block exists)
    /// and, under the crate's single-threaded test default, as a plateau of the
    /// process-wide live `Tuple` count over N spawns (pre-fix: exactly +N).
    #[test]
    fn bounded_tuple_facade_frees_owner_tuple_per_spawn() {
        use crate::value::collections::rt_tuple_len;
        use crate::value::heap::rt_heap_live_count_by_kind;
        let tuple_kind = HeapObjectType::Tuple as i64;
        let (cmd, args) = echo_hi_command();

        // Direct: the owner tuple is live before the copy and released after it.
        unsafe {
            let owner = rt_process_run_bounded(cmd.as_ptr(), cmd.len() as u64, runtime_args(&args), 10_000, -1);
            assert_eq!(rt_tuple_len(owner), 3);
            let stdout = rt_tuple_get(owner, 0);
            let block = process_result_block(owner);
            assert!(!block.is_null());
            assert_eq!(rt_tuple_len(owner), -1, "owner tuple still registered after the block copy");
            assert_eq!(RuntimeValue::from_raw(*block as u64), stdout);
            assert_eq!(*block.add(2), 0);
            assert!(extract_string_test(stdout).starts_with("hi"));
            crate::value::sffi::memory::rt_free(block as *mut u8);
        }

        // Plateau: only meaningful when no other test moves the global counter
        // concurrently (src/compiler_rust/.cargo/config.toml sets RUST_TEST_THREADS=1).
        if std::env::var("RUST_TEST_THREADS").ok().as_deref() != Some("1") {
            eprintln!("skipping live-tuple plateau: tests are not single-threaded");
            return;
        }
        let iterations = 200_i64;
        let before = rt_heap_live_count_by_kind(tuple_kind);
        for _ in 0..iterations {
            unsafe {
                let args = runtime_args(&args);
                let block = rt_process_run_bounded_tuple(cmd.as_ptr(), cmd.len() as u64, args, 10_000, -1);
                assert!(!block.is_null());
                assert_eq!(*block.add(2), 0);
                crate::value::sffi::memory::rt_free(block as *mut u8);
            }
        }
        let delta = rt_heap_live_count_by_kind(tuple_kind) - before;
        assert!(delta < iterations / 2, "owner tuples leaked across {iterations} spawns: live Tuple delta {delta}");
    }

    /// The raw word blocks are the C twins' `rt_alloc` blocks: the tracked
    /// allocator must own them (a transient raw scope sees their words), so
    /// that a scope end reclaims them exactly as it reclaims the C ones.
    #[test]
    fn cpuid_tuple_block_is_owned_by_the_tracked_allocator() {
        extern "C" {
            fn rt_transient_raw_scope_begin() -> i32;
            fn rt_transient_raw_scope_end() -> i32;
            fn rt_transient_raw_words(value: i64, words: *mut *const usize, canonical_ptr: *mut usize) -> i64;
        }
        // The raw scope is process-global (safe under the crate's default
        // RUST_TEST_THREADS=1); another test may still briefly hold it.
        let scope_deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        while unsafe { rt_transient_raw_scope_begin() } == 0 {
            assert!(std::time::Instant::now() < scope_deadline, "transient raw scope stayed busy");
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
        let block = rt_cpuid_tuple_block(0, 0);
        let words = unsafe { rt_transient_raw_words(block as i64, std::ptr::null_mut(), std::ptr::null_mut()) };
        let regs: Vec<i64> = if block.is_null() {
            Vec::new()
        } else {
            unsafe { std::slice::from_raw_parts(block, 4).to_vec() }
        };
        if !block.is_null() {
            // Our block: free it here so the scope end does not free it again.
            crate::value::sffi::memory::rt_free(block as *mut u8);
        }
        assert_eq!(unsafe { rt_transient_raw_scope_end() }, 1);

        assert!(!block.is_null());
        assert_eq!(words, 4, "cpuid block is not an rt_alloc allocation (word count {words})");
        let tuple = rt_cpuid_tuple(0, 0);
        let expected: Vec<i64> = (0..4).map(|index| rt_tuple_get(tuple, index).as_int()).collect();
        assert_eq!(regs, expected);
    }

    /// Timeout cleanup must take the whole tree, not only the shell leader
    /// (`sh -c 'sleep 30 &'` leaves the sleep behind when only sh is killed).
    #[cfg(unix)]
    #[test]
    fn process_run_timeout_kills_the_detached_grandchild() {
        let pid_file = std::env::temp_dir().join(format!(
            "simple-rt-timeout-grandchild-{}-{}.pid",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0)
        ));
        let script = format!("sleep 30 & echo $! > '{}'; wait", pid_file.display());
        let cmd = "/bin/sh";
        let result = unsafe {
            let args = runtime_args(&["-c", &script]);
            rt_process_run_timeout(cmd.as_ptr(), cmd.len() as u64, args, 1_000)
        };
        let (stdout, stderr, status) = unsafe {
            (
                extract_string_test(rt_tuple_get(result, 0)),
                extract_string_test(rt_tuple_get(result, 1)),
                rt_tuple_get(result, 2).as_int(),
            )
        };
        let grandchild: i32 = std::fs::read_to_string(&pid_file)
            .ok()
            .and_then(|text| text.trim().parse().ok())
            .expect("grandchild pid file");
        let _ = std::fs::remove_file(&pid_file);

        // Poll: the orphaned sleep is reaped by init shortly after SIGKILL.
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(3);
        let mut alive = true;
        while alive && std::time::Instant::now() < deadline {
            alive = unsafe { libc::kill(grandchild, 0) } == 0;
            if alive {
                std::thread::sleep(std::time::Duration::from_millis(20));
            }
        }
        if alive {
            // Never leave a 30 s sleep behind on a failing run.
            unsafe { libc::kill(grandchild, libc::SIGKILL) };
        }
        assert_eq!((stdout.as_str(), stderr.as_str(), status), ("", "TIMEOUT", -1));
        assert!(!alive, "grandchild sleep {grandchild} survived the timeout");
    }

    /// Unix limits are real rlimits; the fd limit is the cheapest to observe.
    #[cfg(unix)]
    #[test]
    fn process_run_with_limits_applies_the_fd_limit() {
        let cmd = "/bin/sh";
        let result = unsafe {
            let args = runtime_args(&["-c", "ulimit -n"]);
            rt_process_run_with_limits(cmd.as_ptr(), cmd.len() as u64, args, 10_000, 0, 0, 64, 0)
        };
        let stdout = unsafe { extract_string_test(rt_tuple_get(result, 0)) };
        assert_eq!(unsafe { rt_tuple_get(result, 2).as_int() }, 0);
        assert_eq!(stdout.trim(), "64");
    }

    /// A host without rlimits must refuse a requested limit, never run the
    /// child unlimited and report success.
    #[cfg(not(unix))]
    #[test]
    fn process_run_with_limits_refuses_limits_on_hosts_without_rlimit() {
        let (cmd, args) = echo_hi_command();
        let result = unsafe {
            let args = runtime_args(&args);
            rt_process_run_with_limits(cmd.as_ptr(), cmd.len() as u64, args, 10_000, 1 << 20, 0, 0, 0)
        };
        let stderr = unsafe { extract_string_test(rt_tuple_get(result, 1)) };
        assert_eq!(unsafe { rt_tuple_get(result, 2).as_int() }, -1);
        assert!(stderr.contains("not supported on this host"), "{stderr}");
        assert!(stderr.contains("memory_bytes"), "{stderr}");
    }

    #[cfg(unix)]
    #[test]
    fn test_process_kill_reaps_child() {
        let child = std::process::Command::new("sleep").arg("30").spawn().unwrap();
        let pid = child.id() as i64;
        SPAWNED_CHILDREN.lock().unwrap().insert(pid, child);

        assert!(rt_process_kill(pid));

        let mut status = 0;
        let result = unsafe { libc::waitpid(pid as libc::pid_t, &mut status, libc::WNOHANG) };
        assert_eq!(result, -1);
        assert_eq!(std::io::Error::last_os_error().raw_os_error(), Some(libc::ECHILD));
    }

    #[test]
    fn test_process_exists_checks_os_processes_and_rejects_invalid_pids() {
        assert!(rt_process_exists(std::process::id() as i64));
        assert!(!rt_process_exists(0));
        assert!(!rt_process_exists(-1));
    }

    // rt_process_is_running_lane_drift_non_child_pid_2026-11-26: a pid this
    // process did not spawn is answered by the OS, as the interpreter and the
    // C runtime do.
    #[test]
    fn test_process_is_running_probes_os_for_untracked_pid() {
        assert!(rt_process_is_running(std::process::id() as i64));
        assert!(!rt_process_is_running(0));
        assert!(!rt_process_is_running(-1));
        assert!(!rt_process_is_running(999_999_999));
    }

    #[cfg(unix)]
    #[test]
    fn test_process_wait_timeout_keeps_child_tracked_until_killed() {
        unsafe {
            let cmd = "/bin/sh";
            let args = runtime_args(&["-c", "sleep 30"]);
            let pid = rt_process_spawn_async(cmd.as_ptr(), cmd.len() as u64, args);
            assert!(pid > 0);
            assert_eq!(rt_process_wait(pid, 10), -2);
            assert!(rt_process_is_running(pid));
            assert!(rt_process_kill(pid));
            assert!(!rt_process_is_running(pid));
        }
    }

    /// rt_env_get_raw (sffi_minimal raw tier) forwards to rt_env_get.
    #[test]
    fn test_env_get_raw_matches_env_get() {
        unsafe {
            let (name_ptr, name_len) = str_to_ptr("TEST_VAR_SIMPLE_RAW_TWIN");
            let (value_ptr, value_len) = str_to_ptr("raw_twin_value");
            assert!(rt_env_set(name_ptr, name_len, value_ptr, value_len));
            let raw = rt_env_get_raw(name_ptr, name_len);
            let typed = rt_env_get(name_ptr, name_len);
            assert!(!raw.is_nil());
            assert_eq!(rt_string_len(raw), rt_string_len(typed));
            let (missing_ptr, missing_len) = str_to_ptr("TEST_VAR_SIMPLE_RAW_TWIN_MISSING");
            assert!(rt_env_get_raw(missing_ptr, missing_len).is_nil());
        }
    }

    #[test]
    fn test_env_get_set() {
        unsafe {
            // Set environment variable
            let (name_ptr, name_len) = str_to_ptr("TEST_VAR_SIMPLE");
            let (value_ptr, value_len) = str_to_ptr("test_value_123");

            assert!(rt_env_set(name_ptr, name_len, value_ptr, value_len));

            // Get environment variable
            let result = rt_env_get(name_ptr, name_len);
            assert!(!result.is_nil());

            let value = extract_string_test(result);
            assert_eq!(value, "test_value_123");

            // Clean up
            std::env::remove_var("TEST_VAR_SIMPLE");
        }
    }

    #[test]
    fn env_set_rejects_invalid_input_without_panicking() {
        unsafe {
            let value = b"ok";
            for name in ["", "TEST=INVALID", "TEST\0INVALID"] {
                let (name_ptr, name_len) = str_to_ptr(name);
                assert!(!rt_env_set(name_ptr, name_len, value.as_ptr(), value.len() as u64));
            }

            let (name_ptr, name_len) = str_to_ptr("TEST_ENV_NUL_SIMPLE");
            let invalid_value = b"\0";
            assert!(!rt_env_set(
                name_ptr,
                name_len,
                invalid_value.as_ptr(),
                invalid_value.len() as u64
            ));
        }
    }

    #[test]
    fn test_env_get_nonexistent() {
        unsafe {
            let (ptr, len) = str_to_ptr("NONEXISTENT_VAR_XYZ_123");
            let result = rt_env_get(ptr, len);
            assert!(result.is_nil());
        }
    }

    #[test]
    fn lexer_source_slice_is_owned_bounded_and_replaceable() {
        unsafe {
            let source = "aéz";
            assert!(rt_lexer_source_set(source.as_ptr(), source.len() as u64));
            let saved = rt_lexer_source_slice(1, 2);
            assert_eq!(extract_string_test(saved), "é");
            assert!(rt_lexer_source_slice(-1, 1).is_nil());
            assert_eq!(extract_string_test(rt_lexer_source_slice(2, 3)), "z");
            assert!(rt_lexer_source_slice(3, 2).is_nil());
            assert!(rt_lexer_source_slice(0, 99).is_nil());

            let replacement = "new";
            assert!(rt_lexer_source_set(replacement.as_ptr(), replacement.len() as u64));
            assert_eq!(extract_string_test(saved), "é");
            assert_eq!(extract_string_test(rt_lexer_source_slice(0, 3)), "new");

            assert!(rt_lexer_source_set("".as_ptr(), 0));
            assert_eq!(extract_string_test(rt_lexer_source_slice(0, 0)), "");
        }
    }

    #[test]
    fn test_env_get_i64_uses_default_for_missing_invalid_or_null() {
        unsafe {
            std::env::set_var("TEST_VAR_SIMPLE_I64", "42");
            std::env::set_var("TEST_VAR_SIMPLE_I64_BAD", "not-an-int");

            let (valid_ptr, valid_len) = str_to_ptr("TEST_VAR_SIMPLE_I64");
            let (bad_ptr, bad_len) = str_to_ptr("TEST_VAR_SIMPLE_I64_BAD");
            let (missing_ptr, missing_len) = str_to_ptr("TEST_VAR_SIMPLE_I64_MISSING");

            assert_eq!(rt_env_get_i64(valid_ptr, valid_len, 7), 42);
            assert_eq!(rt_env_get_i64(bad_ptr, bad_len, 7), 7);
            assert_eq!(rt_env_get_i64(missing_ptr, missing_len, 7), 7);
            assert_eq!(rt_env_get_i64(std::ptr::null(), 0, 7), 7);

            std::env::remove_var("TEST_VAR_SIMPLE_I64");
            std::env::remove_var("TEST_VAR_SIMPLE_I64_BAD");
        }
    }

    #[test]
    fn test_env_cwd() {
        unsafe {
            let result = rt_env_cwd();
            assert!(!result.is_nil());

            let cwd = extract_string_test(result);
            assert!(!cwd.is_empty());
            assert!(std::path::Path::new(&cwd).exists());
        }
    }

    #[test]
    fn test_process_run() {
        unsafe {
            // Run a simple command (pwd on Unix, cmd /c cd on Windows)
            #[cfg(unix)]
            let (cmd_ptr, cmd_len) = str_to_ptr("pwd");
            #[cfg(windows)]
            let (cmd_ptr, cmd_len) = str_to_ptr("cmd");

            #[cfg(unix)]
            let args = rt_array_new(0);
            #[cfg(windows)]
            let args = {
                let arr = rt_array_new(0);
                let arg1 = rt_string_new(b"/c".as_ptr(), 2);
                let arg2 = rt_string_new(b"cd".as_ptr(), 2);
                rt_array_push(arr, arg1);
                rt_array_push(arr, arg2);
                arr
            };

            let result = rt_process_run(cmd_ptr, cmd_len, args);
            assert!(!result.is_nil());

            // Check tuple structure
            let stdout = rt_tuple_get(result, 0);
            let stderr = rt_tuple_get(result, 1);
            let exit_code = rt_tuple_get(result, 2);

            // Just check that we got some output (pwd/cd returns current directory)
            let stdout_str = extract_string_test(stdout);
            assert!(!stdout_str.is_empty());

            assert!(exit_code.is_int());
            assert_eq!(exit_code.as_int(), 0);
        }
    }

    #[test]
    fn test_process_execute() {
        unsafe {
            // Execute a command that should succeed
            #[cfg(unix)]
            let (cmd_ptr, cmd_len) = str_to_ptr("true");
            #[cfg(windows)]
            let (cmd_ptr, cmd_len) = str_to_ptr("cmd");

            #[cfg(unix)]
            let args = rt_array_new(0);
            #[cfg(windows)]
            let args = {
                let arr = rt_array_new(0);
                let arg1 = rt_string_new(b"/c".as_ptr(), 2);
                let arg2 = rt_string_new(b"exit".as_ptr(), 4);
                let arg3 = rt_string_new(b"0".as_ptr(), 1);
                rt_array_push(arr, arg1);
                rt_array_push(arr, arg2);
                rt_array_push(arr, arg3);
                arr
            };

            let exit_code = rt_process_execute(cmd_ptr, cmd_len, args);
            assert_eq!(exit_code, 0);
        }
    }

    #[test]
    fn test_platform_name() {
        unsafe {
            let result = rt_platform_name();
            assert!(!result.is_nil());

            let platform = extract_string_test(result);
            assert!(!platform.is_empty());

            // Exactly the names the C runtime's rt_platform_name can emit
            // (src/runtime/runtime_native.c). "unix" is deliberately absent.
            assert!(
                matches!(
                    platform.as_str(),
                    "windows" | "macos" | "linux" | "freebsd" | "illumos" | "solaris" | "openbsd" | "netbsd" | "unknown"
                ),
                "unexpected platform name {platform:?}"
            );

            // Verify it matches the current platform
            #[cfg(target_os = "windows")]
            assert_eq!(platform, "windows");
            #[cfg(target_os = "macos")]
            assert_eq!(platform, "macos");
            #[cfg(target_os = "linux")]
            assert_eq!(platform, "linux");
            #[cfg(target_os = "freebsd")]
            assert_eq!(platform, "freebsd");
            #[cfg(target_os = "illumos")]
            assert_eq!(platform, "illumos");
            #[cfg(target_os = "solaris")]
            assert_eq!(platform, "solaris");
            #[cfg(target_os = "openbsd")]
            assert_eq!(platform, "openbsd");
            #[cfg(target_os = "netbsd")]
            assert_eq!(platform, "netbsd");
            #[cfg(not(any(
                target_os = "windows",
                target_os = "macos",
                target_os = "linux",
                target_os = "freebsd",
                target_os = "illumos",
                target_os = "solaris",
                target_os = "openbsd",
                target_os = "netbsd"
            )))]
            assert_eq!(platform, "unknown");
        }
    }

    /// Pins every row of the seed table against the C runtime's
    /// `#if` chain, independent of the host this test happens to run on.
    #[test]
    fn test_platform_name_table_matches_c_runtime() {
        for (target_os, expected) in [
            ("windows", "windows"),
            ("macos", "macos"),
            ("linux", "linux"),
            ("freebsd", "freebsd"),
            ("illumos", "illumos"),
            ("solaris", "solaris"),
            ("openbsd", "openbsd"),
            ("netbsd", "netbsd"),
            // (Android/iOS are deliberately not pinned: C sees them through
            // __linux__/__APPLE__ and Rust through their own target_os; the
            // runtime has no supported lane for either.)
            ("", "unknown"),
        ] {
            assert_eq!(platform_name_for_target_os(target_os), expected, "target_os {target_os:?}");
        }
    }

    #[test]
    fn architecture_probe_exports_match_host_or_fail_closed() {
        assert_eq!(
            rt_is_darwin_arm64(),
            cfg!(all(target_os = "macos", target_arch = "aarch64"))
        );
        assert_eq!(rt_cuda_sm_version(0), 0);
        assert_eq!(rt_getauxval(0), 0);

        #[cfg(not(target_os = "macos"))]
        assert_eq!(rt_sysctlbyname_i32(RuntimeValue::NIL), 0);
        assert_eq!(
            rt_riscv_read_vlenb() > 0,
            rt_riscv_has_v_ext() || cfg!(all(target_arch = "riscv64", target_feature = "v"))
        );
        #[cfg(not(all(target_os = "linux", target_arch = "aarch64")))]
        assert_eq!(rt_sve_read_vl_bytes(), 0);
        #[cfg(not(all(target_os = "linux", target_arch = "riscv64")))]
        assert!(!rt_riscv_has_v_ext());
        #[cfg(not(all(target_os = "linux", target_arch = "riscv64")))]
        assert_eq!(rt_riscv_hwprobe(4), 0);

        #[cfg(target_arch = "x86_64")]
        {
            // CPUID.OSXSAVE proves xgetbv is legal before exercising the export.
            let cpuid = unsafe { std::arch::x86_64::__cpuid(1) };
            if cpuid.ecx & (1 << 27) != 0 {
                assert_ne!(rt_xgetbv(0), 0);
            }
        }
        #[cfg(not(target_arch = "x86_64"))]
        assert_eq!(rt_xgetbv(0), 0);
    }

    /// The three CPU predicates are a PARTITION of the architectures the
    /// runtime is built for: exactly one answers 1 on any supported host, and
    /// the answer must agree with the `cfg!` the rest of the runtime uses.
    /// A stub that returned 0 everywhere (which is what an all-zero fallback
    /// would look like) fails the sum assertion, so this discriminates.
    #[test]
    fn test_cpu_arch_gates_partition_the_host() {
        let x86 = rt_cpu_is_x86_64();
        let arm = rt_cpu_is_aarch64();
        let riscv = rt_cpu_is_riscv64();
        for value in [x86, arm, riscv] {
            assert!(value == 0 || value == 1, "gate must be 0 or 1, got {value}");
        }
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64"))]
        assert_eq!(x86 + arm + riscv, 1, "exactly one architecture gate may be 1");

        assert_eq!(x86, i32::from(cfg!(target_arch = "x86_64")));
        assert_eq!(arm, i32::from(cfg!(target_arch = "aarch64")));
        assert_eq!(riscv, i32::from(cfg!(target_arch = "riscv64")));
    }

    /// CPUID leaf 0 returns the vendor string in ebx/edx/ecx on every x86 part
    /// ever made, so a non-zero ebx is a real oracle rather than "it returned
    /// something". Off x86 the C twin returns all-zero and so must this.
    #[test]
    fn test_rt_cpuid_matches_the_c_twin_contract() {
        #[cfg(target_arch = "x86_64")]
        {
            let vendor = rt_cpuid(0, 0);
            assert_ne!(vendor.b, 0, "CPUID.0 must report a vendor string in ebx");
            // "GenuineIntel" / "AuthenticAMD" both put ASCII letters in ebx.
            assert!(vendor.a >= 0, "max leaf is a small non-negative number");
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            let zero = rt_cpuid(0, 0);
            assert_eq!((zero.a, zero.b, zero.c, zero.d), (0, 0, 0, 0));
            let also_zero = rt_cpuid(7, 1);
            assert_eq!((also_zero.a, also_zero.b, also_zero.c, also_zero.d), (0, 0, 0, 0));
        }
    }

    #[test]
    fn test_cpuid_tuple_preserves_registers() {
        let expected = rt_cpuid(0, 0);
        let tuple = rt_cpuid_tuple(0, 0);
        assert!(!tuple.is_nil());
        for (index, register) in [expected.a, expected.b, expected.c, expected.d]
            .into_iter()
            .enumerate()
        {
            assert_eq!(rt_tuple_get(tuple, index as u64).as_int(), register as i64);
        }
    }

    #[test]
    fn test_env_vars() {
        unsafe {
            // Set a test environment variable
            let (name_ptr, name_len) = str_to_ptr("TEST_ENV_VARS_SIMPLE");
            let (value_ptr, value_len) = str_to_ptr("test_value");
            rt_env_set(name_ptr, name_len, value_ptr, value_len);

            // Get all environment variables (both functions should work the same)
            let result1 = rt_env_vars();
            let result2 = rt_env_all();
            assert!(!result1.is_nil());
            assert!(!result2.is_nil());

            // Check that it's an array
            let len = rt_array_len(result1);
            assert!(len > 0);

            // Find our test variable in the results
            let mut found = false;
            for i in 0..len {
                let tuple = rt_array_get(result1, i);
                let key = rt_tuple_get(tuple, 0);
                let value = rt_tuple_get(tuple, 1);

                let key_str = extract_string_test(key);
                if key_str == "TEST_ENV_VARS_SIMPLE" {
                    let value_str = extract_string_test(value);
                    assert_eq!(value_str, "test_value");
                    found = true;
                    break;
                }
            }

            assert!(found, "TEST_ENV_VARS_SIMPLE not found in environment variables");

            // Clean up
            std::env::remove_var("TEST_ENV_VARS_SIMPLE");
        }
    }

    #[test]
    fn test_env_exists() {
        unsafe {
            // Set a test variable
            let (name_ptr, name_len) = str_to_ptr("TEST_ENV_EXISTS_SIMPLE");
            let (value_ptr, value_len) = str_to_ptr("exists");
            rt_env_set(name_ptr, name_len, value_ptr, value_len);

            // Check it exists
            assert!(rt_env_exists(name_ptr, name_len));

            // Remove it
            assert!(rt_env_remove(name_ptr, name_len));

            // Check it no longer exists
            assert!(!rt_env_exists(name_ptr, name_len));
        }
    }

    #[test]
    fn test_env_home() {
        unsafe {
            let result = rt_env_home();
            // Should return a path (might be NIL on some systems, but usually not)
            if !result.is_nil() {
                let home = extract_string_test(result);
                assert!(!home.is_empty());
            }
        }
    }

    #[test]
    fn test_env_temp() {
        unsafe {
            let result = rt_env_temp();
            assert!(!result.is_nil());

            let temp = extract_string_test(result);
            assert!(!temp.is_empty());
            assert!(std::path::Path::new(&temp).exists());
        }
    }
}
// The sealed executable owner is currently implemented only by the admitted C
// runtime.  Keep the Rust runtime lane explicit and fail closed until it owns
// an equivalent sealed-image table and digest implementation.  On macOS and
// Linux the C runtime_process_owned.c (compiled into this crate by build.rs)
// defines the real pin -- the Darwin snapshot pin and the Linux sealed memfd --
// (and on Windows the Win32 handle pin in runtime_process_observation_v4_win32_impl.h)
// so these stubs must not exist there: on Linux they used to shadow the C
// owner and made every Stage 2 profile HIR worker pin fail.
#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
#[no_mangle]
pub unsafe extern "C" fn rt_process_pin_executable_owned(_path: *const std::ffi::c_char) -> i64 {
    -1
}

#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
#[no_mangle]
pub unsafe extern "C" fn rt_process_pin_executable_owned_value(_path: *const u8, _path_len: u64) -> i64 {
    -1
}

#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
#[no_mangle]
pub extern "C" fn rt_process_close_pinned_executable_owned(_handle: i64) -> bool {
    false
}

#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
#[no_mangle]
pub extern "C" fn rt_process_close_pinned_executable_owned_value(_handle: i64) -> i32 {
    0
}

#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
#[no_mangle]
pub extern "C" fn rt_process_acquire_pinned_executable(_handle: i64) -> i64 {
    -1
}

#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
#[no_mangle]
pub extern "C" fn rt_process_pinned_executable_sha256_value(_handle: i64) -> RuntimeValue {
    RuntimeValue::NIL
}

#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
#[no_mangle]
pub extern "C" fn rt_process_pinned_executable_producer_sha256_value(_handle: i64) -> RuntimeValue {
    RuntimeValue::NIL
}

/// The crate-exported owned pin must be the real C sealed-memfd owner on Linux
/// (doc/08_tracking/bug/profile_hir_workers_linux_pin_rejects_dynamic_elf_2026-11-12.md):
/// the Stage 2 compiler links this crate, never runtime_process.c, so a Rust
/// stub here made every profile HIR worker report "owned executable pin was
/// rejected". Pins a dynamic, root-owned system ELF through the exported ABI.
#[cfg(all(test, target_os = "linux"))]
mod linux_owned_pin_tests {
    use crate::value::collections::{rt_array_get, rt_array_len};
    use crate::value::RuntimeValue;

    #[allow(clashing_extern_declarations)]
    extern "C" {
        fn rt_process_pin_executable_owned_value(path: *const u8, path_len: u64) -> i64;
        fn rt_process_acquire_pinned_executable(handle: i64) -> i64;
        fn rt_process_pinned_executable_sha256_value(handle: i64) -> RuntimeValue;
        fn rt_process_close_pinned_executable_owned_value(handle: i64) -> i32;
    }

    fn dynamic_fixture() -> &'static str {
        ["/usr/bin/true", "/bin/true"]
            .into_iter()
            .find(|path| std::path::Path::new(path).exists())
            .expect("a system true(1) binary")
    }

    #[test]
    fn owned_pin_admits_dynamic_elf_through_crate_abi() {
        let path = dynamic_fixture();
        let expected = std::process::Command::new("sha256sum")
            .arg(path)
            .output()
            .expect("sha256sum");
        let expected = String::from_utf8(expected.stdout).unwrap();
        let expected = expected.split_whitespace().next().unwrap().to_string();
        unsafe {
            let handle = rt_process_pin_executable_owned_value(path.as_ptr(), path.len() as u64);
            assert!(handle > 0, "owned pin of dynamic ELF {path} returned {handle}");

            let fd = rt_process_acquire_pinned_executable(handle);
            assert!(fd >= 3, "acquire returned {fd}");
            let link = std::fs::read_link(format!("/proc/self/fd/{fd}")).unwrap();
            assert!(
                link.to_string_lossy().contains("simple-rthal"),
                "acquired fd is not the sealed memfd: {link:?}"
            );
            libc::close(fd as i32);

            let digest = rt_process_pinned_executable_sha256_value(handle);
            assert!(!digest.is_nil(), "pinned digest is nil");
            assert_eq!(rt_array_len(digest), 32);
            let hex: String = (0..32)
                .map(|i| format!("{:02x}", rt_array_get(digest, i).as_int()))
                .collect();
            assert_eq!(hex, expected, "pinned digest differs from sha256sum");

            assert_eq!(rt_process_close_pinned_executable_owned_value(handle), 1);
            assert!(
                rt_process_acquire_pinned_executable(handle) < 0,
                "closed pin still acquirable"
            );
        }
    }

    /// A dynamic system ELF padded to `len` bytes (padding after the last
    /// segment leaves the ELF headers valid), mode 0755, in a private temp dir.
    fn padded_dynamic_fixture(tag: &str, len: u64) -> std::path::PathBuf {
        use std::os::unix::fs::PermissionsExt;
        let dir = std::env::temp_dir().join(format!(
            "simple-pin-image-cap-{}-{}",
            tag,
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("image");
        std::fs::copy(dynamic_fixture(), &path).unwrap();
        let file = std::fs::OpenOptions::new().write(true).open(&path).unwrap();
        file.set_len(len).unwrap();
        drop(file);
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        path
    }

    /// Repro (doc/08_tracking/bug/linux_owned_pin_rejects_images_over_64mib_2026-11-20.md):
    /// a statically LLVM-linked Stage 2 compiler is ~177 MB, and a 64 MiB image
    /// cap made every profile HIR worker report "owned executable pin was
    /// rejected". Pin AND acquire must both admit an image above 64 MiB.
    #[test]
    fn owned_pin_admits_image_larger_than_64_mib() {
        let path = padded_dynamic_fixture("large", 200 * 1024 * 1024);
        let text = path.to_str().unwrap();
        unsafe {
            let handle = rt_process_pin_executable_owned_value(text.as_ptr(), text.len() as u64);
            assert!(handle > 0, "owned pin of 200 MiB dynamic ELF returned {handle}");
            let fd = rt_process_acquire_pinned_executable(handle);
            assert!(fd >= 3, "acquire of 200 MiB pinned image returned {fd}");
            libc::close(fd as i32);
            let digest = rt_process_pinned_executable_sha256_value(handle);
            assert!(!digest.is_nil(), "pinned digest of large image is nil");
            assert_eq!(rt_process_close_pinned_executable_owned_value(handle), 1);
        }
        let _ = std::fs::remove_dir_all(path.parent().unwrap());
    }

    /// Similar pattern: the image bound still exists, so an image above it is
    /// refused rather than copied into a memfd.
    #[test]
    fn owned_pin_refuses_image_above_bound() {
        let path = padded_dynamic_fixture("over", (1u64 << 30) + 1);
        let text = path.to_str().unwrap();
        unsafe {
            let handle = rt_process_pin_executable_owned_value(text.as_ptr(), text.len() as u64);
            assert!(handle <= 0, "image above the pin bound was admitted: {handle}");
        }
        let _ = std::fs::remove_dir_all(path.parent().unwrap());
    }
}

/// Rust-lane counterpart for platforms where the canonical C OwnedProcess V3
/// owner is unavailable. These functions are deliberately Rust-mangled: the C
/// owner alone exports the public ABI, avoiding duplicate linker definitions.
#[cfg(windows)]
const OWNED_PROCESS_ENOTSUP: i64 = 129;

#[cfg(not(windows))]
const OWNED_PROCESS_ENOTSUP: i64 = libc::ENOTSUP as i64;

unsafe fn owned_process_v3_unsupported_words(count: u64, error_index: u64) -> RuntimeValue {
    use crate::value::collections::{rt_array_new, rt_array_push};

    const OPAQUE_V3_VERSION: i64 = 3;
    let values = rt_array_new(count);
    for index in 0..count {
        let value = if index == 0 {
            OPAQUE_V3_VERSION
        } else if index == error_index {
            OWNED_PROCESS_ENOTSUP
        } else {
            0
        };
        if !rt_array_push(values, RuntimeValue::from_int(value)) {
            return RuntimeValue::NIL;
        }
    }
    values
}

pub unsafe fn rt_process_owned_v3_input_value(_handle: i64) -> RuntimeValue {
    owned_process_v3_unsupported_words(39, 6)
}

pub unsafe fn rt_process_owned_v3_cancel_value(_handle: i64) -> RuntimeValue {
    owned_process_v3_unsupported_words(4, 3)
}

pub unsafe fn rt_process_owned_v3_result_value(_handle: i64) -> RuntimeValue {
    owned_process_v3_unsupported_words(15, 14)
}

pub unsafe fn rt_process_owned_v3_collect_value(_handle: i64) -> RuntimeValue {
    owned_process_v3_unsupported_words(15, 14)
}

pub fn rt_process_owned_v3_release_value(_handle: i64) -> i8 {
    // A platform without an OwnedProcess V3 table owns no lease to release.
    0
}

#[cfg(windows)]
fn os_hostname_string() -> String {
    unsafe extern "system" {
        fn GetComputerNameW(lpBuffer: *mut u16, nSize: *mut u32) -> i32;
    }
    let mut buf = [0u16; 256];
    let mut len = buf.len() as u32;
    if unsafe { GetComputerNameW(buf.as_mut_ptr(), &mut len) } != 0 && len > 0 {
        let s = String::from_utf16_lossy(&buf[..len as usize]);
        if !s.is_empty() {
            return s;
        }
    }
    std::env::var("COMPUTERNAME")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "localhost".to_string())
}

#[cfg(unix)]
fn os_hostname_string() -> String {
    let mut buf = [0u8; 256];
    if unsafe { libc::gethostname(buf.as_mut_ptr() as *mut libc::c_char, buf.len()) } == 0 {
        let end = buf.iter().position(|&b| b == 0).unwrap_or(buf.len());
        if end > 0 {
            return String::from_utf8_lossy(&buf[..end]).into_owned();
        }
    }
    if let Ok(h) = std::fs::read_to_string("/etc/hostname") {
        let trimmed = h.trim();
        if !trimmed.is_empty() {
            return trimmed.to_string();
        }
    }
    std::env::var("HOSTNAME")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "localhost".to_string())
}

#[cfg(not(any(unix, windows)))]
fn os_hostname_string() -> String {
    std::env::var("HOSTNAME")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "localhost".to_string())
}

/// Return the host's configured hostname as a Simple text RuntimeValue.
#[no_mangle]
pub extern "C" fn rt_hostname() -> RuntimeValue {
    let host = os_hostname_string();
    unsafe { rt_string_new(host.as_ptr(), host.len() as u64) }
}

#[cfg(all(test, unix))]
mod process_run_limit_tests {
    use super::*;

    fn run_sh(script: &str, limit: usize) -> (String, String, i64, bool) {
        let mut cmd = std::process::Command::new("sh");
        cmd.arg("-c").arg(script);
        let child = spawn_capture_child(&mut cmd).expect("spawn sh");
        let (out, err, code, overflow) = finish_child_output_with_limit(child, limit).expect("finish");
        (
            String::from_utf8_lossy(&out).into_owned(),
            String::from_utf8_lossy(&err).into_owned(),
            code,
            overflow,
        )
    }

    #[test]
    fn process_run_output_limit_kills_and_reaps_runaway_children() {
        let (out, err, code, overflow) = run_sh("echo out; echo err >&2; exit 7", 65536);
        assert!(!overflow);
        assert_eq!(code, 7);
        assert_eq!(out, "out\n");
        assert_eq!(err, "err\n");

        let (out, err, code, overflow) = run_sh("head -c 65536 /dev/zero | tr '\\0' x", 65536);
        assert!(!overflow);
        assert_eq!(code, 0);
        assert_eq!(out.len(), 65536);
        assert!(err.is_empty());

        let (out, err, code, overflow) = run_sh("trap '' PIPE; exec yes", 65536);
        assert!(overflow);
        assert_eq!(code, -1);
        assert!(out.is_empty());
        assert_eq!(err, RT_PROCESS_RUN_OUTPUT_LIMIT_MSG);

        let (out, err, code, overflow) =
            run_sh("trap '' PIPE; while :; do printf '0123456789abcdef\\n' >&2; done", 65536);
        assert!(overflow);
        assert_eq!(code, -1);
        assert!(out.is_empty());
        assert_eq!(err, RT_PROCESS_RUN_OUTPUT_LIMIT_MSG);
    }
}
