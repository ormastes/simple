//! System operations extern functions
//!
//! Functions for accessing system-level information (command-line args, environment, etc.).

use crate::error::CompileError;
use crate::value::Value;
use std::collections::VecDeque;
use std::io::Read;
use std::process::Child;

/// Read the environment-crossing counter (diagnostic; counts
/// `rt_env_get`/`rt_env_get_i64` SFFI crossings in the runtime, gated by
/// SIMPLE_FLATBRIDGE_ENV_COUNT=1 — see
/// doc/08_tracking/bug/flat_ast_bridge_phase3_snapshot_throughput_2026-08-31).
pub fn rt_env_get_counter_read(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(
        simple_runtime::value::sffi::env_process::env_get_crossing_count() as i64,
    ))
}

/// Reset the environment-crossing counter (diagnostic; see
/// `rt_env_get_counter_read`).
pub fn rt_env_get_counter_reset(_args: &[Value]) -> Result<Value, CompileError> {
    simple_runtime::value::sffi::env_process::env_get_crossing_count_reset();
    Ok(Value::Bool(true))
}

/// Owned-process V3 exposes opaque native leases that the interpreter cannot
/// safely manufacture or project. Keep every registered entry fail-closed.
pub fn rt_process_owned_v3_adapter_unavailable(name: &str) -> Result<Value, CompileError> {
    Err(CompileError::Runtime(format!(
        "{name}: OwnedProcessV3 opaque adapter is unavailable in the interpreter; it requires the native runtime provider"
    )))
}

fn clear_simple_child_stack_env(command: &mut std::process::Command) {
    command.env_remove("_SIMPLE_STACK_SET");
}

/// Resolve a POSIX absolute interpreter path (`/bin/sh`, `/bin/bash`,
/// `/usr/bin/env`, ...) to something `std::process::Command` can actually
/// spawn on Windows. Mirror of the SFFI-lane helper in
/// `runtime/src/value/sffi/env_process.rs` (48f49e11883, 2026-08-09): on
/// Windows `Command::new("/bin/sh")` treats the leading `/` as the current
/// drive root (`C:in\sh`), and CreateProcess does not fall back to a
/// PATH search once a separator is present — spawn fails with
/// ERROR_FILE_NOT_FOUND. Bare names do PATH-search and resolve via Git
/// Bash. Only rewrites well-known POSIX interpreter paths, only on
/// Windows, and only when the literal path does not already exist.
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

#[cfg(unix)]
fn configure_timeout_child_process_group(command: &mut std::process::Command) {
    use std::os::unix::process::CommandExt;

    // Express the group through spawn attributes rather than a pre_exec hook.
    // The hook forces fork on FreeBSD, transiently duplicating a large
    // interpreter's RSS in the process-tree budget before exec. This keeps
    // the same group-leader/timeout cleanup contract and permits posix_spawn.
    command.process_group(0);
}

#[cfg(not(unix))]
fn configure_timeout_child_process_group(_command: &mut std::process::Command) {}

const OUTPUT_TRUNCATION_PREFIX: &str = "\n[output truncated: ";
const POST_TIMEOUT_DRAIN_GRACE: std::time::Duration = std::time::Duration::from_millis(100);

struct BoundedOutputReader {
    handle: std::thread::JoinHandle<()>,
    output: std::sync::mpsc::Receiver<Vec<u8>>,
}

fn read_bounded<R: Read>(mut reader: R, max_bytes: usize) -> Vec<u8> {
    let head_len = (max_bytes + 1) / 2;
    let tail_len = max_bytes - head_len;
    // Allocate only as output arrives; a hostile caller can request an enormous
    // limit and must not force that allocation before the child writes anything.
    let mut head = Vec::new();
    let mut tail: VecDeque<u8> = VecDeque::new();
    let mut total = 0usize;
    let mut chunk = [0u8; 8192];

    while let Ok(count) = reader.read(&mut chunk) {
        if count == 0 {
            break;
        }
        total = total.saturating_add(count);
        let head_count = (head_len - head.len()).min(count);
        head.extend_from_slice(&chunk[..head_count]);
        if tail_len == 0 || head_count == count {
            continue;
        }
        let rest = &chunk[head_count..count];
        let overflow = tail.len().saturating_add(rest.len()).saturating_sub(tail_len);
        tail.drain(..overflow.min(tail.len()));
        let rest_start = rest.len().saturating_sub(tail_len);
        tail.extend(&rest[rest_start..]);
        while tail.len() > tail_len {
            tail.pop_front();
        }
    }

    if total <= max_bytes {
        head.extend(tail);
        return head;
    }

    let marker = format!("{OUTPUT_TRUNCATION_PREFIX}{} bytes omitted]\n", total - max_bytes);
    head.extend_from_slice(marker.as_bytes());
    head.extend(tail);
    head
}

fn spawn_bounded_output_reader<R: Read + Send + 'static>(
    reader: Option<R>,
    max_bytes: usize,
) -> Option<BoundedOutputReader> {
    reader.map(|pipe| {
        let (sender, output) = std::sync::mpsc::channel();
        let handle = std::thread::spawn(move || {
            let _ = sender.send(read_bounded(pipe, max_bytes));
        });
        BoundedOutputReader { handle, output }
    })
}

fn receive_bounded_output(output: std::sync::mpsc::Receiver<Vec<u8>>, bounded_wait: bool) -> Vec<u8> {
    if bounded_wait {
        output.recv_timeout(POST_TIMEOUT_DRAIN_GRACE).unwrap_or_default()
    } else {
        output.recv().unwrap_or_default()
    }
}

fn finish_bounded_output_reader(reader: Option<BoundedOutputReader>, bounded_wait: bool) -> Vec<u8> {
    let Some(reader) = reader else {
        return Vec::new();
    };
    if !bounded_wait {
        let _ = reader.handle.join();
    }
    receive_bounded_output(reader.output, bounded_wait)
}

fn finish_child_output_bounded(mut child: Child, timeout_ms: i64, max_output_bytes: usize) -> (Vec<u8>, Vec<u8>, i64) {
    simple_runtime::child_peak_rss::reset();
    let stdout_reader = spawn_bounded_output_reader(child.stdout.take(), max_output_bytes);
    let stderr_reader = spawn_bounded_output_reader(child.stderr.take(), max_output_bytes);
    let deadline = std::time::Instant::now().checked_add(std::time::Duration::from_millis(timeout_ms.max(0) as u64));

    let mut timed_out = false;
    let mut aborted = false;
    let mut status = None;
    loop {
        if status.is_none() {
            match simple_runtime::child_peak_rss::reap(&mut child, true) {
                Ok(Some(exit_status)) => status = Some(exit_status),
                Ok(None) if timeout_ms <= 0 => status = simple_runtime::child_peak_rss::reap(&mut child, false).ok().flatten(),
                Ok(None) => {}
                Err(_) => {
                    aborted = true;
                    let _ = child.kill();
                    let _ = child.wait();
                    break;
                }
            }
        }
        let readers_finished = stdout_reader.as_ref().is_none_or(|reader| reader.handle.is_finished())
            && stderr_reader.as_ref().is_none_or(|reader| reader.handle.is_finished());
        if status.is_some() && readers_finished {
            break;
        }
        if timeout_ms > 0 && deadline.is_some_and(|deadline| std::time::Instant::now() >= deadline) {
            timed_out = true;
            #[cfg(unix)]
            {
                let rc = unsafe { libc::kill(-(child.id() as i32), libc::SIGKILL) };
                if rc != 0 {
                    let _ = child.kill();
                }
            }
            #[cfg(not(unix))]
            let _ = child.kill();
            if status.is_none() {
                let _ = simple_runtime::child_peak_rss::reap(&mut child, false);
            }
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }

    let bounded_drain = timed_out || aborted;
    let stdout = finish_bounded_output_reader(stdout_reader, bounded_drain);
    let mut stderr = finish_bounded_output_reader(stderr_reader, bounded_drain);
    if timed_out {
        if !stderr.is_empty() {
            stderr.push(b'\n');
        }
        stderr.extend_from_slice(b"Process timed out");
    }
    (
        stdout,
        stderr,
        if timed_out {
            -1
        } else {
            status.and_then(|status| status.code()).unwrap_or(-1) as i64
        },
    )
}

fn finish_child_output_with_timeout(mut child: Child, timeout_ms: i64) -> Result<(String, String, i64), ()> {
    simple_runtime::child_peak_rss::reset();
    let stdout_handle = child.stdout.take().map(|mut pipe| {
        std::thread::spawn(move || {
            let mut buf = String::new();
            let _ = pipe.read_to_string(&mut buf);
            buf
        })
    });
    let stderr_handle = child.stderr.take().map(|mut pipe| {
        std::thread::spawn(move || {
            let mut buf = String::new();
            let _ = pipe.read_to_string(&mut buf);
            buf
        })
    });

    let timeout = std::time::Duration::from_millis(timeout_ms as u64);
    let start = std::time::Instant::now();
    let poll_interval = std::time::Duration::from_millis(10);

    let status = loop {
        match simple_runtime::child_peak_rss::reap(&mut child, true) {
            Ok(Some(status)) => break Ok(status),
            Ok(None) => {
                if start.elapsed() >= timeout {
                    // The leader was spawned as a process-group leader
                    // (configure_timeout_child_process_group), so kill the
                    // group: a leader-only kill left `sh -c 'x &'` children
                    // running and, holding the pipe write ends, kept the
                    // reader threads below from reaching EOF.
                    #[cfg(unix)]
                    {
                        let rc = unsafe { libc::kill(-(child.id() as i32), libc::SIGKILL) };
                        if rc != 0 {
                            let _ = child.kill();
                        }
                    }
                    #[cfg(not(unix))]
                    let _ = child.kill();
                    let _ = child.wait();
                    break Err(());
                }
                std::thread::sleep(poll_interval);
            }
            Err(_) => {
                let _ = child.kill();
                let _ = simple_runtime::child_peak_rss::reap(&mut child, false);
                break Err(());
            }
        }
    };

    let stdout = stdout_handle
        .map(|handle| handle.join().unwrap_or_default())
        .unwrap_or_default();
    let stderr = stderr_handle
        .map(|handle| handle.join().unwrap_or_default())
        .unwrap_or_default();

    match status {
        Ok(exit_status) => Ok((stdout, stderr, exit_status.code().unwrap_or(-1) as i64)),
        Err(()) => {
            let stderr = if stderr.is_empty() {
                "Process timed out".to_string()
            } else {
                format!("{stderr}\nProcess timed out")
            };
            Ok((stdout, stderr, -1))
        }
    }
}
use crate::value_bridge::runtime_to_value;

use std::collections::HashMap;
use std::sync::Mutex;

lazy_static::lazy_static! {
    /// Map of spawned child processes by PID for rt_process_spawn_async/rt_process_wait
    static ref SPAWNED_PROCESSES: Mutex<HashMap<i64, std::process::Child>> = Mutex::new(HashMap::new());
}

fn publish_spawned_process(registry: &Mutex<HashMap<i64, std::process::Child>>, mut child: std::process::Child) -> i64 {
    let pid = child.id() as i64;
    match registry.lock() {
        Ok(mut processes) => {
            processes.insert(pid, child);
            pid
        }
        Err(_) => {
            // A positive PID promises that wait/kill owns this child. Reap it
            // before returning the failure sentinel if publication fails.
            let _ = child.kill();
            let _ = child.wait();
            -1
        }
    }
}
use simple_runtime::value::{
    rt_env_all as sffi_env_all, rt_env_cwd as sffi_env_cwd, rt_env_exists as sffi_env_exists,
    rt_env_get as sffi_env_get, rt_env_get_i64 as sffi_env_get_i64, rt_env_home as sffi_env_home,
    rt_lexer_source_set as sffi_lexer_source_set, rt_lexer_source_slice as sffi_lexer_source_slice,
    rt_env_remove as sffi_env_remove, rt_env_set as sffi_env_set, rt_env_temp as sffi_env_temp,
    rt_set_debug_mode as sffi_set_debug_mode, rt_set_macro_trace as sffi_set_macro_trace,
    rt_package_host_evidence as sffi_package_host_evidence,
    rt_platform_name as sffi_platform_name, rt_term_enable_ansi as sffi_term_enable_ansi,
};
use simple_runtime::value::sffi::config::{
    rt_is_debug_mode_enabled as sffi_is_debug_mode_enabled, rt_is_macro_trace_enabled as sffi_is_macro_trace_enabled,
};

/// Get command-line arguments
///
/// Callable from Simple as: `sys_get_args()`
///
/// # Arguments
/// * `args` - Evaluated arguments (none expected)
///
/// # Returns
/// * Array of strings representing command-line arguments
pub fn sys_get_args(_args: &[Value]) -> Result<Value, CompileError> {
    // Get command line arguments from runtime SFFI (unified approach)
    use crate::value_bridge::runtime_to_value;
    use simple_runtime::value::rt_get_args;

    let runtime_array = rt_get_args();
    let value = runtime_to_value(runtime_array);

    Ok(value)
}

/// Exit the process with a status code
///
/// Callable from Simple as: `sys_exit(code)`
///
/// This is identical to the `exit()` function but with `sys_` prefix
/// for consistency with other system operations.
///
/// # Arguments
/// * `args` - Evaluated arguments [optional exit_code]
///
/// # Returns
/// * Never returns - terminates the process
pub fn sys_exit(args: &[Value]) -> Result<Value, CompileError> {
    let code = args.first().map(|v| v.as_int()).transpose()?.unwrap_or(0) as i32;
    std::process::exit(code);
}

/// Set an environment variable
///
/// Callable from Simple as: `rt_env_set(key, value)`
///
/// # Arguments
/// * `args` - Evaluated arguments [key: String, value: String]
///
/// # Returns
/// * Bool indicating success
pub fn rt_env_set(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime("rt_env_set requires 2 arguments (key, value)"));
    }

    let key = match &args[0] {
        Value::Str(s) => s.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_env_set: key must be a string")),
    };
    let value = match &args[1] {
        Value::Str(s) => s.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_env_set: value must be a string")),
    };

    unsafe {
        let result = sffi_env_set(key.as_ptr(), key.len() as u64, value.as_ptr(), value.len() as u64);
        Ok(Value::Bool(result))
    }
}

/// Get an environment variable
///
/// Callable from Simple as: `rt_env_get(key)`
///
/// # Arguments
/// * `args` - Evaluated arguments [key: String]
///
/// # Returns
/// * String value of the environment variable
pub fn rt_env_get(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_env_get requires 1 argument (key)"));
    }

    let key = match &args[0] {
        Value::Str(s) => s.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_env_get: key must be a string")),
    };

    unsafe {
        let result = sffi_env_get(key.as_ptr(), key.len() as u64);
        Ok(runtime_to_value(result))
    }
}

/// `extern fn rt_env_get_raw(name_ptr: i64, name_len: i64) -> i64?`: raw-ABI
/// twin of [`rt_env_get`] for `src/compiler/70.backend/sffi_minimal.spl`.
pub fn rt_env_get_raw(args: &[Value]) -> Result<Value, CompileError> {
    let key = super::file_io::raw_ptr_len_text(args, 0, "rt_env_get_raw")?;
    rt_env_get(&[Value::text(key)])
}

pub fn rt_lexer_source_set(args: &[Value]) -> Result<Value, CompileError> {
    let Some(Value::Str(source)) = args.first() else {
        return Err(CompileError::runtime("rt_lexer_source_set requires a text source"));
    };
    Ok(Value::Bool(unsafe {
        sffi_lexer_source_set(source.as_ptr(), source.len() as u64)
    }))
}

pub fn rt_lexer_source_slice(args: &[Value]) -> Result<Value, CompileError> {
    let (Some(Value::Int(start)), Some(Value::Int(end))) = (args.first(), args.get(1)) else {
        return Err(CompileError::runtime(
            "rt_lexer_source_slice requires integer start and end",
        ));
    };
    Ok(runtime_to_value(sffi_lexer_source_slice(*start, *end)))
}

/// Get an environment variable parsed as i64.
pub fn rt_env_get_i64(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime(
            "rt_env_get_i64 requires 2 arguments (key, default)",
        ));
    }

    let key = match &args[0] {
        Value::Str(s) => s.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_env_get_i64: key must be a string")),
    };
    let default_value = args[1].as_int()?;

    unsafe {
        Ok(Value::Int(sffi_env_get_i64(
            key.as_ptr(),
            key.len() as u64,
            default_value,
        )))
    }
}

/// Get an environment variable parsed as bool.
pub fn sys_env_bool(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("sys_env_bool requires 1 argument (key)"));
    }

    let key = match &args[0] {
        Value::Str(s) => s,
        _ => return Err(CompileError::runtime("sys_env_bool: key must be a string")),
    };
    let value = std::env::var(key.as_str()).unwrap_or_default().to_ascii_lowercase();
    Ok(Value::Bool(matches!(value.as_str(), "1" | "true" | "yes" | "on")))
}

/// Check if an environment variable exists
///
/// Callable from Simple as: `rt_env_exists(key)`
///
/// # Arguments
/// * `args` - Evaluated arguments [key: String]
///
/// # Returns
/// * Bool indicating if the variable exists
pub fn rt_env_exists(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_env_exists requires 1 argument (key)"));
    }

    let key = match &args[0] {
        Value::Str(s) => s.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_env_exists: key must be a string")),
    };

    unsafe {
        let result = sffi_env_exists(key.as_ptr(), key.len() as u64);
        Ok(Value::Bool(result))
    }
}

/// Remove an environment variable
///
/// Callable from Simple as: `rt_env_remove(key)`
///
/// # Arguments
/// * `args` - Evaluated arguments [key: String]
///
/// # Returns
/// * Bool indicating success
pub fn rt_env_remove(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_env_remove requires 1 argument (key)"));
    }

    let key = match &args[0] {
        Value::Str(s) => s.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_env_remove: key must be a string")),
    };

    unsafe {
        let result = sffi_env_remove(key.as_ptr(), key.len() as u64);
        Ok(Value::Bool(result))
    }
}

/// Get all environment variables
///
/// Callable from Simple as: `rt_env_all()`
///
/// # Returns
/// * Array of (key, value) tuples
pub fn rt_env_all(args: &[Value]) -> Result<Value, CompileError> {
    if !args.is_empty() {
        return Err(CompileError::runtime("rt_env_all/rt_env_vars require no arguments"));
    }
    unsafe {
        let result = sffi_env_all();
        Ok(runtime_to_value(result))
    }
}

/// Get home directory
///
/// Callable from Simple as: `rt_env_home()`
///
/// # Returns
/// * String path to home directory
pub fn rt_env_home(_args: &[Value]) -> Result<Value, CompileError> {
    unsafe {
        let result = sffi_env_home();
        // Return raw RuntimeValue as i64 for SFFI interop
        Ok(Value::Int(result.to_raw() as i64))
    }
}

/// Get temp directory
///
/// Callable from Simple as: `rt_env_temp()`
///
/// # Returns
/// * String path to temp directory
pub fn rt_env_temp(_args: &[Value]) -> Result<Value, CompileError> {
    unsafe {
        let result = sffi_env_temp();
        // Return raw RuntimeValue as i64 for SFFI interop
        Ok(Value::Int(result.to_raw() as i64))
    }
}

/// Get current working directory
///
/// Callable from Simple as: `rt_env_cwd()`
///
/// # Returns
/// * String path to current working directory
pub fn rt_env_cwd(_args: &[Value]) -> Result<Value, CompileError> {
    unsafe {
        let result = sffi_env_cwd();
        Ok(runtime_to_value(result))
    }
}

/// Enable or disable macro trace mode
///
/// Callable from Simple as: `rt_set_macro_trace(enabled)`
///
/// # Arguments
/// * `args` - Evaluated arguments [enabled: Bool]
///
/// # Returns
/// * Nil
pub fn rt_set_macro_trace(args: &[Value]) -> Result<Value, CompileError> {
    let enabled = match args.first() {
        Some(Value::Bool(b)) => *b,
        _ => false,
    };
    sffi_set_macro_trace(enabled);
    Ok(Value::Nil)
}

/// Enable or disable debug mode
///
/// Callable from Simple as: `rt_set_debug_mode(enabled)`
///
/// # Arguments
/// * `args` - Evaluated arguments [enabled: Bool]
///
/// # Returns
/// * Nil
pub fn rt_set_debug_mode(args: &[Value]) -> Result<Value, CompileError> {
    let enabled = match args.first() {
        Some(Value::Bool(b)) => *b,
        _ => false,
    };
    sffi_set_debug_mode(enabled);
    Ok(Value::Nil)
}

/// Check if macro trace is enabled
///
/// Callable from Simple as: `rt_is_macro_trace_enabled()`
///
/// # Returns
/// * Bool - true if macro trace is enabled
pub fn rt_is_macro_trace_enabled(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Bool(sffi_is_macro_trace_enabled()))
}

/// Check if debug mode is enabled
///
/// Callable from Simple as: `rt_is_debug_mode_enabled()`
///
/// # Returns
/// * Bool - true if debug mode is enabled
pub fn rt_is_debug_mode_enabled(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Bool(sffi_is_debug_mode_enabled()))
}

pub fn rt_is_interpreter_runtime(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Bool(true))
}

/// The interpreter lane is never the seed-JIT lane.
pub fn rt_is_jit_runtime(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Bool(false))
}

/// Run a command and capture output
///
/// Callable from Simple as: `rt_process_run(cmd, args)`
///
/// Implemented directly in the interpreter (not via SFFI) to return proper
/// Value::Tuple with Value::Str elements. The SFFI path via runtime_to_value
/// converts heap objects (strings, tuples) to opaque Value::Int pointers,
/// breaking tuple destructuring in interpreted code.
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

fn finish_child_output_with_limit(mut child: Child, max_output_bytes: usize) -> (Vec<u8>, Vec<u8>, i64) {
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::mpsc::TryRecvError;
    use std::sync::Arc;
    use std::time::Duration;

    simple_runtime::child_peak_rss::reset();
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
                let _ = simple_runtime::child_peak_rss::reap(&mut child, false);
            }
            if stdout_bytes.is_none() {
                let _ = stdout.recv_timeout(Duration::from_millis(100));
            }
            if stderr_bytes.is_none() {
                let _ = stderr.recv_timeout(Duration::from_millis(100));
            }
            return (
                Vec::new(),
                RT_PROCESS_RUN_OUTPUT_LIMIT_MSG.as_bytes().to_vec(),
                -1,
            );
        }

        if status.is_none() {
            match simple_runtime::child_peak_rss::reap(&mut child, true) {
                Ok(child_status) => status = child_status,
                Err(_) => {
                    #[cfg(unix)]
                    {
                        if unsafe { libc::kill(-(child_pid as i32), libc::SIGKILL) } != 0 {
                            let _ = child.kill();
                        }
                    }
                    #[cfg(not(unix))]
                    let _ = child.kill();
                    let _ = child.wait();
                    return (Vec::new(), Vec::new(), -1);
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
            return (
                stdout_bytes.take().unwrap_or_default(),
                stderr_bytes.take().unwrap_or_default(),
                status.take().and_then(|s| s.code()).unwrap_or(-1) as i64,
            );
        }
        std::thread::sleep(pause);
        pause = (pause * 2).min(Duration::from_millis(10));
    }
}

///
/// # Returns
/// * Tuple of (stdout: String, stderr: String, exit_code: Int)
pub fn rt_process_run(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime("rt_process_run requires 2 arguments (cmd, args)"));
    }

    let cmd = match &args[0] {
        Value::Str(s) => s.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_process_run: cmd must be a string")),
    };

    let cmd_args: Vec<String> = match &args[1] {
        Value::Array(arr) => {
            let mut v = Vec::with_capacity(arr.len());
            for item in arr.iter() {
                let Value::Str(s) = item else {
                    return Err(CompileError::runtime("rt_process_run: every argument must be a string"));
                };
                v.push(s.as_ref().clone());
            }
            v
        }
        _ => {
            return Err(CompileError::runtime(
                "rt_process_run: args must be an array of strings",
            ))
        }
    };

    let mut command = std::process::Command::new(resolve_command_path(&*cmd));
    clear_simple_child_stack_env(&mut command);
    configure_timeout_child_process_group(&mut command);
    let child = match command
        .args(&cmd_args)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
    {
        Ok(child) => child,
        Err(_) => {
            return Ok(Value::Tuple(vec![
                Value::text(String::new()),
                Value::text(String::new()),
                Value::Int(-1),
            ]));
        }
    };

    let (stdout_bytes, stderr_bytes, exit_code) = finish_child_output_with_limit(child, RT_PROCESS_RUN_OUTPUT_LIMIT);
    let stdout = String::from_utf8_lossy(&stdout_bytes).to_string();
    let stderr = String::from_utf8_lossy(&stderr_bytes).to_string();
    Ok(Value::Tuple(vec![
        Value::text(stdout),
        Value::text(stderr),
        Value::Int(exit_code),
    ]))
}

/// Run a foreground command with inherited stdin/stdout/stderr.
pub fn rt_process_run_inherit(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime(
            "rt_process_run_inherit requires 2 arguments (cmd, args)",
        ));
    }
    let cmd = match &args[0] {
        Value::Str(value) => value.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_process_run_inherit: cmd must be a string")),
    };
    let cmd_args = match &args[1] {
        Value::Array(values) => values
            .iter()
            .filter_map(|value| match value {
                Value::Str(text) => Some(text.as_ref().clone()),
                _ => None,
            })
            .collect::<Vec<_>>(),
        _ => {
            return Err(CompileError::runtime(
                "rt_process_run_inherit: args must be an array of strings",
            ))
        }
    };
    let mut command = std::process::Command::new(resolve_command_path(&*cmd));
    clear_simple_child_stack_env(&mut command);
    let code = command
        .args(cmd_args)
        .stdin(std::process::Stdio::inherit())
        .stdout(std::process::Stdio::inherit())
        .stderr(std::process::Stdio::inherit())
        .status()
        .ok()
        .and_then(|status| status.code())
        .unwrap_or(-1) as i64;
    Ok(Value::Int(code))
}

/// Run a command synchronously and return only the exit code.
///
/// Callable from Simple as: `rt_process_execute(cmd, args)`
///
/// # Returns
/// * Int - exit code (0 = success, -1 = error)
pub fn rt_process_execute(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime(
            "rt_process_execute requires 2 arguments (cmd, args)",
        ));
    }

    let cmd = match &args[0] {
        Value::Str(s) => s.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_process_execute: cmd must be a string")),
    };

    let cmd_args: Vec<String> = match &args[1] {
        Value::Array(arr) => {
            let mut v = Vec::with_capacity(arr.len());
            for item in arr.iter() {
                let Value::Str(s) = item else {
                    return Err(CompileError::runtime(
                        "rt_process_execute: every argument must be a string",
                    ));
                };
                v.push(s.as_ref().clone());
            }
            v
        }
        _ => {
            return Err(CompileError::runtime(
                "rt_process_execute: args must be an array of strings",
            ))
        }
    };

    let mut command = std::process::Command::new(resolve_command_path(&*cmd));
    clear_simple_child_stack_env(&mut command);
    let status = command
        .args(&cmd_args)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status();

    match status {
        Ok(s) => Ok(Value::Int(s.code().unwrap_or(-1) as i64)),
        Err(_) => Ok(Value::Int(-1)),
    }
}

/// Run a command with timeout and capture output
///
/// Callable from Simple as: `rt_process_run_timeout(cmd, args, timeout_ms)`
///
/// Implemented directly in the interpreter (not via SFFI) to return proper
/// Value::Tuple with Value::Str elements, avoiding the runtime_to_value bug.
///
/// # Arguments
/// * `args` - Evaluated arguments [cmd: String, args: List<String>, timeout_ms: Int]
///
/// # Returns
/// * Tuple of (stdout: String, stderr: String, exit_code: Int) where exit_code=-1 on timeout
pub fn rt_process_run_timeout(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 3 {
        return Err(CompileError::runtime(
            "rt_process_run_timeout requires 3 arguments (cmd, args, timeout_ms)",
        ));
    }

    let cmd = match &args[0] {
        Value::Str(s) => s.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_process_run_timeout: cmd must be a string")),
    };

    let cmd_args: Vec<String> = match &args[1] {
        Value::Array(arr) => {
            let mut v = Vec::new();
            for item in arr.iter() {
                if let Value::Str(s) = item {
                    v.push(s.as_ref().clone());
                }
            }
            v
        }
        _ => {
            return Err(CompileError::runtime(
                "rt_process_run_timeout: args must be an array of strings",
            ))
        }
    };

    let timeout_ms = match &args[2] {
        Value::Int(n) => *n,
        _ => {
            return Err(CompileError::runtime(
                "rt_process_run_timeout: timeout_ms must be an integer",
            ))
        }
    };

    let mut command = std::process::Command::new(resolve_command_path(&*cmd));
    clear_simple_child_stack_env(&mut command);
    // Same group-leader contract as rt_process_run_bounded: the deadline must
    // reach the children the leader forked, not just the leader.
    configure_timeout_child_process_group(&mut command);
    let mut child = match command
        .args(&cmd_args)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
    {
        Ok(child) => child,
        Err(_) => {
            return Ok(Value::Tuple(vec![
                Value::text(String::new()),
                Value::text(String::new()),
                Value::Int(-1),
            ]));
        }
    };

    match finish_child_output_with_timeout(child, timeout_ms) {
        Ok((stdout, stderr, exit_code)) => Ok(Value::Tuple(vec![
            Value::text(stdout),
            Value::text(stderr),
            Value::Int(exit_code),
        ])),
        Err(()) => Ok(Value::Tuple(vec![
            Value::text(String::new()),
            Value::text("Process timed out".to_string()),
            Value::Int(-1),
        ])),
    }
}

/// Run a command while retaining at most `max_output_bytes` from each stream.
///
/// Truncated streams contain their retained head and tail separated by
/// `\n[output truncated: N bytes omitted]\n`; the marker is outside the byte budget.
fn bounded_output_limit(value: &Value) -> Option<usize> {
    match value {
        // -1 means unlimited, the same contract as the C runtime owner. Use
        // i64::MAX rather than usize::MAX so read_bounded's `(max + 1) / 2`
        // cannot overflow.
        Value::Int(-1) => Some(i64::MAX as usize),
        Value::Int(value) if *value >= 0 => Some(usize::try_from(*value).unwrap_or(usize::MAX)),
        Value::UInt { value, .. } => Some(usize::try_from(*value).unwrap_or(usize::MAX)),
        _ => None,
    }
}

pub fn rt_process_run_bounded(args: &[Value]) -> Result<Value, CompileError> {
    let (stdout, stderr, exit_code) = process_run_bounded_raw(args)?;
    Ok(Value::Tuple(vec![
        Value::text(String::from_utf8_lossy(&stdout).into_owned()),
        Value::text(String::from_utf8_lossy(&stderr).into_owned()),
        Value::Int(exit_code),
    ]))
}

/// Byte-exact twin of `rt_process_run_bounded` (std process_run_bounded_bytes).
pub fn rt_process_run_bounded_bytes(args: &[Value]) -> Result<Value, CompileError> {
    let (stdout, stderr, exit_code) = process_run_bounded_raw(args)?;
    Ok(Value::Tuple(vec![
        Value::byte_array(stdout),
        Value::byte_array(stderr),
        Value::Int(exit_code),
    ]))
}

fn process_run_bounded_raw(args: &[Value]) -> Result<(Vec<u8>, Vec<u8>, i64), CompileError> {
    if args.len() < 4 {
        return Err(CompileError::runtime(
            "rt_process_run_bounded requires 4 arguments (cmd, args, timeout_ms, max_output_bytes)",
        ));
    }
    let cmd = match &args[0] {
        Value::Str(value) => value.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_process_run_bounded: cmd must be a string")),
    };
    let cmd_args = match &args[1] {
        Value::Array(values) => values
            .iter()
            .filter_map(|value| match value {
                Value::Str(value) => Some(value.as_ref().clone()),
                _ => None,
            })
            .collect::<Vec<_>>(),
        _ => {
            return Err(CompileError::runtime(
                "rt_process_run_bounded: args must be an array of strings",
            ))
        }
    };
    let timeout_ms = match args[2] {
        Value::Int(value) => value,
        _ => {
            return Err(CompileError::runtime(
                "rt_process_run_bounded: timeout_ms must be an integer",
            ))
        }
    };
    // Imported `i64` constants can retain their unsigned literal carrier in
    // bootstrap interpretation even though binding/type checking has already
    // admitted them as i64. Accept that equivalent representation as well as
    // the canonical signed -1 unlimited sentinel.
    let max_output_bytes = match bounded_output_limit(&args[3]) {
        Some(value) => value,
        None => {
            return Err(CompileError::runtime(
                "rt_process_run_bounded: max_output_bytes must be a non-negative integer or -1 (unlimited)",
            ))
        }
    };

    let mut command = std::process::Command::new(resolve_command_path(&*cmd));
    clear_simple_child_stack_env(&mut command);
    configure_timeout_child_process_group(&mut command);
    let child = match command
        .args(cmd_args)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
    {
        Ok(child) => child,
        Err(_) => return Ok((Vec::new(), Vec::new(), -1)),
    };
    let (stdout, stderr, exit_code) = finish_child_output_bounded(child, timeout_ms, max_output_bytes);
    Ok((stdout.to_vec(), stderr.to_vec(), exit_code))
}

/// Mirror of `RtOwnedProcessReceipt` in `src/runtime/runtime.h`.
#[repr(C)]
#[derive(Default)]
struct RtOwnedProcessReceipt {
    version: u64,
    slot: u64,
    generation: u64,
    pid: i64,
    process_group_id: i64,
    start_identity: u64,
    stdout_bytes_seen: u64,
    stderr_bytes_seen: u64,
    stdout_bytes_kept: u64,
    stderr_bytes_kept: u64,
    exit_code: i64,
    timed_out: i32,
    term_sent: i32,
    kill_sent: i32,
    identity_revalidated: i32,
    reaped: i32,
    stdout_truncated: i32,
    stderr_truncated: i32,
    runtime_error: i32,
}

/// Mirror of `RtOwnedProcessObservationV1` in `src/runtime/runtime.h`.
#[repr(C)]
#[derive(Default)]
struct RtOwnedProcessObservationV1 {
    version: u64,
    evidence_flags: u64,
    user_cpu_ms: i64,
    system_cpu_ms: i64,
    peak_direct_child_rss_bytes: i64,
    peak_tree_charge_bytes: i64,
    io_read_bytes: i64,
    io_write_bytes: i64,
    pids_peak: i64,
    termination_signal: i64,
    runtime_error: i32,
}

/// Mirror of `RtOwnedProcessLimitsV2` in `src/runtime/runtime.h`.
#[repr(C)]
#[derive(Default, Clone, Copy)]
struct RtOwnedProcessLimitsV2 {
    version: u64,
    max_process_memory_bytes: i64,
    max_job_memory_bytes: i64,
    max_active_processes: i64,
    max_cpu_ms: i64,
    max_fds: i64,
    cancel_after_ms: i64,
}

/// Mirror of `RtOwnedProcessObservationV2` in `src/runtime/runtime.h`.
#[repr(C)]
#[derive(Default, Clone, Copy)]
struct RtOwnedProcessObservationV2 {
    version: u64,
    evidence_flags: u64,
    user_cpu_ms: i64,
    system_cpu_ms: i64,
    peak_direct_child_rss_bytes: i64,
    peak_tree_charge_bytes: i64,
    io_read_bytes: i64,
    io_write_bytes: i64,
    pids_peak: i64,
    termination_signal: i64,
    runtime_error: i32,
    limit_violations: u64,
    total_processes: i64,
    active_processes_at_exit: i64,
    applied_limits_mask: u64,
}

std::thread_local! {
    static LAST_OWNED_V2_OBS: std::cell::RefCell<Option<RtOwnedProcessObservationV2>> =
        const { std::cell::RefCell::new(None) };
}

// Core owned-process runners from src/runtime/runtime_process_owned.c, which
// the runtime crate compiles (see runtime/build.rs). The `*_value` C wrappers
// return seed-runtime string/array handles the interpreter cannot own, so the
// interpreter calls the core entry and builds the tuple itself.
mod owned_c_ffi {
    use super::{RtOwnedProcessLimitsV2, RtOwnedProcessObservationV2, RtOwnedProcessReceipt};
    unsafe extern "C" {
        pub fn rt_process_run_owned_contained_bounded_v2(
            cmd: *const std::os::raw::c_char,
            argv: *const *const std::os::raw::c_char,
            timeout_ms: i64,
            max_output_bytes: u64,
            limits: *const RtOwnedProcessLimitsV2,
            out: *mut std::os::raw::c_char,
            out_cap: u64,
            err: *mut std::os::raw::c_char,
            err_cap: u64,
            receipt: *mut RtOwnedProcessReceipt,
            observation: *mut RtOwnedProcessObservationV2,
        ) -> bool;
        pub fn rt_process_owned_v2_set_pending_limits(
            max_process_memory_bytes: i64,
            max_job_memory_bytes: i64,
            max_active_processes: i64,
            max_cpu_ms: i64,
            cancel_after_ms: i64,
        ) -> i64;
    }
}

/// Capability discovery is a query, not an authority-minting operation.  The
/// interpreter therefore returns the exact unavailable receipt instead of
/// throwing while all lease-bearing V3 operations continue to fail closed.
pub fn rt_process_owned_v3_capabilities_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::array(vec![
        Value::Int(1),
        Value::Int(0),
        Value::Int(0),
    ]))
}

/// Cooperative snapshots are native-only; interpreter never acquires authority.
pub fn rt_sosix_darwin_snapshot_v1_capabilities_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::array([1,0,0,0,0,1,95,0,0,0].iter().map(|v| Value::Int(*v)).collect::<Vec<_>>()))
}
pub fn rt_sosix_darwin_snapshot_v1_provider_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime("Darwin snapshot V1 requires the native Darwin runtime; interpreter cannot acquire process authority"))
}

pub fn rt_process_observation_v4_capabilities_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::array(vec![
        Value::Int(4),
        Value::Int(8),
        Value::Int(0),
        Value::Int(0),
        Value::Int(0),
        Value::Int(0),
        Value::Int(0),
        Value::Int(95),
    ]))
}

/// Process Observation V4 never falls back to the V1/V3 process providers.
/// Interpreter mode exposes the symbol surface but cannot mint V4 authority.
pub fn rt_process_observation_v4_provider_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime(
        "process observation V4 is unavailable in interpreter mode; use the exact native V4 provider",
    ))
}

/// Process inspection V1 requires the native pinned process provider.
pub fn rt_process_inspection_v1_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime(
        "process inspection V1 is unavailable in interpreter mode; use the native runtime provider",
    ))
}

/// Pinned executable execution requires native file-descriptor pinning.
pub fn rt_process_pinned_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime(
        "pinned executable process execution requires the native runtime provider",
    ))
}

/// Piped byte endpoints require native descriptor-only pipe ownership.
pub fn rt_process_byte_endpoint_v1_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime(
        "piped byte endpoint V1 requires the native runtime provider",
    ))
}

/// SOSIX directory-pair admission requires native directory descriptors.
pub fn rt_sosix_directory_pair_v1_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime(
        "SOSIX directory-pair V1 requires the native runtime provider",
    ))
}

unsafe extern "C" {
    fn spl_interp_sosix_directory_pair_check_v1(
        shared: *const std::ffi::c_char,
        private_root: *const std::ffi::c_char,
    ) -> i64;
}

fn extract_sosix_path_bytes(value: &Value) -> Option<Vec<u8>> {
    match value {
        Value::ByteArray(bytes) | Value::FrozenByteArray(bytes) => Some(bytes.iter().copied().collect()),
        Value::Array(items) | Value::FrozenArray(items) => items
            .iter()
            .map(|item| match item {
                Value::Int(v) if (0..=255).contains(v) => Some(*v as u8),
                Value::UInt { value, .. } if *value <= 255 => Some(*value as u8),
                _ => None,
            })
            .collect(),
        _ => None,
    }
}

/// Interpreter bridge for `rt_sosix_directory_pair_check_v1(shared: [u8], private_root: [u8]) -> i64`.
/// Mirrors `rt_sdr_values_paths_v1` + `rt_sdr_check_v1` in `src/runtime/runtime_native.c`
/// and `src/runtime/runtime_sosix_directory_roots_v1.h`.
pub fn rt_sosix_directory_pair_check_v1(args: &[Value]) -> Result<Value, CompileError> {
    const RT_SDR_PATH_V1: usize = 4096;
    const NEG_EINVAL: i64 = -22;
    if args.len() != 2 {
        return Ok(Value::Int(NEG_EINVAL));
    }
    let (Some(shared), Some(private_root)) = (
        extract_sosix_path_bytes(&args[0]),
        extract_sosix_path_bytes(&args[1]),
    ) else {
        return Ok(Value::Int(NEG_EINVAL));
    };
    if shared.is_empty()
        || shared.len() >= RT_SDR_PATH_V1
        || private_root.is_empty()
        || private_root.len() >= RT_SDR_PATH_V1
        || shared.contains(&0)
        || private_root.contains(&0)
    {
        return Ok(Value::Int(NEG_EINVAL));
    }
    let Ok(c_shared) = std::ffi::CString::new(shared) else {
        return Ok(Value::Int(NEG_EINVAL));
    };
    let Ok(c_private) = std::ffi::CString::new(private_root) else {
        return Ok(Value::Int(NEG_EINVAL));
    };
    let status = unsafe { spl_interp_sosix_directory_pair_check_v1(c_shared.as_ptr(), c_private.as_ptr()) };
    Ok(Value::Int(status))
}

/// Fork parent resource metrics require native fork() mode.
pub fn rt_fork_parent_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime(
        "fork parent resource metrics require the native runtime; interpreter cannot fork",
    ))
}

/// HAL caller-owned buffer dispatch requires the native HAL runtime.
pub fn rt_hal_dispatch_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime(
        "HAL caller-owned buffer dispatch requires the native runtime provider",
    ))
}

/// Linux process-group cgroup/pidfd owners are native-Linux only.
pub fn rt_linux_group_v2_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime(
        "Linux process-group owner requires the native Linux runtime; interpreter cannot acquire cgroup authority",
    ))
}

/// Local Unix socket byte owners require native Unix socket descriptors.
pub fn rt_local_unix_v1_unavailable(_args: &[Value]) -> Result<Value, CompileError> {
    Err(CompileError::runtime(
        "local Unix byte owner requires the native runtime; interpreter cannot hold Unix socket descriptors",
    ))
}

/// `rt_process_run_owned_observed_bounded_value(cmd, args, timeout_ms, max_output_bytes) -> (text, text, [i64])`
///
/// Interpreter twin of the C `_value` wrapper in `runtime_process_owned.c`:
/// the 30-field `[i64]` is 19 receipt fields followed by 11 observation
/// fields, in the exact `OWNED_PUSH` order (`fields[0] == 1`,
/// `fields[19] == 2` are the layout versions the Simple facade checks).
/// Argument validation and clamps mirror `owned_run_bounded_value_impl`.
fn parse_owned_limits_v2(arg: &Value, name: &str) -> Result<RtOwnedProcessLimitsV2, CompileError> {
    match arg {
        Value::Nil => Ok(RtOwnedProcessLimitsV2 {
            version: 2,
            ..Default::default()
        }),
        Value::Array(items) => {
            if let Some(first) = items.first() {
                match first {
                    Value::Int(0 | 2) => {}
                    _ => {
                        return Err(CompileError::runtime(format!(
                            "{name}: limits[0] version must be 0 or 2"
                        )));
                    }
                }
            }
            let parse_limit = |idx: usize, field: &str| -> Result<i64, CompileError> {
                match items.get(idx) {
                    None => Ok(0),
                    Some(Value::Int(v)) if *v >= 0 => Ok(*v),
                    Some(Value::Int(_)) => Err(CompileError::runtime(format!(
                        "{name}: limits[{idx}] ({field}) must be non-negative"
                    ))),
                    Some(_) => Err(CompileError::runtime(format!(
                        "{name}: limits[{idx}] ({field}) must be an integer"
                    ))),
                }
            };
            Ok(RtOwnedProcessLimitsV2 {
                version: 2,
                max_process_memory_bytes: parse_limit(1, "max_process_memory_bytes")?,
                max_job_memory_bytes: parse_limit(2, "max_job_memory_bytes")?,
                max_active_processes: parse_limit(3, "max_active_processes")?,
                max_cpu_ms: parse_limit(4, "max_cpu_ms")?,
                max_fds: parse_limit(5, "max_fds")?,
                cancel_after_ms: parse_limit(6, "cancel_after_ms")?,
            })
        }
        _ => Err(CompileError::runtime(format!(
            "{name}: limits must be an array of integers or nil"
        ))),
    }
}

struct ParsedOwnedBoundedV2Args {
    cmd: std::ffi::CString,
    cmd_args: Vec<std::ffi::CString>,
    timeout_ms: i64,
    max_output_bytes: i64,
    explicit_limits: Option<RtOwnedProcessLimitsV2>,
}

fn parse_owned_bounded_v2_args(
    args: &[Value],
    include_v2: bool,
    name: &str,
) -> Result<ParsedOwnedBoundedV2Args, CompileError> {
    const RT_OWNED_ABI_MAX_TIMEOUT_MS: i64 = 3_600_000;
    const RT_OWNED_ABI_MAX_OUTPUT_BYTES: i64 = 16 * 1024 * 1024;
    let min_args = if include_v2 { 5 } else { 4 };
    if args.len() < min_args {
        return Err(CompileError::runtime(format!(
            "{name} requires {min_args} arguments"
        )));
    }
    let cmd = match &args[0] {
        Value::Str(value) => std::ffi::CString::new(value.as_str())
            .map_err(|_| CompileError::runtime(format!("{name}: cmd must not contain NUL")))?,
        _ => return Err(CompileError::runtime(format!("{name}: cmd must be a string"))),
    };
    let cmd_args = match &args[1] {
        Value::Array(values) => values
            .iter()
            .map(|value| match value {
                Value::Str(value) => std::ffi::CString::new(value.as_str())
                    .map_err(|_| CompileError::runtime(format!("{name}: args must not contain NUL"))),
                _ => Err(CompileError::runtime(format!(
                    "{name}: args must be an array of strings"
                ))),
            })
            .collect::<Result<Vec<_>, _>>()?,
        _ => {
            return Err(CompileError::runtime(format!(
                "{name}: args must be an array of strings"
            )))
        }
    };
    let timeout_ms = match args[2] {
        Value::Int(value) if value >= 0 => value.min(RT_OWNED_ABI_MAX_TIMEOUT_MS),
        _ => {
            return Err(CompileError::runtime(format!(
                "{name}: timeout_ms must be a non-negative integer"
            )))
        }
    };
    let max_output_bytes = match args[3] {
        Value::Int(value) if value >= 0 => value.min(RT_OWNED_ABI_MAX_OUTPUT_BYTES),
        _ => {
            return Err(CompileError::runtime(format!(
                "{name}: max_output_bytes must be a non-negative integer"
            )))
        }
    };
    let explicit_limits = if include_v2 {
        Some(parse_owned_limits_v2(&args[4], name)?)
    } else {
        None
    };
    Ok(ParsedOwnedBoundedV2Args {
        cmd,
        cmd_args,
        timeout_ms,
        max_output_bytes,
        explicit_limits,
    })
}

fn owned_run_bounded_v2_interp(args: &[Value], include_v2: bool) -> Result<Value, CompileError> {
    let name = if include_v2 {
        "rt_process_run_owned_contained_bounded_v2_value"
    } else {
        "rt_process_run_owned_observed_bounded_value"
    };
    LAST_OWNED_V2_OBS.with(|slot| *slot.borrow_mut() = None);
    let parsed = match parse_owned_bounded_v2_args(args, include_v2, name) {
        Ok(parsed) => parsed,
        Err(err) => {
            if !include_v2 {
                // Consume/clear any armed pending limits so validation failures never leak into the next call.
                let _ = unsafe { owned_c_ffi::rt_process_owned_v2_set_pending_limits(-1, 0, 0, 0, 0) };
            }
            return Err(err);
        }
    };
    let ParsedOwnedBoundedV2Args {
        cmd,
        cmd_args,
        timeout_ms,
        max_output_bytes,
        explicit_limits,
    } = parsed;

    let mut argv: Vec<*const std::os::raw::c_char> = Vec::with_capacity(cmd_args.len() + 2);
    argv.push(cmd.as_ptr());
    argv.extend(cmd_args.iter().map(|arg| arg.as_ptr()));
    argv.push(std::ptr::null());

    let capacity = max_output_bytes as usize + 1;
    let mut out = vec![0u8; capacity];
    let mut err = vec![0u8; capacity];
    let mut receipt = RtOwnedProcessReceipt::default();
    let mut observation = RtOwnedProcessObservationV2::default();
    let limits_ptr = explicit_limits
        .as_ref()
        .map(|l| l as *const RtOwnedProcessLimitsV2)
        .unwrap_or(std::ptr::null());
    let _ = unsafe {
        owned_c_ffi::rt_process_run_owned_contained_bounded_v2(
            cmd.as_ptr(),
            argv.as_ptr(),
            timeout_ms,
            max_output_bytes as u64,
            limits_ptr,
            out.as_mut_ptr() as *mut std::os::raw::c_char,
            capacity as u64,
            err.as_mut_ptr() as *mut std::os::raw::c_char,
            capacity as u64,
            &mut receipt,
            &mut observation,
        )
    };
    LAST_OWNED_V2_OBS.with(|slot| *slot.borrow_mut() = Some(observation));

    let stdout_kept = (receipt.stdout_bytes_kept as usize).min(capacity);
    let stderr_kept = (receipt.stderr_bytes_kept as usize).min(capacity);
    let r = &receipt;
    let o = &observation;
    let mut fields: Vec<i64> = vec![
        r.version as i64,
        r.slot as i64,
        r.generation as i64,
        r.pid,
        r.process_group_id,
        r.start_identity as i64,
        r.stdout_bytes_seen as i64,
        r.stderr_bytes_seen as i64,
        r.stdout_bytes_kept as i64,
        r.stderr_bytes_kept as i64,
        r.exit_code,
        r.timed_out as i64,
        r.term_sent as i64,
        r.kill_sent as i64,
        r.identity_revalidated as i64,
        r.reaped as i64,
        r.stdout_truncated as i64,
        r.stderr_truncated as i64,
        r.runtime_error as i64,
        if include_v2 { o.version as i64 } else { 2 },
        o.evidence_flags as i64,
        o.user_cpu_ms,
        o.system_cpu_ms,
        o.peak_direct_child_rss_bytes,
        o.peak_tree_charge_bytes,
        o.io_read_bytes,
        o.io_write_bytes,
        o.pids_peak,
        o.termination_signal,
        o.runtime_error as i64,
    ];
    if include_v2 {
        fields.push(o.limit_violations as i64);
        fields.push(o.total_processes);
        fields.push(o.active_processes_at_exit);
        fields.push(o.applied_limits_mask as i64);
    }
    Ok(Value::Tuple(vec![
        Value::text(String::from_utf8_lossy(&out[..stdout_kept]).into_owned()),
        Value::text(String::from_utf8_lossy(&err[..stderr_kept]).into_owned()),
        Value::array(fields.into_iter().map(Value::Int).collect::<Vec<Value>>()),
    ]))
}

pub fn rt_process_run_owned_observed_bounded_value(args: &[Value]) -> Result<Value, CompileError> {
    owned_run_bounded_v2_interp(args, false)
}

pub fn rt_process_run_owned_contained_bounded_v2_value(args: &[Value]) -> Result<Value, CompileError> {
    owned_run_bounded_v2_interp(args, true)
}

pub fn rt_process_owned_v2_set_pending_limits(args: &[Value]) -> Result<Value, CompileError> {
    LAST_OWNED_V2_OBS.with(|slot| *slot.borrow_mut() = None);
    let get_i64 = |idx: usize| -> Result<i64, CompileError> {
        match args.get(idx) {
            Some(Value::Int(v)) => Ok(*v),
            _ => Err(CompileError::runtime("rt_process_owned_v2_set_pending_limits: integer argument expected")),
        }
    };
    let max_proc_mem = get_i64(0)?;
    let max_job_mem = get_i64(1)?;
    let max_procs = get_i64(2)?;
    let max_cpu_ms = get_i64(3)?;
    let cancel_after_ms = get_i64(4)?;
    let rc = unsafe {
        owned_c_ffi::rt_process_owned_v2_set_pending_limits(
            max_proc_mem,
            max_job_mem,
            max_procs,
            max_cpu_ms,
            cancel_after_ms,
        )
    };
    Ok(Value::Int(rc))
}

pub fn rt_process_owned_v2_last_receipt_value(_args: &[Value]) -> Result<Value, CompileError> {
    let obs = LAST_OWNED_V2_OBS.with(|slot| *slot.borrow()).unwrap_or(RtOwnedProcessObservationV2 {
        version: 3,
        runtime_error: 2,
        ..Default::default()
    });
    let fields = [
        obs.version as i64,
        obs.evidence_flags as i64,
        obs.user_cpu_ms,
        obs.system_cpu_ms,
        obs.peak_direct_child_rss_bytes,
        obs.peak_tree_charge_bytes,
        obs.io_read_bytes,
        obs.io_write_bytes,
        obs.pids_peak,
        obs.termination_signal,
        obs.runtime_error as i64,
        obs.limit_violations as i64,
        obs.total_processes,
        obs.active_processes_at_exit,
        obs.applied_limits_mask as i64,
    ];
    Ok(Value::array(
        fields.into_iter().map(Value::Int).collect::<Vec<Value>>(),
    ))
}

/// Spawn a process asynchronously and return its PID
///
/// Callable from Simple as: `rt_process_spawn_async(cmd, args)`
///
/// # Arguments
/// * `args` - Evaluated arguments [cmd: String, args: List<String>]
///
/// # Returns
/// * Int - process ID (PID), or -1 on failure
fn process_spawn(args: &[Value], guarded: bool) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime(
            "rt_process_spawn_async requires 2 arguments (cmd, args)",
        ));
    }

    let cmd = match &args[0] {
        Value::Str(s) => s.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_process_spawn_async: cmd must be a string")),
    };

    let cmd_args: Vec<String> = match &args[1] {
        Value::Array(arr) => {
            let mut v = Vec::with_capacity(arr.len());
            for item in arr.iter() {
                let Value::Str(s) = item else {
                    return Err(CompileError::runtime(
                        "rt_process_spawn_async: every argument must be a string",
                    ));
                };
                v.push(s.as_ref().clone());
            }
            v
        }
        _ => {
            return Err(CompileError::runtime(
                "rt_process_spawn_async: args must be an array of strings",
            ))
        }
    };

    #[cfg(target_os = "linux")]
    let mut command = if guarded {
        let mut shell = std::process::Command::new(resolve_command_path("/bin/sh"));
        shell
            .arg("-c")
            .arg("child=; stop(){ [ -z \"$child\" ] || { kill -TERM -- \"-$child\" 2>/dev/null || true; sleep 0.1; kill -KILL -- \"-$child\" 2>/dev/null || true; }; }; die(){ sig=$1; stop; trap - \"$sig\"; kill \"-$sig\" \"$$\"; exit 143; }; trap 'die 1' HUP; trap 'die 2' INT; trap 'die 15' TERM; setsid /bin/sh -c 'sleep 3600 & exec \"$@\"' simple-guard-grp \"$@\" & child=$!; wait \"$child\"; code=$?; stop; if [ \"$code\" -gt 128 ]; then sig=$((code-128)); trap - \"$sig\"; kill \"-$sig\" \"$$\"; fi; exit \"$code\"")
            .arg("simple-guard")
            .arg(&*cmd);
        shell
    } else {
        std::process::Command::new(resolve_command_path(&*cmd))
    };
    #[cfg(not(target_os = "linux"))]
    let mut command = std::process::Command::new(resolve_command_path(&*cmd));
    clear_simple_child_stack_env(&mut command);
    command
        .args(&cmd_args)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::inherit())
        .stderr(std::process::Stdio::inherit());
    #[cfg(unix)]
    if guarded {
        use std::os::unix::process::CommandExt;
        let expected_parent = unsafe { libc::getpid() };
        unsafe {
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
        }
    }
    match command.spawn() {
        Ok(child) => Ok(Value::Int(publish_spawned_process(&SPAWNED_PROCESSES, child))),
        Err(error) => {
            if std::env::var_os("SIMPLE_PROCESS_DEBUG").is_some() {
                eprintln!("rt_process_spawn_guarded: {error}");
            }
            Ok(Value::Int(-1))
        }
    }
}

pub fn rt_process_spawn_async(args: &[Value]) -> Result<Value, CompileError> {
    process_spawn(args, false)
}

pub fn rt_process_spawn_guarded(args: &[Value]) -> Result<Value, CompileError> {
    process_spawn(args, true)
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

/// Wait for a spawned process to complete
///
/// Callable from Simple as: `rt_process_wait(pid, timeout_ms)`
///
/// # Arguments
/// * `args` - Evaluated arguments [pid: Int, optional timeout_ms: Int]
///
/// # Returns
/// * Int - exit code, -2 on timeout, or -1 on failure
pub fn rt_process_wait(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_process_wait requires 1 argument (pid)"));
    }

    let pid = match &args[0] {
        Value::Int(n) => *n,
        _ => return Err(CompileError::runtime("rt_process_wait: pid must be an integer")),
    };

    let timeout_ms = match args.get(1) {
        Some(Value::Int(n)) => *n,
        Some(_) => return Err(CompileError::runtime("rt_process_wait: timeout must be an integer")),
        None => 0,
    };

    // Reaping goes through child_peak_rss::reap so the supervised builder can
    // read this child's own peak RSS via rt_process_last_child_peak_rss_kib.
    simple_runtime::child_peak_rss::reset();
    if timeout_ms > 0 {
        let deadline = std::time::Instant::now() + std::time::Duration::from_millis(timeout_ms as u64);
        loop {
            let poll = {
                let mut processes = SPAWNED_PROCESSES.lock().unwrap();
                match processes.get_mut(&pid) {
                    Some(child) => simple_runtime::child_peak_rss::reap(child, true),
                    None => return Ok(Value::Int(-1)),
                }
            };
            match poll {
                Ok(Some(status)) => {
                    SPAWNED_PROCESSES.lock().unwrap().remove(&pid);
                    return Ok(Value::Int(wait_status_to_code(status)));
                }
                Ok(None) if std::time::Instant::now() >= deadline => return Ok(Value::Int(-2)),
                Ok(None) => std::thread::sleep(std::time::Duration::from_millis(10)),
                Err(_) => {
                    SPAWNED_PROCESSES.lock().unwrap().remove(&pid);
                    return Ok(Value::Int(-1));
                }
            }
        }
    }

    let mut processes = SPAWNED_PROCESSES.lock().unwrap();
    match processes.remove(&pid) {
        Some(mut child) => match simple_runtime::child_peak_rss::reap(&mut child, false) {
            Ok(Some(status)) => Ok(Value::Int(wait_status_to_code(status))),
            _ => Ok(Value::Int(-1)),
        },
        None => {
            // Process not found in our map - may have already been waited on
            Ok(Value::Int(-1))
        }
    }
}

/// Check if a previously spawned async process is still running.
///
/// Callable from Simple as: `rt_process_is_running(pid: i64) -> bool`
///
/// # Returns
/// * Bool: true if the process is still running, false if exited or not found
pub fn rt_process_is_running(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_process_is_running requires 1 argument (pid)"));
    }
    let pid = match &args[0] {
        Value::Int(n) => *n,
        _ => return Err(CompileError::runtime("rt_process_is_running: pid must be an integer")),
    };
    let mut processes = SPAWNED_PROCESSES.lock().unwrap();
    match processes.get_mut(&pid) {
        Some(child) => match child.try_wait() {
            Ok(None) => Ok(Value::Bool(true)), // still running
            _ => Ok(Value::Bool(false)),       // exited or error
        },
        // Not one of OUR children. `false` here is wrong: a pid we did not
        // spawn can be perfectly alive. The C runtime
        // (src/runtime/runtime_process.c:54) already gets this right — it
        // falls back to `kill(pid, 0)` when waitpid reports ECHILD — and the
        // interpreter must match, or callers silently get "dead" for every
        // process they did not spawn themselves.
        //
        // This was reported as a caret bug: `cs`'s roster showed every agent
        // as `exited: pane pid <N> is not running` while `tmux list-panes`
        // said `dead=0`, because tmux — not cs — is the pane's parent.
        // See doc/08_tracking/bug/interpreter_process_is_running_false_for_unspawned_pid_2026-09-06.md
        None => Ok(Value::Bool(pid_is_live(pid))),
    }
}

/// Liveness probe for a pid this process did not spawn.
///
/// Signal 0 performs the permission and existence checks without delivering a
/// signal. EPERM means the process exists but belongs to another user, which
/// is still "alive" for our purposes — treating it as dead is the bug this
/// exists to avoid.
fn pid_is_live(pid: i64) -> bool {
    if pid <= 0 {
        return false;
    }
    #[cfg(unix)]
    {
        let rc = unsafe { libc::kill(pid as libc::pid_t, 0) };
        if rc == 0 {
            return true;
        }
        std::io::Error::last_os_error().raw_os_error() == Some(libc::EPERM)
    }
    #[cfg(not(unix))]
    {
        // No cheap portable probe here; report unknown as not-running rather
        // than claiming liveness we did not verify.
        false
    }
}

/// Kill a previously spawned async process.
///
/// Callable from Simple as: `rt_process_kill(pid: i64) -> bool`
///
/// # Returns
/// * Bool: true if killed successfully, false otherwise
pub fn rt_process_kill(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_process_kill requires 1 argument (pid)"));
    }
    let pid = match &args[0] {
        Value::Int(n) => *n,
        _ => return Err(CompileError::runtime("rt_process_kill: pid must be an integer")),
    };
    let child = SPAWNED_PROCESSES.lock().unwrap().remove(&pid);
    match child {
        Some(mut child) => {
            let killed = child.kill().is_ok();
            let reaped = child.wait().is_ok();
            Ok(Value::Bool(killed && reaped))
        }
        None => Ok(Value::Bool(false)),
    }
}

// ---------------------------------------------------------------------------
// Piped-process family (rt_process_spawn_piped / write_stdin / read_stdout /
// is_alive / close_piped).
//
// These five have existed in the C runtime (`src/runtime/runtime_process.c`)
// and are declared `extern fn` by real callers (e.g.
// `src/app/editor/debug_process_runtime.spl`), but were never registered in the
// interpreter's extern dispatch table. Any interpreted program touching them
// died with `error: semantic: unknown extern function: rt_process_spawn_piped`
// -- the whole DAP/adapter debug path was unreachable under the interpreter.
// See doc/08_tracking/bug/interpreter_sffi_missing_piped_process_externs_2026-07-29.md
//
// Semantics are matched to the C implementation deliberately, because a
// divergence here is exactly the silent cross-engine defect class:
//   * spawn_piped -> real OS pid as the handle, -1 on failure; stdin AND
//     stdout are pipes, stderr is inherited.
//   * read_stdout is NON-BLOCKING (O_NONBLOCK) and returns "" when no data is
//     available -- it must never block, and "no data yet" is not an error.
//   * write_stdin / close_piped / is_alive return bool.
// ---------------------------------------------------------------------------

lazy_static::lazy_static! {
    /// Children spawned by `rt_process_spawn_piped`, keyed by OS pid.
    /// Kept separate from `SPAWNED_PROCESSES` because these own live pipe
    /// handles that `rt_process_wait`/`rt_process_kill` must not steal.
    static ref PIPED_PROCESSES: Mutex<HashMap<i64, PipedProcess>> = Mutex::new(HashMap::new());
}

struct PipedProcess {
    child: std::process::Child,
    stdout_state: i64,
    stdout_tail: Vec<u8>,
    exit_status: Option<std::process::ExitStatus>,
    /// Registry generation for `PipedProcessRefV1` (0 = legacy pid-only spawn).
    generation: i64,
    /// Split spawn only (`rt_process_spawn_piped_split_v1`); `child.stderr` is
    /// `None` for the legacy shape, where stderr is inherited.
    stderr_state: i64,
    stderr_tail: Vec<u8>,
}

impl PipedProcess {
    fn observe_exit(&mut self) -> std::io::Result<Option<std::process::ExitStatus>> {
        if self.exit_status.is_none() {
            self.exit_status = self.child.try_wait()?;
        }
        Ok(self.exit_status)
    }
}

fn piped_arg_pid(args: &[Value], who: &str) -> Result<i64, CompileError> {
    match args.first() {
        Some(Value::Int(n)) => Ok(*n),
        _ => Err(CompileError::runtime(format!("{who}: pid must be an integer"))),
    }
}

/// Spawn a child with piped stdin+stdout.
///
/// Callable from Simple as: `rt_process_spawn_piped(cmd: text, args: [text]) -> i64`
pub fn rt_process_spawn_piped(args: &[Value]) -> Result<Value, CompileError> {
    piped_spawn_child(args, false)
}

fn piped_spawn_child(args: &[Value], split_stderr: bool) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime(
            "rt_process_spawn_piped requires 2 arguments (cmd, args)",
        ));
    }
    let cmd = match &args[0] {
        Value::Str(s) => s.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_process_spawn_piped: cmd must be a string")),
    };
    let cmd_args: Vec<String> = match &args[1] {
        Value::Array(arr) => arr
            .iter()
            .filter_map(|item| match item {
                Value::Str(s) => Some(s.as_ref().clone()),
                _ => None,
            })
            .collect(),
        _ => {
            return Err(CompileError::runtime(
                "rt_process_spawn_piped: args must be an array of strings",
            ))
        }
    };

    let mut command = std::process::Command::new(resolve_command_path(&*cmd));
    clear_simple_child_stack_env(&mut command);
    command.args(&cmd_args);
    spawn_piped_child(command, "rt_process_spawn_piped", split_stderr)
}

/// Shared by every piped spawn form so stdio wiring and registry publication
/// cannot diverge between them.
fn spawn_piped_child(mut command: std::process::Command, who: &str, split_stderr: bool) -> Result<Value, CompileError> {
    command
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(if split_stderr {
            std::process::Stdio::piped()
        } else {
            std::process::Stdio::inherit()
        });

    match command.spawn() {
        Ok(child) => {
            let pid = child.id() as i64;
            // Match the C runtime: stdout is non-blocking, so `read_stdout`
            // can return "" instead of parking the interpreter forever.
            #[cfg(unix)]
            if let Some(out) = child.stdout.as_ref() {
                use std::os::unix::io::AsRawFd;
                let fd = out.as_raw_fd();
                unsafe {
                    let flags = libc::fcntl(fd, libc::F_GETFL);
                    if flags >= 0 {
                        libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK);
                    }
                }
            }
            if split_stderr && !piped_split_endpoints_nonblocking(&child) {
                let mut child = child;
                let _ = child.kill();
                let _ = child.wait();
                return Ok(Value::Int(-1));
            }
            PIPED_PROCESSES.lock().unwrap().insert(pid, PipedProcess {
                child,
                stdout_state: 0,
                stdout_tail: Vec::new(),
                exit_status: None,
                generation: 0,
                stderr_state: 0,
                stderr_tail: Vec::new(),
            });
            Ok(Value::Int(pid))
        }
        Err(error) => {
            if std::env::var_os("SIMPLE_PROCESS_DEBUG").is_some() {
                eprintln!("{who}: {error}");
            }
            Ok(Value::Int(-1))
        }
    }
}

// ---------------------------------------------------------------------------
// Explicit child environment + bounded readiness (piped and async). Codes are
// shared with the C owner (src/runtime/runtime_process_observer_private.h)
// and the Rust piped observer: PID > 0 / -22 rejected / -1 spawn failure, and
// wait 1 ready / 0 timeout / -2 unknown / -3 not piped / -5 OS / -22 invalid.
// ---------------------------------------------------------------------------
const CHILD_ENV_INVALID: i64 = -22;
const PIPED_WAIT_READY: i64 = 1;
const PIPED_WAIT_TIMEOUT: i64 = 0;
const PIPED_WAIT_UNKNOWN: i64 = -2;
const PIPED_WAIT_NOT_PIPED: i64 = -3;
const PIPED_WAIT_OS_ERROR: i64 = -5;
const PIPED_WAIT_INVALID: i64 = -22;
const PIPED_WAIT_MAX_MS: i64 = 86_400_000;

/// Parse `[text]` "KEY=VALUE" entries. Rejects (None) anything the C owner
/// rejects: non-text, NUL, empty key, missing '=', duplicate key (Windows keys
/// compare case-insensitively, Unix keys exactly), and the size bounds.
fn child_environment_entries(value: &Value) -> Option<Vec<(String, String)>> {
    let Value::Array(items) = value else { return None };
    if items.len() > 65_536 {
        return None;
    }
    let mut entries = Vec::with_capacity(items.len());
    let mut seen = std::collections::HashSet::new();
    let mut bytes = 0usize;
    for item in items.iter() {
        let Value::Str(text) = item else { return None };
        let text: &str = text.as_str();
        bytes = bytes.checked_add(text.len())?;
        if bytes > 4 * 1_048_576 || text.contains('\0') {
            return None;
        }
        // Windows keeps hidden per-drive cwd keys of the exact form "=C:".
        let search_from = if cfg!(windows) && text.starts_with('=') { 1 } else { 0 };
        let split = search_from + text[search_from..].find('=')?;
        let key = &text[..split];
        if key.is_empty() {
            return None;
        }
        if key.starts_with('=') {
            let b = key.as_bytes();
            if !(b.len() == 3 && b[1].is_ascii_alphabetic() && b[2] == b':') {
                return None;
            }
        }
        let identity = if cfg!(windows) { key.to_ascii_uppercase() } else { key.to_owned() };
        if !seen.insert(identity) {
            return None;
        }
        entries.push((key.to_owned(), text[split + 1..].to_owned()));
    }
    Some(entries)
}

/// Build the command for an explicit-environment spawn, or None to reject.
/// mode 0 overlays the parent environment, 1 replaces it. `_SIMPLE_STACK_SET`
/// never reaches the child. Command lookup always uses the parent PATH.
fn child_environment_command(args: &[Value], who: &str) -> Result<Option<std::process::Command>, CompileError> {
    if args.len() < 4 {
        return Err(CompileError::runtime(format!(
            "{who} requires 4 arguments (cmd, args, environment, mode)"
        )));
    }
    let (Value::Str(cmd), Value::Array(argv), Value::Int(mode)) = (&args[0], &args[1], &args[3]) else {
        return Ok(None);
    };
    let cmd: &str = cmd.as_str();
    if cmd.is_empty() || cmd.contains('\0') || (*mode != 0 && *mode != 1) {
        return Ok(None);
    }
    let Some(entries) = child_environment_entries(&args[2]) else { return Ok(None) };
    let mut arguments = Vec::with_capacity(argv.len());
    for item in argv.iter() {
        let Value::Str(text) = item else { return Ok(None) };
        if text.contains('\0') {
            return Ok(None);
        }
        arguments.push(text.as_ref().clone());
    }
    let mut command = std::process::Command::new(resolve_command_path(cmd));
    command.args(&arguments);
    if *mode == 1 {
        command.env_clear();
    }
    command.envs(entries);
    clear_simple_child_stack_env(&mut command);
    Ok(Some(command))
}

/// Callable from Simple as:
/// `rt_process_spawn_piped_environment_v1(cmd: text, args: [text], environment: [text], mode: i64) -> i64`
pub fn rt_process_spawn_piped_environment_v1(args: &[Value]) -> Result<Value, CompileError> {
    match child_environment_command(args, "rt_process_spawn_piped_environment_v1")? {
        Some(command) => spawn_piped_child(command, "rt_process_spawn_piped_environment_v1", false),
        None => Ok(Value::Int(CHILD_ENV_INVALID)),
    }
}

/// Callable from Simple as:
/// `rt_process_spawn_async_env_v1(cmd: text, args: [text], environment: [text], mode: i64) -> i64`
/// Same registry as `rt_process_spawn_async` / `rt_process_wait`.
pub fn rt_process_spawn_async_env_v1(args: &[Value]) -> Result<Value, CompileError> {
    let Some(mut command) = child_environment_command(args, "rt_process_spawn_async_env_v1")? else {
        return Ok(Value::Int(CHILD_ENV_INVALID));
    };
    command
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::inherit())
        .stderr(std::process::Stdio::inherit());
    match command.spawn() {
        Ok(child) => Ok(Value::Int(publish_spawned_process(&SPAWNED_PROCESSES, child))),
        Err(error) => {
            if std::env::var_os("SIMPLE_PROCESS_DEBUG").is_some() {
                eprintln!("rt_process_spawn_async_env_v1: {error}");
            }
            Ok(Value::Int(-1))
        }
    }
}

/// Bounded readiness of a piped child stream (1 stdout, 2 stderr).
///
/// Callable from Simple as: `rt_process_wait_readable_v1(pid: i64, stream: i64, timeout_ms: i64) -> i64`
/// The registry lock is held only to validate and duplicate the stream handle;
/// the wait runs on the private duplicate, so other piped calls never block
/// behind it and a concurrent close cannot recycle the handle under it.
pub fn rt_process_wait_readable_v1(args: &[Value]) -> Result<Value, CompileError> {
    let int_at = |i: usize| match args.get(i) {
        Some(Value::Int(n)) => Some(*n),
        _ => None,
    };
    let (Some(pid), Some(stream), Some(timeout_ms)) = (int_at(0), int_at(1), int_at(2)) else {
        return Ok(Value::Int(PIPED_WAIT_INVALID));
    };
    if pid <= 0 || (stream != 1 && stream != 2) || !(0..=PIPED_WAIT_MAX_MS).contains(&timeout_ms) {
        return Ok(Value::Int(PIPED_WAIT_INVALID));
    }
    let duplicate = {
        let map = PIPED_PROCESSES.lock().unwrap();
        let Some(process) = map.get(&pid) else {
            return Ok(Value::Int(PIPED_WAIT_UNKNOWN));
        };
        if stream == 2 {
            return Ok(Value::Int(PIPED_WAIT_NOT_PIPED));
        }
        if process.stdout_state != 0 {
            return Ok(Value::Int(PIPED_WAIT_READY));
        }
        let Some(stdout) = process.child.stdout.as_ref() else {
            return Ok(Value::Int(PIPED_WAIT_NOT_PIPED));
        };
        #[cfg(unix)]
        let duplicate = std::os::unix::io::AsFd::as_fd(stdout).try_clone_to_owned();
        #[cfg(windows)]
        let duplicate = std::os::windows::io::AsHandle::as_handle(stdout).try_clone_to_owned();
        match duplicate {
            Ok(owned) => owned,
            Err(_) => return Ok(Value::Int(PIPED_WAIT_OS_ERROR)),
        }
    };
    Ok(Value::Int(piped_wait_owned(&duplicate, timeout_ms)))
}

#[cfg(unix)]
fn piped_wait_owned(fd: &std::os::fd::OwnedFd, timeout_ms: i64) -> i64 {
    use std::os::fd::AsRawFd;
    let deadline = std::time::Instant::now() + std::time::Duration::from_millis(timeout_ms as u64);
    loop {
        let remaining = deadline.saturating_duration_since(std::time::Instant::now());
        let mut item = libc::pollfd { fd: fd.as_raw_fd(), events: libc::POLLIN, revents: 0 };
        let wait = remaining.as_millis().min(i32::MAX as u128) as i32;
        let ready = unsafe { libc::poll(&mut item, 1, wait) };
        if ready > 0 {
            return PIPED_WAIT_READY; // POLLIN/POLLHUP/POLLERR: the read decides
        }
        if ready == 0 {
            if remaining.is_zero() || std::time::Instant::now() >= deadline {
                return PIPED_WAIT_TIMEOUT;
            }
            continue;
        }
        if std::io::Error::last_os_error().kind() != std::io::ErrorKind::Interrupted {
            return PIPED_WAIT_OS_ERROR;
        }
    }
}

/// Anonymous pipes have no overlapped reads or "data pending" wait object:
/// sample PeekNamedPipe on ~1 ms against a monotonic deadline. A broken pipe
/// with nothing pending is EOF; process exit is not (grandchildren may hold
/// the write end).
#[cfg(windows)]
fn piped_wait_owned(handle: &std::os::windows::io::OwnedHandle, timeout_ms: i64) -> i64 {
    use std::os::windows::io::AsRawHandle;
    unsafe extern "system" {
        fn PeekNamedPipe(
            pipe: *mut std::ffi::c_void,
            buffer: *mut std::ffi::c_void,
            size: u32,
            read: *mut u32,
            available: *mut u32,
            left: *mut u32,
        ) -> i32;
    }
    let deadline = std::time::Instant::now() + std::time::Duration::from_millis(timeout_ms as u64);
    loop {
        let mut available: u32 = 0;
        let ok = unsafe {
            PeekNamedPipe(
                handle.as_raw_handle() as *mut std::ffi::c_void,
                std::ptr::null_mut(),
                0,
                std::ptr::null_mut(),
                &mut available,
                std::ptr::null_mut(),
            )
        };
        if ok == 0 {
            return if std::io::Error::last_os_error().raw_os_error() == Some(109) {
                PIPED_WAIT_READY
            } else {
                PIPED_WAIT_OS_ERROR
            };
        }
        if available > 0 {
            return PIPED_WAIT_READY;
        }
        let remaining = deadline.saturating_duration_since(std::time::Instant::now());
        if remaining.is_zero() {
            return PIPED_WAIT_TIMEOUT;
        }
        // std::thread::sleep uses a high-resolution waitable timer where the
        // host supports it, so a 1 ms slice is ~1 ms rather than a 15.6 ms tick.
        std::thread::sleep(remaining.min(std::time::Duration::from_millis(1)));
    }
}

/// Write to a piped child's stdin.
///
/// Callable from Simple as: `rt_process_write_stdin(pid: i64, data: text) -> bool`
pub fn rt_process_write_stdin(args: &[Value]) -> Result<Value, CompileError> {
    use std::io::Write;
    if args.len() < 2 {
        return Err(CompileError::runtime(
            "rt_process_write_stdin requires 2 arguments (pid, data)",
        ));
    }
    let pid = piped_arg_pid(args, "rt_process_write_stdin")?;
    let data = match &args[1] {
        Value::Str(s) => s.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_process_write_stdin: data must be a string")),
    };
    let mut map = PIPED_PROCESSES.lock().unwrap();
    let ok = match map.get_mut(&pid).and_then(|c| c.child.stdin.as_mut()) {
        Some(stdin) => stdin.write_all(data.as_bytes()).and_then(|()| stdin.flush()).is_ok(),
        None => false,
    };
    Ok(Value::Bool(ok))
}

/// Partial (bounded) write to a piped child's stdin.
///
/// Callable from Simple as:
/// `rt_process_write_stdin_some(pid: i64, data: text, data_len: i64, offset: i64, max_bytes: i64) -> i64`
///
/// Argument validation mirrors the C implementation EXACTLY, because the two
/// lanes must agree on the sentinel values: `-1` for a bad argument or an
/// unknown/closed child, and `0` for "offset is already at the end" (a
/// legitimate no-op, not an error).
pub fn rt_process_write_stdin_some(args: &[Value]) -> Result<Value, CompileError> {
    use std::io::Write;
    if args.len() < 5 {
        return Err(CompileError::runtime(
            "rt_process_write_stdin_some requires 5 arguments (pid, data, data_len, offset, max_bytes)",
        ));
    }
    let pid = piped_arg_pid(args, "rt_process_write_stdin_some")?;
    let data = match &args[1] {
        Value::Str(s) => s.as_ref().clone(),
        _ => {
            return Err(CompileError::runtime(
                "rt_process_write_stdin_some: data must be a string",
            ))
        }
    };
    let int_at = |i: usize, name: &str| -> Result<i64, CompileError> {
        match &args[i] {
            Value::Int(n) => Ok(*n),
            _ => Err(CompileError::runtime(format!(
                "rt_process_write_stdin_some: {name} must be an integer"
            ))),
        }
    };
    let data_len = int_at(2, "data_len")?;
    let offset = int_at(3, "offset")?;
    let max_bytes = int_at(4, "max_bytes")?;

    if pid <= 0 || data_len < 0 || offset < 0 || offset > data_len || max_bytes <= 0 {
        return Ok(Value::Int(-1));
    }
    if offset == data_len {
        return Ok(Value::Int(0));
    }

    let bytes = data.as_bytes();
    // `data_len` is the caller's view of the payload length; never read past
    // the actual buffer even if the caller over-reports it.
    let end_of_data = (data_len as usize).min(bytes.len());
    let start = (offset as usize).min(end_of_data);
    let remaining = end_of_data - start;
    let request = remaining.min(max_bytes as usize);
    if request == 0 {
        return Ok(Value::Int(0));
    }

    let mut map = PIPED_PROCESSES.lock().unwrap();
    match map.get_mut(&pid).and_then(|c| c.child.stdin.as_mut()) {
        Some(stdin) => match stdin.write(&bytes[start..start + request]) {
            Ok(n) => {
                let _ = stdin.flush();
                Ok(Value::Int(n as i64))
            }
            Err(_) => Ok(Value::Int(-1)),
        },
        None => Ok(Value::Int(-1)),
    }
}

/// Decode bytes already joined with the previous stdout tail. Malformed UTF-8
/// follows the native owner's maximal-subpart replacement policy. Only a final
/// incomplete valid prefix is retained while the OS observer is still pending.
/// Stream state is an input: decoding cannot turn data errors into I/O errors or
/// clear a genuine read failure. Valid text retains the original allocation.
fn piped_stdout_text(mut bytes: Vec<u8>, stdout_state: i64, tail: &mut Vec<u8>) -> String {
    if stdout_state == 0 {
        let mut offset = 0;
        while offset < bytes.len() {
            match std::str::from_utf8(&bytes[offset..]) {
                Ok(_) => break,
                Err(error) => {
                    offset += error.valid_up_to();
                    match error.error_len() {
                        Some(length) => offset += length,
                        None => {
                            *tail = bytes.split_off(offset);
                            break;
                        }
                    }
                }
            }
        }
    }
    match String::from_utf8(bytes) {
        Ok(text) => text,
        Err(error) => String::from_utf8_lossy(error.as_bytes()).into_owned(),
    }
}

/// Non-blocking read of whatever is currently buffered on a piped child's stdout.
///
/// Callable from Simple as: `rt_process_read_stdout(pid: i64) -> text`
/// Returns "" when the child is unknown or no data is available yet -- this is
/// the documented C behaviour, not an error.
pub fn rt_process_read_stdout(args: &[Value]) -> Result<Value, CompileError> {
    use std::io::Read;
    let pid = piped_arg_pid(args, "rt_process_read_stdout")?;
    let mut map = PIPED_PROCESSES.lock().unwrap();
    let mut out = Vec::new();
    if let Some(process) = map.get_mut(&pid) {
        if process.stdout_state != 0 {
            return Ok(Value::text(String::new()));
        }
        let Some(stdout) = process.child.stdout.as_mut() else {
            process.stdout_state = -1;
            return Ok(Value::text(String::new()));
        };
        out.append(&mut process.stdout_tail);
        let mut buf = [0u8; 8192];
        // One bounded nonblocking chunk per call, like the C owner. A noisy
        // peer must not hold the registry lock by continually refilling it.
        for _ in 0..1 {
            // Windows anonymous pipes have no O_NONBLOCK: a read with nothing
            // pending blocks until the child writes. Ask how much is waiting
            // and read only that, so "no data yet" is "" here too.
            #[cfg(windows)]
            let want = match piped_bytes_available(stdout) {
                Ok(0) => break,
                Ok(n) => n.min(buf.len()),
                Err(error) => {
                    process.stdout_state = if error.raw_os_error() == Some(109) { 1 } else { -1 };
                    break;
                }
            };
            #[cfg(not(windows))]
            let want = buf.len();
            match stdout.read(&mut buf[..want]) {
                Ok(0) => {
                    process.stdout_state = 1;
                    break;
                }
                Ok(n) => {
                    out.extend_from_slice(&buf[..n]);
                    if n < want {
                        break;
                    }
                }
                // WouldBlock is the normal "nothing yet" answer on the
                // O_NONBLOCK fd; every other error also yields "".
                Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => break,
                Err(error) if error.kind() == std::io::ErrorKind::Interrupted => break,
                Err(_) => {
                    process.stdout_state = -1;
                    break;
                }
            }
        }
        return Ok(Value::text(piped_stdout_text(out, process.stdout_state, &mut process.stdout_tail)));
    }
    Ok(Value::text(String::new()))
}

/// Preserve empty versus broken/error: only an observed broken pipe proves EOF.
#[cfg(windows)]
fn piped_bytes_available(stdout: &std::process::ChildStdout) -> std::io::Result<usize> {
    use std::os::windows::io::AsRawHandle;
    unsafe extern "system" {
        fn PeekNamedPipe(
            pipe: *mut std::ffi::c_void,
            buffer: *mut std::ffi::c_void,
            size: u32,
            read: *mut u32,
            available: *mut u32,
            left: *mut u32,
        ) -> i32;
    }
    let mut available: u32 = 0;
    let ok = unsafe {
        PeekNamedPipe(
            stdout.as_raw_handle() as *mut std::ffi::c_void,
            std::ptr::null_mut(),
            0,
            std::ptr::null_mut(),
            &mut available,
            std::ptr::null_mut(),
        )
    };
    if ok == 0 {
        Err(std::io::Error::last_os_error())
    } else {
        Ok(available as usize)
    }
}

/// Is a piped child still running?
///
/// Callable from Simple as: `rt_process_is_alive(pid: i64) -> bool`
pub fn rt_process_is_alive(args: &[Value]) -> Result<Value, CompileError> {
    let pid = piped_arg_pid(args, "rt_process_is_alive")?;
    let mut map = PIPED_PROCESSES.lock().unwrap();
    let alive = match map.get_mut(&pid) {
        // try_wait -> Ok(None) means "still running".
        Some(process) => matches!(process.observe_exit(), Ok(None)),
        None => false,
    };
    Ok(Value::Bool(alive))
}

/// Close a piped child: drop its stdin (EOF to the child), then kill+reap it.
///
/// Callable from Simple as: `rt_process_close_piped(pid: i64) -> bool`
pub fn rt_process_close_piped(args: &[Value]) -> Result<Value, CompileError> {
    let pid = piped_arg_pid(args, "rt_process_close_piped")?;
    let child = PIPED_PROCESSES.lock().unwrap().remove(&pid);
    match child {
        Some(mut process) => {
            // Dropping stdin sends EOF, giving a well-behaved child the chance
            // to exit on its own before we escalate.
            drop(process.child.stdin.take());
            let _ = process.child.kill();
            let _ = process.child.wait();
            Ok(Value::Bool(true))
        }
        None => Ok(Value::Bool(false)),
    }
}

// ---------------------------------------------------------------------------
// PipedProcessRefV1: generation-checked twin of the C registry
// (`src/runtime/runtime_process.c` rt_process_*_ref_v1). Same sentinels:
// -2 stale/unknown reference, -3 "POSIX unsupported" for liveness and close
// (a generation is not kernel group authority, so nothing is signalled or
// reaped through a reference), -1 failure.
// ---------------------------------------------------------------------------

const PIPED_REF_MAX_ARGS_V1: usize = 64;
static NEXT_PIPED_GENERATION_V1: std::sync::atomic::AtomicI64 = std::sync::atomic::AtomicI64::new(1);

fn piped_ref_int(args: &[Value], index: usize) -> i64 {
    match args.get(index) {
        Some(Value::Int(n)) => *n,
        _ => -1,
    }
}

/// True when (pid, generation) names a live generation-checked entry.
fn piped_ref_matches(map: &HashMap<i64, PipedProcess>, pid: i64, generation: i64) -> bool {
    pid > 0 && pid <= i32::MAX as i64 && generation > 0 && map.get(&pid).is_some_and(|p| p.generation == generation)
}

/// `rt_process_spawn_piped_generation_v1(cmd: text, cmd_len: i64, args: [text]) -> i64`
pub fn rt_process_spawn_piped_generation_v1(args: &[Value]) -> Result<Value, CompileError> {
    let (Some(Value::Str(cmd)), Some(Value::Int(cmd_len)), Some(Value::Array(argv))) =
        (args.first(), args.get(1), args.get(2))
    else {
        return Ok(Value::Int(-1));
    };
    if *cmd_len <= 0 || *cmd_len as usize != cmd.len() || cmd.contains('\0') || argv.len() > PIPED_REF_MAX_ARGS_V1 {
        return Ok(Value::Int(-1));
    }
    if !argv.iter().all(|a| matches!(a, Value::Str(s) if !s.contains('\0'))) {
        return Ok(Value::Int(-1));
    }
    let Value::Int(pid) = rt_process_spawn_piped(&[Value::Str(cmd.clone()), Value::Array(argv.clone())])? else {
        return Ok(Value::Int(-1));
    };
    if pid <= 0 {
        return Ok(Value::Int(-1));
    }
    let generation = NEXT_PIPED_GENERATION_V1.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    match PIPED_PROCESSES.lock().unwrap().get_mut(&pid) {
        Some(process) => process.generation = generation,
        None => return Ok(Value::Int(-1)),
    }
    Ok(Value::Int(generation))
}

/// `rt_process_piped_pid_for_generation_v1(generation: i64) -> i64` (-2 unknown).
pub fn rt_process_piped_pid_for_generation_v1(args: &[Value]) -> Result<Value, CompileError> {
    let generation = piped_ref_int(args, 0);
    if generation <= 0 {
        return Ok(Value::Int(-2));
    }
    let map = PIPED_PROCESSES.lock().unwrap();
    let pid = map
        .iter()
        .find(|(_, p)| p.generation == generation)
        .map_or(-2, |(pid, _)| *pid);
    Ok(Value::Int(pid))
}

/// `rt_process_read_stdout_ref_v1(pid, generation) -> text` ("" for a stale reference).
pub fn rt_process_read_stdout_ref_v1(args: &[Value]) -> Result<Value, CompileError> {
    let (pid, generation) = (piped_ref_int(args, 0), piped_ref_int(args, 1));
    if !piped_ref_matches(&PIPED_PROCESSES.lock().unwrap(), pid, generation) {
        return Ok(Value::text(String::new()));
    }
    rt_process_read_stdout(&[Value::Int(pid)])
}

/// `rt_process_stdout_state_ref_v1(pid, generation) -> i64` (0 deferred, 1 EOF, -1 failure, -2 stale).
pub fn rt_process_stdout_state_ref_v1(args: &[Value]) -> Result<Value, CompileError> {
    let (pid, generation) = (piped_ref_int(args, 0), piped_ref_int(args, 1));
    let map = PIPED_PROCESSES.lock().unwrap();
    if !piped_ref_matches(&map, pid, generation) {
        return Ok(Value::Int(-2));
    }
    Ok(Value::Int(map.get(&pid).map_or(-2, |p| p.stdout_state)))
}

/// `rt_process_validate_piped_ref_v1(pid, generation) -> i64` (0 valid, -2 stale).
pub fn rt_process_validate_piped_ref_v1(args: &[Value]) -> Result<Value, CompileError> {
    let (pid, generation) = (piped_ref_int(args, 0), piped_ref_int(args, 1));
    let valid = piped_ref_matches(&PIPED_PROCESSES.lock().unwrap(), pid, generation);
    Ok(Value::Int(if valid { 0 } else { -2 }))
}

// ---------------------------------------------------------------------------
// Group-stream V2 owned references (`rt_process_*_owned_v2`). The seed has no
// stream-V2 registry: it cannot reserve, bind or launch a group stream, so no
// owned slot ever exists and every owned reference is unbound. These answer
// exactly what the C owner (`src/runtime/runtime_process.c`) answers for an
// unbound slot: "" for a read, -2 (stale) for state/validate/write. No fd is
// touched. Non-POSIX hosts keep the C stub's fail-closed -1.
// ---------------------------------------------------------------------------

const PIPED_OWNED_UNBOUND_V2: i64 = if cfg!(unix) { -2 } else { -1 };

/// `rt_process_read_stdout_owned_v2(pid, generation, root, root_len, identity, identity_len) -> text`.
pub fn rt_process_read_stdout_owned_v2(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::text(String::new()))
}

/// `rt_process_stdout_state_owned_v2(pid, generation, root, root_len, identity, identity_len) -> i64`.
pub fn rt_process_stdout_state_owned_v2(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(PIPED_OWNED_UNBOUND_V2))
}

/// `rt_process_validate_piped_owned_v2(pid, generation, root, root_len, identity, identity_len) -> i64`.
pub fn rt_process_validate_piped_owned_v2(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(PIPED_OWNED_UNBOUND_V2))
}

/// `rt_process_write_stdin_some_owned_v2(pid, generation, root, root_len, identity, identity_len, data, data_len, offset, max_bytes) -> i64`.
pub fn rt_process_write_stdin_some_owned_v2(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(PIPED_OWNED_UNBOUND_V2))
}

/// `rt_process_write_stdin_some_ref_v1(pid, generation, data, data_len, offset, max_bytes) -> i64`.
pub fn rt_process_write_stdin_some_ref_v1(args: &[Value]) -> Result<Value, CompileError> {
    let (pid, generation) = (piped_ref_int(args, 0), piped_ref_int(args, 1));
    if args.len() < 6 {
        return Ok(Value::Int(-1));
    }
    if !piped_ref_matches(&PIPED_PROCESSES.lock().unwrap(), pid, generation) {
        return Ok(Value::Int(-2));
    }
    let mut forwarded = vec![Value::Int(pid)];
    forwarded.extend_from_slice(&args[2..6]);
    rt_process_write_stdin_some(&forwarded)
}

/// `rt_process_is_piped_alive_ref_v1(pid, generation) -> i64`: -3 for a live
/// reference (POSIX liveness through a generation is unsupported), -2 stale.
pub fn rt_process_is_piped_alive_ref_v1(args: &[Value]) -> Result<Value, CompileError> {
    let (pid, generation) = (piped_ref_int(args, 0), piped_ref_int(args, 1));
    let valid = piped_ref_matches(&PIPED_PROCESSES.lock().unwrap(), pid, generation);
    Ok(Value::Int(if valid { -3 } else { -2 }))
}

/// `rt_process_close_piped_ref_v1(pid, generation) -> i64`: -3 for a live
/// reference (close unsupported; descriptors and the slot are retained), -2 stale.
pub fn rt_process_close_piped_ref_v1(args: &[Value]) -> Result<Value, CompileError> {
    let (pid, generation) = (piped_ref_int(args, 0), piped_ref_int(args, 1));
    let valid = piped_ref_matches(&PIPED_PROCESSES.lock().unwrap(), pid, generation);
    Ok(Value::Int(if valid { -3 } else { -2 }))
}

// ---------------------------------------------------------------------------
// Split-stderr / byte-safe piped family. Interpreter twin of the C exports at
// the end of src/runtime/runtime_process.c (and of the Rust observer provider
// in compiler_rust/runtime/src/piped_process_observer.rs). Same contract:
//   * spawn_piped_split_v1 gives stderr its own pipe; legacy spawn inherits it.
//   * every read and write is ONE nonblocking step and never parks, so a
//     caller polling stdout and stderr in turn cannot deadlock against a child
//     that fills the other pipe (process_piped_pump_bytes_v1 is that loop);
//   * byte reads return at most min(max_bytes, 65536) bytes, [] when idle;
//   * stderr state: -2 not separately piped, -1 unknown/error, 0 open, 1 EOF.
// ---------------------------------------------------------------------------

const PIPED_BYTES_CAP_V1: usize = 65536;
const PIPED_WRITE_CHUNK_V1: usize = 4096;

/// stderr must never park the interpreter: O_NONBLOCK on unix; Windows reads
/// are gated by PeekNamedPipe instead (anonymous pipes have no O_NONBLOCK).
/// Windows split children also get PIPE_NOWAIT on stdin: the write-only handle
/// lacks FILE_READ_ATTRIBUTES, so free space cannot be queried; a PIPE_NOWAIT
/// write of <= 4 KiB is accepted whole or returns 0 (measured on Win11).
fn piped_split_endpoints_nonblocking(child: &std::process::Child) -> bool {
    #[cfg(windows)]
    {
        use std::os::windows::io::AsRawHandle;
        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn SetNamedPipeHandleState(pipe: *mut std::ffi::c_void, mode: *const u32,
                max_collection: *const u32, timeout: *const u32) -> i32;
        }
        const PIPE_NOWAIT: u32 = 1;
        let Some(stdin) = child.stdin.as_ref() else { return false };
        let ok = unsafe {
            SetNamedPipeHandleState(stdin.as_raw_handle() as *mut std::ffi::c_void, &PIPE_NOWAIT,
                std::ptr::null(), std::ptr::null())
        };
        if ok == 0 {
            return false;
        }
    }
    #[cfg(unix)]
    {
        use std::os::unix::io::AsRawFd;
        let Some(err) = child.stderr.as_ref() else { return false };
        let fd = err.as_raw_fd();
        unsafe {
            let flags = libc::fcntl(fd, libc::F_GETFL);
            flags >= 0 && libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) == 0
        }
    }
    #[cfg(not(unix))]
    {
        child.stderr.is_some()
    }
}

/// `rt_process_spawn_piped_split_v1(cmd: text, cmd_len: i64, args: [text]) -> i64`
pub fn rt_process_spawn_piped_split_v1(args: &[Value]) -> Result<Value, CompileError> {
    let (Some(Value::Str(cmd)), Some(Value::Int(cmd_len)), Some(Value::Array(argv))) =
        (args.first(), args.get(1), args.get(2))
    else {
        return Ok(Value::Int(-1));
    };
    if *cmd_len <= 0 || *cmd_len as usize != cmd.len() || cmd.contains('\0') || argv.len() > PIPED_REF_MAX_ARGS_V1 {
        return Ok(Value::Int(-1));
    }
    if !argv.iter().all(|a| matches!(a, Value::Str(s) if !s.contains('\0'))) {
        return Ok(Value::Int(-1));
    }
    piped_spawn_child(&[Value::Str(cmd.clone()), Value::Array(argv.clone())], true)
}

#[cfg(windows)]
fn piped_handle_bytes_available(handle: std::os::windows::io::RawHandle) -> std::io::Result<usize> {
    unsafe extern "system" {
        fn PeekNamedPipe(pipe: *mut std::ffi::c_void, buffer: *mut std::ffi::c_void, size: u32,
            read: *mut u32, available: *mut u32, left: *mut u32) -> i32;
    }
    let mut available: u32 = 0;
    let ok = unsafe {
        PeekNamedPipe(handle as *mut std::ffi::c_void, std::ptr::null_mut(), 0,
            std::ptr::null_mut(), &mut available, std::ptr::null_mut())
    };
    if ok == 0 { Err(std::io::Error::last_os_error()) } else { Ok(available as usize) }
}

/// One nonblocking read step. Hands back any UTF-8 tail a previous text read
/// held first, so mixing text and byte reads never drops or reorders a byte.
fn piped_read_raw(process: &mut PipedProcess, stderr: bool, cap: usize) -> Vec<u8> {
    use std::io::Read;
    let PipedProcess { child, stdout_state, stdout_tail, stderr_state, stderr_tail, .. } = process;
    let (state, tail) = if stderr { (stderr_state, stderr_tail) } else { (stdout_state, stdout_tail) };
    let take = tail.len().min(cap);
    let mut out: Vec<u8> = tail.drain(..take).collect();
    if *state != 0 || out.len() == cap {
        return out;
    }
    let want_max = cap - out.len();
    #[cfg(windows)]
    let want = {
        use std::os::windows::io::AsRawHandle;
        let handle = if stderr {
            child.stderr.as_ref().map(|h| h.as_raw_handle())
        } else {
            child.stdout.as_ref().map(|h| h.as_raw_handle())
        };
        match handle.map(piped_handle_bytes_available) {
            Some(Ok(0)) => return out,
            Some(Ok(n)) => n.min(want_max),
            Some(Err(error)) => {
                *state = if error.raw_os_error() == Some(109) { 1 } else { -1 };
                return out;
            }
            None => {
                *state = -1;
                return out;
            }
        }
    };
    #[cfg(not(windows))]
    let want = want_max;
    let reader: Option<&mut dyn Read> = if stderr {
        child.stderr.as_mut().map(|r| r as &mut dyn Read)
    } else {
        child.stdout.as_mut().map(|r| r as &mut dyn Read)
    };
    let Some(reader) = reader else {
        *state = -1;
        return out;
    };
    let start = out.len();
    out.resize(start + want, 0);
    match reader.read(&mut out[start..]) {
        Ok(0) => {
            *state = 1;
            out.truncate(start);
        }
        Ok(n) => out.truncate(start + n),
        Err(error) => {
            out.truncate(start);
            if !matches!(error.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::Interrupted) {
                *state = if error.raw_os_error() == Some(109) { 1 } else { -1 };
            }
        }
    }
    out
}

fn piped_read_bytes_export(args: &[Value], stderr: bool, who: &str) -> Result<Value, CompileError> {
    let pid = piped_arg_pid(args, who)?;
    let max_bytes = match args.get(1) {
        Some(Value::Int(n)) => *n,
        _ => return Err(CompileError::runtime(format!("{who}: max_bytes must be an integer"))),
    };
    if pid <= 0 || max_bytes <= 0 {
        return Ok(Value::byte_array(Vec::new()));
    }
    let cap = (max_bytes as u64).min(PIPED_BYTES_CAP_V1 as u64) as usize;
    let mut map = PIPED_PROCESSES.lock().unwrap();
    let bytes = match map.get_mut(&pid) {
        Some(process) if !stderr || process.child.stderr.is_some() => piped_read_raw(process, stderr, cap),
        _ => Vec::new(),
    };
    Ok(Value::byte_array(bytes))
}

/// `rt_process_read_stdout_bytes_v1(pid: i64, max_bytes: i64) -> [u8]`
pub fn rt_process_read_stdout_bytes_v1(args: &[Value]) -> Result<Value, CompileError> {
    piped_read_bytes_export(args, false, "rt_process_read_stdout_bytes_v1")
}

/// `rt_process_read_stderr_bytes_v1(pid: i64, max_bytes: i64) -> [u8]`
pub fn rt_process_read_stderr_bytes_v1(args: &[Value]) -> Result<Value, CompileError> {
    piped_read_bytes_export(args, true, "rt_process_read_stderr_bytes_v1")
}

/// `rt_process_read_stderr(pid: i64) -> text`: stderr twin of
/// `rt_process_read_stdout`. Text holds back an incomplete UTF-8 tail until
/// the next read; at EOF it is flushed lossily.
pub fn rt_process_read_stderr(args: &[Value]) -> Result<Value, CompileError> {
    let pid = piped_arg_pid(args, "rt_process_read_stderr")?;
    let mut map = PIPED_PROCESSES.lock().unwrap();
    let Some(process) = map.get_mut(&pid) else { return Ok(Value::text(String::new())) };
    if process.child.stderr.is_none() {
        return Ok(Value::text(String::new()));
    }
    let mut held = piped_read_raw(process, true, 8192);
    if process.stderr_state != 0 {
        return Ok(Value::text(String::from_utf8_lossy(&held).into_owned()));
    }
    // Keep at most 3 trailing bytes of an incomplete UTF-8 sequence for later.
    let valid = match std::str::from_utf8(&held) {
        Ok(_) => held.len(),
        Err(e) if e.error_len().is_none() => e.valid_up_to(),
        Err(_) => held.len(),
    };
    process.stderr_tail = held.split_off(valid);
    Ok(Value::text(String::from_utf8_lossy(&held).into_owned()))
}

/// `rt_process_stderr_state_v1(pid: i64) -> i64`
pub fn rt_process_stderr_state_v1(args: &[Value]) -> Result<Value, CompileError> {
    let pid = piped_arg_pid(args, "rt_process_stderr_state_v1")?;
    let map = PIPED_PROCESSES.lock().unwrap();
    Ok(Value::Int(match map.get(&pid) {
        None => -1,
        Some(process) if process.child.stderr.is_none() => -2,
        Some(process) if process.stderr_state == 1 && !process.stderr_tail.is_empty() => 0,
        Some(process) => process.stderr_state,
    }))
}

/// Bytes the child stdin pipe accepts right now without parking.
#[cfg(unix)]
fn piped_stdin_writable_now(stdin: &std::process::ChildStdin, request: usize) -> usize {
    use std::os::unix::io::AsRawFd;
    let mut poll = libc::pollfd { fd: stdin.as_raw_fd(), events: libc::POLLOUT, revents: 0 };
    let ready = unsafe { libc::poll(&mut poll, 1, 0) };
    // POLLOUT on a pipe means at least PIPE_BUF bytes fit; never ask for more.
    if ready == 1 && poll.revents & libc::POLLOUT != 0 { request.min(libc::PIPE_BUF) } else { 0 }
}

/// Windows: split children carry PIPE_NOWAIT on stdin (see
/// piped_split_endpoints_nonblocking), so a <= 4 KiB write never parks; legacy
/// children are blocking and refused by the caller.
#[cfg(windows)]
fn piped_stdin_writable_now(_stdin: &std::process::ChildStdin, request: usize) -> usize {
    request
}

/// `rt_process_write_stdin_bytes_some_v1(pid: i64, data: [u8], offset: i64, max_bytes: i64) -> i64`
/// One nonblocking step: count accepted (0 = pipe full), -1 bad argument/unknown child.
pub fn rt_process_write_stdin_bytes_some_v1(args: &[Value]) -> Result<Value, CompileError> {
    use std::io::Write;
    let pid = piped_arg_pid(args, "rt_process_write_stdin_bytes_some_v1")?;
    let int_at = |i: usize| match args.get(i) { Some(Value::Int(n)) => Some(*n), _ => None };
    let (Some(offset), Some(max_bytes)) = (int_at(2), int_at(3)) else {
        return Err(CompileError::runtime(
            "rt_process_write_stdin_bytes_some_v1: offset and max_bytes must be integers",
        ));
    };
    let Some(data) = args.get(1) else { return Ok(Value::Int(-1)) };
    let owned;
    let bytes: &[u8] = match data.byte_array_view() {
        Some(view) => view,
        None => match data.try_array_bytes() {
            Some(vec) => { owned = vec; &owned }
            None => return Ok(Value::Int(-1)),
        },
    };
    if pid <= 0 || offset < 0 || max_bytes <= 0 || offset as u64 > bytes.len() as u64 {
        return Ok(Value::Int(-1));
    }
    let start = offset as usize;
    if start == bytes.len() {
        return Ok(Value::Int(0));
    }
    let request = (bytes.len() - start).min(max_bytes as usize).min(PIPED_WRITE_CHUNK_V1);
    let mut map = PIPED_PROCESSES.lock().unwrap();
    let Some(process) = map.get_mut(&pid) else { return Ok(Value::Int(-1)) };
    // Windows legacy children have a blocking stdin; only split spawns are nonblocking.
    if cfg!(windows) && process.child.stderr.is_none() {
        return Ok(Value::Int(-1));
    }
    let Some(stdin) = process.child.stdin.as_mut() else { return Ok(Value::Int(-1)) };
    let now = piped_stdin_writable_now(stdin, request);
    if now == 0 {
        return Ok(Value::Int(0));
    }
    match stdin.write(&bytes[start..start + now]) {
        Ok(n) => Ok(Value::Int(n as i64)),
        Err(error) if matches!(error.kind(), std::io::ErrorKind::Interrupted | std::io::ErrorKind::WouldBlock) => Ok(Value::Int(0)),
        Err(_) => Ok(Value::Int(-1)),
    }
}

/// `rt_process_close_stdin_v1(pid: i64) -> i64`
/// Closes the child stdin write end so EOF-driven children observe EOF; 0 on success, -1 on unknown child.
pub fn rt_process_close_stdin_v1(args: &[Value]) -> Result<Value, CompileError> {
    let pid = piped_arg_pid(args, "rt_process_close_stdin_v1")?;
    if pid <= 0 {
        return Ok(Value::Int(-1));
    }
    let mut map = PIPED_PROCESSES.lock().unwrap();
    let Some(process) = map.get_mut(&pid) else {
        return Ok(Value::Int(-1));
    };
    let _ = process.child.stdin.take();
    Ok(Value::Int(0))
}

/// Read the same owned stream state consumed by process_read_stdout_result.
pub fn rt_process_stdout_state(args: &[Value]) -> Result<Value, CompileError> {
    let pid = piped_arg_pid(args, "rt_process_stdout_state")?;
    let map = PIPED_PROCESSES.lock().unwrap();
    Ok(Value::Int(map.get(&pid).map_or(-1, |process| process.stdout_state)))
}

/// ABI v1: [version, state, exit_code, OS_error]. Pending is not exit zero.
/// The piped owner and observed stdout EOF are required; async wait owns a
/// different registry and must never consume this child.
pub fn rt_process_piped_exit_status_value(args: &[Value]) -> Result<Value, CompileError> {
    let pid = piped_arg_pid(args, "rt_process_piped_exit_status_value")?;
    let receipt = |state, code, error| Value::array(vec![
        Value::Int(1), Value::Int(state), Value::Int(code), Value::Int(error),
    ]);
    #[cfg(windows)]
    let (invalid, unknown, read_error) = (87, 6, 30);
    #[cfg(not(windows))]
    let (invalid, unknown, read_error) = (libc::EINVAL as i64, libc::EINVAL as i64, libc::EIO as i64);
    if pid <= 0 {
        return Ok(receipt(-1, 0, invalid));
    }
    #[cfg(windows)]
    if pid > u32::MAX as i64 {
        return Ok(receipt(-1, 0, invalid));
    }
    let mut map = PIPED_PROCESSES.lock().unwrap();
    let Some(process) = map.get_mut(&pid) else {
        return Ok(receipt(-1, 0, unknown));
    };
    if process.stdout_state < 0 {
        return Ok(receipt(-1, 0, read_error));
    }
    if process.stdout_state != 1 {
        return Ok(receipt(0, 0, 0));
    }
    match process.observe_exit() {
        Ok(None) => Ok(receipt(0, 0, 0)),
        Ok(Some(status)) => {
            #[cfg(unix)]
            let code = {
                use std::os::unix::process::ExitStatusExt;
                match (status.code(), status.signal()) {
                    (Some(code), _) => i64::from(code),
                    (_, Some(signal)) => 128 + i64::from(signal),
                    _ => return Ok(receipt(-1, 0, libc::EINVAL as i64)),
                }
            };
            #[cfg(not(unix))]
            let code = match status.code() {
                Some(code) => i64::from(code as u32),
                None => return Ok(receipt(-1, 0, 13)), // ERROR_INVALID_DATA
            };
            Ok(receipt(1, code, 0))
        }
        Err(error) => Ok(receipt(-1, 0, error.raw_os_error().map(i64::from).unwrap_or(read_error))),
    }
}

/// Get platform name
///
/// Callable from Simple as: `rt_platform_name()`
///
/// # Returns
/// * String: "linux", "macos", "windows", etc.
pub fn rt_platform_name(_args: &[Value]) -> Result<Value, CompileError> {
    unsafe {
        let result = sffi_platform_name();
        Ok(runtime_to_value(result))
    }
}

/// Get native package host evidence string
///
/// Callable from Simple as: `rt_package_host_evidence()`
///
/// # Returns
/// * String: "<triple>|<arch>|<libc>|<libc_version>" or "" when unsupported
pub fn rt_package_host_evidence(_args: &[Value]) -> Result<Value, CompileError> {
    unsafe {
        let result = sffi_package_host_evidence();
        Ok(runtime_to_value(result))
    }
}

/// Enable ANSI virtual terminal processing on Windows
///
/// Callable from Simple as: `rt_term_enable_ansi()`
///
/// # Returns
/// * Bool: always true
pub fn rt_term_enable_ansi(_args: &[Value]) -> Result<Value, CompileError> {
    unsafe {
        let result = sffi_term_enable_ansi();
        Ok(runtime_to_value(result))
    }
}

/// Get terminal size (columns, rows)
///
/// Callable from Simple as: `rt_term_get_size()`
///
/// # Returns
/// * Tuple(Int, Int): (columns, rows), falls back to (80, 24) if detection fails
pub fn rt_term_get_size(_args: &[Value]) -> Result<Value, CompileError> {
    let (cols, rows) = get_terminal_size_impl();
    Ok(Value::Tuple(vec![Value::Int(cols as i64), Value::Int(rows as i64)]))
}

/// Platform-specific terminal size detection
fn get_terminal_size_impl() -> (i32, i32) {
    #[cfg(unix)]
    {
        unsafe {
            let mut ws: libc::winsize = std::mem::zeroed();
            if libc::ioctl(libc::STDOUT_FILENO, libc::TIOCGWINSZ, &mut ws) == 0 && ws.ws_col > 0 && ws.ws_row > 0 {
                return (ws.ws_col as i32, ws.ws_row as i32);
            }
        }
    }
    #[cfg(windows)]
    {
        use std::os::windows::io::AsRawHandle;
        extern "system" {
            fn GetConsoleScreenBufferInfo(handle: isize, info: *mut ConsoleScreenBufferInfo) -> i32;
        }
        #[repr(C)]
        struct Coord {
            x: i16,
            y: i16,
        }
        #[repr(C)]
        struct SmallRect {
            left: i16,
            top: i16,
            right: i16,
            bottom: i16,
        }
        #[repr(C)]
        struct ConsoleScreenBufferInfo {
            size: Coord,
            cursor_position: Coord,
            attributes: u16,
            window: SmallRect,
            maximum_window_size: Coord,
        }
        let handle = std::io::stdout().as_raw_handle() as isize;
        unsafe {
            let mut info: ConsoleScreenBufferInfo = std::mem::zeroed();
            if GetConsoleScreenBufferInfo(handle, &mut info) != 0 {
                let cols = info.window.right - info.window.left + 1;
                let rows = info.window.bottom - info.window.top + 1;
                if cols > 0 && rows > 0 {
                    return (cols as i32, rows as i32);
                }
            }
        }
    }
    // Fallback
    (80, 24)
}

/// Exit the process with given exit code
///
/// Callable from Simple as: `rt_exit(code)`
///
/// # Arguments
/// * `args` - Evaluated arguments [code: Int]
pub fn rt_exit(args: &[Value]) -> Result<Value, CompileError> {
    let code = match args.first() {
        Some(Value::Int(n)) => *n as i32,
        _ => 1,
    };
    std::process::exit(code);
}

/// `rt_debug_exit_success()`: hosted equivalent of the baremetal QEMU
/// isa-debug-exit "success" write — flush and exit 0.
pub fn rt_debug_exit_success(_args: &[Value]) -> Result<Value, CompileError> {
    use std::io::Write;
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();
    std::process::exit(0);
}

#[cfg(unix)]
fn shell_command(cmd: &str) -> std::process::Command {
    let mut command = std::process::Command::new(resolve_command_path("/bin/sh"));
    command.arg("-c").arg(cmd);
    command
}

#[cfg(windows)]
fn shell_command(cmd: &str) -> std::process::Command {
    let mut command = std::process::Command::new("cmd");
    command.arg("/C").arg(cmd);
    command
}

thread_local! {
    /// Exit code of the most recent `rt_shell_exec` call on this thread.
    /// Backs the stateful `rt_shell_exec(cmd)` + `rt_shell_exit_code()`
    /// two-call convention used by test_daemon adapters and the T32 hardware
    /// helpers (the majority of real `rt_shell_exec` call sites).
    static LAST_SHELL_EXIT_CODE: std::cell::Cell<i64> = std::cell::Cell::new(0);
}

/// Execute `cmd` through the platform shell (`sh -c` on Unix, `cmd /C` on
/// Windows), returning captured stdout as text. The real exit code is
/// stashed on this thread for a follow-up `rt_shell_exit_code()` call.
///
/// Callable from Simple as: `rt_shell_exec(cmd)`.
///
/// Shell metacharacters (pipes, redirection, quoting) in `cmd` are honored by
/// design -- real callers rely on this (e.g. trailing `2>/dev/null`). As with
/// any shell_exec-style primitive, passing unsanitized/untrusted input as
/// `cmd` is command injection; that risk is inherent to the primitive's
/// contract (same shape as `rt_process_run`/the pre-existing `spl_shell`
/// runtime helper), not something introduced or "fixed" here.
///
/// # Returns
/// * Text - captured stdout (stderr is discarded; see `rt_shell_exec_tuple`
///   for a variant that also returns stderr)
pub fn rt_shell_exec(args: &[Value]) -> Result<Value, CompileError> {
    let cmd = match args.first() {
        Some(Value::Str(s)) => s.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_shell_exec: cmd must be a string")),
    };

    let mut command = shell_command(&cmd);
    clear_simple_child_stack_env(&mut command);
    let output = command.stdin(std::process::Stdio::null()).output();

    match output {
        Ok(out) => {
            let stdout = String::from_utf8_lossy(&out.stdout).to_string();
            let exit_code = out.status.code().unwrap_or(-1) as i64;
            LAST_SHELL_EXIT_CODE.with(|c| c.set(exit_code));
            Ok(Value::text(stdout))
        }
        Err(_) => {
            LAST_SHELL_EXIT_CODE.with(|c| c.set(-1));
            Ok(Value::text(String::new()))
        }
    }
}

/// Return the exit code recorded by the most recent `rt_shell_exec` call on
/// this thread (0 if `rt_shell_exec` has not been called yet on this
/// thread).
///
/// Callable from Simple as: `rt_shell_exit_code()`.
pub fn rt_shell_exit_code(_args: &[Value]) -> Result<Value, CompileError> {
    Ok(Value::Int(LAST_SHELL_EXIT_CODE.with(|c| c.get())))
}

/// Execute `cmd` through the platform shell and capture stdout, stderr, and
/// exit code as a single atomic tuple -- the convention declared by
/// `src/lib/nogc_sync_mut/terminal/relay_terminal.spl` and
/// `src/lib/nogc_sync_mut/terminal/power/{host_power,relay_power}.spl`
/// (`extern fn rt_shell_exec_tuple(cmd: text) -> (text, text, i64)`).
///
/// Kept as a distinct name/registration from `rt_shell_exec` rather than
/// overloading one dispatch-table entry with two incompatible return shapes
/// (`text` vs a 3-tuple) -- the interpreter's extern dispatch is by bare
/// name only, so the two conventions cannot share an entry safely.
///
/// # Returns
/// * Tuple of (stdout: Text, stderr: Text, exit_code: Int)
pub fn rt_shell_exec_tuple(args: &[Value]) -> Result<Value, CompileError> {
    let cmd = match args.first() {
        Some(Value::Str(s)) => s.as_ref().clone(),
        _ => return Err(CompileError::runtime("rt_shell_exec_tuple: cmd must be a string")),
    };

    let mut command = shell_command(&cmd);
    clear_simple_child_stack_env(&mut command);
    let output = command.stdin(std::process::Stdio::null()).output();

    match output {
        Ok(out) => {
            let stdout = String::from_utf8_lossy(&out.stdout).to_string();
            let stderr = String::from_utf8_lossy(&out.stderr).to_string();
            let exit_code = out.status.code().unwrap_or(-1) as i64;
            Ok(Value::Tuple(vec![
                Value::text(stdout),
                Value::text(stderr),
                Value::Int(exit_code),
            ]))
        }
        Err(_) => Ok(Value::Tuple(vec![
            Value::text(String::new()),
            Value::text(String::new()),
            Value::Int(-1),
        ])),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    fn piped_text_chunk(tail: &mut Vec<u8>, chunk: &[u8], state: i64) -> String {
        let mut bytes = Vec::new();
        bytes.append(tail);
        bytes.extend_from_slice(chunk);
        piped_stdout_text(bytes, state, tail)
    }

    #[test]
    fn piped_stdout_replaces_invalid_byte_without_retaining_it() {
        let mut tail = Vec::new();
        assert_eq!(piped_text_chunk(&mut tail, &[0xff], 0), "\u{fffd}");
        assert!(tail.is_empty());
    }

    #[test]
    fn piped_stdout_replaces_maximal_subparts_and_truncated_eof() {
        let mut tail = Vec::new();
        assert_eq!(piped_text_chunk(&mut tail, &[0xe1, 0x80, 0x41, 0xe2, 0x82], 1),
            "\u{fffd}A\u{fffd}");
        assert!(tail.is_empty());
    }

    #[test]
    fn piped_stdout_scans_invalid_subparts_before_retaining_valid_suffix() {
        let mut tail = Vec::new();
        assert_eq!(piped_text_chunk(&mut tail, &[0xe1, 0x80, 0x41, 0xe2, 0x82], 0),
            "\u{fffd}A");
        assert_eq!(tail, vec![0xe2, 0x82]);
        assert_eq!(piped_text_chunk(&mut tail, &[0xac], 1), "\u{20ac}");
        assert!(tail.is_empty());
    }

    #[test]
    fn piped_stdout_scans_multiple_invalid_subparts_before_four_byte_tail() {
        let mut tail = Vec::new();
        assert_eq!(piped_text_chunk(&mut tail, &[0xff, 0xe1, 0x80, 0x41, 0xfe, 0xf0, 0x9f], 0),
            "\u{fffd}\u{fffd}A\u{fffd}");
        assert_eq!(tail, vec![0xf0, 0x9f]);
        assert_eq!(piped_text_chunk(&mut tail, &[0x98, 0x80], 1), "\u{1f600}");
        assert!(tail.is_empty());
    }

    #[test]
    fn piped_stdout_keeps_ready_and_split_scalar_without_premature_replacement() {
        let mut tail = Vec::new();
        assert_eq!(piped_text_chunk(&mut tail, b"ready\n\xe2\x82", 0), "ready\n");
        assert_eq!(tail, vec![0xe2, 0x82]);
        // An empty pending poll must not flush the still-valid suffix.
        assert_eq!(piped_text_chunk(&mut tail, &[], 0), "");
        assert_eq!(tail, vec![0xe2, 0x82]);
        assert_eq!(piped_text_chunk(&mut tail, &[0xac], 1), "\u{20ac}");
        assert!(tail.is_empty());
    }

    #[test]
    fn piped_stdout_flushes_retained_suffix_at_real_eof_or_read_failure() {
        for state in [1, -1] {
            let mut tail = vec![0xe2, 0x82];
            assert_eq!(piped_text_chunk(&mut tail, &[], state), "\u{fffd}");
            assert!(tail.is_empty());
        }
    }

    #[test]
    fn piped_stdout_does_not_defer_impossible_utf8_prefixes() {
        let mut tail = Vec::new();
        assert_eq!(piped_text_chunk(&mut tail, &[0xe0, 0x80, 0x80], 0),
            "\u{fffd}\u{fffd}\u{fffd}");
        assert!(tail.is_empty());
    }

    #[test]
    fn piped_stdout_valid_text_reuses_allocation_and_preserves_nul() {
        let bytes = b"valid\0text".to_vec();
        let pointer = bytes.as_ptr();
        let mut tail = Vec::new();
        let text = piped_stdout_text(bytes, 0, &mut tail);
        assert_eq!(text.as_bytes(), b"valid\0text");
        assert_eq!(text.as_ptr(), pointer);
        assert!(tail.is_empty());
    }

    fn piped_dispatch(name: &str, args: &[Value]) -> Value {
        let handler = crate::interpreter::interpreter_extern::EXTERN_DISPATCH
            .get(name).unwrap_or_else(|| panic!("missing public extern {name}"));
        handler(args, &mut crate::value::Env::new(), &mut HashMap::new(),
            &mut HashMap::new(), &HashMap::new(), &HashMap::new()).unwrap()
    }

    #[test]
    fn piped_exit_receipt_requires_eof_and_preserves_real_exit_and_registry() {
        use std::time::{Duration, Instant};
        for exit in [0, 7, 259] {
            // POSIX exit status is one byte; Windows must preserve 259 rather
            // than misclassify STILL_ACTIVE's numeric value as pending.
            #[cfg(unix)]
            if exit == 259 { continue; }
            let (cmd, script) = if cfg!(windows) {
                ("cmd.exe", vec!["/C".to_string(), format!("echo receipt-marker& exit /b {exit}")])
            } else {
                ("/bin/sh", vec!["-c".to_string(), format!("printf receipt-marker; exit {exit}")])
            };
            let Value::Int(pid) = piped_dispatch("rt_process_spawn_piped", &[
                Value::text(cmd.to_string()),
                Value::array(script.into_iter().map(Value::text).collect::<Vec<_>>()),
            ]) else { panic!("expected pid"); };
            assert!(pid > 0);
            let args = [Value::Int(pid)];
            // Neither waiting on the async registry nor liveness may steal
            // this owner's child. A completed process still needs observed EOF.
            assert!(!SPAWNED_PROCESSES.lock().unwrap().contains_key(&pid));
            let deadline = Instant::now() + Duration::from_secs(5);
            while rt_process_is_alive(&args).unwrap() == Value::Bool(true) {
                assert!(Instant::now() < deadline, "child did not exit");
                std::thread::sleep(Duration::from_millis(5));
            }
            assert_eq!(piped_dispatch("rt_process_stdout_state", &args), Value::Int(0));
            assert_eq!(piped_dispatch("rt_process_piped_exit_status_value", &args),
                Value::array(vec![Value::Int(1), Value::Int(0), Value::Int(0), Value::Int(0)]));
            let mut output = String::new();
            let expected = Value::array(vec![Value::Int(1), Value::Int(1), Value::Int(exit), Value::Int(0)]);
            loop {
                let Value::Str(chunk) = piped_dispatch("rt_process_read_stdout", &args) else { panic!("expected text"); };
                output.push_str(&chunk);
                if piped_dispatch("rt_process_piped_exit_status_value", &args) == expected { break; }
                assert!(Instant::now() < deadline, "EOF/status not observed");
                std::thread::sleep(Duration::from_millis(5));
            }
            assert_eq!(output.trim(), "receipt-marker");
            assert_eq!(piped_dispatch("rt_process_stdout_state", &args), Value::Int(1));
            for _ in 0..3 {
                assert_eq!(piped_dispatch("rt_process_read_stdout", &args), Value::text(String::new()));
                assert_eq!(piped_dispatch("rt_process_stdout_state", &args), Value::Int(1));
                assert_eq!(piped_dispatch("rt_process_piped_exit_status_value", &args), expected);
            }
            assert_eq!(piped_dispatch("rt_process_close_piped", &args), Value::Bool(true));
            assert_eq!(piped_dispatch("rt_process_stdout_state", &args), Value::Int(-1));
            let Value::Array(receipt) = rt_process_piped_exit_status_value(&args).unwrap() else { panic!("expected receipt"); };
            assert_eq!(receipt[1], Value::Int(-1));
            assert_eq!(receipt[2], Value::Int(0));
            assert_ne!(receipt[3], Value::Int(0));
        }
    }

    #[test]
    fn piped_exit_receipt_rejects_unknown_and_invalid_owners() {
        for pid in [-1, 0, i64::MAX] {
            assert_eq!(piped_dispatch("rt_process_stdout_state", &[Value::Int(pid)]), Value::Int(-1));
            let Value::Array(receipt) = rt_process_piped_exit_status_value(&[Value::Int(pid)]).unwrap() else { panic!("expected receipt"); };
            assert_eq!(receipt.len(), 4);
            assert_eq!(receipt[0], Value::Int(1));
            assert_eq!(receipt[1], Value::Int(-1));
            assert_eq!(receipt[2], Value::Int(0));
            assert_ne!(receipt[3], Value::Int(0));
        }
    }

    #[cfg(unix)]
    #[test]
    fn piped_dispatch_replaces_real_invalid_utf8_and_reports_clean_exit() {
        use std::time::{Duration, Instant};
        let Value::Int(pid) = piped_dispatch("rt_process_spawn_piped", &[
            Value::text("/bin/sh".to_string()),
            Value::array(vec![Value::text("-c".to_string()),
                Value::text("printf '\\377'; exit 0".to_string())]),
        ]) else { panic!("expected pid"); };
        assert!(pid > 0);
        let args = [Value::Int(pid)];
        let deadline = Instant::now() + Duration::from_secs(5);
        let mut output = String::new();
        let expected = Value::array(vec![Value::Int(1), Value::Int(1), Value::Int(0), Value::Int(0)]);
        loop {
            let Value::Str(chunk) = piped_dispatch("rt_process_read_stdout", &args) else { panic!("expected text"); };
            output.push_str(&chunk);
            assert_ne!(piped_dispatch("rt_process_stdout_state", &args), Value::Int(-1),
                "malformed bytes are replacement text, not a read failure");
            if piped_dispatch("rt_process_piped_exit_status_value", &args) == expected { break; }
            assert!(Instant::now() < deadline, "replacement/EOF/exit receipt not observed");
            std::thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(output, "\u{fffd}");
        assert_eq!(piped_dispatch("rt_process_stdout_state", &args), Value::Int(1));
        assert_eq!(piped_dispatch("rt_process_piped_exit_status_value", &args), expected);
        assert_eq!(piped_dispatch("rt_process_close_piped", &args), Value::Bool(true));
    }

    #[cfg(unix)]
    #[test]
    fn spawned_process_publication_failure_reaps_child_and_returns_error() {
        let registry = Mutex::new(HashMap::new());
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _guard = registry.lock().unwrap();
            panic!("poison process registry");
        }));
        let child = std::process::Command::new(resolve_command_path("/bin/sh"))
            .args(["-c", "sleep 30"])
            .spawn()
            .expect("spawn sabotage child");
        let pid = child.id() as libc::pid_t;

        assert_eq!(publish_spawned_process(&registry, child), -1);
        assert_eq!(
            unsafe { libc::kill(pid, 0) },
            -1,
            "child must be reaped before failure is returned"
        );
    }

    #[test]
    fn async_spawn_rejects_non_text_arguments() {
        let result = rt_process_spawn_async(&[
            Value::text(if cfg!(windows) { "cmd.exe" } else { "/bin/true" }.to_string()),
            Value::array(vec![Value::Int(7)]),
        ]);
        assert!(result.is_err());
    }

    #[cfg(unix)]
    #[test]
    fn process_wait_timeout_keeps_child_tracked_until_killed() {
        let pid = rt_process_spawn_async(&[
            Value::text("/bin/sh".to_string()),
            Value::array(vec![
                Value::text("-c".to_string()),
                Value::text("sleep 30".to_string()),
            ]),
        ])
        .expect("spawn")
        .as_int()
        .expect("pid");
        assert!(pid > 0);
        assert_eq!(
            rt_process_wait(&[Value::Int(pid), Value::Int(10)]).unwrap(),
            Value::Int(-2)
        );
        assert_eq!(rt_process_is_running(&[Value::Int(pid)]).unwrap(), Value::Bool(true));
        assert_eq!(rt_process_kill(&[Value::Int(pid)]).unwrap(), Value::Bool(true));
        assert_eq!(rt_process_is_running(&[Value::Int(pid)]).unwrap(), Value::Bool(false));
    }

    #[test]
    fn test_sys_get_args() {
        // Should return an array
        let result = sys_get_args(&[]);
        assert!(result.is_ok());
        // Value type depends on runtime implementation
    }

    #[cfg(unix)]
    #[test]
    fn shell_exec_captures_stdout_and_exit_code_via_shell() {
        let out = rt_shell_exec(&[Value::text("echo hello".to_string())]).expect("rt_shell_exec should succeed");
        let Value::Str(stdout) = out else {
            panic!("expected text result, got {out:?}");
        };
        assert_eq!(stdout.as_str().trim(), "hello");
        assert_eq!(
            rt_shell_exit_code(&[]).unwrap(),
            Value::Int(0),
            "rt_shell_exit_code must reflect the last rt_shell_exec call"
        );
    }

    #[cfg(unix)]
    #[test]
    fn shell_exec_records_nonzero_exit_code() {
        let _ = rt_shell_exec(&[Value::text("exit 7".to_string())])
            .expect("rt_shell_exec should succeed even on nonzero exit");
        assert_eq!(rt_shell_exit_code(&[]).unwrap(), Value::Int(7));
    }

    #[cfg(unix)]
    #[test]
    fn shell_exec_honors_shell_metacharacters() {
        // Real callers (e.g. container_adapter.spl) rely on pipes/redirection
        // being interpreted, not passed literally to argv[1].
        let out = rt_shell_exec(&[Value::text("echo one; echo two 1>&2 2>/dev/null".to_string())])
            .expect("rt_shell_exec should succeed");
        let Value::Str(stdout) = out else {
            panic!("expected text result, got {out:?}");
        };
        assert_eq!(stdout.as_str().trim(), "one");
    }

    #[cfg(unix)]
    #[test]
    fn shell_exec_tuple_returns_stdout_stderr_and_exit_code_separately() {
        let result = rt_shell_exec_tuple(&[Value::text("printf out; printf err 1>&2; exit 3".to_string())])
            .expect("rt_shell_exec_tuple should succeed");
        let Value::Tuple(parts) = result else {
            panic!("expected tuple result, got {result:?}");
        };
        assert_eq!(parts.len(), 3);
        let Value::Str(stdout) = &parts[0] else {
            panic!("expected stdout string");
        };
        let Value::Str(stderr) = &parts[1] else {
            panic!("expected stderr string");
        };
        let Value::Int(exit_code) = parts[2] else {
            panic!("expected exit code int");
        };
        assert_eq!(stdout.as_str(), "out");
        assert_eq!(stderr.as_str(), "err");
        assert_eq!(exit_code, 3);
    }

    #[cfg(unix)]
    #[test]
    fn test_process_run_clears_simple_stack_env_for_children() {
        unsafe {
            std::env::set_var("_SIMPLE_STACK_SET", "1");
        }
        let result = rt_process_run(&[
            Value::text("/bin/sh".to_string()),
            Value::array(vec![
                Value::text("-c".to_string()),
                Value::text(
                    "if env | grep '^_SIMPLE_STACK_SET=' >/dev/null; then printf present; else printf unset; fi"
                        .to_string(),
                ),
            ]),
        ])
        .expect("rt_process_run should succeed");

        let Value::Tuple(parts) = result else {
            panic!("expected tuple result");
        };
        assert_eq!(parts.len(), 3);
        let Value::Str(stdout) = &parts[0] else {
            panic!("expected stdout string");
        };
        let Value::Int(exit_code) = parts[2] else {
            panic!("expected exit code int");
        };

        assert_eq!(stdout.as_str(), "unset");
        assert_eq!(exit_code, 0);
        unsafe {
            std::env::remove_var("_SIMPLE_STACK_SET");
        }
    }

    /// -1 is the documented "unlimited" bound (C runtime contract; std
    /// process_run passes it on Windows). It must run the child, not error.
    #[test]
    fn process_run_bounded_accepts_minus_one_as_unlimited() {
        let (cmd, script) = if cfg!(windows) {
            ("cmd.exe", vec!["/C", "echo bounded-ok"])
        } else {
            ("/bin/sh", vec!["-c", "echo bounded-ok"])
        };
        let result = rt_process_run_bounded(&[
            Value::text(cmd.to_string()),
            Value::array(
                script.into_iter().map(|s| Value::text(s.to_string())).collect::<Vec<Value>>(),
            ),
            Value::Int(0),
            Value::Int(-1),
        ])
        .expect("-1 must be accepted as unlimited");
        let Value::Tuple(parts) = result else {
            panic!("expected tuple");
        };
        assert_eq!(parts[2], Value::Int(0));
        let Value::Str(stdout) = &parts[0] else {
            panic!("expected stdout string");
        };
        assert!(stdout.contains("bounded-ok"), "stdout: {}", stdout);
        assert!(rt_process_run_bounded(&[
            Value::text(cmd.to_string()),
            Value::array(vec![]),
            Value::Int(0),
            Value::Int(-2),
        ])
        .is_err());
    }

    #[cfg(unix)]
    #[test]
    fn process_run_bounded_drains_flooding_streams_with_head_and_tail() {
        let result = rt_process_run_bounded(&[
            Value::text("/bin/sh".to_string()),
            Value::array(vec![
                Value::text("-c".to_string()),
                Value::text(
                    "printf HEAD; head -c 10000 /dev/zero | tr '\\0' x; printf TAIL; printf HEAD >&2; head -c 10000 /dev/zero | tr '\\0' y >&2; printf TAIL >&2"
                        .to_string(),
                ),
            ]),
            Value::Int(5_000),
            Value::Int(64),
        ])
        .unwrap();
        let Value::Tuple(parts) = result else {
            panic!("expected tuple");
        };
        assert_eq!(parts[2], Value::Int(0));
        for part in &parts[..2] {
            let Value::Str(output) = part else {
                panic!("expected string");
            };
            assert!(output.starts_with("HEAD"));
            assert!(output.ends_with("TAIL"));
            assert!(output.contains("\n[output truncated: 9944 bytes omitted]\n"));
        }
    }

    #[cfg(unix)]
    #[test]
    fn process_run_bounded_accepts_unsigned_nonnegative_output_limit() {
        let result = rt_process_run_bounded(&[
            Value::text("/bin/true".to_string()),
            Value::array(vec![]),
            Value::Int(5_000),
            Value::UInt { value: 64, width: 64 },
        ])
        .unwrap();
        let Value::Tuple(parts) = result else {
            panic!("expected tuple");
        };
        assert_eq!(parts[2], Value::Int(0));
    }

    #[test]
    fn bounded_output_limit_accepts_both_integer_carriers() {
        assert_eq!(bounded_output_limit(&Value::Int(64)), Some(64));
        assert_eq!(bounded_output_limit(&Value::UInt { value: 64, width: 64 }), Some(64));
        assert_eq!(bounded_output_limit(&Value::Int(-1)), Some(i64::MAX as usize));
        assert_eq!(bounded_output_limit(&Value::Int(-2)), None);
    }

    #[cfg(unix)]
    #[test]
    fn process_run_bounded_timeout_kills_descendant_process_group() {
        let result = rt_process_run_bounded(&[
            Value::text("/bin/sh".to_string()),
            Value::array(vec![
                Value::text("-c".to_string()),
                Value::text("sleep 30 & child=$!; printf '%s' \"$child\"".to_string()),
            ]),
            Value::Int(100),
            Value::Int(128),
        ])
        .unwrap();
        let Value::Tuple(parts) = result else {
            panic!("expected tuple");
        };
        assert_eq!(parts[2], Value::Int(-1));
        let Value::Str(stdout) = &parts[0] else {
            panic!("expected stdout string");
        };
        let Value::Str(stderr) = &parts[1] else {
            panic!("expected stderr string");
        };
        let descendant = stdout.parse::<i32>().expect("descendant pid");
        assert!(stderr.ends_with("Process timed out"));
        for _ in 0..100 {
            if unsafe { libc::kill(descendant, 0) } != 0 {
                return;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        panic!("descendant process {descendant} survived timeout cleanup");
    }

    #[test]
    fn bounded_output_timeout_does_not_wait_for_an_open_pipe() {
        let (sender, receiver) = std::sync::mpsc::channel();
        let started = std::time::Instant::now();
        assert!(receive_bounded_output(receiver, true).is_empty());
        assert!(started.elapsed() < std::time::Duration::from_millis(500));
        drop(sender);
    }

    #[test]
    fn lexer_source_slice_handler_preserves_owned_text() {
        assert_eq!(
            rt_lexer_source_set(&[Value::text("aéz".to_string())]).unwrap(),
            Value::Bool(true)
        );
        let saved = rt_lexer_source_slice(&[Value::Int(1), Value::Int(2)]).unwrap();
        assert_eq!(saved, Value::text("é".to_string()));
        assert_eq!(
            rt_lexer_source_set(&[Value::text("new".to_string())]).unwrap(),
            Value::Bool(true)
        );
        assert_eq!(saved, Value::text("é".to_string()));
        assert_eq!(
            rt_lexer_source_slice(&[Value::Int(0), Value::Int(3)]).unwrap(),
            Value::text("new".to_string())
        );
        assert_eq!(
            rt_lexer_source_slice(&[Value::Int(1), Value::Int(99)]).unwrap(),
            Value::Nil
        );
    }

    #[test]
    fn interpreter_runtime_reports_interpreter_abi() {
        assert_eq!(rt_is_interpreter_runtime(&[]).unwrap(), Value::Bool(true));
    }

    #[test]
    fn owned_process_v3_adapter_fails_closed_in_interpreter() {
        let error = rt_process_owned_v3_adapter_unavailable("rt_process_owned_v3_observation_value")
            .expect_err("interpreter must not mint a lease");
        assert!(error.to_string().contains("rt_process_owned_v3_observation_value:"));
        assert!(error.to_string().contains("opaque adapter is unavailable"));
        assert!(error.to_string().contains("native runtime provider"));
    }

    #[test]
    fn owned_process_v3_capability_query_reports_unavailable_in_interpreter() {
        assert_eq!(
            rt_process_owned_v3_capabilities_unavailable(&[]).unwrap(),
            Value::array(vec![Value::Int(1), Value::Int(0), Value::Int(0),])
        );
    }

    #[test]
    fn owned_pinned_process_adapter_fails_closed_in_interpreter() {
        let error = rt_process_owned_v3_adapter_unavailable("rt_process_pin_executable_owned_value")
            .expect_err("interpreter must not mint an executable pin");
        assert!(error.to_string().contains("rt_process_pin_executable_owned_value:"));
        assert!(error.to_string().contains("opaque adapter is unavailable"));
    }

    #[test]
    fn owned_v2_pending_limits_are_consumed_and_do_not_leak_in_interpreter() {
        #[cfg(windows)]
        let (sleep_cmd, sleep_args, ok_cmd, ok_args) = (
            "cmd.exe",
            vec![Value::text("/c"), Value::text("ping -n 15 127.0.0.1 > NUL")],
            "cmd.exe",
            vec![Value::text("/c"), Value::text("echo ok")],
        );
        #[cfg(unix)]
        let (sleep_cmd, sleep_args, ok_cmd, ok_args) = (
            "/bin/sh",
            vec![Value::text("-c"), Value::text("sleep 15")],
            "/bin/sh",
            vec![Value::text("-c"), Value::text("echo ok")],
        );

        let rc = rt_process_owned_v2_set_pending_limits(&[
            Value::Int(0),
            Value::Int(0),
            Value::Int(0),
            Value::Int(0),
            Value::Int(120),
        ])
        .unwrap();
        assert_eq!(rc, Value::Int(0));

        // set_pending_limits must clear any prior LAST_OWNED_V2_OBS (ENOENT=2).
        let Value::Array(cleared) = rt_process_owned_v2_last_receipt_value(&[]).unwrap() else {
            panic!("expected array");
        };
        assert_eq!(cleared[10], Value::Int(2));

        let res = rt_process_run_owned_observed_bounded_value(&[
            Value::text(sleep_cmd),
            Value::array(sleep_args),
            Value::Int(5_000),
            Value::Int(4_096),
        ])
        .unwrap();
        let Value::Tuple(parts) = res else {
            panic!("expected tuple");
        };
        let Value::Array(fields) = &parts[2] else {
            panic!("expected fields");
        };
        assert_eq!(fields[11], Value::Int(0), "external cancel should not set timed_out");
        assert_eq!(fields[12], Value::Int(1), "pending cancel_after_ms must trigger term_sent");

        let Value::Array(last) = rt_process_owned_v2_last_receipt_value(&[]).unwrap() else {
            panic!("expected array");
        };
        assert_eq!(last[10], Value::Int(0), "runtime_error");
        let Value::Int(violations) = last[11] else {
            panic!("expected int");
        };
        assert_ne!(violations & 32, 0, "expected EXTERNAL_CANCEL bit in limit_violations");

        // Arm pending limits then trigger early validation error: must NOT leak into next call.
        rt_process_owned_v2_set_pending_limits(&[
            Value::Int(0),
            Value::Int(0),
            Value::Int(0),
            Value::Int(0),
            Value::Int(1),
        ])
        .unwrap();
        assert!(rt_process_run_owned_observed_bounded_value(&[
            Value::text(ok_cmd),
            Value::array(ok_args.clone()),
            Value::Int(-1),
            Value::Int(4_096),
        ])
        .is_err());

        let Value::Tuple(ok_parts) = rt_process_run_owned_observed_bounded_value(&[
            Value::text(ok_cmd),
            Value::array(ok_args),
            Value::Int(5_000),
            Value::Int(4_096),
        ])
        .unwrap() else {
            panic!("expected tuple");
        };
        let Value::Array(ok_fields) = &ok_parts[2] else {
            panic!("expected fields");
        };
        assert_eq!(ok_fields[10], Value::Int(0), "subsequent call must exit 0 cleanly");
        assert_eq!(ok_fields[12], Value::Int(0), "pending limits must not leak past failed call");
    }

    #[test]
    fn owned_v2_limits_array_validation_matches_c_abi() {
        #[cfg(windows)]
        let (cmd, cmd_args) = ("cmd.exe", vec![Value::text("/c"), Value::text("echo hi")]);
        #[cfg(unix)]
        let (cmd, cmd_args) = ("/bin/sh", vec![Value::text("-c"), Value::text("echo hi")]);

        // Non-array (non-nil) limits rejected.
        assert!(rt_process_run_owned_contained_bounded_v2_value(&[
            Value::text(cmd),
            Value::array(cmd_args.clone()),
            Value::Int(5_000),
            Value::Int(4_096),
            Value::Int(42),
        ])
        .is_err());

        // Invalid limits[0] version rejected.
        assert!(rt_process_run_owned_contained_bounded_v2_value(&[
            Value::text(cmd),
            Value::array(cmd_args.clone()),
            Value::Int(5_000),
            Value::Int(4_096),
            Value::array(vec![Value::Int(1)]),
        ])
        .is_err());

        // Negative limit value rejected rather than clamped.
        assert!(rt_process_run_owned_contained_bounded_v2_value(&[
            Value::text(cmd),
            Value::array(cmd_args.clone()),
            Value::Int(5_000),
            Value::Int(4_096),
            Value::array(vec![Value::Int(2), Value::Int(-5)]),
        ])
        .is_err());

        // Nil limits accepted.
        let ok = rt_process_run_owned_contained_bounded_v2_value(&[
            Value::text(cmd),
            Value::array(cmd_args),
            Value::Int(5_000),
            Value::Int(4_096),
            Value::Nil,
        ]);
        assert!(ok.is_ok());
    }

    #[test]
    fn sosix_directory_pair_check_v1_rejects_bad_args_and_paths() {
        let valid_bytes = |s: &str| Value::ByteArray(std::sync::Arc::new(s.as_bytes().to_vec()));
        // Arity and type validation return -EINVAL (-22), matching rt_sdr_values_paths_v1.
        assert_eq!(rt_sosix_directory_pair_check_v1(&[]).unwrap(), Value::Int(-22));
        assert_eq!(
            rt_sosix_directory_pair_check_v1(&[Value::Int(1), Value::Int(2)]).unwrap(),
            Value::Int(-22)
        );
        assert_eq!(
            rt_sosix_directory_pair_check_v1(&[valid_bytes(""), valid_bytes("/tmp/a")]).unwrap(),
            Value::Int(-22)
        );
        assert_eq!(
            rt_sosix_directory_pair_check_v1(&[valid_bytes("/tmp/a\0b"), valid_bytes("/tmp/c")]).unwrap(),
            Value::Int(-22)
        );
        assert_eq!(
            rt_sosix_directory_pair_check_v1(&[valid_bytes("relative/path"), valid_bytes("/tmp/c")]).unwrap(),
            Value::Int(-22)
        );
        assert_eq!(
            rt_sosix_directory_pair_check_v1(&[valid_bytes("/tmp/../etc"), valid_bytes("/tmp/c")]).unwrap(),
            Value::Int(-22)
        );
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn sosix_directory_pair_check_v1_admits_disjoint_and_rejects_overlap_and_symlink() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let shared = tmp.path().join("shared");
        std::fs::create_dir(&shared).expect("create shared");
        let private_root = tmp.path().join("private");

        let to_bytes = |p: &std::path::Path| Value::ByteArray(std::sync::Arc::new(p.to_string_lossy().as_bytes().to_vec()));
        let to_u8_array = |p: &std::path::Path| {
            Value::array(
                p.to_string_lossy()
                    .as_bytes()
                    .iter()
                    .map(|b| Value::Int(*b as i64))
                    .collect::<Vec<_>>(),
            )
        };

        // First call creates the disjoint private root and admits the pair.
        assert_eq!(
            rt_sosix_directory_pair_check_v1(&[to_bytes(&shared), to_bytes(&private_root)]).unwrap(),
            Value::Int(0)
        );
        assert!(private_root.is_dir(), "private root should be created");

        // Second call (including [u8] as Value::Array) revalidates cleanly.
        assert_eq!(
            rt_sosix_directory_pair_check_v1(&[to_u8_array(&shared), to_u8_array(&private_root)]).unwrap(),
            Value::Int(0)
        );

        // Overlapping / nested roots return RT_SDR_OVERLAP_V1 (-1001).
        let nested = shared.join("nested");
        assert_eq!(
            rt_sosix_directory_pair_check_v1(&[to_bytes(&shared), to_bytes(&shared)]).unwrap(),
            Value::Int(-1001)
        );
        assert_eq!(
            rt_sosix_directory_pair_check_v1(&[to_bytes(&shared), to_bytes(&nested)]).unwrap(),
            Value::Int(-1001)
        );

        // Symlinked root is rejected with a negative errno (-ELOOP).
        let link = tmp.path().join("shared_link");
        std::os::unix::fs::symlink(&shared, &link).expect("symlink");
        let other_private = tmp.path().join("private_for_link");
        let link_rc = rt_sosix_directory_pair_check_v1(&[to_bytes(&link), to_bytes(&other_private)])
            .unwrap()
            .as_int()
            .expect("int");
        assert!(link_rc < 0, "symlink root must be rejected, got {link_rc}");
    }

    // Note: Can't test sys_exit() as it terminates the process
}
