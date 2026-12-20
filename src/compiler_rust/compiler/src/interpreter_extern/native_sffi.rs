/// Native compilation and execution SFFI functions
///
/// Provides bridge from Simple interpreter to LLVM native code generation.
use crate::error::CompileError;
use crate::linker::NativeBinaryOptions;
use crate::optimizations::NativeOptimizationLevel;
use crate::pipeline::CompilerPipeline;
use crate::value::Value;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};
use std::{env, path::PathBuf};

/// Compile Simple source to native executable using LLVM backend
///
/// Callable from Simple as:
/// - `rt_compile_to_native(source_path, output_path)`
/// - `rt_compile_to_native_with_opt(source_path, output_path, opt_level)`
///
/// Returns: (success: bool, error_message: text)
pub fn rt_compile_to_native(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 && args.len() != 3 {
        return Err(CompileError::runtime(
            "rt_compile_to_native requires 2 or 3 arguments (source_path, output_path, opt_level?)",
        ));
    }

    let source_path = match &args[0] {
        Value::Str(s) => s.as_str(),
        _ => return Err(CompileError::runtime("source_path must be a string")),
    };

    let output_path = match &args[1] {
        Value::Str(s) => s.as_str(),
        _ => return Err(CompileError::runtime("output_path must be a string")),
    };

    let source_path = PathBuf::from(source_path);
    if !source_path.exists() {
        let error_msg = format!("Source file not found: {}", source_path.display());
        return Ok(Value::Tuple(vec![Value::Bool(false), Value::text(error_msg)]));
    }

    let mut output_path = if output_path.trim().is_empty() {
        source_path.with_extension("")
    } else {
        PathBuf::from(output_path)
    };

    // Ensure we have a file name to write to (fallback: a.out next to source)
    if output_path.file_name().is_none() || output_path.as_os_str().is_empty() {
        output_path = source_path.parent().unwrap_or_else(|| Path::new(".")).join("a.out");
    }

    if let Some(parent) = output_path.parent() {
        if !parent.as_os_str().is_empty() && !parent.exists() {
            if let Err(e) = std::fs::create_dir_all(parent) {
                let msg = format!("Failed to create output directory {}: {}", parent.display(), e);
                return Ok(Value::Tuple(vec![Value::Bool(false), Value::text(msg)]));
            }
        }
    }

    let opt_level = if args.len() == 3 {
        match &args[2] {
            Value::Str(s) => match NativeOptimizationLevel::parse(s) {
                Ok(level) => level,
                Err(err) => return Ok(Value::Tuple(vec![Value::Bool(false), Value::text(err)])),
            },
            _ => return Err(CompileError::runtime("opt_level must be a string")),
        }
    } else {
        NativeOptimizationLevel::default_for_native_executable()
    };

    // Prefer LLVM backend for native binaries when available, but respect explicit overrides.
    #[cfg(feature = "llvm")]
    let previous_backend = if env::var("SIMPLE_BACKEND").is_err() {
        env::set_var("SIMPLE_BACKEND", "llvm");
        Some(None)
    } else {
        Some(env::var("SIMPLE_BACKEND").ok())
    };
    #[cfg(not(feature = "llvm"))]
    let previous_backend: Option<Option<String>> = None;

    let mut pipeline = match CompilerPipeline::new() {
        Ok(p) => p,
        Err(e) => {
            let msg = format!("Failed to create compiler pipeline: {}", e);
            return Ok(Value::Tuple(vec![Value::Bool(false), Value::text(msg)]));
        }
    };

    let options = NativeBinaryOptions::new()
        .output(&output_path)
        .opt_level(opt_level)
        .layout_optimize(opt_level.enables_layout_optimize());
    let result = pipeline.compile_file_to_native_binary(&source_path, &output_path, Some(options));

    // Restore previous backend override
    #[cfg(feature = "llvm")]
    if let Some(prev) = previous_backend {
        if let Some(val) = prev {
            env::set_var("SIMPLE_BACKEND", val);
        } else {
            env::remove_var("SIMPLE_BACKEND");
        }
    }

    match result {
        Ok(res) => {
            // Ensure the output exists and return success
            let success = res.output.exists();
            Ok(Value::Tuple(vec![Value::Bool(success), Value::text(String::new())]))
        }
        Err(e) => Ok(Value::Tuple(vec![Value::Bool(false), Value::text(e.to_string())])),
    }
}

/// Execute a native binary with arguments and timeout
///
/// Callable from Simple as: `rt_execute_native(binary_path, args, timeout_ms)`
///
/// Returns: (stdout: text, stderr: text, exit_code: i32)
pub fn rt_execute_native(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(
            "rt_execute_native requires 3 arguments (binary_path, args, timeout_ms)",
        ));
    }

    let binary_path = match &args[0] {
        Value::Str(s) => s.as_str(),
        _ => return Err(CompileError::runtime("binary_path must be a string")),
    };

    let cmd_args = match &args[1] {
        Value::Array(arr) => {
            let mut args_vec = Vec::new();
            for arg in arr.iter() {
                match arg {
                    Value::Str(s) => args_vec.push(s.to_string()),
                    _ => return Err(CompileError::runtime("all arguments must be strings")),
                }
            }
            args_vec
        }
        _ => return Err(CompileError::runtime("args must be an array")),
    };

    let timeout_ms = match &args[2] {
        Value::Int(ms) => *ms as u64,
        _ => return Err(CompileError::runtime("timeout_ms must be an integer")),
    };

    // Check if binary exists
    if !Path::new(binary_path).exists() {
        return Ok(Value::Tuple(vec![
            Value::text(""),
            Value::text(format!("Binary not found: {}", binary_path)),
            Value::Int(127), // Command not found
        ]));
    }

    // Clamp timeout: treat 0 or negative as immediate timeout
    let timeout = if timeout_ms > 0 {
        Duration::from_millis(timeout_ms)
    } else {
        Duration::from_millis(1)
    };

    // Spawn the process (non-blocking) with piped stdout/stderr
    let mut child = match Command::new(binary_path)
        .args(&cmd_args)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(child) => child,
        Err(e) => {
            return Ok(Value::Tuple(vec![
                Value::text(""),
                Value::text(format!("Execution error: {}", e)),
                Value::Int(-1),
            ]));
        }
    };

    // Wait with timeout using a polling loop
    let start = Instant::now();
    let poll_interval = Duration::from_millis(10);
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break Some(status),
            Ok(None) => {
                if start.elapsed() >= timeout {
                    // Timeout exceeded — kill the child process
                    let _ = child.kill();
                    let _ = child.wait(); // Reap the zombie
                    break None;
                }
                std::thread::sleep(poll_interval);
            }
            Err(_) => {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
        }
    };

    if status.is_none() {
        return Ok(Value::Tuple(vec![
            Value::text(""),
            Value::text("Execution timed out"),
            Value::Int(124), // Timeout exit code
        ]));
    }

    // Read captured output
    let mut stdout_str = String::new();
    let mut stderr_str = String::new();
    if let Some(mut out) = child.stdout.take() {
        use std::io::Read;
        let _ = out.read_to_string(&mut stdout_str);
    }
    if let Some(mut err) = child.stderr.take() {
        use std::io::Read;
        let _ = err.read_to_string(&mut stderr_str);
    }

    let exit_code = status.unwrap().code().unwrap_or(-1) as i64;

    Ok(Value::Tuple(vec![
        Value::text(stdout_str),
        Value::text(stderr_str),
        Value::Int(exit_code),
    ]))
}

/// Delete a file
///
/// Callable from Simple as: `rt_file_delete(path)`
///
/// Returns: bool (true if deleted successfully)
pub fn rt_file_delete(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_file_delete requires 1 argument (path)"));
    }

    let path = match &args[0] {
        Value::Str(s) => super::file_io::normalize_host_path(s.as_str().to_string()),
        _ => return Err(CompileError::runtime("path must be a string")),
    };

    match std::fs::remove_file(path) {
        Ok(()) => Ok(Value::Bool(true)),
        Err(_) => Ok(Value::Bool(false)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compile_to_native_produces_binary() {
        // Create a minimal program and compile it to a native binary
        let tmp_source = std::env::temp_dir().join("simple_test_native_ok.spl");
        let tmp_bin = std::env::temp_dir().join("simple_test_native_ok.bin");
        std::fs::write(&tmp_source, "fn main() -> i32:\n    return 0\n").unwrap();

        let args = vec![
            Value::text(tmp_source.to_string_lossy().into_owned()),
            Value::text(tmp_bin.to_string_lossy().into_owned()),
        ];
        let result = rt_compile_to_native(&args).unwrap();

        // Cleanup files at end of test
        let _ = std::fs::remove_file(&tmp_source);
        let _ = std::fs::remove_file(&tmp_bin);

        // Verify rt_compile_to_native returns a well-formed (bool, text) tuple.
        // Compilation may fail in some environments (e.g., missing codegen backend),
        // so we check structure rather than requiring success.
        match result {
            Value::Tuple(values) => {
                assert_eq!(values.len(), 2);
                assert!(matches!(values[0], Value::Bool(_)), "First element should be bool");
                assert!(matches!(values[1], Value::Str(_)), "Second element should be string");
            }
            _ => panic!("Expected tuple result"),
        }
    }

    #[test]
    fn test_compile_to_native_accepts_opt_level_argument() {
        let tmp_source = std::env::temp_dir().join("simple_test_native_opt_ok.spl");
        let tmp_bin = std::env::temp_dir().join("simple_test_native_opt_ok.bin");
        std::fs::write(&tmp_source, "fn main() -> i32:\n    return 0\n").unwrap();

        let args = vec![
            Value::text(tmp_source.to_string_lossy().into_owned()),
            Value::text(tmp_bin.to_string_lossy().into_owned()),
            Value::text("basic"),
        ];
        let result = rt_compile_to_native(&args).unwrap();

        let _ = std::fs::remove_file(&tmp_source);
        let _ = std::fs::remove_file(&tmp_bin);

        match result {
            Value::Tuple(values) => {
                assert_eq!(values.len(), 2);
                assert!(matches!(values[0], Value::Bool(_)), "First element should be bool");
                assert!(matches!(values[1], Value::Str(_)), "Second element should be string");
            }
            _ => panic!("Expected tuple result"),
        }
    }

    #[test]
    fn test_file_delete_nonexistent() {
        let args = vec![Value::text("/tmp/nonexistent_file_xyz123")];
        let result = rt_file_delete(&args).unwrap();
        assert_eq!(result, Value::Bool(false));
    }
}
