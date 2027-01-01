//! Interpreter bridge SFFI for hybrid execution.
//!
//! Provides function pointers that allow the runtime to call back into the interpreter
//! without circular dependencies. The compiler crate sets these handlers during initialization.
//!
//! ## Usage Pattern
//!
//! 1. Compiler crate calls `set_interp_call_handler` and `set_interp_eval_handler` during init
//! 2. Compiled code calls `rt_interp_call` or `rt_interp_eval` to invoke interpreter
//! 3. Runtime dispatches through the registered handler
//! 4. If no handler is set (e.g. standalone native binary with no embedded interpreter),
//!    prints a diagnostic to stderr and exits with `NOT_FOUND_EXIT_CODE` (70) instead of
//!    silently returning NIL.
//!
//! ## Thread Safety
//!
//! Handler pointers are stored in `AtomicPtr` with `SeqCst` ordering for thread-safe access.

use super::error_handling::NOT_FOUND_EXIT_CODE;
use crate::value::core::RuntimeValue;
use std::io::Write;
use std::sync::atomic::{AtomicPtr, Ordering};

/// Type for rt_interp_call handler function.
///
/// Takes function name, argument count, and argument array, returns RuntimeValue.
pub type InterpCallFn =
    unsafe extern "C" fn(name_ptr: *const u8, name_len: u64, argc: u64, argv: *const RuntimeValue) -> RuntimeValue;

/// Type for rt_interp_eval handler function.
///
/// Takes expression index, returns RuntimeValue.
pub type InterpEvalFn = extern "C" fn(expr_index: i64) -> RuntimeValue;

fn default_interp_call_message(name: Option<&str>) -> String {
    match name {
        Some(name) if !name.is_empty() => format!(
            "Runtime error: interpreter call '{name}' is unavailable in a standalone native binary \
             (no embedded interpreter)"
        ),
        _ => "Runtime error: interpreter call is unavailable in a standalone native binary \
              (no embedded interpreter)"
            .to_string(),
    }
}

fn default_interp_eval_message(expr_index: i64) -> String {
    format!(
        "Runtime error: interpreter eval (expr #{expr_index}) is unavailable in a standalone \
         native binary (no embedded interpreter)"
    )
}

fn abort_missing_interpreter(message: String) -> ! {
    eprintln!("{message}");
    let _ = std::io::stderr().flush();
    let _ = std::io::stdout().flush();
    crate::sandbox_exit::before_fatal();
    std::process::exit(NOT_FOUND_EXIT_CODE)
}

/// Default handler when no interpreter is registered (standalone native binary).
///
/// Terminates the process with exit code 70 instead of silently returning NIL
/// and letting the native program continue with a corrupted value and exit 0.
unsafe extern "C" fn default_interp_call(
    name_ptr: *const u8,
    name_len: u64,
    _argc: u64,
    _argv: *const RuntimeValue,
) -> RuntimeValue {
    let owned;
    let name = if name_ptr.is_null() || name_len == 0 {
        None
    } else {
        let bytes = std::slice::from_raw_parts(name_ptr, name_len as usize);
        owned = String::from_utf8_lossy(bytes).into_owned();
        Some(owned.as_str())
    };
    abort_missing_interpreter(default_interp_call_message(name))
}

/// Default handler when no interpreter is registered (standalone native binary).
///
/// Terminates the process with exit code 70 instead of silently returning NIL.
extern "C" fn default_interp_eval(expr_index: i64) -> RuntimeValue {
    abort_missing_interpreter(default_interp_eval_message(expr_index))
}

/// Global function pointer for rt_interp_call.
/// Set by compiler crate via `set_interp_call_handler`.
static INTERP_CALL_HANDLER: AtomicPtr<()> = AtomicPtr::new(default_interp_call as *const () as *mut ());

/// Global function pointer for rt_interp_eval.
/// Set by compiler crate via `set_interp_eval_handler`.
static INTERP_EVAL_HANDLER: AtomicPtr<()> = AtomicPtr::new(default_interp_eval as *const () as *mut ());

/// Set the interpreter call handler. Called by compiler crate during initialization.
///
/// # Safety
/// The handler function must have the correct signature and remain valid for the
/// lifetime of the program.
pub unsafe fn set_interp_call_handler(handler: InterpCallFn) {
    INTERP_CALL_HANDLER.store(handler as *const () as *mut (), Ordering::SeqCst);
}

/// Set the interpreter eval handler. Called by compiler crate during initialization.
///
/// # Safety
/// The handler function must have the correct signature and remain valid for the
/// lifetime of the program.
pub unsafe fn set_interp_eval_handler(handler: InterpEvalFn) {
    INTERP_EVAL_HANDLER.store(handler as *const () as *mut (), Ordering::SeqCst);
}

/// Call an interpreted function by name with RuntimeValue arguments.
///
/// This dispatches to the handler set by the compiler crate, or prints a
/// diagnostic and exits with code 70 if no handler has been set.
///
/// # Arguments
/// * `name_ptr` - Pointer to function name string (UTF-8)
/// * `name_len` - Length of function name
/// * `argc` - Number of arguments
/// * `argv` - Pointer to array of RuntimeValue arguments
///
/// # Returns
/// RuntimeValue containing the result (does not return if no interpreter is registered)
///
/// # Safety
/// name_ptr must be a valid pointer to name_len bytes of UTF-8 data.
/// argv must be a valid pointer to argc RuntimeValue elements (or null if argc is 0).
#[no_mangle]
pub unsafe extern "C" fn rt_interp_call(
    name_ptr: *const u8,
    name_len: u64,
    argc: u64,
    argv: *const RuntimeValue,
) -> RuntimeValue {
    let handler_ptr = INTERP_CALL_HANDLER.load(Ordering::SeqCst);
    let handler: InterpCallFn = std::mem::transmute(handler_ptr);
    handler(name_ptr, name_len, argc, argv)
}

/// Evaluate an expression by index via the interpreter.
///
/// This dispatches to the handler set by the compiler crate, or prints a
/// diagnostic and exits with code 70 if no handler has been set.
///
/// # Arguments
/// * `expr_index` - Index of the stored expression
///
/// # Returns
/// RuntimeValue containing the result (does not return if no interpreter is registered)
#[no_mangle]
pub extern "C" fn rt_interp_eval(expr_index: i64) -> RuntimeValue {
    let handler_ptr = INTERP_EVAL_HANDLER.load(Ordering::SeqCst);
    let handler: InterpEvalFn = unsafe { std::mem::transmute(handler_ptr) };
    handler(expr_index)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Mutex;

    // Serialize tests that swap the process-global handler pointers so one
    // test's restore to `default_interp_call` cannot race another test's
    // `rt_interp_call` and exit the test runner process.
    static HANDLER_TEST_LOCK: Mutex<()> = Mutex::new(());

    #[test]
    fn default_interp_call_message_names_function_and_standalone_binary() {
        assert_eq!(
            default_interp_call_message(Some("slow")),
            "Runtime error: interpreter call 'slow' is unavailable in a standalone native binary (no embedded interpreter)"
        );
        assert_eq!(
            default_interp_call_message(None),
            "Runtime error: interpreter call is unavailable in a standalone native binary (no embedded interpreter)"
        );
        assert_eq!(
            default_interp_call_message(Some("")),
            "Runtime error: interpreter call is unavailable in a standalone native binary (no embedded interpreter)"
        );
    }

    #[test]
    fn default_interp_eval_message_names_expr_index_and_standalone_binary() {
        assert_eq!(
            default_interp_eval_message(42),
            "Runtime error: interpreter eval (expr #42) is unavailable in a standalone native binary (no embedded interpreter)"
        );
    }

    #[test]
    fn default_interp_call_exits_nonzero_in_child_process() {
        // Re-invoke this single test binary in a child process with a sentinel
        // env var so we can observe the real exit code (70) and stderr message
        // without terminating the parent test runner.
        const SENTINEL_ENV: &str = "SIMPLE_TEST_INVOKE_DEFAULT_INTERP_CALL";
        if std::env::var(SENTINEL_ENV).as_deref() == Ok("1") {
            let name = b"slow";
            unsafe {
                let _ = default_interp_call(name.as_ptr(), name.len() as u64, 0, std::ptr::null());
            }
            unreachable!("default_interp_call must terminate the process");
        }

        let exe = std::env::current_exe().expect("current test executable");
        let output = std::process::Command::new(exe)
            .arg("--exact")
            .arg("value::sffi::interpreter_bridge::tests::default_interp_call_exits_nonzero_in_child_process")
            .arg("--nocapture")
            .env(SENTINEL_ENV, "1")
            .output()
            .expect("spawn child test process");

        assert_eq!(
            output.status.code(),
            Some(NOT_FOUND_EXIT_CODE),
            "expected exit code {NOT_FOUND_EXIT_CODE}, got {:?}, stderr: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("interpreter call 'slow' is unavailable"),
            "unexpected stderr: {stderr}"
        );
    }

    #[test]
    fn test_set_interp_call_handler() {
        let _guard = HANDLER_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        unsafe extern "C" fn test_handler(
            _name_ptr: *const u8,
            _name_len: u64,
            _argc: u64,
            _argv: *const RuntimeValue,
        ) -> RuntimeValue {
            RuntimeValue::from_int(12345)
        }

        unsafe {
            set_interp_call_handler(test_handler);
            let result = rt_interp_call(std::ptr::null(), 0, 0, std::ptr::null());
            assert_eq!(result.as_int(), 12345);

            // Restore default
            set_interp_call_handler(default_interp_call);
        }
    }

    #[test]
    fn test_set_interp_eval_handler() {
        let _guard = HANDLER_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        extern "C" fn test_handler(expr_index: i64) -> RuntimeValue {
            RuntimeValue::from_int(expr_index * 2)
        }

        unsafe {
            set_interp_eval_handler(test_handler);
        }

        let result = rt_interp_eval(21);
        assert_eq!(result.as_int(), 42);

        // Restore default
        unsafe {
            set_interp_eval_handler(default_interp_eval);
        }
    }

    #[test]
    fn test_interp_call_with_function_name() {
        let _guard = HANDLER_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        unsafe extern "C" fn name_echo_handler(
            name_ptr: *const u8,
            name_len: u64,
            _argc: u64,
            _argv: *const RuntimeValue,
        ) -> RuntimeValue {
            if name_ptr.is_null() || name_len == 0 {
                return RuntimeValue::from_int(0);
            }
            // Return the length of the function name as proof we got it
            RuntimeValue::from_int(name_len as i64)
        }

        unsafe {
            set_interp_call_handler(name_echo_handler);

            let name = b"my_function";
            let result = rt_interp_call(name.as_ptr(), name.len() as u64, 0, std::ptr::null());
            assert_eq!(result.as_int(), 11); // Length of "my_function"

            // Restore default
            set_interp_call_handler(default_interp_call);
        }
    }

    #[test]
    fn test_interp_call_with_args() {
        let _guard = HANDLER_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        unsafe extern "C" fn arg_sum_handler(
            _name_ptr: *const u8,
            _name_len: u64,
            argc: u64,
            argv: *const RuntimeValue,
        ) -> RuntimeValue {
            if argv.is_null() || argc == 0 {
                return RuntimeValue::from_int(0);
            }

            let mut sum = 0i64;
            for i in 0..argc {
                let arg = *argv.offset(i as isize);
                if arg.is_int() {
                    sum += arg.as_int();
                }
            }
            RuntimeValue::from_int(sum)
        }

        unsafe {
            set_interp_call_handler(arg_sum_handler);

            let args = [
                RuntimeValue::from_int(10),
                RuntimeValue::from_int(20),
                RuntimeValue::from_int(30),
            ];
            let result = rt_interp_call(std::ptr::null(), 0, 3, args.as_ptr());
            assert_eq!(result.as_int(), 60);

            // Restore default
            set_interp_call_handler(default_interp_call);
        }
    }
}
