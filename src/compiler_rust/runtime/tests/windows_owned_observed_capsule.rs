//! Todo 984 (option A): the C owned observed capsule, linked into the seed
//! runtime, must answer the seed ABI on Windows: a 5-word call
//! `(cmd_ptr, cmd_len, args, timeout_ms, max_output_bytes)` and a REGISTERED
//! tuple `(stdout, stderr, fields[30])` that `rt_tuple_get` can destructure.
//! This is runtime-lane evidence only; it is not a qualified-artifact probe.
#![cfg(windows)]
use simple_runtime::value::{rt_array_get, rt_array_len, rt_array_new, rt_array_push, rt_string_new, rt_tuple_get};
use simple_runtime::value::{rt_string_data, rt_string_len, RuntimeValue};

extern "C" {
    fn rt_process_run_owned_observed_bounded_value(
        cmd_data: *const u8,
        cmd_len: u64,
        args: RuntimeValue,
        timeout_ms: i64,
        max_output_bytes: i64,
    ) -> *mut i64;
}

unsafe fn text(value: RuntimeValue) -> String {
    let len = rt_string_len(value);
    if len <= 0 {
        return String::new();
    }
    let bytes = std::slice::from_raw_parts(rt_string_data(value), len as usize);
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn owned_observed_capsule_returns_registered_tuple_with_exit_stdout_and_evidence() {
    let cmd = "cmd.exe";
    unsafe {
        let args = rt_array_new(3);
        for arg in ["/c", "echo", "capsule984"] {
            assert!(rt_array_push(args, rt_string_new(arg.as_ptr(), arg.len() as u64)));
        }
        let handle = rt_process_run_owned_observed_bounded_value(cmd.as_ptr(), cmd.len() as u64, args, 10_000, 4096);
        assert!(!handle.is_null(), "owner refused before producing a receipt");
        let tuple = RuntimeValue::from_raw(handle as u64);
        let stdout = text(rt_tuple_get(tuple, 0));
        let fields = rt_tuple_get(tuple, 2);
        assert_eq!(rt_array_len(fields), 30, "fields payload shape");
        let field = |i: i64| rt_array_get(fields, i).as_int();
        assert_eq!(field(0), 1, "receipt version");
        assert_eq!(field(19), 2, "receipt kind");
        assert_eq!(field(18), 0, "lifecycle_error (129 = Win32 ENOTSUP stub)");
        assert_eq!(field(10), 0, "exit code");
        assert_eq!(field(11), 0, "timed out");
        assert!(stdout.contains("capsule984"), "stdout was {stdout:?}");
        assert_ne!(field(20) & (1 | 2 | 8), 0, "evidence flags report Unavailable: {}", field(20));
    }
}
