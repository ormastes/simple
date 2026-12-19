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
    fn rt_process_run_owned_contained_bounded_v2_value(
        cmd_data: *const u8,
        cmd_len: u64,
        args: RuntimeValue,
        timeout_ms: i64,
        max_output_bytes: i64,
        limits: RuntimeValue,
    ) -> *mut i64;
    fn rt_process_owned_v2_set_pending_limits(
        max_process_memory_bytes: i64,
        max_job_memory_bytes: i64,
        max_active_processes: i64,
        max_cpu_ms: i64,
        cancel_after_ms: i64,
    ) -> i64;
    fn rt_process_owned_v2_last_receipt_value() -> RuntimeValue;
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

#[test]
fn owned_v2_stale_tls_cleared_on_set_pending_and_early_validation_failure() {
    let cmd = "cmd.exe";
    unsafe {
        let ok_args = rt_array_new(3);
        for arg in ["/c", "echo", "clean984"] {
            assert!(rt_array_push(ok_args, rt_string_new(arg.as_ptr(), arg.len() as u64)));
        }

        // First run populates last_receipt with runtime_error == 0.
        let handle = rt_process_run_owned_observed_bounded_value(
            cmd.as_ptr(),
            cmd.len() as u64,
            ok_args,
            10_000,
            4096,
        );
        assert!(!handle.is_null());
        let last_ok = rt_process_owned_v2_last_receipt_value();
        assert_eq!(rt_array_get(last_ok, 0).as_int(), 3);
        assert_eq!(rt_array_get(last_ok, 10).as_int(), 0);

        // set_pending_limits must clear stale last_receipt (ENOENT=2).
        assert_eq!(rt_process_owned_v2_set_pending_limits(0, 0, 0, 0, 50), 0);
        let cleared = rt_process_owned_v2_last_receipt_value();
        assert_eq!(rt_array_get(cleared, 10).as_int(), 2, "set_pending_limits must clear stale observation");

        // Early validation failure on *_value must consume pending limits and keep last_receipt cleared.
        let bad_handle = rt_process_run_owned_observed_bounded_value(
            cmd.as_ptr(),
            cmd.len() as u64,
            ok_args,
            -1,
            4096,
        );
        assert!(bad_handle.is_null());
        let after_bad = rt_process_owned_v2_last_receipt_value();
        assert_eq!(rt_array_get(after_bad, 10).as_int(), 2, "failed *_value must not leave stale observation");

        // Subsequent slow-enough command must NOT get cancelled by the earlier 50ms pending limit.
        let sleep_args = rt_array_new(2);
        for arg in ["/c", "ping -n 2 127.0.0.1 > NUL"] {
            assert!(rt_array_push(sleep_args, rt_string_new(arg.as_ptr(), arg.len() as u64)));
        }
        let next_handle = rt_process_run_owned_observed_bounded_value(
            cmd.as_ptr(),
            cmd.len() as u64,
            sleep_args,
            10_000,
            4096,
        );
        assert!(!next_handle.is_null());
        let next_tuple = RuntimeValue::from_raw(next_handle as u64);
        let next_fields = rt_tuple_get(next_tuple, 2);
        assert_eq!(rt_array_get(next_fields, 10).as_int(), 0, "pending cancel_after_ms leaked past early error");
        assert_eq!(rt_array_get(next_fields, 12).as_int(), 0, "term_sent must be 0");

        // Invalid v2 limits array returns NULL and clears last_receipt.
        let bad_limits = rt_array_new(2);
        assert!(rt_array_push(bad_limits, RuntimeValue::from_int(2)));
        assert!(rt_array_push(bad_limits, RuntimeValue::from_int(-1)));
        let bad_v2 = rt_process_run_owned_contained_bounded_v2_value(
            cmd.as_ptr(),
            cmd.len() as u64,
            ok_args,
            10_000,
            4096,
            bad_limits,
        );
        assert!(bad_v2.is_null());
        let after_bad_v2 = rt_process_owned_v2_last_receipt_value();
        assert_eq!(rt_array_get(after_bad_v2, 10).as_int(), 2, "invalid v2 limits must clear stale observation");
    }
}
