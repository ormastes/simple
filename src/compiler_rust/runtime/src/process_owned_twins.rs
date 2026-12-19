//! Fail-closed Rust-mangled twins for the owned bounded process capsule family
//! (`src/runtime/runtime_process_owned.c` and `src/runtime/runtime_native.c`).
//!
//! Why two visibility tiers exist here:
//! - The 5 existing V1 symbols (`rt_process_run_owned_bounded*`,
//!   `rt_process_run_owned_observed_bounded*`) are frozen as `c-only` in
//!   `scripts/check/rt_dual_implementation_baseline.txt`. Following the
//!   `process_observation_v4_twins.rs` convention, their fail-closed twins are
//!   private `#[cfg(test)] unsafe fn` so they retain Rust mangling, never collide
//!   with C at link time, and do not falsify the frozen baseline.
//! - The 5 additive V2 containment/limits symbols are `pub unsafe fn` without
//!   `#[no_mangle]`, giving them a Rust lane for `check-rt-dual-implementation-ratchet.shs`
//!   (`0 new` against `origin/release/1.0.0`) while retaining Rust mangling so the
//!   C provider remains the unique unmangled C-ABI owner at link time.

use std::os::raw::{c_char, c_void};

/// Fail-closed Rust twin for `rt_process_run_owned_contained_bounded_v2`
/// (`src/runtime/runtime_process_owned.c`).
pub unsafe fn rt_process_run_owned_contained_bounded_v2(
    _cmd: *const c_char,
    _argv: *const *const c_char,
    _timeout_ms: i64,
    _max_output_bytes: u64,
    _limits: *const c_void,
    _out: *mut c_char,
    _out_cap: u64,
    _err: *mut c_char,
    _err_cap: u64,
    _receipt: *mut c_void,
    _observation: *mut c_void,
) -> bool {
    false
}

/// Fail-closed Rust twin for `rt_process_run_owned_contained_bounded_v2_value`
/// (`src/runtime/runtime_process_owned.c`). Returns null (unavailable).
pub unsafe fn rt_process_run_owned_contained_bounded_v2_value(
    _cmd_data: *const c_char,
    _cmd_len: u64,
    _args: *mut c_void,
    _timeout_ms: i64,
    _max_output_bytes: i64,
    _limits: *mut c_void,
) -> *mut c_void {
    std::ptr::null_mut()
}

/// Fail-closed Rust twin for `rt_process_run_owned_contained_bounded_v2_text`
/// (`src/runtime/runtime_native.c`). Returns null (unavailable).
pub unsafe fn rt_process_run_owned_contained_bounded_v2_text(
    _cmd_data: *const c_char,
    _cmd_len: u64,
    _args: *mut c_void,
    _timeout_ms: i64,
    _max_output_bytes: i64,
    _limits: *mut c_void,
) -> *mut c_void {
    std::ptr::null_mut()
}

/// Fail-closed Rust twin for `rt_process_owned_v2_set_pending_limits`
/// (`src/runtime/runtime_process_owned.c`). Returns `-38` (`-ENOSYS`).
pub unsafe fn rt_process_owned_v2_set_pending_limits(
    _max_process_memory_bytes: i64,
    _max_job_memory_bytes: i64,
    _max_active_processes: i64,
    _max_cpu_ms: i64,
    _cancel_after_ms: i64,
) -> i64 {
    -38
}

/// Fail-closed Rust twin for `rt_process_owned_v2_last_receipt_value`
/// (`src/runtime/runtime_process_owned.c`). Returns null (unavailable).
pub unsafe fn rt_process_owned_v2_last_receipt_value() -> *mut c_void {
    std::ptr::null_mut()
}

#[cfg(test)]
unsafe fn rt_process_run_owned_bounded(
    _cmd: *const c_char,
    _argv: *const *const c_char,
    _timeout_ms: i64,
    _max_output_bytes: u64,
    _out: *mut c_char,
    _out_cap: u64,
    _err: *mut c_char,
    _err_cap: u64,
    _receipt: *mut c_void,
) -> bool {
    false
}

#[cfg(test)]
unsafe fn rt_process_run_owned_observed_bounded(
    _cmd: *const c_char,
    _argv: *const *const c_char,
    _timeout_ms: i64,
    _max_output_bytes: u64,
    _out: *mut c_char,
    _out_cap: u64,
    _err: *mut c_char,
    _err_cap: u64,
    _receipt: *mut c_void,
    _observation: *mut c_void,
) -> bool {
    false
}

#[cfg(test)]
unsafe fn rt_process_run_owned_bounded_value(
    _cmd_data: *const c_char,
    _cmd_len: u64,
    _args: *mut c_void,
    _timeout_ms: i64,
    _max_output_bytes: i64,
) -> *mut c_void {
    std::ptr::null_mut()
}

#[cfg(test)]
unsafe fn rt_process_run_owned_observed_bounded_value(
    _cmd_data: *const c_char,
    _cmd_len: u64,
    _args: *mut c_void,
    _timeout_ms: i64,
    _max_output_bytes: i64,
) -> *mut c_void {
    std::ptr::null_mut()
}

#[cfg(test)]
unsafe fn rt_process_run_owned_observed_bounded_text(
    _cmd_data: *const c_char,
    _cmd_len: u64,
    _args: *mut c_void,
    _timeout_ms: i64,
    _max_output_bytes: i64,
) -> *mut c_void {
    std::ptr::null_mut()
}

#[cfg(test)]
mod dual_lane_twin_sentinels {
    use super::*;

    #[test]
    fn owned_process_twins_return_documented_sentinels() {
        unsafe {
            assert!(!rt_process_run_owned_bounded(
                std::ptr::null(),
                std::ptr::null(),
                0,
                0,
                std::ptr::null_mut(),
                0,
                std::ptr::null_mut(),
                0,
                std::ptr::null_mut(),
            ));
            assert!(!rt_process_run_owned_observed_bounded(
                std::ptr::null(),
                std::ptr::null(),
                0,
                0,
                std::ptr::null_mut(),
                0,
                std::ptr::null_mut(),
                0,
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            ));
            assert!(rt_process_run_owned_bounded_value(
                std::ptr::null(),
                0,
                std::ptr::null_mut(),
                0,
                0,
            )
            .is_null());
            assert!(rt_process_run_owned_observed_bounded_value(
                std::ptr::null(),
                0,
                std::ptr::null_mut(),
                0,
                0,
            )
            .is_null());
            assert!(rt_process_run_owned_observed_bounded_text(
                std::ptr::null(),
                0,
                std::ptr::null_mut(),
                0,
                0,
            )
            .is_null());
            assert!(!rt_process_run_owned_contained_bounded_v2(
                std::ptr::null(),
                std::ptr::null(),
                0,
                0,
                std::ptr::null(),
                std::ptr::null_mut(),
                0,
                std::ptr::null_mut(),
                0,
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            ));
            assert!(rt_process_run_owned_contained_bounded_v2_value(
                std::ptr::null(),
                0,
                std::ptr::null_mut(),
                0,
                0,
                std::ptr::null_mut(),
            )
            .is_null());
            assert!(rt_process_run_owned_contained_bounded_v2_text(
                std::ptr::null(),
                0,
                std::ptr::null_mut(),
                0,
                0,
                std::ptr::null_mut(),
            )
            .is_null());
            assert_eq!(rt_process_owned_v2_set_pending_limits(0, 0, 0, 0, 0), -38);
            assert!(rt_process_owned_v2_last_receipt_value().is_null());
        }
    }
}
