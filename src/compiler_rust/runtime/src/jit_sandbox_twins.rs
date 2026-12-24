//! Rust twins of the C lane's `rt_jit_*` refusals for `std.jit.sandboxed_jit`
//! (`src/runtime/runtime_native.c`). The JIT sandbox exists only in the seed
//! interpreter (`interpreter_extern/jit_sandbox_native.rs`, `jit_jir.rs`), so
//! no handle can exist in a compiled program and every entry refuses with the
//! C lane's values. None reports success.

use crate::value::{rt_array_new, rt_string_new, RuntimeValue};

fn jit_sandbox_unavailable() -> RuntimeValue {
    let message = b"sandbox: no JIT provider in this runtime";
    rt_string_new(message.as_ptr(), message.len() as u64)
}

#[no_mangle]
pub extern "C" fn rt_jit_sandbox_create(_imports: RuntimeValue) -> i64 {
    -1
}

#[no_mangle]
pub extern "C" fn rt_jit_sandbox_set_budget(_handle: i64, _steps: i64, _task_micros: i64, _memory_bytes: i64) -> i64 {
    -1
}

#[no_mangle]
pub extern "C" fn rt_jit_sandbox_compile(_handle: i64, _source: RuntimeValue, _trust: RuntimeValue) -> RuntimeValue {
    jit_sandbox_unavailable()
}

#[no_mangle]
pub extern "C" fn rt_jit_sandbox_has_function(_handle: i64, _name: RuntimeValue) -> bool {
    false
}

#[no_mangle]
pub extern "C" fn rt_jit_sandbox_arg_i64(_handle: i64, _value: i64) -> i64 {
    -1
}

#[no_mangle]
pub extern "C" fn rt_jit_sandbox_invoke(_handle: i64, _name: RuntimeValue) -> i64 {
    -1
}

#[no_mangle]
pub extern "C" fn rt_jit_sandbox_result_i64(_handle: i64) -> i64 {
    0
}

#[no_mangle]
pub extern "C" fn rt_jit_sandbox_error(_handle: i64) -> RuntimeValue {
    jit_sandbox_unavailable()
}

#[no_mangle]
pub extern "C" fn rt_jit_sandbox_steps_used(_handle: i64) -> i64 {
    0
}

#[no_mangle]
pub extern "C" fn rt_jit_sandbox_cleanup(_handle: i64) -> i64 {
    -1
}

#[no_mangle]
pub extern "C" fn rt_jit_compile_ir(
    _handle: i64,
    _module_id: i64,
    _ir_bytes: RuntimeValue,
    _limits_blob: RuntimeValue,
) -> RuntimeValue {
    jit_sandbox_unavailable()
}

#[no_mangle]
pub extern "C" fn rt_jit_ir_function_count(_handle: i64, _module_id: i64) -> i64 {
    -1
}

#[no_mangle]
pub extern "C" fn rt_jit_call_desc(
    _handle: i64,
    _module_id: i64,
    _function_index: i64,
    _desc: RuntimeValue,
    _args: RuntimeValue,
) -> RuntimeValue {
    rt_array_new(0)
}

#[no_mangle]
pub extern "C" fn rt_jit_entry_count(_handle: i64, _module_id: i64, _function_index: i64) -> i64 {
    -1
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::{rt_array_len, rt_string_len};

    /// Same expectations as `src/runtime/test/jit_sandbox_unavailable_selfcheck.c`.
    #[test]
    fn every_entry_refuses_like_the_c_lane() {
        let nil = RuntimeValue::NIL;
        assert_eq!(rt_jit_sandbox_create(nil), -1);
        assert_eq!(rt_jit_sandbox_set_budget(1, 1, 1, 1), -1);
        assert!(rt_string_len(rt_jit_sandbox_compile(1, nil, nil)) > 0);
        assert!(!rt_jit_sandbox_has_function(1, nil));
        assert_eq!(rt_jit_sandbox_arg_i64(1, 1), -1);
        assert_eq!(rt_jit_sandbox_invoke(1, nil), -1);
        assert_eq!(rt_jit_sandbox_result_i64(1), 0);
        assert!(rt_string_len(rt_jit_sandbox_error(1)) > 0);
        assert_eq!(rt_jit_sandbox_steps_used(1), 0);
        assert_eq!(rt_jit_sandbox_cleanup(1), -1);
        assert!(rt_string_len(rt_jit_compile_ir(1, 1, nil, nil)) > 0);
        assert_eq!(rt_jit_ir_function_count(1, 1), -1);
        assert_eq!(rt_array_len(rt_jit_call_desc(1, 1, 0, nil, nil)), 0);
        assert_eq!(rt_jit_entry_count(1, 1, 0), -1);
    }
}
