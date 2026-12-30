//! Contract checking implemented directly in Rust.

/// Native codegen passes `text` extern arguments as a raw `(ptr, len)`
/// byte-span pair, not a NUL-terminated C string (same convention as
/// `rt_file_exists`/`rt_env_get`/`rt_mem_attr_set_owner`; see
/// doc/08_tracking/bug/extern_text_cchar_abi_family_sweep_2026-07-29.md).
/// This was previously declared `*const c_char` and decoded with
/// `CStr::from_ptr`, which silently dropped the panic message (an empty or
/// garbage string) under the JIT/native engine while still aborting.
///
/// Reports `panic: <message>` and exits 1, as the interpreter
/// (`error: semantic: panic: <message>`, exit 1) and the C lane (`spl_panic`,
/// exit 1) do. It used to print the bare message and `abort()` (exit 134).
/// Bug: doc/08_tracking/bug/jit_error_paths_diverge_from_interpreter_2026-12-03.md
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub unsafe extern "C" fn rt_panic(message_ptr: *const u8, message_len: u64) {
    let message = string_arg_or_unknown(message_ptr, message_len as i64);
    let message = if message == "<unknown>" {
        "panic".to_string()
    } else {
        message
    };
    eprintln!("panic: {message}");
    crate::sandbox_exit::before_fatal();
    std::process::exit(1);
}

/// A failed contract check ends the process with exit 1, as the interpreter
/// does (it used to `abort()`, exit 134). A failed `assert` (kind 5) leads
/// with the interpreter's `assertion failed` wording.
fn contract_failure_exit(kind: i64, func_name: &str, message: Option<&str>) -> ! {
    let kind_name = contract_kind_name(kind);
    let lead = if kind == 5 { "assertion failed: " } else { "" };
    match message {
        Some(message) => {
            eprintln!("{lead}{kind_name} violation in function '{func_name}': contract condition failed ({message})")
        }
        None => eprintln!("{lead}{kind_name} violation in function '{func_name}': contract condition failed"),
    }
    crate::sandbox_exit::before_fatal();
    std::process::exit(1);
}

fn contract_kind_name(kind: i64) -> &'static str {
    match kind {
        0 => "Precondition",
        1 => "Postcondition",
        2 => "Error postcondition",
        3 => "Entry invariant",
        4 => "Exit invariant",
        5 => "Assertion",
        _ => "Precondition",
    }
}

#[no_mangle]
pub unsafe extern "C" fn simple_contract_check(
    condition: i64,
    kind: i64,
    func_name_ptr: *const u8,
    func_name_len: i64,
) {
    if condition != 0 {
        return;
    }

    let func_name = string_arg_or_unknown(func_name_ptr, func_name_len);
    contract_failure_exit(kind, &func_name, None);
}

#[no_mangle]
pub unsafe extern "C" fn simple_contract_check_msg(
    condition: i64,
    kind: i64,
    func_name_ptr: *const u8,
    func_name_len: i64,
    message_ptr: *const u8,
    message_len: i64,
) {
    if condition != 0 {
        return;
    }

    let func_name = string_arg_or_unknown(func_name_ptr, func_name_len);
    let message = string_arg(message_ptr, message_len);
    contract_failure_exit(kind, &func_name, message.as_deref());
}

unsafe fn string_arg_or_unknown(ptr: *const u8, len: i64) -> String {
    string_arg(ptr, len).unwrap_or_else(|| "<unknown>".to_string())
}

unsafe fn string_arg(ptr: *const u8, len: i64) -> Option<String> {
    if ptr.is_null() || len <= 0 {
        return None;
    }
    let bytes = std::slice::from_raw_parts(ptr, len as usize);
    Some(String::from_utf8_lossy(bytes).into_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn contract_kind_names_match_legacy_runtime() {
        assert_eq!(contract_kind_name(0), "Precondition");
        assert_eq!(contract_kind_name(1), "Postcondition");
        assert_eq!(contract_kind_name(2), "Error postcondition");
        assert_eq!(contract_kind_name(3), "Entry invariant");
        assert_eq!(contract_kind_name(4), "Exit invariant");
        assert_eq!(contract_kind_name(5), "Assertion");
        assert_eq!(contract_kind_name(99), "Precondition");
    }

    #[test]
    fn passing_contract_checks_return() {
        let name = b"fn_name";
        let message = b"ok";
        unsafe {
            simple_contract_check(1, 0, name.as_ptr(), name.len() as i64);
            simple_contract_check_msg(
                1,
                1,
                name.as_ptr(),
                name.len() as i64,
                message.as_ptr(),
                message.len() as i64,
            );
        }
    }

    #[test]
    fn string_args_handle_null_and_empty() {
        unsafe {
            assert_eq!(string_arg_or_unknown(std::ptr::null(), 3), "<unknown>");
            assert_eq!(string_arg_or_unknown(b"abc".as_ptr(), 0), "<unknown>");
            assert_eq!(string_arg_or_unknown(b"abc".as_ptr(), 3), "abc");
        }
    }
}
