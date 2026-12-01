//! Native implementations of spl_dlopen/spl_dlsym/spl_dlclose/spl_wffi_call_i64
//! and spl_wffi_call_f64.
//!
//! These accept tagged RuntimeValues (as Cranelift/LLVM passes them) and decode
//! text arguments to raw C strings before calling libc. This bridges the gap
//! between the Simple extern fn declarations and the C ABI.

use super::core::RuntimeValue;
use super::collections::{byte_array_bytes, byte_array_write, rt_array_get, rt_array_len, rt_string_data, rt_string_len};

const WFFI_OK: i64 = 0;
const WFFI_INVALID_ARGUMENT: i64 = 1;
const WFFI_NULL_FUNCTION: i64 = 2;
const WFFI_UNSUPPORTED_SIGNATURE: i64 = 3;
const WFFI_INVALID_OUTPUT: i64 = 4;

unsafe extern "C" {
    /// Native C twin compiled from `runtime_backend_plugin.c`.
    pub fn spl_backend_plugin_run_v1(
        path_bytes: RuntimeValue,
        request_bytes: RuntimeValue,
        mir_bytes: RuntimeValue,
    ) -> RuntimeValue;
    /// Native C twin: reports the provider's real descriptor.
    pub fn spl_backend_plugin_describe_v1(provider_bytes: RuntimeValue) -> RuntimeValue;
}

fn store_i64_output(out: RuntimeValue, value: i64) -> bool {
    if rt_array_len(out) < 1 {
        return false;
    }
    super::collections::rt_array_set(out, 0, RuntimeValue::from_int(value))
}

fn checked_i64_result(status: i64, value: i64) -> RuntimeValue {
    let result = super::collections::rt_array_new(2);
    if result.is_nil() {
        return RuntimeValue::NIL;
    }
    if !super::collections::rt_array_push(result, RuntimeValue::from_int(status))
        || !super::collections::rt_array_push(result, RuntimeValue::from_int(value))
    {
        return RuntimeValue::NIL;
    }
    result
}

fn raw_text_cstring(ptr: *const u8, len: i64) -> Option<std::ffi::CString> {
    if ptr.is_null() || len <= 0 || len > 1024 * 1024 {
        return None;
    }
    let bytes = unsafe { std::slice::from_raw_parts(ptr, len as usize) };
    std::ffi::CString::new(bytes).ok()
}

#[no_mangle]
pub extern "C" fn rt_host_dynlib_open(path_ptr: *const u8, path_len: i64, mode: i64) -> i64 {
    let Some(path) = raw_text_cstring(path_ptr, path_len) else {
        return 0;
    };
    #[cfg(unix)]
    unsafe {
        let flags = if mode & 2 != 0 { libc::RTLD_NOW } else { libc::RTLD_LAZY } | libc::RTLD_LOCAL;
        libc::dlopen(path.as_ptr(), flags) as i64
    }
    #[cfg(windows)]
    unsafe {
        use windows_sys::Win32::System::LibraryLoader::LoadLibraryW;
        let Ok(path_utf8) = path.to_str() else {
            return 0;
        };
        let wide: Vec<u16> = path_utf8.encode_utf16().chain(std::iter::once(0)).collect();
        LoadLibraryW(wide.as_ptr()) as i64
    }
}

#[no_mangle]
pub extern "C" fn rt_host_dynlib_symbol(handle: i64, name_ptr: *const u8, name_len: i64) -> i64 {
    if handle <= 0 {
        return 0;
    }
    let Some(name) = raw_text_cstring(name_ptr, name_len) else {
        return 0;
    };
    #[cfg(unix)]
    unsafe {
        libc::dlsym(handle as *mut libc::c_void, name.as_ptr()) as i64
    }
    #[cfg(windows)]
    unsafe {
        use windows_sys::Win32::System::LibraryLoader::GetProcAddress;
        GetProcAddress(handle as _, name.as_ptr() as *const u8)
            .map(|symbol| symbol as *const () as i64)
            .unwrap_or(0)
    }
}

#[no_mangle]
pub extern "C" fn rt_host_dynlib_close(handle: i64) -> i64 {
    if handle <= 0 {
        return -1;
    }
    #[cfg(unix)]
    unsafe {
        libc::dlclose(handle as *mut libc::c_void) as i64
    }
    #[cfg(windows)]
    unsafe {
        use windows_sys::Win32::Foundation::FreeLibrary;
        if FreeLibrary(handle as _) != 0 {
            0
        } else {
            -1
        }
    }
}

/// Seed twin of `spl_dynlib_snapshot_linux` in `src/runtime/runtime_dynload.c`.
///
/// Copies the regular file at `path` (no symlink follow, <= 1 GiB) into a
/// sealed memfd and returns its descriptor, or -1 on any failure / non-Linux.
pub fn dynlib_snapshot_linux_path(path: &[u8]) -> i64 {
    #[cfg(target_os = "linux")]
    {
        const LIMIT: u64 = 1 << 30;
        if path.is_empty() || path.contains(&0) {
            return -1;
        }
        let mut c_path = Vec::with_capacity(path.len() + 1);
        c_path.extend_from_slice(path);
        c_path.push(0);
        unsafe {
            let source = libc::open(
                c_path.as_ptr() as *const libc::c_char,
                libc::O_RDONLY | libc::O_CLOEXEC | libc::O_NOFOLLOW | libc::O_NONBLOCK,
            );
            if source < 0 {
                return -1;
            }
            let mut st: libc::stat = std::mem::zeroed();
            if libc::fstat(source, &mut st) != 0
                || (st.st_mode & libc::S_IFMT) != libc::S_IFREG
                || st.st_size < 0
                || st.st_size as u64 > LIMIT
            {
                libc::close(source);
                return -1;
            }
            let snapshot = libc::memfd_create(
                b"simple-sffi-provider\0".as_ptr() as *const libc::c_char,
                libc::MFD_CLOEXEC | libc::MFD_ALLOW_SEALING,
            );
            if snapshot < 0 {
                libc::close(source);
                return -1;
            }
            let mut buffer = vec![0u8; 65536];
            let mut total: u64 = 0;
            loop {
                let got = libc::read(source, buffer.as_mut_ptr() as *mut libc::c_void, buffer.len());
                if got == 0 {
                    break;
                }
                if got < 0 {
                    if std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR) {
                        continue;
                    }
                    libc::close(source);
                    libc::close(snapshot);
                    return -1;
                }
                if got as u64 > LIMIT - total {
                    libc::close(source);
                    libc::close(snapshot);
                    return -1;
                }
                total += got as u64;
                let mut offset: isize = 0;
                while offset < got {
                    let put = libc::write(
                        snapshot,
                        buffer.as_ptr().offset(offset) as *const libc::c_void,
                        (got - offset) as usize,
                    );
                    if put < 0 && std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR) {
                        continue;
                    }
                    if put <= 0 {
                        libc::close(source);
                        libc::close(snapshot);
                        return -1;
                    }
                    offset += put;
                }
            }
            if total != st.st_size as u64
                || libc::close(source) != 0
                || libc::lseek(snapshot, 0, libc::SEEK_SET) < 0
                || libc::fcntl(
                    snapshot,
                    libc::F_ADD_SEALS,
                    libc::F_SEAL_WRITE | libc::F_SEAL_GROW | libc::F_SEAL_SHRINK | libc::F_SEAL_SEAL,
                ) != 0
            {
                libc::close(snapshot);
                return -1;
            }
            snapshot as i64
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = path;
        -1
    }
}

/// spl_dynlib_snapshot_linux(path: text) -> i64 — native ABI (tagged text).
#[no_mangle]
pub extern "C" fn spl_dynlib_snapshot_linux(path_rv: RuntimeValue) -> i64 {
    let raw_ptr = rt_string_data(path_rv);
    let len = rt_string_len(path_rv);
    if raw_ptr.is_null() || len <= 0 {
        return -1;
    }
    let slice = unsafe { std::slice::from_raw_parts(raw_ptr, len as usize) };
    dynlib_snapshot_linux_path(slice)
}

/// spl_dlopen(path: text) -> i64
///
/// Decodes the tagged text RuntimeValue to a raw C string, calls dlopen.
/// Returns the handle as a raw i64 (not tagged).
#[no_mangle]
pub extern "C" fn spl_dlopen(path_rv: RuntimeValue) -> i64 {
    let mut handle = 0i64;
    if spl_dlopen_checked(path_rv, &mut handle) == 0 {
        handle
    } else {
        0
    }
}

/// Status/out dynamic-library admission primitive.
///
/// Returns zero only when `out_handle` receives a non-null library handle.
/// Failure initializes `out_handle` to zero.
#[no_mangle]
pub extern "C" fn spl_dlopen_checked(path_rv: RuntimeValue, out_handle: *mut i64) -> i64 {
    if out_handle.is_null() {
        return 1;
    }
    unsafe { out_handle.write(0) };
    let raw_ptr = rt_string_data(path_rv);
    if raw_ptr.is_null() {
        return 1;
    }

    // rt_string_data returns a pointer to the string bytes (not necessarily
    // null-terminated). We need a null-terminated C string for dlopen.
    let len = rt_string_len(path_rv);
    if len <= 0 {
        return 1;
    }

    // Build a null-terminated copy
    let slice = unsafe { std::slice::from_raw_parts(raw_ptr, len as usize) };
    if slice.contains(&0) {
        return 1;
    }
    let mut buf = Vec::with_capacity(len as usize + 1);
    buf.extend_from_slice(slice);
    buf.push(0); // null terminator

    #[cfg(unix)]
    {
        let handle = unsafe { libc::dlopen(buf.as_ptr() as *const libc::c_char, libc::RTLD_NOW) };
        if handle.is_null() {
            return 2;
        }
        unsafe { out_handle.write(handle as i64) };
        0
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::LibraryLoader::LoadLibraryW;
        let Ok(path_utf8) = std::str::from_utf8(slice) else {
            return 1;
        };
        let wide: Vec<u16> = path_utf8.encode_utf16().chain(std::iter::once(0)).collect();
        let handle = unsafe { LoadLibraryW(wide.as_ptr()) };
        if handle.is_null() {
            return 2;
        }
        unsafe { out_handle.write(handle as i64) };
        0
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = buf;
        4
    }
}

/// spl_dlsym(handle: i64, name: text) -> i64
///
/// `handle` is a raw pointer-as-i64 returned by spl_dlopen.
/// `name_rv` is a tagged RuntimeValue text.
/// Returns the symbol address as a raw i64.
#[no_mangle]
pub extern "C" fn spl_dlsym(handle: i64, name_rv: RuntimeValue) -> i64 {
    let mut symbol = 0i64;
    if spl_dlsym_checked(handle, name_rv, &mut symbol) == 0 {
        symbol
    } else {
        0
    }
}

/// Status/out symbol-resolution primitive.
#[no_mangle]
pub extern "C" fn spl_dlsym_checked(handle: i64, name_rv: RuntimeValue, out_symbol: *mut i64) -> i64 {
    if out_symbol.is_null() {
        return 1;
    }
    unsafe { out_symbol.write(0) };
    let raw_ptr = rt_string_data(name_rv);
    if raw_ptr.is_null() || handle == 0 {
        return 1;
    }

    let len = rt_string_len(name_rv);
    if len <= 0 {
        return 1;
    }

    // Build a null-terminated copy
    let slice = unsafe { std::slice::from_raw_parts(raw_ptr, len as usize) };
    if slice.contains(&0) {
        return 1;
    }
    let mut buf = Vec::with_capacity(len as usize + 1);
    buf.extend_from_slice(slice);
    buf.push(0);

    #[cfg(unix)]
    {
        let result = unsafe { libc::dlsym(handle as *mut libc::c_void, buf.as_ptr() as *const libc::c_char) };
        if result.is_null() {
            return 3;
        }
        unsafe { out_symbol.write(result as i64) };
        0
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::LibraryLoader::GetProcAddress;
        let result = unsafe { GetProcAddress(handle as _, buf.as_ptr()) };
        let Some(symbol) = result else {
            return 3;
        };
        unsafe { out_symbol.write(symbol as *const () as i64) };
        0
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = buf;
        4
    }
}

/// Checked current-process symbol resolution without overloading a null handle.
#[no_mangle]
pub extern "C" fn spl_dlsym_process_checked(name_rv: RuntimeValue, out_symbol: *mut i64) -> i64 {
    if out_symbol.is_null() {
        return 1;
    }
    unsafe { out_symbol.write(0) };
    let raw_ptr = rt_string_data(name_rv);
    let len = rt_string_len(name_rv);
    if raw_ptr.is_null() || len <= 0 {
        return 1;
    }
    let slice = unsafe { std::slice::from_raw_parts(raw_ptr, len as usize) };
    if slice.contains(&0) {
        return 1;
    }
    let mut buf = Vec::with_capacity(len as usize + 1);
    buf.extend_from_slice(slice);
    buf.push(0);

    #[cfg(unix)]
    {
        let result = unsafe { libc::dlsym(std::ptr::null_mut(), buf.as_ptr() as *const libc::c_char) };
        if result.is_null() {
            return 3;
        }
        unsafe { out_symbol.write(result as i64) };
        0
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::LibraryLoader::{GetModuleHandleW, GetProcAddress};
        let process = unsafe { GetModuleHandleW(std::ptr::null()) };
        // windows-sys models HMODULE as `*mut c_void` (it was `isize` in older
        // releases), so the `== 0` this used to do no longer type-checks. This
        // whole block is `#[cfg(windows)]`, so the break was invisible to every
        // Linux and macOS build and only surfaces when the seed is compiled on
        // Windows -- which is exactly the lane that had not been reachable.
        if process.is_null() {
            return 3;
        }
        let result = unsafe { GetProcAddress(process, buf.as_ptr()) };
        let Some(symbol) = result else {
            return 3;
        };
        unsafe { out_symbol.write(symbol as *const () as i64) };
        0
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = buf;
        4
    }
}

/// spl_dlclose(handle: i64) -> i64
///
/// Closes a dynamic library handle. Returns 0 on success, non-zero on error.
#[no_mangle]
pub extern "C" fn spl_dlclose(handle: i64) -> i64 {
    if handle == 0 {
        // This ABI is status-valued: zero means that a library was closed.
        // A null handle closes nothing, so returning success would fabricate
        // an operation result and hide an invalid-handle defect.
        return -1;
    }
    #[cfg(unix)]
    {
        let result = unsafe { libc::dlclose(handle as *mut libc::c_void) };
        result as i64
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::Foundation::FreeLibrary;
        if unsafe { FreeLibrary(handle as _) } != 0 {
            0
        } else {
            -1
        }
    }
}

/// spl_wffi_call_i64(fptr: i64, args: RuntimeValue_array, nargs: i64) -> i64
///
/// `fptr` is a raw function pointer (not tagged).
/// `args_rv` is a tagged RuntimeValue representing an Array of i64 values.
/// `nargs` is the argument count.
///
/// Each element in the array is a tagged Simple integer. Decode it before
/// crossing the C ABI; forwarding `.0` would shift every argument left by the
/// integer tag width.
#[no_mangle]
pub extern "C" fn spl_wffi_call_i64(fptr: i64, args_rv: RuntimeValue, nargs: i64) -> i64 {
    try_call_i64_value(fptr, args_rv, nargs).unwrap_or(0)
}

/// Exact mixed ABI for a resolved `i32(i64, u32, u32, f64)` entry.
/// The final integer is an f64 bit pattern, so the Simple extern stays all-i64.
#[no_mangle]
pub extern "C" fn spl_wffi_call_i32_i64_u32_u32_f64_bits(
    fptr: i64, arg0: i64, arg1: i64, arg2: i64, arg3_bits: i64,
) -> i64 {
    if fptr == 0 || arg1 <= 0 || arg2 <= 0 || arg1 > u32::MAX as i64 || arg2 > u32::MAX as i64 {
        return -1;
    }
    type Target = unsafe extern "C" fn(i64, u32, u32, f64) -> i32;
    let target: Target = unsafe { std::mem::transmute(fptr as usize) };
    unsafe { target(arg0, arg1 as u32, arg2 as u32, f64::from_bits(arg3_bits as u64)) as i64 }
}

/// Allocation-free typed C-boolean call with no arguments.
#[no_mangle]
pub extern "C" fn spl_wffi_call_bool0_checked(fptr: i64, out_value: *mut bool) -> i64 {
    if out_value.is_null() {
        return WFFI_INVALID_ARGUMENT;
    }
    unsafe { out_value.write(false) };
    if fptr == 0 {
        return WFFI_NULL_FUNCTION;
    }
    type Fn = unsafe extern "C" fn() -> bool;
    let value = unsafe { std::mem::transmute::<usize, Fn>(fptr as usize)() };
    unsafe { out_value.write(value) };
    WFFI_OK
}

/// Allocation-free typed C-boolean call with one i64 argument.
#[no_mangle]
pub extern "C" fn spl_wffi_call_bool1_checked(fptr: i64, arg0: i64, out_value: *mut bool) -> i64 {
    if out_value.is_null() {
        return WFFI_INVALID_ARGUMENT;
    }
    unsafe { out_value.write(false) };
    if fptr == 0 {
        return WFFI_NULL_FUNCTION;
    }
    type Fn = unsafe extern "C" fn(i64) -> bool;
    let value = unsafe { std::mem::transmute::<usize, Fn>(fptr as usize)(arg0) };
    unsafe { out_value.write(value) };
    WFFI_OK
}

/// Checked integer WFFI transport.
///
/// Returns a bridge status and writes the foreign result to `out[0]` only on
/// success. This keeps a legitimate foreign zero distinct from a bridge error.
#[no_mangle]
pub extern "C" fn spl_wffi_try_call_i64(fptr: i64, args_rv: RuntimeValue, nargs: i64, out: RuntimeValue) -> i64 {
    let result = match try_call_i64_value(fptr, args_rv, nargs) {
        Ok(result) => result,
        Err(status) => return status,
    };
    if store_i64_output(out, result) {
        WFFI_OK
    } else {
        WFFI_INVALID_OUTPUT
    }
}

/// Allocation-free checked integer transport using caller-owned scalar output.
#[no_mangle]
pub extern "C" fn spl_wffi_try_call_i64_out(fptr: i64, args_rv: RuntimeValue, nargs: i64, out_value: *mut i64) -> i64 {
    if out_value.is_null() {
        return WFFI_INVALID_ARGUMENT;
    }
    unsafe { out_value.write(0) };
    match try_call_i64_value(fptr, args_rv, nargs) {
        Ok(value) => {
            unsafe { out_value.write(value) };
            WFFI_OK
        }
        Err(status) => status,
    }
}

#[inline]
fn try_call_i64_value(fptr: i64, args_rv: RuntimeValue, nargs: i64) -> Result<i64, i64> {
    if fptr == 0 {
        return Err(WFFI_NULL_FUNCTION);
    }
    let Ok(n) = usize::try_from(nargs) else {
        return Err(WFFI_INVALID_ARGUMENT);
    };
    let Ok(available) = usize::try_from(rt_array_len(args_rv)) else {
        return Err(WFFI_INVALID_ARGUMENT);
    };
    if n > 8 {
        return Err(WFFI_UNSUPPORTED_SIGNATURE);
    }
    if n > available {
        return Err(WFFI_INVALID_ARGUMENT);
    }

    let mut raw_args: [i64; 8] = [0; 8];
    for (i, slot) in raw_args.iter_mut().enumerate().take(n) {
        let val = rt_array_get(args_rv, i as i64);
        if !val.is_int() {
            return Err(WFFI_INVALID_ARGUMENT);
        }
        *slot = val.as_int();
    }

    type Fn0 = unsafe extern "C" fn() -> i64;
    type Fn1 = unsafe extern "C" fn(i64) -> i64;
    type Fn2 = unsafe extern "C" fn(i64, i64) -> i64;
    type Fn3 = unsafe extern "C" fn(i64, i64, i64) -> i64;
    type Fn4 = unsafe extern "C" fn(i64, i64, i64, i64) -> i64;
    type Fn5 = unsafe extern "C" fn(i64, i64, i64, i64, i64) -> i64;
    type Fn6 = unsafe extern "C" fn(i64, i64, i64, i64, i64, i64) -> i64;
    type Fn7 = unsafe extern "C" fn(i64, i64, i64, i64, i64, i64, i64) -> i64;
    type Fn8 = unsafe extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64) -> i64;

    Ok(unsafe {
        match n {
            0 => std::mem::transmute::<usize, Fn0>(fptr as usize)(),
            1 => std::mem::transmute::<usize, Fn1>(fptr as usize)(raw_args[0]),
            2 => std::mem::transmute::<usize, Fn2>(fptr as usize)(raw_args[0], raw_args[1]),
            3 => std::mem::transmute::<usize, Fn3>(fptr as usize)(raw_args[0], raw_args[1], raw_args[2]),
            4 => std::mem::transmute::<usize, Fn4>(fptr as usize)(raw_args[0], raw_args[1], raw_args[2], raw_args[3]),
            5 => std::mem::transmute::<usize, Fn5>(fptr as usize)(
                raw_args[0],
                raw_args[1],
                raw_args[2],
                raw_args[3],
                raw_args[4],
            ),
            6 => std::mem::transmute::<usize, Fn6>(fptr as usize)(
                raw_args[0],
                raw_args[1],
                raw_args[2],
                raw_args[3],
                raw_args[4],
                raw_args[5],
            ),
            7 => std::mem::transmute::<usize, Fn7>(fptr as usize)(
                raw_args[0],
                raw_args[1],
                raw_args[2],
                raw_args[3],
                raw_args[4],
                raw_args[5],
                raw_args[6],
            ),
            8 => std::mem::transmute::<usize, Fn8>(fptr as usize)(
                raw_args[0],
                raw_args[1],
                raw_args[2],
                raw_args[3],
                raw_args[4],
                raw_args[5],
                raw_args[6],
                raw_args[7],
            ),
            _ => unreachable!("argument count validated above"),
        }
    })
}

/// Interpreter/native-equivalent checked transport returning `[status, value]`.
/// The value slot is meaningful only when status is `WFFI_OK`.
#[no_mangle]
pub extern "C" fn spl_wffi_call_i64_checked(fptr: i64, args_rv: RuntimeValue, nargs: i64) -> RuntimeValue {
    match try_call_i64_value(fptr, args_rv, nargs) {
        Ok(value) => checked_i64_result(WFFI_OK, value),
        Err(status) => checked_i64_result(status, 0),
    }
}

unsafe fn call_i64_raw(fptr: i64, args: &[i64]) -> i64 {
    type Fn0 = unsafe extern "C" fn() -> i64;
    type Fn1 = unsafe extern "C" fn(i64) -> i64;
    type Fn2 = unsafe extern "C" fn(i64, i64) -> i64;
    type Fn3 = unsafe extern "C" fn(i64, i64, i64) -> i64;
    type Fn4 = unsafe extern "C" fn(i64, i64, i64, i64) -> i64;
    type Fn5 = unsafe extern "C" fn(i64, i64, i64, i64, i64) -> i64;
    type Fn6 = unsafe extern "C" fn(i64, i64, i64, i64, i64, i64) -> i64;
    type Fn7 = unsafe extern "C" fn(i64, i64, i64, i64, i64, i64, i64) -> i64;
    type Fn8 = unsafe extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64) -> i64;
    match args {
        [] => std::mem::transmute::<usize, Fn0>(fptr as usize)(),
        [a] => std::mem::transmute::<usize, Fn1>(fptr as usize)(*a),
        [a, b] => std::mem::transmute::<usize, Fn2>(fptr as usize)(*a, *b),
        [a, b, c] => std::mem::transmute::<usize, Fn3>(fptr as usize)(*a, *b, *c),
        [a, b, c, d] => std::mem::transmute::<usize, Fn4>(fptr as usize)(*a, *b, *c, *d),
        [a, b, c, d, e] => std::mem::transmute::<usize, Fn5>(fptr as usize)(*a, *b, *c, *d, *e),
        [a, b, c, d, e, f] => std::mem::transmute::<usize, Fn6>(fptr as usize)(*a, *b, *c, *d, *e, *f),
        [a, b, c, d, e, f, g] => std::mem::transmute::<usize, Fn7>(fptr as usize)(*a, *b, *c, *d, *e, *f, *g),
        [a, b, c, d, e, f, g, h] => std::mem::transmute::<usize, Fn8>(fptr as usize)(*a, *b, *c, *d, *e, *f, *g, *h),
        _ => 0,
    }
}

fn runtime_i64_values(value: RuntimeValue) -> Option<Vec<i64>> {
    let len = usize::try_from(rt_array_len(value)).ok()?;
    if len > 6 {
        return None;
    }
    Some(
        (0..len)
            .map(|index| rt_array_get(value, index as i64).as_int())
            .collect(),
    )
}

/// One-call dynamic dispatch with a byte descriptor inserted between scalar
/// prefix and suffix arguments. The byte address exists only in this frame.
#[no_mangle]
pub extern "C" fn spl_wffi_call_i64_with_bytes(
    fptr: i64,
    prefix_args: RuntimeValue,
    bytes: RuntimeValue,
    offset: i64,
    length: i64,
    suffix_args: RuntimeValue,
) -> i64 {
    let checked = spl_wffi_call_i64_with_bytes_checked(fptr, prefix_args, bytes, offset, length, suffix_args);
    if checked.is_nil() || rt_array_get(checked, 0).as_int() != WFFI_OK {
        return 0;
    }
    rt_array_get(checked, 1).as_int()
}

/// Checked byte-descriptor dispatch returning `[status, value]`.
#[no_mangle]
pub extern "C" fn spl_wffi_call_i64_with_bytes_checked(
    fptr: i64,
    prefix_args: RuntimeValue,
    bytes: RuntimeValue,
    offset: i64,
    length: i64,
    suffix_args: RuntimeValue,
) -> RuntimeValue {
    if fptr == 0 {
        return checked_i64_result(WFFI_NULL_FUNCTION, 0);
    }
    let Some(owner) = byte_array_bytes(bytes) else {
        return checked_i64_result(WFFI_INVALID_ARGUMENT, 0);
    };
    let (Ok(offset), Ok(length)) = (usize::try_from(offset), usize::try_from(length)) else {
        return checked_i64_result(WFFI_INVALID_ARGUMENT, 0);
    };
    let Some(end) = offset.checked_add(length) else {
        return checked_i64_result(WFFI_INVALID_ARGUMENT, 0);
    };
    if end > owner.len() {
        return checked_i64_result(WFFI_INVALID_ARGUMENT, 0);
    }
    let (Some(mut args), Some(suffix)) = (runtime_i64_values(prefix_args), runtime_i64_values(suffix_args)) else {
        return checked_i64_result(WFFI_INVALID_ARGUMENT, 0);
    };
    if args.len() + 2 + suffix.len() > 8 {
        return checked_i64_result(WFFI_UNSUPPORTED_SIGNATURE, 0);
    }
    let ptr = if length == 0 {
        0
    } else {
        owner[offset..end].as_ptr() as i64
    };
    args.push(ptr);
    args.push(length as i64);
    args.extend_from_slice(&suffix);
    checked_i64_result(WFFI_OK, unsafe { call_i64_raw(fptr, &args) })
}

/// One-call dynamic dispatch with a caller-allocated OUT byte buffer.
///
/// The sibling `spl_wffi_call_i64_with_bytes` passes bytes **IN** only: it
/// hands the callee a pointer to a copy that dies with this frame, so anything
/// the callee writes there is lost. Providers that follow the
/// `(buf, cap, out_len)` idiom -- the only shape that lets Simple own the
/// allocation instead of holding C memory -- therefore had no facade at all.
///
/// Arg marshalling mirrors `_with_bytes` exactly, with one extra foreign
/// argument: the callee receives `prefix..., buf_ptr, cap, out_len_ptr,
/// suffix...`. `out_bytes[offset .. offset + cap]` is the writable window; at
/// most `cap` bytes are copied back into the Simple array, whose length is
/// never changed. The callee's `i64` return is returned verbatim, so a
/// provider status (`UNAVAILABLE`, `INVALID_HANDLE`, ...) reaches Simple
/// unaltered. `out_len` receives whatever the callee reported, clamped to a
/// non-negative value; a facade-level rejection returns the same
/// `WFFI_*` negatives the checked transports use and writes `0`.
#[no_mangle]
pub extern "C" fn spl_wffi_call_i64_into_bytes(
    fptr: i64,
    prefix_args: RuntimeValue,
    out_bytes: RuntimeValue,
    offset: i64,
    capacity: i64,
    out_len: *mut i64,
    suffix_args: RuntimeValue,
) -> i64 {
    if out_len.is_null() {
        return -WFFI_INVALID_ARGUMENT;
    }
    unsafe { out_len.write(0) };
    if fptr == 0 {
        return -WFFI_NULL_FUNCTION;
    }
    let Some(mut owner) = byte_array_bytes(out_bytes) else {
        return -WFFI_INVALID_ARGUMENT;
    };
    let (Ok(offset), Ok(capacity)) = (usize::try_from(offset), usize::try_from(capacity)) else {
        return -WFFI_INVALID_ARGUMENT;
    };
    let Some(end) = offset.checked_add(capacity) else {
        return -WFFI_INVALID_ARGUMENT;
    };
    if end > owner.len() {
        return -WFFI_INVALID_ARGUMENT;
    }
    let (Some(mut args), Some(suffix)) = (runtime_i64_values(prefix_args), runtime_i64_values(suffix_args)) else {
        return -WFFI_INVALID_ARGUMENT;
    };
    if args.len() + 3 + suffix.len() > 8 {
        return -WFFI_UNSUPPORTED_SIGNATURE;
    }
    let mut reported: i64 = 0;
    // A zero CAPACITY is not a null buffer. The `(buf, cap, out_len)` idiom lets
    // a caller ask "how much would you need?" by offering room for nothing, and
    // a provider answers that by filling `out_len` -- but only if `buf` is a
    // real address, since a NULL buffer is an invalid request to most of them.
    // (The IN-only sibling passes 0 for an empty payload, which is right there:
    // there is no data to point at. Here there is an allocation, just no room.)
    let ptr = if owner.is_empty() {
        0
    } else {
        owner[offset..end].as_mut_ptr() as i64
    };
    args.push(ptr);
    args.push(capacity as i64);
    args.push(&mut reported as *mut i64 as i64);
    args.extend_from_slice(&suffix);
    let rc = unsafe { call_i64_raw(fptr, &args) };
    // The callee wrote into `owner`, which is this frame's copy of the Simple
    // array; publish it back before anything else can observe the array.
    if !byte_array_write(out_bytes, &owner) {
        return -WFFI_INVALID_ARGUMENT;
    }
    unsafe { out_len.write(reported.max(0)) };
    rc
}

#[no_mangle]
pub extern "C" fn spl_fonts_call_init_blob(fptr: i64, blob: RuntimeValue, digest: RuntimeValue) -> i64 {
    if fptr == 0 {
        return 0;
    }
    let (Some(blob), Some(digest)) = (byte_array_bytes(blob), byte_array_bytes(digest)) else {
        return 0;
    };
    let args = [
        blob.as_ptr() as i64,
        blob.len() as i64,
        digest.as_ptr() as i64,
        digest.len() as i64,
    ];
    unsafe { call_i64_raw(fptr, &args) }
}

#[no_mangle]
pub extern "C" fn spl_fonts_call_init_path(fptr: i64, path: RuntimeValue) -> i64 {
    if fptr == 0 {
        return 0;
    }
    let Some(path) = byte_array_bytes(path) else {
        return 0;
    };
    let args = [path.as_ptr() as i64, path.len() as i64];
    unsafe { call_i64_raw(fptr, &args) }
}

#[no_mangle]
pub extern "C" fn spl_fonts_call_layout_text(fptr: i64, text: RuntimeValue, size_px: i64, max_width: i64) -> i64 {
    if fptr == 0 {
        return 0;
    }
    let Some(text) = byte_array_bytes(text) else {
        return 0;
    };
    let args = [text.as_ptr() as i64, text.len() as i64, size_px, max_width];
    unsafe { call_i64_raw(fptr, &args) }
}

/// spl_wffi_call_f64(fptr: i64, args: RuntimeValue_array, nargs: i64) -> f64
#[no_mangle]
pub extern "C" fn spl_wffi_call_f64(fptr: i64, args_rv: RuntimeValue, nargs: i64) -> f64 {
    try_call_f64_value(fptr, args_rv, nargs).unwrap_or(0.0)
}

/// Interpreter/native-equivalent checked float transport. The second element
/// is the exact IEEE-754 bit pattern and is meaningful only for status zero.
#[no_mangle]
pub extern "C" fn spl_wffi_call_f64_checked(fptr: i64, args_rv: RuntimeValue, nargs: i64) -> RuntimeValue {
    match try_call_f64_value(fptr, args_rv, nargs) {
        Ok(value) => checked_i64_result(WFFI_OK, value.to_bits() as i64),
        Err(status) => checked_i64_result(status, 0),
    }
}

#[inline]
fn try_call_f64_value(fptr: i64, args_rv: RuntimeValue, nargs: i64) -> Result<f64, i64> {
    if fptr == 0 {
        return Err(WFFI_NULL_FUNCTION);
    }

    let Ok(n) = usize::try_from(nargs) else {
        return Err(WFFI_INVALID_ARGUMENT);
    };
    let Ok(available) = usize::try_from(rt_array_len(args_rv)) else {
        return Err(WFFI_INVALID_ARGUMENT);
    };
    if n > 8 {
        return Err(WFFI_UNSUPPORTED_SIGNATURE);
    }
    if n > available {
        return Err(WFFI_INVALID_ARGUMENT);
    }
    let mut raw_args: [f64; 8] = [0.0; 8];
    for (i, slot) in raw_args.iter_mut().enumerate().take(n) {
        let val = rt_array_get(args_rv, i as i64);
        let Some(value) = runtime_value_to_f64(val) else {
            return Err(WFFI_INVALID_ARGUMENT);
        };
        *slot = value;
    }

    type Fn0 = unsafe extern "C" fn() -> f64;
    type Fn1 = unsafe extern "C" fn(f64) -> f64;
    type Fn2 = unsafe extern "C" fn(f64, f64) -> f64;
    type Fn3 = unsafe extern "C" fn(f64, f64, f64) -> f64;
    type Fn4 = unsafe extern "C" fn(f64, f64, f64, f64) -> f64;
    type Fn5 = unsafe extern "C" fn(f64, f64, f64, f64, f64) -> f64;
    type Fn6 = unsafe extern "C" fn(f64, f64, f64, f64, f64, f64) -> f64;
    type Fn7 = unsafe extern "C" fn(f64, f64, f64, f64, f64, f64, f64) -> f64;
    type Fn8 = unsafe extern "C" fn(f64, f64, f64, f64, f64, f64, f64, f64) -> f64;

    Ok(unsafe {
        match n {
            0 => std::mem::transmute::<usize, Fn0>(fptr as usize)(),
            1 => std::mem::transmute::<usize, Fn1>(fptr as usize)(raw_args[0]),
            2 => std::mem::transmute::<usize, Fn2>(fptr as usize)(raw_args[0], raw_args[1]),
            3 => std::mem::transmute::<usize, Fn3>(fptr as usize)(raw_args[0], raw_args[1], raw_args[2]),
            4 => std::mem::transmute::<usize, Fn4>(fptr as usize)(raw_args[0], raw_args[1], raw_args[2], raw_args[3]),
            5 => std::mem::transmute::<usize, Fn5>(fptr as usize)(
                raw_args[0],
                raw_args[1],
                raw_args[2],
                raw_args[3],
                raw_args[4],
            ),
            6 => std::mem::transmute::<usize, Fn6>(fptr as usize)(
                raw_args[0],
                raw_args[1],
                raw_args[2],
                raw_args[3],
                raw_args[4],
                raw_args[5],
            ),
            7 => std::mem::transmute::<usize, Fn7>(fptr as usize)(
                raw_args[0],
                raw_args[1],
                raw_args[2],
                raw_args[3],
                raw_args[4],
                raw_args[5],
                raw_args[6],
            ),
            8 => std::mem::transmute::<usize, Fn8>(fptr as usize)(
                raw_args[0],
                raw_args[1],
                raw_args[2],
                raw_args[3],
                raw_args[4],
                raw_args[5],
                raw_args[6],
                raw_args[7],
            ),
            _ => unreachable!("argument count validated above"),
        }
    })
}

fn runtime_value_to_f64(value: RuntimeValue) -> Option<f64> {
    if value.is_float() {
        return Some(value.as_float());
    }
    if value.0 & 0x7 == 0 {
        return Some(value.as_int() as f64);
    }
    None
}

/// spl_str_ptr(s: text) -> i64
///
/// Decodes a tagged text RuntimeValue to a NUL-terminated C-string pointer for
/// Simple code that hands raw pointers to dynamically loaded C functions
/// (GuiRenderer window titles, TRACE32 ctypes bridge). The pointer aliases a
/// thread-local buffer valid until the next spl_str_ptr call on the same
/// thread — callers pass it straight into the C call. Non-text values pass
/// through unchanged, matching the runtime_native.c provider.
#[no_mangle]
pub extern "C" fn spl_str_ptr(value_rv: RuntimeValue) -> i64 {
    let raw_ptr = rt_string_data(value_rv);
    if raw_ptr.is_null() {
        return value_rv.0 as i64;
    }
    let len = rt_string_len(value_rv);
    if len < 0 {
        return value_rv.0 as i64;
    }
    thread_local! {
        static STR_PTR_BUF: std::cell::RefCell<Vec<u8>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    STR_PTR_BUF.with(|buf| {
        let mut buf = buf.borrow_mut();
        buf.clear();
        buf.extend_from_slice(unsafe { std::slice::from_raw_parts(raw_ptr, len as usize) });
        buf.push(0);
        buf.as_ptr() as i64
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::collections::{rt_array_new, rt_array_push, rt_string_new};

    unsafe extern "C" fn i64_two_args(a: i64, b: i64) -> i64 {
        a + b
    }

    unsafe extern "C" fn i64_zero() -> i64 {
        0
    }

    unsafe extern "C" fn bool_true() -> bool {
        true
    }

    unsafe extern "C" fn bool_is_positive(value: i64) -> bool {
        value > 0
    }

    #[test]
    fn checked_dynload_initializes_output_and_rejects_invalid_contracts() {
        let empty = rt_string_new(std::ptr::NonNull::<u8>::dangling().as_ptr(), 0);
        let mut handle = 99i64;
        assert_eq!(spl_dlopen_checked(empty, &mut handle), 1);
        assert_eq!(handle, 0);
        assert_eq!(spl_dlopen_checked(empty, std::ptr::null_mut()), 1);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn dynlib_snapshot_linux_seals_regular_files_and_rejects_others() {
        let dir = std::env::temp_dir().join(format!("spl_dynsnap_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("provider.bin");
        std::fs::write(&file, b"sealed-bytes").unwrap();
        let fd = dynlib_snapshot_linux_path(file.to_str().unwrap().as_bytes());
        assert!(fd >= 0);
        let seals = unsafe { libc::fcntl(fd as i32, libc::F_GET_SEALS) };
        assert!(seals & libc::F_SEAL_WRITE != 0 && seals & libc::F_SEAL_SEAL != 0);
        let mut buf = [0u8; 32];
        let got = unsafe { libc::read(fd as i32, buf.as_mut_ptr() as *mut libc::c_void, buf.len()) };
        assert_eq!(&buf[..got as usize], b"sealed-bytes");
        unsafe { libc::close(fd as i32) };
        let link = dir.join("provider.link");
        let _ = std::fs::remove_file(&link);
        std::os::unix::fs::symlink(&file, &link).unwrap();
        assert_eq!(dynlib_snapshot_linux_path(link.to_str().unwrap().as_bytes()), -1);
        assert_eq!(dynlib_snapshot_linux_path(dir.to_str().unwrap().as_bytes()), -1);
        assert_eq!(dynlib_snapshot_linux_path(b""), -1);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn checked_symbol_lookup_initializes_output_and_rejects_null_handle() {
        let name = rt_string_new(b"rt_probe".as_ptr(), 8);
        let mut symbol = 99i64;
        assert_eq!(spl_dlsym_checked(0, name, &mut symbol), 1);
        assert_eq!(symbol, 0);
        assert_eq!(spl_dlsym_checked(0, name, std::ptr::null_mut()), 1);
    }

    #[test]
    fn checked_process_symbol_lookup_initializes_output_on_failure() {
        let name = rt_string_new(b"simple_missing_process_symbol".as_ptr(), 29);
        let mut symbol = 99i64;
        assert_eq!(spl_dlsym_process_checked(name, &mut symbol), 3);
        assert_eq!(symbol, 0);
        assert_eq!(spl_dlsym_process_checked(name, std::ptr::null_mut()), 1);
    }

    #[test]
    fn spl_wffi_call_i64_decodes_tagged_integer_arguments() {
        let args = rt_array_new(2);
        assert!(rt_array_push(args, RuntimeValue::from_int(0x24c_7468)));
        assert!(rt_array_push(args, RuntimeValue::from_int(7)));

        let result = spl_wffi_call_i64(i64_two_args as usize as i64, args, 2);

        assert_eq!(result, 0x24c_746f);
    }

    #[test]
    fn checked_i64_transport_distinguishes_zero_from_bridge_failure() {
        let args = rt_array_new(0);
        let ok = spl_wffi_call_i64_checked(i64_zero as usize as i64, args, 0);
        assert_eq!(rt_array_len(ok), 2);
        assert_eq!(rt_array_get(ok, 0).as_int(), WFFI_OK);
        assert_eq!(rt_array_get(ok, 1).as_int(), 0);

        let rejected = spl_wffi_call_i64_checked(0, args, 0);
        assert_eq!(rt_array_get(rejected, 0).as_int(), WFFI_NULL_FUNCTION);
    }

    #[test]
    fn checked_i64_transport_rejects_count_beyond_array_without_calling() {
        let args = rt_array_new(0);
        let rejected = spl_wffi_call_i64_checked(i64_zero as usize as i64, args, 1);
        assert_eq!(rt_array_get(rejected, 0).as_int(), WFFI_INVALID_ARGUMENT);
    }

    /// Status table for the allocation-free scalar transport. These four cases
    /// plus the null-output case below are asserted identically against the C
    /// provider by `test/harness/wffi_i64_alloc_count_c_harness.c`, so the two
    /// lanes cannot drift apart on the contract.
    #[test]
    fn try_call_i64_out_matches_the_cross_lane_status_table() {
        let args = rt_array_new(2);
        assert!(rt_array_push(args, RuntimeValue::from_int(3)));
        assert!(rt_array_push(args, RuntimeValue::from_int(4)));
        let fptr = i64_two_args as usize as i64;

        let mut value = -1i64;
        assert_eq!(spl_wffi_try_call_i64_out(fptr, args, 2, &mut value), WFFI_OK);
        assert_eq!(value, 7);

        value = -1;
        assert_eq!(spl_wffi_try_call_i64_out(0, args, 2, &mut value), WFFI_NULL_FUNCTION);
        assert_eq!(value, 0);

        value = -1;
        assert_eq!(
            spl_wffi_try_call_i64_out(fptr, args, 3, &mut value),
            WFFI_INVALID_ARGUMENT
        );
        assert_eq!(value, 0);

        value = -1;
        assert_eq!(
            spl_wffi_try_call_i64_out(fptr, args, 9, &mut value),
            WFFI_UNSUPPORTED_SIGNATURE
        );
        assert_eq!(value, 0);
    }

    #[test]
    fn try_call_i64_out_rejects_a_null_output_slot() {
        let args = rt_array_new(0);
        assert_eq!(
            spl_wffi_try_call_i64_out(i64_zero as usize as i64, args, 0, std::ptr::null_mut()),
            WFFI_INVALID_ARGUMENT
        );
    }

    /// A foreign zero must stay distinguishable from a bridge failure on the
    /// scalar transport too: status zero with a zero output is a real result.
    #[test]
    fn try_call_i64_out_preserves_a_valid_foreign_zero() {
        let args = rt_array_new(0);
        let mut value = -1i64;
        assert_eq!(
            spl_wffi_try_call_i64_out(i64_zero as usize as i64, args, 0, &mut value),
            WFFI_OK
        );
        assert_eq!(value, 0);
    }

    #[test]
    fn checked_boolean_transport_preserves_bool_and_failure_identity() {
        let mut value = false;
        assert_eq!(
            spl_wffi_call_bool0_checked(bool_true as usize as i64, &mut value),
            WFFI_OK
        );
        assert!(value);
        assert_eq!(
            spl_wffi_call_bool1_checked(bool_is_positive as usize as i64, -1, &mut value),
            WFFI_OK
        );
        assert!(!value);
        value = true;
        assert_eq!(spl_wffi_call_bool0_checked(0, &mut value), WFFI_NULL_FUNCTION);
        assert!(!value);
        assert_eq!(
            spl_wffi_call_bool0_checked(bool_true as usize as i64, std::ptr::null_mut()),
            WFFI_INVALID_ARGUMENT
        );
    }

    unsafe extern "C" fn f64_no_args() -> f64 {
        6.25
    }

    unsafe extern "C" fn f64_zero() -> f64 {
        0.0
    }

    #[test]
    fn spl_wffi_call_f64_invokes_no_arg_function_pointer() {
        let result = spl_wffi_call_f64(f64_no_args as usize as i64, RuntimeValue::NIL, 0);
        assert_eq!(result, 6.25);
    }

    #[test]
    fn checked_f64_transport_distinguishes_zero_from_bridge_failure() {
        let args = rt_array_new(0);
        let ok = spl_wffi_call_f64_checked(f64_zero as usize as i64, args, 0);
        assert_eq!(rt_array_get(ok, 0).as_int(), WFFI_OK);
        assert_eq!(f64::from_bits(rt_array_get(ok, 1).as_int() as u64), 0.0);

        let rejected = spl_wffi_call_f64_checked(0, args, 0);
        assert_eq!(rt_array_get(rejected, 0).as_int(), WFFI_NULL_FUNCTION);
    }

    #[test]
    fn spl_dlclose_rejects_null_handle_instead_of_fabricating_success() {
        assert_eq!(spl_dlclose(0), -1);
        assert_eq!(rt_host_dynlib_close(0), -1);
    }

    #[test]
    fn font_init_status_bridges_report_failure_for_null_function_pointer() {
        // The font initialization contract uses 1 for success and 0 for
        // failure, so zero is an explicit failure status here, not a
        // fabricated value-return sentinel.
        assert_eq!(spl_fonts_call_init_blob(0, RuntimeValue::NIL, RuntimeValue::NIL), 0);
        assert_eq!(spl_fonts_call_init_path(0, RuntimeValue::NIL), 0);
    }
}
