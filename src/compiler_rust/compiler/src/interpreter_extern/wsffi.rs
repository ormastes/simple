//! Wrapped SFFI (WFFI) functions for dynamic library loading
//!
//! Provides spl_dlopen, spl_dlsym, spl_dlclose, spl_wffi_call_i64,
//! spl_wffi_call_f64,
//! spl_f64_to_bits, spl_bits_to_f64, spl_str_ptr, and rt_cstring_to_text
//! for the interpreter, enabling dynamic loading of native shared libraries
//! (e.g., libspl_torch.so) at runtime.

use crate::error::CompileError;
use crate::value::Value;
use std::collections::HashMap;
use std::ffi::{CStr, CString};
use std::sync::Mutex;

/// Global registry of loaded libraries to prevent double-loading
static LOADED_LIBS: std::sync::LazyLock<Mutex<HashMap<String, usize>>> =
    std::sync::LazyLock::new(|| Mutex::new(HashMap::new()));

const BACKEND_PLUGIN_ABI_V1: u32 = 1;
const BACKEND_BRIDGE_MAGIC_V1: u32 = 0x3150_4253;
const BACKEND_BRIDGE_HEADER_SIZE_V1: usize = 32;

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct BackendSliceV1 {
    data: *const u8,
    size: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct BackendOwnedBufferV1 {
    data: *const u8,
    size: u64,
    owner_token: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct BackendRequestV1 {
    abi_version: u32,
    struct_size: u32,
    role: u32,
    reserved0: u32,
    backend_name: BackendSliceV1,
    target: BackendSliceV1,
    cpu: BackendSliceV1,
    features_wire: BackendSliceV1,
    optimization: BackendSliceV1,
    mir_abi_digest: BackendSliceV1,
    required_capabilities: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct BackendCompileResultV1 {
    abi_version: u32,
    struct_size: u32,
    result_kind: u32,
    status: i32,
    payload: BackendOwnedBufferV1,
}

type BackendOpenV1 = unsafe extern "C" fn(*const BackendRequestV1, *mut u64) -> i32;
type BackendCompileV1 = unsafe extern "C" fn(u64, BackendSliceV1, *mut BackendCompileResultV1) -> i32;
type BackendFinalizeV1 = unsafe extern "C" fn(u64, *mut BackendCompileResultV1) -> i32;
type BackendDiagnosticsV1 = unsafe extern "C" fn(u64, *mut BackendOwnedBufferV1) -> i32;
type BackendCloseV1 = unsafe extern "C" fn(u64) -> i32;
type BackendReleaseV1 = unsafe extern "C" fn(u64, BackendOwnedBufferV1) -> i32;

#[repr(C)]
struct BackendVtableV1 {
    abi_version: u32,
    struct_size: u32,
    open_session: Option<BackendOpenV1>,
    compile_module: Option<BackendCompileV1>,
    finalize_object: Option<BackendFinalizeV1>,
    diagnostics: Option<BackendDiagnosticsV1>,
    close_session: Option<BackendCloseV1>,
    release_buffer: Option<BackendReleaseV1>,
}

#[repr(C)]
struct BackendDescriptorV1 {
    abi_version: u32,
    struct_size: u32,
    provider_identity: BackendSliceV1,
    provider_version: BackendSliceV1,
    build_id: BackendSliceV1,
    mir_abi_digest: BackendSliceV1,
    roles: u64,
    capabilities: u64,
    targets_wire: BackendSliceV1,
    vtable: *const BackendVtableV1,
}

fn backend_bytes(value: &Value) -> Option<Vec<u8>> {
    if let Some(bytes) = value.byte_array_view() {
        return Some(bytes.to_vec());
    }
    let values = match value {
        Value::Array(values) | Value::FrozenArray(values) => values,
        _ => return None,
    };
    values
        .iter()
        .map(|value| match value {
            Value::Int(value) if (0..=255).contains(value) => Some(*value as u8),
            Value::UInt { value, .. } if *value <= 255 => Some(*value as u8),
            _ => None,
        })
        .collect()
}

const BACKEND_REQUEST_MAGIC_V1: u32 = 0x3151_4253;
const BACKEND_REQUEST_HEADER_SIZE_V1: usize = 48;

// SBQ1 slices borrow the original wire buffer through session close.
fn decode_backend_request_v1(wire: &[u8]) -> Option<BackendRequestV1> {
    fn word(bytes: &[u8]) -> Option<u32> {
        Some(u32::from_le_bytes(bytes.get(..4)?.try_into().ok()?))
    }

    fn valid_text(bytes: &[u8]) -> bool {
        bytes.len() <= 4096 && !bytes.contains(&0) && std::str::from_utf8(bytes).is_ok()
    }

    fn validate_features(bytes: &[u8]) -> Option<()> {
        let count = word(bytes)?;
        if bytes.len() > 32768 || count > 128 {
            return None;
        }
        let mut items = &bytes[4..];
        for _ in 0..count {
            let len = word(items)? as usize;
            items = &items[4..];
            if len == 0 || !valid_text(items.get(..len)?) {
                return None;
            }
            items = &items[len..];
        }
        items.is_empty().then_some(())
    }

    if !(BACKEND_REQUEST_HEADER_SIZE_V1..=65536).contains(&wire.len())
        || word(wire)? != BACKEND_REQUEST_MAGIC_V1
        || word(&wire[4..])? != 1
        || word(&wire[8..])? != BACKEND_PLUGIN_ABI_V1
    {
        return None;
    }
    let role = word(&wire[12..])?;
    let required_capabilities = u64::from_le_bytes(wire[16..24].try_into().ok()?);
    if !matches!(role, 1 | 2) || required_capabilities & !0xff != 0 {
        return None;
    }

    let mut fields = [BackendSliceV1::default(); 6];
    let mut rest = &wire[BACKEND_REQUEST_HEADER_SIZE_V1..];
    for (index, field) in fields.iter_mut().enumerate() {
        let len = word(&wire[24 + index * 4..])? as usize;
        let bytes = rest.get(..len)?;
        rest = &rest[len..];
        if index == 3 {
            validate_features(bytes)?;
        } else if (index != 2 && bytes.is_empty()) || !valid_text(bytes) {
            return None;
        }
        *field = BackendSliceV1 {
            data: bytes.as_ptr(),
            size: len as u64,
        };
    }
    if !rest.is_empty() {
        return None;
    }
    let [backend_name, target, cpu, features_wire, optimization, mir_abi_digest] = fields;
    Some(BackendRequestV1 {
        abi_version: BACKEND_PLUGIN_ABI_V1,
        struct_size: std::mem::size_of::<BackendRequestV1>() as u32,
        role,
        reserved0: 0,
        backend_name,
        target,
        cpu,
        features_wire,
        optimization,
        mir_abi_digest,
        required_capabilities,
    })
}

fn backend_envelope(status: i32, result_kind: u32, payload: &[u8], diagnostic: &[u8]) -> Value {
    let mut wire = Vec::with_capacity(BACKEND_BRIDGE_HEADER_SIZE_V1 + payload.len() + diagnostic.len());
    wire.extend_from_slice(&BACKEND_BRIDGE_MAGIC_V1.to_le_bytes());
    wire.extend_from_slice(&BACKEND_PLUGIN_ABI_V1.to_le_bytes());
    wire.extend_from_slice(&status.to_le_bytes());
    wire.extend_from_slice(&result_kind.to_le_bytes());
    wire.extend_from_slice(&(payload.len() as u64).to_le_bytes());
    wire.extend_from_slice(&(diagnostic.len() as u64).to_le_bytes());
    wire.extend_from_slice(payload);
    wire.extend_from_slice(diagnostic);
    Value::byte_array(wire)
}

unsafe fn copy_backend_buffer(buffer: BackendOwnedBufferV1) -> Option<Vec<u8>> {
    if buffer.size == 0 {
        return Some(Vec::new());
    }
    if buffer.data.is_null() || buffer.size > isize::MAX as u64 {
        return None;
    }
    Some(unsafe { std::slice::from_raw_parts(buffer.data, buffer.size as usize) }.to_vec())
}

/// Interpreter twin of the native backend-plugin bridge. All arguments and
/// the result use packed Simple `[u8]` values.
pub fn spl_backend_plugin_run_v1(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Ok(backend_envelope(100, 0, &[], &[]));
    }
    let (Some(path_bytes), Some(request_bytes), Some(mir)) = (
        backend_bytes(&args[0]),
        backend_bytes(&args[1]),
        backend_bytes(&args[2]),
    ) else {
        return Ok(backend_envelope(100, 0, &[], &[]));
    };
    if path_bytes.is_empty() || path_bytes.contains(&0) || mir.is_empty() {
        return Ok(backend_envelope(100, 0, &[], &[]));
    }

    let Some(request) = decode_backend_request_v1(&request_bytes) else {
        return Ok(backend_envelope(100, 0, &[], &[]));
    };

    #[cfg(any(unix, windows))]
    unsafe {
        let library = match open_backend_library(&path_bytes) {
            Ok(library) => library,
            Err(status) => return Ok(backend_envelope(status, 0, &[], &[])),
        };
        let finish = |value| {
            close_backend_library(library);
            Ok(value)
        };
        let symbol = lookup_backend_symbol(library, c"simple_backend_plugin_v1");
        if symbol.is_null() {
            return finish(backend_envelope(104, 0, &[], &[]));
        }
        let entry: unsafe extern "C" fn() -> *const BackendDescriptorV1 = std::mem::transmute(symbol);
        let descriptor = entry();
        if descriptor.is_null()
            || (*descriptor).abi_version != BACKEND_PLUGIN_ABI_V1
            || (*descriptor).struct_size < std::mem::size_of::<BackendDescriptorV1>() as u32
            || (*descriptor).vtable.is_null()
            || (*(*descriptor).vtable).abi_version != BACKEND_PLUGIN_ABI_V1
            || (*(*descriptor).vtable).struct_size < std::mem::size_of::<BackendVtableV1>() as u32
        {
            return finish(backend_envelope(105, 0, &[], &[]));
        }
        let vtable = &*(*descriptor).vtable;
        let (Some(open), Some(compile), Some(finalize), Some(diagnostics), Some(close), Some(release)) = (
            vtable.open_session,
            vtable.compile_module,
            vtable.finalize_object,
            vtable.diagnostics,
            vtable.close_session,
            vtable.release_buffer,
        ) else {
            return finish(backend_envelope(105, 0, &[], &[]));
        };
        let mut session = 0;
        let status = open(&request, &mut session);
        if status != 0 || session == 0 {
            return finish(backend_envelope(if status != 0 { status } else { 106 }, 0, &[], &[]));
        }
        let mut module = BackendCompileResultV1::default();
        let mut object = BackendCompileResultV1::default();
        let mut diagnostic = BackendOwnedBufferV1::default();
        let mut status = compile(
            session,
            BackendSliceV1 {
                data: mir.as_ptr(),
                size: mir.len() as u64,
            },
            &mut module,
        );
        if status == 0 {
            status = finalize(session, &mut object);
        }
        // Match the native bridge: diagnostics are meaningful on failure too.
        // Retain the primary compile/finalize status when collection succeeds
        // or has its own secondary failure.
        let diagnostic_status = diagnostics(session, &mut diagnostic);
        if status == 0 && diagnostic_status != 0 {
            status = diagnostic_status;
        }
        let payload_bytes = if status == 0 {
            copy_backend_buffer(object.payload).unwrap_or_default()
        } else {
            Vec::new()
        };
        let diagnostic_bytes = copy_backend_buffer(diagnostic).unwrap_or_default();
        let result = backend_envelope(status, object.result_kind, &payload_bytes, &diagnostic_bytes);
        if !module.payload.data.is_null() {
            let _ = release(session, module.payload);
        }
        if !object.payload.data.is_null() {
            let _ = release(session, object.payload);
        }
        if !diagnostic.data.is_null() {
            let _ = release(session, diagnostic);
        }
        let close_status = close(session);
        if close_status != 0 {
            return finish(backend_envelope(close_status, 0, &[], &[]));
        }
        finish(result)
    }

    #[cfg(not(any(unix, windows)))]
    {
        let _ = (&path_bytes, &request, &mir);
        Ok(backend_envelope(102, 0, &[], &[]))
    }
}

#[cfg(any(unix, windows))]
fn open_backend_library(provider: &[u8]) -> Result<*mut std::ffi::c_void, i32> {
    #[cfg(unix)]
    {
        let Ok(path) = CString::new(provider) else {
            return Err(100);
        };
        let library = unsafe { libc::dlopen(path.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
        if library.is_null() {
            Err(103)
        } else {
            Ok(library)
        }
    }

    #[cfg(windows)]
    {
        use windows_sys::Win32::System::LibraryLoader::LoadLibraryW;
        let Ok(path) = std::str::from_utf8(provider) else {
            return Err(100);
        };
        if path.contains('\0') {
            return Err(100);
        }
        let wide: Vec<u16> = path.encode_utf16().chain(std::iter::once(0)).collect();
        let library = unsafe { LoadLibraryW(wide.as_ptr()) } as *mut std::ffi::c_void;
        if library.is_null() {
            Err(103)
        } else {
            Ok(library)
        }
    }
}

#[cfg(any(unix, windows))]
unsafe fn lookup_backend_symbol(library: *mut std::ffi::c_void, name: &CStr) -> *mut std::ffi::c_void {
    #[cfg(unix)]
    {
        unsafe { libc::dlsym(library, name.as_ptr()) }
    }

    #[cfg(windows)]
    {
        extern "system" {
            fn GetProcAddress(hModule: isize, lpProcName: *const u8) -> *mut std::ffi::c_void;
        }
        unsafe { GetProcAddress(library as isize, name.to_bytes_with_nul().as_ptr()) }
    }
}

#[cfg(any(unix, windows))]
unsafe fn close_backend_library(library: *mut std::ffi::c_void) {
    #[cfg(unix)]
    unsafe {
        libc::dlclose(library);
    }

    #[cfg(windows)]
    unsafe {
        extern "system" {
            fn FreeLibrary(hLibModule: isize) -> i32;
        }
        FreeLibrary(library as isize);
    }
}

/// Interpreter twin of `spl_backend_plugin_describe_v1`: reports the
/// provider's real descriptor in the bridge envelope (result kind 5). Accepts
/// the same retained-handle packet or legacy path as the native bridge. Unix
/// and Windows hosts load libraries here; other hosts report status 102
/// (matching `spl_backend_plugin_run_v1`).
pub fn spl_backend_plugin_describe_v1(args: &[Value]) -> Result<Value, CompileError> {
    let Some(provider) = args.first().and_then(backend_bytes) else {
        return Ok(backend_envelope(100, 0, &[], &[]));
    };
    if args.len() != 1 || provider.is_empty() {
        return Ok(backend_envelope(100, 0, &[], &[]));
    }

    #[cfg(any(unix, windows))]
    unsafe {
        let (library, owned) = if provider.len() >= 4 && provider[0..4] == 0x3148_4253u32.to_le_bytes() {
            if provider.len() != 16 || provider[4..8] != 1u32.to_le_bytes() {
                return Ok(backend_envelope(107, 0, &[], &[]));
            }
            let handle = u64::from_le_bytes(provider[8..16].try_into().unwrap());
            if handle == 0 {
                return Ok(backend_envelope(107, 0, &[], &[]));
            }
            (handle as usize as *mut std::ffi::c_void, false)
        } else {
            match open_backend_library(&provider) {
                Ok(library) => (library, true),
                Err(status) => return Ok(backend_envelope(status, 0, &[], &[])),
            }
        };
        let finish = |value| {
            if owned {
                close_backend_library(library);
            }
            Ok(value)
        };
        let symbol = lookup_backend_symbol(library, c"simple_backend_plugin_v1");
        if symbol.is_null() {
            return finish(backend_envelope(104, 0, &[], &[]));
        }
        let entry: unsafe extern "C" fn() -> *const BackendDescriptorV1 = std::mem::transmute(symbol);
        let descriptor = entry();
        if descriptor.is_null()
            || (*descriptor).abi_version != BACKEND_PLUGIN_ABI_V1
            || (*descriptor).struct_size < std::mem::size_of::<BackendDescriptorV1>() as u32
            || (*descriptor).vtable.is_null()
            || (*(*descriptor).vtable).abi_version != BACKEND_PLUGIN_ABI_V1
            || (*(*descriptor).vtable).struct_size < std::mem::size_of::<BackendVtableV1>() as u32
        {
            return finish(backend_envelope(105, 0, &[], &[]));
        }
        let vtable = &*(*descriptor).vtable;
        if vtable.open_session.is_none()
            || vtable.compile_module.is_none()
            || vtable.finalize_object.is_none()
            || vtable.diagnostics.is_none()
            || vtable.close_session.is_none()
            || vtable.release_buffer.is_none()
        {
            return finish(backend_envelope(105, 0, &[], &[]));
        }
        let d = &*descriptor;
        let mut payload = Vec::new();
        for slice in [d.provider_identity, d.provider_version, d.build_id, d.mir_abi_digest] {
            let Some(bytes) = copy_backend_buffer(BackendOwnedBufferV1 {
                data: slice.data,
                size: slice.size,
                owner_token: 0,
            }) else {
                return finish(backend_envelope(105, 0, &[], &[]));
            };
            if bytes.len() > u32::MAX as usize {
                return finish(backend_envelope(105, 0, &[], &[]));
            }
            payload.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
            payload.extend_from_slice(&bytes);
        }
        payload.extend_from_slice(&d.roles.to_le_bytes());
        payload.extend_from_slice(&d.capabilities.to_le_bytes());
        let Some(targets) = copy_backend_buffer(BackendOwnedBufferV1 {
            data: d.targets_wire.data,
            size: d.targets_wire.size,
            owner_token: 0,
        }) else {
            return finish(backend_envelope(105, 0, &[], &[]));
        };
        if targets.len() > u32::MAX as usize {
            return finish(backend_envelope(105, 0, &[], &[]));
        }
        payload.extend_from_slice(&(targets.len() as u32).to_le_bytes());
        payload.extend_from_slice(&targets);
        finish(backend_envelope(0, 5, &payload, &[]))
    }

    #[cfg(not(any(unix, windows)))]
    {
        let _ = provider;
        Ok(backend_envelope(102, 0, &[], &[]))
    }
}

/// Open a shared library and return its handle as i64.
///
/// Callable from Simple as: `spl_dlopen(path: text) -> i64`
/// A load failure returns 0 (the C runtime's `spl_dlopen` contract; 0 is never a live handle),
/// so callers observe the documented non-positive-handle failure instead of an abort.
/// Malformed arguments (arity, non-text, interior NUL) remain typed errors.
pub fn spl_dlopen(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("spl_dlopen requires 1 argument (path)"));
    }

    let path = match &args[0] {
        Value::Str(s) => s.clone(),
        _ => return Err(CompileError::runtime("spl_dlopen: path must be a string")),
    };

    #[cfg(unix)]
    {
        let c_path = match CString::new(path.as_str()) {
            Ok(c) => c,
            Err(_) => return Err(CompileError::runtime("spl_dlopen: path contains an interior NUL")),
        };

        let handle = unsafe { libc::dlopen(c_path.as_ptr(), libc::RTLD_LAZY | libc::RTLD_LOCAL) };

        if handle.is_null() {
            let err = unsafe { libc::dlerror() };
            if !err.is_null() {
                let err_str = unsafe { CStr::from_ptr(err) }.to_string_lossy();
                tracing::warn!("spl_dlopen failed for '{}': {}", path, err_str);
            }
            Ok(Value::Int(0)) // load failure: C-runtime parity, 0 is the documented non-handle
        } else {
            Ok(Value::Int(handle as usize as i64))
        }
    }

    #[cfg(windows)]
    {
        use windows_sys::Win32::System::LibraryLoader::LoadLibraryW;
        if path.contains('\0') {
            return Err(CompileError::runtime("spl_dlopen: path contains an interior NUL"));
        }
        let wide: Vec<u16> = path.encode_utf16().chain(std::iter::once(0)).collect();
        let handle = unsafe { LoadLibraryW(wide.as_ptr()) };
        if handle.is_null() {
            tracing::warn!("spl_dlopen failed for '{}'", path);
            Ok(Value::Int(0)) // load failure: C-runtime parity, 0 is the documented non-handle
        } else {
            Ok(Value::Int(handle as usize as i64))
        }
    }

    #[cfg(not(any(unix, windows)))]
    {
        tracing::warn!("spl_dlopen not supported on this platform");
        Err(CompileError::runtime("spl_dlopen is unsupported on this platform"))
    }
}

/// Status/out dynload ABI. Failure initializes the output and returns a
/// non-zero status, preserving a legitimate foreign integer zero elsewhere.
pub fn spl_dlopen_checked(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "spl_dlopen_checked requires 2 arguments (path, out_handle)",
        ));
    }
    let output = match &args[1] {
        Value::BorrowMut(value) => value,
        _ => return Err(CompileError::runtime("spl_dlopen_checked: output must be &mut i64")),
    };
    *output.inner_mut() = Value::Int(0);
    match spl_dlopen(&args[..1]) {
        Ok(Value::Int(handle)) if handle != 0 => {
            *output.inner_mut() = Value::Int(handle);
            Ok(Value::Int(0))
        }
        _ => Ok(Value::Int(2)),
    }
}

/// Sealed Linux provider snapshot (interpreter twin of the C/native
/// `spl_dynlib_snapshot_linux`). Returns a memfd descriptor, or -1.
///
/// Callable from Simple as: `spl_dynlib_snapshot_linux(path: text) -> i64`
pub fn spl_dynlib_snapshot_linux(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "spl_dynlib_snapshot_linux requires 1 argument (path)",
        ));
    }
    let path = match &args[0] {
        Value::Str(s) => s.clone(),
        _ => return Err(CompileError::runtime("spl_dynlib_snapshot_linux: path must be a string")),
    };
    Ok(Value::Int(simple_runtime::value::dynlib_snapshot_linux_path(path.as_bytes())))
}

/// Look up a symbol in a loaded library by name.
///
/// Callable from Simple as: `spl_dlsym(handle: i64, name: text) -> i64`
/// Returns `0` when `name` is absent from a valid library handle (matching C
/// `rt_dynlib_symbol`); invalid handles or malformed arguments raise typed
/// interpreter errors.
pub fn spl_dlsym(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 2 {
        return Err(CompileError::runtime("spl_dlsym requires 2 arguments (handle, name)"));
    }

    let handle_val = match &args[0] {
        Value::Int(h) => *h as usize,
        _ => return Err(CompileError::runtime("spl_dlsym: handle must be an integer")),
    };
    if handle_val == 0 {
        return Err(CompileError::runtime("spl_dlsym: null provider handle"));
    }

    let name = match &args[1] {
        Value::Str(s) => s.clone(),
        _ => return Err(CompileError::runtime("spl_dlsym: name must be a string")),
    };

    let c_name = match CString::new(name.as_str()) {
        Ok(c) => c,
        Err(_) => return Err(CompileError::runtime("spl_dlsym: name contains an interior NUL")),
    };

    #[cfg(unix)]
    {
        let handle = handle_val as *mut libc::c_void;
        let sym = unsafe { libc::dlsym(handle, c_name.as_ptr()) };
        if sym.is_null() {
            Ok(Value::Int(0))
        } else {
            Ok(Value::Int(sym as usize as i64))
        }
    }

    #[cfg(windows)]
    {
        extern "system" {
            fn GetProcAddress(hModule: isize, lpProcName: *const u8) -> *mut std::ffi::c_void;
        }
        let sym = unsafe { GetProcAddress(handle_val as isize, c_name.as_ptr() as *const u8) };
        if sym.is_null() {
            Ok(Value::Int(0))
        } else {
            Ok(Value::Int(sym as usize as i64))
        }
    }

    #[cfg(not(any(unix, windows)))]
    {
        Err(CompileError::runtime("spl_dlsym is unsupported on this platform"))
    }
}

/// Status/out symbol-resolution ABI.
pub fn spl_dlsym_checked(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(
            "spl_dlsym_checked requires 3 arguments (handle, name, out_symbol)",
        ));
    }
    let output = match &args[2] {
        Value::BorrowMut(value) => value,
        _ => return Err(CompileError::runtime("spl_dlsym_checked: output must be &mut i64")),
    };
    *output.inner_mut() = Value::Int(0);
    match spl_dlsym(&args[..2]) {
        Ok(Value::Int(symbol)) if symbol != 0 => {
            *output.inner_mut() = Value::Int(symbol);
            Ok(Value::Int(0))
        }
        _ => Ok(Value::Int(3)),
    }
}

/// Checked current-process symbol resolution, separate from null-handle lookup.
pub fn spl_dlsym_process_checked(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "spl_dlsym_process_checked requires 2 arguments (name, out_symbol)",
        ));
    }
    let output = match &args[1] {
        Value::BorrowMut(value) => value,
        _ => {
            return Err(CompileError::runtime(
                "spl_dlsym_process_checked: output must be &mut i64",
            ))
        }
    };
    *output.inner_mut() = Value::Int(0);
    let name = match &args[0] {
        Value::Str(value) if !value.is_empty() => value,
        _ => return Ok(Value::Int(1)),
    };
    let c_name = match CString::new(name.as_str()) {
        Ok(value) => value,
        Err(_) => return Ok(Value::Int(1)),
    };

    #[cfg(unix)]
    let symbol = unsafe { libc::dlsym(std::ptr::null_mut(), c_name.as_ptr()) };
    #[cfg(windows)]
    let symbol = unsafe {
        extern "system" {
            fn GetModuleHandleW(name: *const u16) -> isize;
            fn GetProcAddress(module: isize, name: *const u8) -> *mut std::ffi::c_void;
        }
        let process = GetModuleHandleW(std::ptr::null());
        if process == 0 {
            std::ptr::null_mut()
        } else {
            GetProcAddress(process, c_name.as_ptr() as *const u8)
        }
    };
    #[cfg(not(any(unix, windows)))]
    let symbol: *mut std::ffi::c_void = std::ptr::null_mut();

    if symbol.is_null() {
        return Ok(Value::Int(3));
    }
    *output.inner_mut() = Value::Int(symbol as usize as i64);
    Ok(Value::Int(0))
}

/// Close a loaded library.
///
/// Callable from Simple as: `spl_dlclose(handle: i64) -> i64`
/// Returns 0 on success.
pub fn spl_dlclose(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("spl_dlclose requires 1 argument (handle)"));
    }

    let handle_val = match &args[0] {
        Value::Int(h) => *h as usize,
        _ => return Err(CompileError::runtime("spl_dlclose: handle must be an integer")),
    };

    #[cfg(unix)]
    {
        let handle = handle_val as *mut libc::c_void;
        let result = unsafe { libc::dlclose(handle) };
        Ok(Value::Int(result as i64))
    }

    #[cfg(windows)]
    {
        extern "system" {
            fn FreeLibrary(hLibModule: isize) -> i32;
        }
        let result = unsafe { FreeLibrary(handle_val as isize) };
        Ok(Value::Int(if result != 0 { 0 } else { 1 }))
    }

    #[cfg(not(any(unix, windows)))]
    {
        Ok(Value::Int(1))
    }
}

/// Call a function pointer with i64 arguments and return an i64 result.
///
/// Callable from Simple as: `spl_wffi_call_i64(fptr: i64, args: [i64], nargs: i64) -> i64`
///
/// This is the core WFFI dispatch function that enables calling arbitrary
/// C functions loaded via dlsym. Supports 0-8 arguments.
pub fn spl_wffi_call_i64(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 3 {
        return Err(CompileError::runtime(
            "spl_wffi_call_i64 requires 3 arguments (fptr, args, nargs)",
        ));
    }

    let fptr = match &args[0] {
        Value::Int(p) => *p as usize,
        _ => return Err(CompileError::runtime("spl_wffi_call_i64: fptr must be an integer")),
    };

    if fptr == 0 {
        return Err(CompileError::runtime("spl_wffi_call_i64: null function pointer"));
    }

    let supplied = match &args[1] {
        Value::Array(arr) => arr,
        _ => return Err(CompileError::runtime("spl_wffi_call_i64: args must be an array")),
    };

    let nargs = match &args[2] {
        Value::Int(n) => {
            usize::try_from(*n).map_err(|_| CompileError::runtime("spl_wffi_call_i64: nargs must be non-negative"))?
        }
        _ => return Err(CompileError::runtime("spl_wffi_call_i64: nargs must be an integer")),
    };
    if nargs > 8 {
        return Err(CompileError::runtime("spl_wffi_call_i64: max 8 arguments supported"));
    }
    if nargs > supplied.len() {
        return Err(CompileError::runtime(
            "spl_wffi_call_i64: nargs exceeds supplied argument array",
        ));
    }
    let mut call_args = [0i64; 8];
    for (index, value) in supplied.iter().take(nargs).enumerate() {
        call_args[index] = match value {
            Value::Int(number) => *number,
            _ => return Err(CompileError::runtime("spl_wffi_call_i64: args must be integers")),
        };
    }

    // Safety: we trust the caller has provided a valid function pointer
    // and the correct number of arguments. This is inherently unsafe SFFI.
    let result: i64 = unsafe {
        match nargs {
            0 => {
                let f: extern "C" fn() -> i64 = std::mem::transmute(fptr);
                f()
            }
            1 => {
                let f: extern "C" fn(i64) -> i64 = std::mem::transmute(fptr);
                f(call_args[0])
            }
            2 => {
                let f: extern "C" fn(i64, i64) -> i64 = std::mem::transmute(fptr);
                f(call_args[0], call_args[1])
            }
            3 => {
                let f: extern "C" fn(i64, i64, i64) -> i64 = std::mem::transmute(fptr);
                f(call_args[0], call_args[1], call_args[2])
            }
            4 => {
                let f: extern "C" fn(i64, i64, i64, i64) -> i64 = std::mem::transmute(fptr);
                f(call_args[0], call_args[1], call_args[2], call_args[3])
            }
            5 => {
                let f: extern "C" fn(i64, i64, i64, i64, i64) -> i64 = std::mem::transmute(fptr);
                f(call_args[0], call_args[1], call_args[2], call_args[3], call_args[4])
            }
            6 => {
                let f: extern "C" fn(i64, i64, i64, i64, i64, i64) -> i64 = std::mem::transmute(fptr);
                f(
                    call_args[0],
                    call_args[1],
                    call_args[2],
                    call_args[3],
                    call_args[4],
                    call_args[5],
                )
            }
            7 => {
                let f: extern "C" fn(i64, i64, i64, i64, i64, i64, i64) -> i64 = std::mem::transmute(fptr);
                f(
                    call_args[0],
                    call_args[1],
                    call_args[2],
                    call_args[3],
                    call_args[4],
                    call_args[5],
                    call_args[6],
                )
            }
            8 => {
                let f: extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64) -> i64 = std::mem::transmute(fptr);
                f(
                    call_args[0],
                    call_args[1],
                    call_args[2],
                    call_args[3],
                    call_args[4],
                    call_args[5],
                    call_args[6],
                    call_args[7],
                )
            }
            _ => {
                return Err(CompileError::runtime("spl_wffi_call_i64: max 8 arguments supported"));
            }
        }
    };

    Ok(Value::Int(result))
}

/// Interpreter twin of the native mixed ABI transport.
pub fn spl_wffi_call_i32_i64_u32_u32_f64_bits(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 5 {
        return Err(CompileError::runtime(
            "spl_wffi_call_i32_i64_u32_u32_f64_bits requires 5 arguments",
        ));
    }
    let mut raw = [0i64; 5];
    for (slot, value) in raw.iter_mut().zip(args.iter()) {
        *slot = match value {
            Value::Int(number) => *number,
            _ => return Err(CompileError::runtime(
                "spl_wffi_call_i32_i64_u32_u32_f64_bits requires integer arguments",
            )),
        };
    }
    if raw[0] == 0 || raw[2] <= 0 || raw[3] <= 0
        || raw[2] > u32::MAX as i64 || raw[3] > u32::MAX as i64
    {
        return Ok(Value::Int(-1));
    }
    type Target = unsafe extern "C" fn(i64, u32, u32, f64) -> i32;
    let target: Target = unsafe { std::mem::transmute(raw[0] as usize) };
    Ok(Value::Int(unsafe {
        target(raw[1], raw[2] as u32, raw[3] as u32, f64::from_bits(raw[4] as u64)) as i64
    }))
}

enum BoolOutTarget<'a> {
    Borrow(&'a crate::value::BorrowMutValue),
    Addr(*mut u8),
}

impl<'a> BoolOutTarget<'a> {
    fn from_value(value: &'a Value) -> Option<Self> {
        match value {
            Value::BorrowMut(borrow) => Some(Self::Borrow(borrow)),
            Value::Int(addr) if *addr > 0 => Some(Self::Addr(*addr as usize as *mut u8)),
            _ => None,
        }
    }

    fn write(&self, value: bool) {
        match self {
            Self::Borrow(borrow) => *borrow.inner_mut() = Value::Bool(value),
            Self::Addr(ptr) => {
                let raw = *ptr;
                unsafe { raw.write(if value { 1 } else { 0 }) };
            }
        }
    }
}

/// Allocation-free typed C-boolean call with no arguments.
pub fn spl_wffi_call_bool0_checked(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Ok(Value::Int(1));
    }
    let Some(output) = BoolOutTarget::from_value(&args[1]) else {
        return Ok(Value::Int(1));
    };
    output.write(false);
    let fptr = match args[0] {
        Value::Int(value) if value != 0 => value as usize,
        _ => return Ok(Value::Int(2)),
    };
    let function: extern "C" fn() -> bool = unsafe { std::mem::transmute(fptr) };
    output.write(function());
    Ok(Value::Int(0))
}

/// Allocation-free typed C-boolean call with one i64 argument.
pub fn spl_wffi_call_bool1_checked(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Ok(Value::Int(1));
    }
    let Some(output) = BoolOutTarget::from_value(&args[2]) else {
        return Ok(Value::Int(1));
    };
    output.write(false);
    let fptr = match args[0] {
        Value::Int(value) if value != 0 => value as usize,
        _ => return Ok(Value::Int(2)),
    };
    let arg0 = match args[1] {
        Value::Int(value) => value,
        _ => return Ok(Value::Int(1)),
    };
    let function: extern "C" fn(i64) -> bool = unsafe { std::mem::transmute(fptr) };
    output.write(function(arg0));
    Ok(Value::Int(0))
}

/// Checked WFFI transport. Returns `[status, value]`; value is meaningful only
/// for status zero. Bridge failures never masquerade as a foreign zero result.
pub fn spl_wffi_call_i64_checked(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Ok(Value::array(vec![Value::Int(1), Value::Int(0)]));
    }
    if !matches!(args[0], Value::Int(p) if p != 0) {
        return Ok(Value::array(vec![Value::Int(2), Value::Int(0)]));
    }
    let supplied = match &args[1] {
        Value::Array(values) if values.iter().all(|value| matches!(value, Value::Int(_))) => values.len(),
        _ => return Ok(Value::array(vec![Value::Int(1), Value::Int(0)])),
    };
    let nargs = match args[2] {
        Value::Int(n) => match usize::try_from(n) {
            Ok(n) => n,
            Err(_) => return Ok(Value::array(vec![Value::Int(1), Value::Int(0)])),
        },
        _ => return Ok(Value::array(vec![Value::Int(1), Value::Int(0)])),
    };
    if nargs > 8 {
        return Ok(Value::array(vec![Value::Int(3), Value::Int(0)]));
    }
    if nargs > supplied {
        return Ok(Value::array(vec![Value::Int(1), Value::Int(0)]));
    }
    let value = spl_wffi_call_i64(args)?;
    Ok(Value::array(vec![Value::Int(0), value]))
}

/// Allocation-free checked integer transport with caller-owned scalar output.
pub fn spl_wffi_try_call_i64_out(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 {
        return Ok(Value::Int(1));
    }
    let output = match &args[3] {
        Value::BorrowMut(value) => value,
        _ => return Ok(Value::Int(1)),
    };
    *output.inner_mut() = Value::Int(0);
    if !matches!(args[0], Value::Int(pointer) if pointer != 0) {
        return Ok(Value::Int(2));
    }
    let supplied = match &args[1] {
        Value::Array(values) if values.iter().all(|value| matches!(value, Value::Int(_))) => values.len(),
        _ => return Ok(Value::Int(1)),
    };
    let nargs = match args[2] {
        Value::Int(value) => match usize::try_from(value) {
            Ok(value) => value,
            Err(_) => return Ok(Value::Int(1)),
        },
        _ => return Ok(Value::Int(1)),
    };
    if nargs > 8 {
        return Ok(Value::Int(3));
    }
    if nargs > supplied {
        return Ok(Value::Int(1));
    }
    match spl_wffi_call_i64(&args[..3])? {
        Value::Int(value) => {
            *output.inner_mut() = Value::Int(value);
            Ok(Value::Int(0))
        }
        _ => Ok(Value::Int(1)),
    }
}

/// Call a function pointer with f64 arguments and return an f64 result.
///
/// Callable from Simple as: `spl_wffi_call_f64(fptr: i64, args: [f64], nargs: i64) -> f64`
///
/// Supports 0-8 arguments. Integer arguments are accepted and widened to f64
/// for parity with normal Simple numeric conversion.
pub fn spl_wffi_call_f64(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() < 3 {
        return Err(CompileError::runtime(
            "spl_wffi_call_f64 requires 3 arguments (fptr, args, nargs)",
        ));
    }

    let fptr = match &args[0] {
        Value::Int(p) => *p as usize,
        _ => return Err(CompileError::runtime("spl_wffi_call_f64: fptr must be an integer")),
    };

    if fptr == 0 {
        return Err(CompileError::runtime("spl_wffi_call_f64: null function pointer"));
    }

    let call_args: Vec<f64> = match &args[1] {
        Value::Array(arr) => arr.iter().map(Value::as_float).collect::<Result<Vec<_>, _>>()?,
        _ => return Err(CompileError::runtime("spl_wffi_call_f64: args must be an array")),
    };

    let nargs = match &args[2] {
        Value::Int(n) => {
            usize::try_from(*n).map_err(|_| CompileError::runtime("spl_wffi_call_f64: nargs must be non-negative"))?
        }
        _ => return Err(CompileError::runtime("spl_wffi_call_f64: nargs must be an integer")),
    };
    if nargs > 8 {
        return Err(CompileError::runtime("spl_wffi_call_f64: max 8 arguments supported"));
    }
    if nargs > call_args.len() {
        return Err(CompileError::runtime(
            "spl_wffi_call_f64: nargs exceeds supplied argument array",
        ));
    }

    let result: f64 = unsafe {
        match nargs {
            0 => {
                let f: extern "C" fn() -> f64 = std::mem::transmute(fptr);
                f()
            }
            1 => {
                let f: extern "C" fn(f64) -> f64 = std::mem::transmute(fptr);
                f(call_args[0])
            }
            2 => {
                let f: extern "C" fn(f64, f64) -> f64 = std::mem::transmute(fptr);
                f(call_args[0], call_args[1])
            }
            3 => {
                let f: extern "C" fn(f64, f64, f64) -> f64 = std::mem::transmute(fptr);
                f(call_args[0], call_args[1], call_args[2])
            }
            4 => {
                let f: extern "C" fn(f64, f64, f64, f64) -> f64 = std::mem::transmute(fptr);
                f(call_args[0], call_args[1], call_args[2], call_args[3])
            }
            5 => {
                let f: extern "C" fn(f64, f64, f64, f64, f64) -> f64 = std::mem::transmute(fptr);
                f(call_args[0], call_args[1], call_args[2], call_args[3], call_args[4])
            }
            6 => {
                let f: extern "C" fn(f64, f64, f64, f64, f64, f64) -> f64 = std::mem::transmute(fptr);
                f(
                    call_args[0],
                    call_args[1],
                    call_args[2],
                    call_args[3],
                    call_args[4],
                    call_args[5],
                )
            }
            7 => {
                let f: extern "C" fn(f64, f64, f64, f64, f64, f64, f64) -> f64 = std::mem::transmute(fptr);
                f(
                    call_args[0],
                    call_args[1],
                    call_args[2],
                    call_args[3],
                    call_args[4],
                    call_args[5],
                    call_args[6],
                )
            }
            8 => {
                let f: extern "C" fn(f64, f64, f64, f64, f64, f64, f64, f64) -> f64 = std::mem::transmute(fptr);
                f(
                    call_args[0],
                    call_args[1],
                    call_args[2],
                    call_args[3],
                    call_args[4],
                    call_args[5],
                    call_args[6],
                    call_args[7],
                )
            }
            _ => {
                return Err(CompileError::runtime("spl_wffi_call_f64: max 8 arguments supported"));
            }
        }
    };

    Ok(Value::Float(result))
}

pub fn spl_wffi_call_f64_checked(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Ok(Value::array(vec![Value::Int(1), Value::Int(0)]));
    }
    if !matches!(args[0], Value::Int(p) if p != 0) {
        return Ok(Value::array(vec![Value::Int(2), Value::Int(0)]));
    }
    let supplied = match &args[1] {
        Value::Array(values)
            if values
                .iter()
                .all(|value| matches!(value, Value::Float(_) | Value::Int(_))) =>
        {
            values.len()
        }
        _ => return Ok(Value::array(vec![Value::Int(1), Value::Int(0)])),
    };
    let nargs = match args[2] {
        Value::Int(n) => match usize::try_from(n) {
            Ok(n) => n,
            Err(_) => return Ok(Value::array(vec![Value::Int(1), Value::Int(0)])),
        },
        _ => return Ok(Value::array(vec![Value::Int(1), Value::Int(0)])),
    };
    if nargs > 8 {
        return Ok(Value::array(vec![Value::Int(3), Value::Int(0)]));
    }
    if nargs > supplied {
        return Ok(Value::array(vec![Value::Int(1), Value::Int(0)]));
    }
    match spl_wffi_call_f64(args)? {
        Value::Float(value) => Ok(Value::array(vec![Value::Int(0), Value::Int(value.to_bits() as i64)])),
        _ => Ok(Value::array(vec![Value::Int(1), Value::Int(0)])),
    }
}

/// Convert f64 to its bit representation as i64.
///
/// Callable from Simple as: `spl_f64_to_bits(f: f64) -> i64`
pub fn spl_f64_to_bits(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("spl_f64_to_bits requires 1 argument"));
    }

    let f = match &args[0] {
        Value::Float(f) => *f,
        Value::Int(n) => *n as f64,
        _ => return Err(CompileError::runtime("spl_f64_to_bits: argument must be a number")),
    };

    Ok(Value::Int(f.to_bits() as i64))
}

/// Convert i64 bit representation back to f64.
///
/// Callable from Simple as: `spl_bits_to_f64(bits: i64) -> f64`
pub fn spl_bits_to_f64(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("spl_bits_to_f64 requires 1 argument"));
    }

    let bits = match &args[0] {
        Value::Int(n) => *n as u64,
        _ => return Err(CompileError::runtime("spl_bits_to_f64: argument must be an integer")),
    };

    Ok(Value::Float(f64::from_bits(bits)))
}

/// Get a pointer to the string data as i64.
///
/// Callable from Simple as: `spl_str_ptr(s: text) -> i64`
///
/// NOTE: The returned pointer is only valid as long as the string lives.
/// For SFFI calls, use it immediately within the same expression.
pub fn spl_str_ptr(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("spl_str_ptr requires 1 argument"));
    }

    let s = match &args[0] {
        Value::Str(s) => s.clone(),
        _ => return Err(CompileError::runtime("spl_str_ptr: argument must be a string")),
    };

    // We need to create a null-terminated copy for C compatibility
    let c_str = match CString::new(s.as_str()) {
        Ok(c) => c,
        Err(_) => return Ok(Value::Int(0)),
    };

    // Leak the CString so the pointer stays valid
    let ptr = c_str.into_raw();
    Ok(Value::Int(ptr as usize as i64))
}

/// Convert a C string pointer to a Simple text value.
///
/// Callable from Simple as: `rt_cstring_to_text(ptr: i64) -> text`
pub fn rt_cstring_to_text(args: &[Value]) -> Result<Value, CompileError> {
    if args.is_empty() {
        return Err(CompileError::runtime("rt_cstring_to_text requires 1 argument"));
    }

    let ptr = match &args[0] {
        Value::Int(p) => *p as usize as *const std::os::raw::c_char,
        _ => return Err(CompileError::runtime("rt_cstring_to_text: argument must be an integer")),
    };

    if ptr.is_null() {
        return Ok(Value::text(""));
    }

    let c_str = unsafe { CStr::from_ptr(ptr) };
    let s = c_str.to_string_lossy().into_owned();
    Ok(Value::text(s))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    extern "C" fn return_i64(value: i64) -> i64 {
        value
    }

    extern "C" fn return_bool_true() -> bool {
        true
    }

    extern "C" fn is_positive_bool(value: i64) -> bool {
        value > 0
    }

    extern "C" fn add_scaled(a: f64, b: f64, scale: f64) -> f64 {
        (a + b) * scale
    }

    #[test]
    fn spl_wffi_call_f64_invokes_function_pointer() {
        let fptr = add_scaled as usize as i64;
        let args = Value::array(vec![
            Value::Float(1.25),
            Value::Float(2.75),
            Value::Float(0.5),
        ]);

        let result = spl_wffi_call_f64(&[Value::Int(fptr), args, Value::Int(3)]).unwrap();

        match result {
            Value::Float(v) => assert_eq!(v, 2.0),
            other => panic!("expected float result, got {other:?}"),
        }
    }

    #[test]
    fn dlopen_load_failure_returns_zero_not_abort() {
        let r = spl_dlopen(&[Value::text("definitely_missing_provider_xyz.dll")]).expect("load failure must not abort");
        assert!(matches!(r, Value::Int(0)));
    }

    #[test]
    fn dynload_rejects_interior_nul_instead_of_returning_zero() {
        assert!(spl_dlopen(&[Value::text("invalid\0library")]).is_err());
    }

    #[test]
    fn symbol_lookup_rejects_null_handle_instead_of_returning_zero() {
        assert!(spl_dlsym(&[Value::Int(0), Value::text("missing")]).is_err());
    }

    #[test]
    fn symbol_lookup_missing_export_returns_zero_not_abort() {
        #[cfg(target_os = "macos")]
        let (lib_path, known_sym) = ("libSystem.B.dylib", "getpid");
        #[cfg(all(unix, not(target_os = "macos")))]
        let (lib_path, known_sym) = ("libc.so.6", "getpid");
        #[cfg(windows)]
        let (lib_path, known_sym) = ("kernel32.dll", "GetCurrentProcessId");

        let handle = match spl_dlopen(&[Value::text(lib_path)]).expect("dlopen platform libc") {
            Value::Int(h) => h,
            other => panic!("expected integer handle, got {other:?}"),
        };
        assert!(handle > 0, "expected live handle for {lib_path}, got {handle}");

        let found = spl_dlsym(&[Value::Int(handle), Value::text(known_sym)]).expect("known symbol must resolve");
        assert!(matches!(found, Value::Int(addr) if addr != 0));

        let missing = spl_dlsym(&[Value::Int(handle), Value::text("NoSuchExport_dhr")])
            .expect("unresolved symbol must return 0 instead of raising");
        assert_eq!(missing, Value::Int(0));

        let _ = spl_dlclose(&[Value::Int(handle)]);
    }

    #[test]
    fn integer_bridge_rejects_boolean_coercion() {
        let values = Value::array(vec![Value::Bool(true)]);
        assert!(spl_wffi_call_i64(&[Value::Int(return_i64 as usize as i64), values, Value::Int(1),]).is_err());
    }

    #[cfg(windows)]
    fn resolve_windows_c_compiler() -> String {
        for key in ["CC", "CC_x86_64_pc_windows_gnullvm"] {
            if let Ok(value) = std::env::var(key) {
                let trimmed = value.trim();
                if !trimmed.is_empty() {
                    return trimmed.to_string();
                }
            }
        }
        if let Some(home) = std::env::var_os("USERPROFILE").or_else(|| std::env::var_os("HOME")) {
            let toolchains = std::path::PathBuf::from(home).join(".simple/toolchains");
            if let Ok(entries) = std::fs::read_dir(toolchains) {
                let mut preferred = Vec::new();
                let mut fallback = Vec::new();
                for entry in entries.flatten() {
                    let name = entry.file_name().to_string_lossy().into_owned();
                    if !name.starts_with("llvm-mingw-") {
                        continue;
                    }
                    let clang = entry.path().join("bin/clang.exe");
                    if clang.is_file() {
                        if name.ends_with("-ucrt-x86_64") {
                            preferred.push(clang);
                        } else {
                            fallback.push(clang);
                        }
                    }
                }
                preferred.sort();
                fallback.sort();
                if let Some(best) = preferred.pop().or_else(|| fallback.pop()) {
                    return best.to_string_lossy().into_owned();
                }
            }
        }
        "clang".to_string()
    }

    #[cfg(windows)]
    fn is_msvc_c_driver(compiler: &str) -> bool {
        let normalized = compiler.replace('\\', "/");
        let base = normalized.rsplit('/').next().unwrap_or(compiler);
        matches!(base.to_ascii_lowercase().as_str(), "cl" | "cl.exe" | "clang-cl" | "clang-cl.exe")
    }

    fn configured_backend_request() -> Vec<u8> {
        let fields: [&[u8]; 6] = [
            b"cranelift",
            b"x86_64-pc-windows-msvc",
            b"znver3",
            b"\x02\0\0\0\x05\0\0\0+sse2\x04\0\0\0-avx",
            b"speed",
            b"mir-config-v1",
        ];
        let mut wire = b"SBQ1".to_vec();
        for word in [1u32, 1, 2, 10, 0] {
            wire.extend_from_slice(&word.to_le_bytes());
        }
        for field in fields {
            wire.extend_from_slice(&(field.len() as u32).to_le_bytes());
        }
        for field in fields {
            wire.extend_from_slice(field);
        }
        wire
    }

    #[test]
    fn backend_plugin_rejects_invalid_requests_before_loading() {
        let valid = configured_backend_request();
        let reject = |request| {
            assert_eq!(
                run_status(&[
                    Value::byte_array(b"missing-provider.dll".to_vec()),
                    Value::byte_array(request),
                    Value::byte_array(vec![1]),
                ]),
                100
            );
        };
        for end in 0..valid.len() {
            reject(valid[..end].to_vec());
        }
        for offset in [0, 4, 8, 12, 20, 24, 36, 48, 48 + 9 + 22 + 6] {
            let mut malformed = valid.clone();
            malformed[offset] = 0xff;
            reject(malformed);
        }
        let mut trailing = valid;
        trailing.push(0);
        reject(trailing);
    }

    #[cfg(any(unix, windows))]
    #[test]
    fn backend_plugin_bridge_runs_real_v1_fixture_and_packs_canonical_envelope() {
        let repo = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        let fixture = repo.join("test/01_unit/compiler/backend_plugin/fixtures/backend_plugin_v1_fixture.c");
        let abi = repo.join("src/compiler/70.backend/backend_plugin/abi");
        #[cfg(unix)]
        let ext = "so";
        #[cfg(windows)]
        let ext = "dll";
        let stem = format!("simple-backend-plugin-v1-{}", std::process::id());
        let temp_dir = std::env::temp_dir();
        let output = temp_dir.join(format!("{stem}.{ext}"));
        let mut cmd_output_files = vec![output.clone()];

        #[cfg(unix)]
        let compile = std::process::Command::new("cc")
            .args(["-std=c11", "-fPIC", "-shared", "-DSBP_REQUIRE_CONFIG", "-I"])
            .arg(&abi)
            .arg(&fixture)
            .arg("-o")
            .arg(&output)
            .output()
            .expect("compile real backend plugin fixture");

        #[cfg(windows)]
        let compile = {
            let compiler = resolve_windows_c_compiler();
            if is_msvc_c_driver(&compiler) {
                let obj = temp_dir.join(format!("{stem}.obj"));
                let implib = temp_dir.join(format!("{stem}.lib"));
                let exp = temp_dir.join(format!("{stem}.exp"));
                cmd_output_files.extend([obj.clone(), implib.clone(), exp]);
                std::process::Command::new(&compiler)
                    .args(["/nologo", "/std:c11", "/LD", "/DSBP_REQUIRE_CONFIG", "/I"])
                    .arg(&abi)
                    .arg(format!("/Fo{}", obj.display()))
                    .arg(&fixture)
                    .arg(format!("/Fe{}", output.display()))
                    .arg("/link")
                    .arg(format!("/IMPLIB:{}", implib.display()))
                    .output()
                    .expect("compile real backend plugin fixture")
            } else {
                std::process::Command::new(&compiler)
                    .args(["-std=c11", "-shared", "-DSBP_REQUIRE_CONFIG", "-I"])
                    .arg(&abi)
                    .arg(&fixture)
                    .arg("-o")
                    .arg(&output)
                    .output()
                    .expect("compile real backend plugin fixture")
            }
        };
        assert!(
            compile.status.success(),
            "compile real backend plugin fixture failed ({}): stdout={} stderr={}",
            compile.status,
            String::from_utf8_lossy(&compile.stdout),
            String::from_utf8_lossy(&compile.stderr),
        );

        let request = configured_backend_request();
        let result = spl_backend_plugin_run_v1(&[
            Value::byte_array(output.as_os_str().as_encoded_bytes().to_vec()),
            Value::byte_array(request),
            Value::byte_array(vec![1, 2, 3, 4]),
        ])
        .expect("interpreter bridge result");
        let wire = result.byte_array_view().expect("packed byte envelope");
        assert_eq!(
            u32::from_le_bytes(wire[0..4].try_into().unwrap()),
            BACKEND_BRIDGE_MAGIC_V1
        );
        assert_eq!(u32::from_le_bytes(wire[4..8].try_into().unwrap()), 1);
        assert_eq!(i32::from_le_bytes(wire[8..12].try_into().unwrap()), 0);
        assert_eq!(u32::from_le_bytes(wire[12..16].try_into().unwrap()), 2);
        assert_eq!(u64::from_le_bytes(wire[16..24].try_into().unwrap()), 9);
        assert_eq!(u64::from_le_bytes(wire[24..32].try_into().unwrap()), 18);
        assert_eq!(&wire[32..41], b"object-ok");
        assert_eq!(&wire[41..], b"fixture-diagnostic");
        for path in cmd_output_files {
            let _ = std::fs::remove_file(path);
        }
    }

    fn run_status(args: &[Value]) -> i32 {
        let result = spl_backend_plugin_run_v1(args).expect("run returns packed envelope");
        let wire = result.byte_array_view().expect("packed byte envelope");
        assert!(wire.len() >= BACKEND_BRIDGE_HEADER_SIZE_V1);
        assert_eq!(
            u32::from_le_bytes(wire[0..4].try_into().unwrap()),
            BACKEND_BRIDGE_MAGIC_V1
        );
        assert_eq!(u32::from_le_bytes(wire[4..8].try_into().unwrap()), BACKEND_PLUGIN_ABI_V1);
        i32::from_le_bytes(wire[8..12].try_into().unwrap())
    }

    #[test]
    fn backend_plugin_run_validates_args_paths_and_missing_symbol() {
        let valid_request = configured_backend_request();
        let valid_mir = vec![1u8, 2, 3, 4];
        assert_eq!(run_status(&[]), 100);
        assert_eq!(
            run_status(&[
                Value::byte_array(Vec::new()),
                Value::byte_array(valid_request.clone()),
                Value::byte_array(valid_mir.clone()),
            ]),
            100
        );
        assert_eq!(
            run_status(&[
                Value::byte_array(b"bad\0provider.dll".to_vec()),
                Value::byte_array(valid_request.clone()),
                Value::byte_array(valid_mir.clone()),
            ]),
            100
        );
        assert_eq!(
            run_status(&[
                Value::byte_array(b"provider.dll".to_vec()),
                Value::byte_array(vec![0u8; 15]),
                Value::byte_array(valid_mir.clone()),
            ]),
            100
        );
        assert_eq!(
            run_status(&[
                Value::byte_array(b"provider.dll".to_vec()),
                Value::byte_array(valid_request.clone()),
                Value::byte_array(Vec::new()),
            ]),
            100
        );

        #[cfg(any(unix, windows))]
        {
            #[cfg(windows)]
            assert_eq!(
                run_status(&[
                    Value::byte_array(vec![0xff, 0xfe]),
                    Value::byte_array(valid_request.clone()),
                    Value::byte_array(valid_mir.clone()),
                ]),
                100
            );

            assert_eq!(
                run_status(&[
                    Value::byte_array(b"definitely_missing_provider_xyz_run.dll".to_vec()),
                    Value::byte_array(valid_request.clone()),
                    Value::byte_array(valid_mir.clone()),
                ]),
                103
            );

            #[cfg(target_os = "macos")]
            let host_lib = "libSystem.B.dylib";
            #[cfg(all(unix, not(target_os = "macos")))]
            let host_lib = "libc.so.6";
            #[cfg(windows)]
            let host_lib = "kernel32.dll";

            assert_eq!(
                run_status(&[
                    Value::byte_array(host_lib.as_bytes().to_vec()),
                    Value::byte_array(valid_request),
                    Value::byte_array(valid_mir),
                ]),
                104
            );
        }
    }

    #[test]
    fn f64_bits_boundary_preserves_float_and_int_but_propagates_wrappers_as_errors() {
        let float = spl_f64_to_bits(&[Value::Float(0.1)]).expect("float boundary");
        assert_eq!(float, Value::Int(0.1f64.to_bits() as i64));

        let integer = spl_f64_to_bits(&[Value::Int(7)]).expect("integer boundary");
        assert_eq!(integer, Value::Int((7.0f64).to_bits() as i64));

        let wrapped = Value::Enum {
            enum_name: "Fixture".to_string(),
            variant: "Number".to_string(),
            payload: Some(Box::new(Value::Float(0.1))),
        };
        assert!(spl_f64_to_bits(&[wrapped]).is_err());
        assert!(spl_f64_to_bits(&[Value::Nil]).is_err());
    }

    #[test]
    fn bool_checked_accepts_address_slot_and_borrow_mut() {
        use crate::value::BorrowMutValue;

        let mut slot: u64 = 0x0101_0101_0101_0101;
        let slot_addr = (&mut slot as *mut u64) as usize as i64;
        let rc0 = spl_wffi_call_bool0_checked(&[
            Value::Int(return_bool_true as usize as i64),
            Value::Int(slot_addr),
        ])
        .unwrap();
        assert_eq!(rc0, Value::Int(0));
        assert_eq!(slot as u8, 1);

        let rc1 = spl_wffi_call_bool1_checked(&[
            Value::Int(is_positive_bool as usize as i64),
            Value::Int(-5),
            Value::Int(slot_addr),
        ])
        .unwrap();
        assert_eq!(rc1, Value::Int(0));
        assert_eq!(slot as u8, 0);

        slot = 0x01;
        let rc_null = spl_wffi_call_bool0_checked(&[Value::Int(0), Value::Int(slot_addr)]).unwrap();
        assert_eq!(rc_null, Value::Int(2));
        assert_eq!(slot as u8, 0);

        let rc_bad_addr = spl_wffi_call_bool1_checked(&[
            Value::Int(is_positive_bool as usize as i64),
            Value::Int(1),
            Value::Int(0),
        ])
        .unwrap();
        assert_eq!(rc_bad_addr, Value::Int(1));

        let borrow = Value::BorrowMut(BorrowMutValue::new(Value::Bool(false)));
        let rc_borrow = spl_wffi_call_bool0_checked(&[
            Value::Int(return_bool_true as usize as i64),
            borrow.clone(),
        ])
        .unwrap();
        assert_eq!(rc_borrow, Value::Int(0));
        match borrow {
            Value::BorrowMut(b) => assert_eq!(*b.inner_mut(), Value::Bool(true)),
            other => panic!("expected BorrowMut, got {other:?}"),
        }
    }

    fn describe_status(args: &[Value]) -> i32 {
        let result = spl_backend_plugin_describe_v1(args).expect("describe returns packed envelope");
        let wire = result.byte_array_view().expect("packed byte envelope");
        assert!(wire.len() >= BACKEND_BRIDGE_HEADER_SIZE_V1);
        assert_eq!(
            u32::from_le_bytes(wire[0..4].try_into().unwrap()),
            BACKEND_BRIDGE_MAGIC_V1
        );
        assert_eq!(u32::from_le_bytes(wire[4..8].try_into().unwrap()), BACKEND_PLUGIN_ABI_V1);
        i32::from_le_bytes(wire[8..12].try_into().unwrap())
    }

    #[test]
    fn backend_plugin_describe_rejects_malformed_args_and_handles() {
        assert_eq!(describe_status(&[]), 100);
        assert_eq!(describe_status(&[Value::byte_array(Vec::new())]), 100);
        assert_eq!(describe_status(&[Value::Int(1)]), 100);
        assert_eq!(
            describe_status(&[
                Value::byte_array(b"a.dll".to_vec()),
                Value::byte_array(b"b".to_vec()),
            ]),
            100
        );

        #[cfg(any(unix, windows))]
        {
            let mut short_packet = Vec::new();
            short_packet.extend_from_slice(&0x3148_4253u32.to_le_bytes());
            short_packet.extend_from_slice(&1u32.to_le_bytes());
            assert_eq!(describe_status(&[Value::byte_array(short_packet)]), 107);

            let mut bad_version = Vec::new();
            bad_version.extend_from_slice(&0x3148_4253u32.to_le_bytes());
            bad_version.extend_from_slice(&2u32.to_le_bytes());
            bad_version.extend_from_slice(&1u64.to_le_bytes());
            assert_eq!(describe_status(&[Value::byte_array(bad_version)]), 107);

            let mut zero_handle = Vec::new();
            zero_handle.extend_from_slice(&0x3148_4253u32.to_le_bytes());
            zero_handle.extend_from_slice(&1u32.to_le_bytes());
            zero_handle.extend_from_slice(&0u64.to_le_bytes());
            assert_eq!(describe_status(&[Value::byte_array(zero_handle)]), 107);
        }
    }

    #[cfg(any(unix, windows))]
    #[test]
    fn backend_plugin_describe_validates_paths_and_loads_missing_as_103() {
        assert_eq!(describe_status(&[Value::byte_array(b"bad\0provider.dll".to_vec())]), 100);
        #[cfg(windows)]
        assert_eq!(describe_status(&[Value::byte_array(vec![0xff, 0xfe])]), 100);

        let missing = describe_status(&[Value::byte_array(
            b"definitely_missing_provider_xyz_describe.dll".to_vec(),
        )]);
        assert_eq!(missing, 103);

        #[cfg(target_os = "macos")]
        let host_lib = "libSystem.B.dylib";
        #[cfg(all(unix, not(target_os = "macos")))]
        let host_lib = "libc.so.6";
        #[cfg(windows)]
        let host_lib = "kernel32.dll";

        assert_eq!(describe_status(&[Value::byte_array(host_lib.as_bytes().to_vec())]), 104);

        let handle = match spl_dlopen(&[Value::text(host_lib)]).expect("dlopen host lib") {
            Value::Int(h) if h > 0 => h as u64,
            other => panic!("expected live handle for {host_lib}, got {other:?}"),
        };
        let mut retained = Vec::with_capacity(16);
        retained.extend_from_slice(&0x3148_4253u32.to_le_bytes());
        retained.extend_from_slice(&1u32.to_le_bytes());
        retained.extend_from_slice(&handle.to_le_bytes());
        assert_eq!(describe_status(&[Value::byte_array(retained)]), 104);
        assert_eq!(spl_dlclose(&[Value::Int(handle as i64)]).unwrap(), Value::Int(0));
    }
}
