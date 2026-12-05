// Allow dead code for incomplete CUDA feature
#![allow(dead_code)]

//! CUDA runtime wrapper for GPU kernel execution.
//!
//! This module provides a safe wrapper around the CUDA Driver API for:
//! - Loading PTX modules
//! - Managing GPU contexts
//! - Launching kernels
//! - Memory management
//!
//! # Architecture
//!
//! ```text
//! ┌─────────────────────────────────────────────┐
//! │            CudaRuntime                      │
//! │  ┌────────────┐  ┌────────────────────┐    │
//! │  │ CudaDevice │  │ CudaModule         │    │
//! │  │            │  │ ┌────────────────┐ │    │
//! │  │ • ordinal  │  │ │ CudaKernel     │ │    │
//! │  │ • context  │  │ │ • function ptr │ │    │
//! │  └────────────┘  │ │ • param info   │ │    │
//! │                  │ └────────────────┘ │    │
//! │                  └────────────────────┘    │
//! └─────────────────────────────────────────────┘
//! ```
//!
//! # Usage
//!
//! ```ignore
//! let runtime = CudaRuntime::new()?;
//! let device = runtime.get_device(0)?;
//! let module = device.load_ptx(ptx_code)?;
//! let kernel = module.get_kernel("my_kernel")?;
//! kernel.launch(grid_dim, block_dim, &[&arg1, &arg2])?;
//! ```

use std::collections::HashMap;
use std::ffi::{CStr, CString};
use std::os::raw::c_char;
use std::os::raw::{c_int, c_uint, c_void};
use std::ptr;
#[cfg(feature = "cuda")]
use std::sync::atomic::{AtomicI64, Ordering};
#[cfg(feature = "cuda")]
use std::sync::Mutex;
use std::sync::OnceLock;

#[cfg(feature = "cuda")]
use crate::cuda_processing_buffer_probe::CudaProcessingBufferAttemptV1;
use crate::value::{byte_array_bytes, RuntimeValue};

/// CUDA error codes (subset)
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CudaError {
    Success = 0,
    InvalidValue = 1,
    OutOfMemory = 2,
    NotInitialized = 3,
    Deinitialized = 4,
    ProfilerDisabled = 5,
    NoDevice = 100,
    InvalidDevice = 101,
    InvalidImage = 200,
    InvalidContext = 201,
    ContextAlreadyCurrent = 202,
    MapFailed = 205,
    UnmapFailed = 206,
    ArrayIsMapped = 207,
    AlreadyMapped = 208,
    NoBinaryForGpu = 209,
    AlreadyAcquired = 210,
    NotMapped = 211,
    NotMappedAsArray = 212,
    NotMappedAsPointer = 213,
    EccUncorrectable = 214,
    UnsupportedLimit = 215,
    ContextAlreadyInUse = 216,
    PeerAccessUnsupported = 217,
    InvalidPtx = 218,
    InvalidGraphicsContext = 219,
    NvlinkUncorrectable = 220,
    JitCompilerNotFound = 221,
    InvalidSource = 300,
    FileNotFound = 301,
    SharedObjectSymbolNotFound = 302,
    SharedObjectInitFailed = 303,
    OperatingSystem = 304,
    InvalidHandle = 400,
    IllegalState = 401,
    NotFound = 500,
    NotReady = 600,
    IllegalAddress = 700,
    LaunchOutOfResources = 701,
    LaunchTimeout = 702,
    LaunchIncompatibleTexturing = 703,
    PeerAccessAlreadyEnabled = 704,
    PeerAccessNotEnabled = 705,
    PrimaryContextActive = 708,
    ContextIsDestroyed = 709,
    Unknown = 999,
}

impl std::fmt::Display for CudaError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "CUDA error: {:?} ({})", self, *self as i32)
    }
}

impl std::error::Error for CudaError {}

/// Result type for CUDA operations
pub type CudaResult<T> = Result<T, CudaError>;

// CUDA Driver API types
type CUdevice = c_int;
type CUcontext = *mut c_void;
type CUmodule = *mut c_void;
type CUfunction = *mut c_void;
type CUdeviceptr = u64;
type CUstream = *mut c_void;
type CUevent = *mut c_void;
type CUexternalMemory = *mut c_void;
type CUexternalSemaphore = *mut c_void;

const CUDA_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_FD: u32 = 1;
const CUDA_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_FD: u32 = 1;

#[repr(C)]
#[derive(Clone, Copy)]
struct CudaExternalMemoryHandleDesc {
    handle_type: u32,
    _pad0: u32,
    fd: c_int,
    _handle_pad: [u32; 3],
    size: u64,
    flags: u32,
    reserved: [u32; 16],
    _pad1: u32,
}

impl Default for CudaExternalMemoryHandleDesc {
    fn default() -> Self {
        Self {
            handle_type: 0,
            _pad0: 0,
            fd: -1,
            _handle_pad: [0; 3],
            size: 0,
            flags: 0,
            reserved: [0; 16],
            _pad1: 0,
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct CudaExternalMemoryBufferDesc {
    offset: u64,
    size: u64,
    flags: u32,
    reserved: [u32; 16],
    _pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct CudaExternalSemaphoreHandleDesc {
    handle_type: u32,
    _pad0: u32,
    fd: c_int,
    _handle_pad: [u32; 3],
    flags: u32,
    reserved: [u32; 16],
    _pad1: u32,
}

impl Default for CudaExternalSemaphoreHandleDesc {
    fn default() -> Self {
        Self {
            handle_type: 0,
            _pad0: 0,
            fd: -1,
            _handle_pad: [0; 3],
            flags: 0,
            reserved: [0; 16],
            _pad1: 0,
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct CudaExternalSemaphoreSignalParams {
    params: [u64; 9],
    flags: u32,
    reserved: [u32; 16],
    _pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct CudaExternalSemaphoreWaitParams {
    params: [u64; 9],
    flags: u32,
    reserved: [u32; 16],
    _pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct CUuuid {
    bytes: [u8; 16],
}

// pub: called from the seed interpreter's GPU extern bridge
// (compiler/src/interpreter_extern/gpu.rs) — private visibility broke the
// whole seed cargo build (E0603) from d310a73..this fix.
pub fn cuda_device_uuid_identity(bytes: &[u8; 16]) -> i64 {
    if bytes.iter().all(|byte| *byte == 0) {
        return 0;
    }
    let mut hash = 14_695_981_039_346_656_037_u64;
    for byte in bytes {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(1_099_511_628_211_u64);
    }
    let identity = hash & ((i64::MAX as u64) >> 3);
    if identity == 0 {
        1
    } else {
        identity as i64
    }
}

#[cfg(feature = "cuda")]
#[allow(non_snake_case)]
mod cuda_driver {
    use super::*;
    use libloading::Library;

    type CuInit = unsafe extern "C" fn(c_uint) -> c_int;
    type CuDeviceGetCount = unsafe extern "C" fn(*mut c_int) -> c_int;
    type CuDeviceGet = unsafe extern "C" fn(*mut CUdevice, c_int) -> c_int;
    type CuDeviceGetName = unsafe extern "C" fn(*mut c_char, c_int, CUdevice) -> c_int;
    type CuDeviceGetUuid = unsafe extern "C" fn(*mut CUuuid, CUdevice) -> c_int;
    type CuDriverGetVersion = unsafe extern "C" fn(*mut c_int) -> c_int;
    type CuDeviceTotalMem = unsafe extern "C" fn(*mut usize, CUdevice) -> c_int;
    type CuDeviceGetAttribute = unsafe extern "C" fn(*mut c_int, c_int, CUdevice) -> c_int;
    type CuCtxCreate = unsafe extern "C" fn(*mut CUcontext, c_uint, CUdevice) -> c_int;
    type CuCtxDestroy = unsafe extern "C" fn(CUcontext) -> c_int;
    type CuCtxGetCurrent = unsafe extern "C" fn(*mut CUcontext) -> c_int;
    type CuCtxSetCurrent = unsafe extern "C" fn(CUcontext) -> c_int;
    type CuCtxPushCurrent = unsafe extern "C" fn(CUcontext) -> c_int;
    type CuCtxPopCurrent = unsafe extern "C" fn(*mut CUcontext) -> c_int;
    type CuModuleLoadData = unsafe extern "C" fn(*mut CUmodule, *const c_void) -> c_int;
    type CuModuleUnload = unsafe extern "C" fn(CUmodule) -> c_int;
    type CuModuleGetFunction = unsafe extern "C" fn(*mut CUfunction, CUmodule, *const c_char) -> c_int;
    type CuLaunchKernel = unsafe extern "C" fn(
        CUfunction,
        c_uint,
        c_uint,
        c_uint,
        c_uint,
        c_uint,
        c_uint,
        c_uint,
        CUstream,
        *mut *mut c_void,
        *mut *mut c_void,
    ) -> c_int;
    type CuMemAlloc = unsafe extern "C" fn(*mut CUdeviceptr, usize) -> c_int;
    type CuMemFree = unsafe extern "C" fn(CUdeviceptr) -> c_int;
    type CuMemcpyHtoD = unsafe extern "C" fn(CUdeviceptr, *const c_void, usize) -> c_int;
    type CuMemcpyDtoH = unsafe extern "C" fn(*mut c_void, CUdeviceptr, usize) -> c_int;
    type CuCtxSynchronize = unsafe extern "C" fn() -> c_int;
    type CuMemcpyDtoD = unsafe extern "C" fn(CUdeviceptr, CUdeviceptr, usize) -> c_int;
    type CuMemsetD8 = unsafe extern "C" fn(CUdeviceptr, u8, usize) -> c_int;
    // CUDA Driver API: CUresult cuMemsetD32_v2(CUdeviceptr dstDevice, unsigned int ui, size_t N)
    // N is a count of 32-BIT ELEMENTS, not bytes, and dstDevice must be 4-byte aligned.
    type CuMemsetD32 = unsafe extern "C" fn(CUdeviceptr, u32, usize) -> c_int;
    type CuModuleLoad = unsafe extern "C" fn(*mut CUmodule, *const c_char) -> c_int;
    type CuDeviceComputeCapability = unsafe extern "C" fn(*mut c_int, *mut c_int, CUdevice) -> c_int;
    // Streams / events / async copies (plan E2).
    type CuStreamCreate = unsafe extern "C" fn(*mut CUstream, c_uint) -> c_int;
    type CuStreamDestroy = unsafe extern "C" fn(CUstream) -> c_int;
    type CuStreamSynchronize = unsafe extern "C" fn(CUstream) -> c_int;
    type CuEventCreate = unsafe extern "C" fn(*mut CUevent, c_uint) -> c_int;
    type CuMemHostAlloc = unsafe extern "C" fn(*mut *mut c_void, usize, c_uint) -> c_int;
    type CuMemFreeHost = unsafe extern "C" fn(*mut c_void) -> c_int;
    type CuMemHostGetDevicePointer = unsafe extern "C" fn(*mut CUdeviceptr, *mut c_void, c_uint) -> c_int;
    type CuEventDestroy = unsafe extern "C" fn(CUevent) -> c_int;
    type CuEventRecord = unsafe extern "C" fn(CUevent, CUstream) -> c_int;
    type CuEventSynchronize = unsafe extern "C" fn(CUevent) -> c_int;
    type CuEventElapsedTime = unsafe extern "C" fn(*mut f32, CUevent, CUevent) -> c_int;
    type CuMemcpyHtoDAsync = unsafe extern "C" fn(CUdeviceptr, *const c_void, usize, CUstream) -> c_int;
    type CuMemcpyDtoHAsync = unsafe extern "C" fn(*mut c_void, CUdeviceptr, usize, CUstream) -> c_int;
    type CuImportExternalMemory =
        unsafe extern "C" fn(*mut CUexternalMemory, *const CudaExternalMemoryHandleDesc) -> c_int;
    type CuExternalMemoryGetMappedBuffer =
        unsafe extern "C" fn(*mut CUdeviceptr, CUexternalMemory, *const CudaExternalMemoryBufferDesc) -> c_int;
    type CuDestroyExternalMemory = unsafe extern "C" fn(CUexternalMemory) -> c_int;
    type CuImportExternalSemaphore =
        unsafe extern "C" fn(*mut CUexternalSemaphore, *const CudaExternalSemaphoreHandleDesc) -> c_int;
    type CuWaitExternalSemaphoresAsync = unsafe extern "C" fn(
        *const CUexternalSemaphore,
        *const CudaExternalSemaphoreWaitParams,
        c_uint,
        CUstream,
    ) -> c_int;
    type CuSignalExternalSemaphoresAsync = unsafe extern "C" fn(
        *const CUexternalSemaphore,
        *const CudaExternalSemaphoreSignalParams,
        c_uint,
        CUstream,
    ) -> c_int;
    type CuDestroyExternalSemaphore = unsafe extern "C" fn(CUexternalSemaphore) -> c_int;

    struct CudaFns {
        _lib: Library,
        cuInit: CuInit,
        cuDeviceGetCount: CuDeviceGetCount,
        cuDeviceGet: CuDeviceGet,
        cuDeviceGetName: CuDeviceGetName,
        cuDeviceGetUuid: CuDeviceGetUuid,
        cuDriverGetVersion: Option<CuDriverGetVersion>,
        cuDeviceTotalMem_v2: Option<CuDeviceTotalMem>,
        cuDeviceGetAttribute: CuDeviceGetAttribute,
        cuCtxCreate_v2: CuCtxCreate,
        cuCtxDestroy_v2: CuCtxDestroy,
        cuCtxGetCurrent: CuCtxGetCurrent,
        cuCtxSetCurrent: CuCtxSetCurrent,
        cuCtxPushCurrent_v2: Option<CuCtxPushCurrent>,
        cuCtxPopCurrent_v2: Option<CuCtxPopCurrent>,
        cuModuleLoadData: CuModuleLoadData,
        cuModuleUnload: CuModuleUnload,
        cuModuleGetFunction: CuModuleGetFunction,
        cuLaunchKernel: CuLaunchKernel,
        cuMemAlloc_v2: CuMemAlloc,
        cuMemFree_v2: CuMemFree,
        cuMemcpyHtoD_v2: CuMemcpyHtoD,
        cuMemcpyDtoH_v2: CuMemcpyDtoH,
        cuCtxSynchronize: CuCtxSynchronize,
        cuMemcpyDtoD_v2: CuMemcpyDtoD,
        cuMemsetD8_v2: CuMemsetD8,
        cuMemsetD32_v2: CuMemsetD32,
        cuModuleLoad: CuModuleLoad,
        cuDeviceComputeCapability: CuDeviceComputeCapability,
        cuStreamCreate: CuStreamCreate,
        cuStreamDestroy_v2: CuStreamDestroy,
        cuStreamSynchronize: CuStreamSynchronize,
        cuEventCreate: CuEventCreate,
        cuMemHostAlloc: CuMemHostAlloc,
        cuMemFreeHost: CuMemFreeHost,
        cuMemHostGetDevicePointer_v2: CuMemHostGetDevicePointer,
        cuEventDestroy_v2: CuEventDestroy,
        cuEventRecord: CuEventRecord,
        cuEventSynchronize: CuEventSynchronize,
        cuEventElapsedTime: CuEventElapsedTime,
        cuMemcpyHtoDAsync_v2: CuMemcpyHtoDAsync,
        cuMemcpyDtoHAsync_v2: CuMemcpyDtoHAsync,
        cuImportExternalMemory: Option<CuImportExternalMemory>,
        cuExternalMemoryGetMappedBuffer: Option<CuExternalMemoryGetMappedBuffer>,
        cuDestroyExternalMemory: Option<CuDestroyExternalMemory>,
        cuImportExternalSemaphore: Option<CuImportExternalSemaphore>,
        cuWaitExternalSemaphoresAsync: Option<CuWaitExternalSemaphoresAsync>,
        cuSignalExternalSemaphoresAsync: Option<CuSignalExternalSemaphoresAsync>,
        cuDestroyExternalSemaphore: Option<CuDestroyExternalSemaphore>,
    }

    unsafe impl Send for CudaFns {}
    unsafe impl Sync for CudaFns {}

    static CUDA_FNS: OnceLock<Result<CudaFns, CudaError>> = OnceLock::new();

    fn load_cuda_fns() -> CudaResult<CudaFns> {
        #[cfg(target_os = "windows")]
        const LIB_NAMES: &[&str] = &["nvcuda.dll"];
        #[cfg(target_os = "macos")]
        const LIB_NAMES: &[&str] = &["libcuda.dylib"];
        #[cfg(all(unix, not(target_os = "macos")))]
        const LIB_NAMES: &[&str] = &["libcuda.so.1", "libcuda.so"];

        // `SIMPLE_CUDA_LIB` overrides the driver library name/path. Its purpose
        // is to make the unavailable branch reachable on a machine that HAS a
        // driver: pointing it at a bogus path must yield
        // `SharedObjectInitFailed` (303), never a fabricated success.
        let override_name = std::env::var("SIMPLE_CUDA_LIB").ok();
        let names: Vec<&str> = match override_name.as_deref() {
            Some(name) => vec![name],
            None => LIB_NAMES.to_vec(),
        };

        let mut lib = None;
        for name in &names {
            if let Ok(candidate) = unsafe { Library::new(*name) } {
                lib = Some(candidate);
                break;
            }
        }
        let lib = lib.ok_or(CudaError::SharedObjectInitFailed)?;

        macro_rules! sym {
            ($name:literal, $ty:ty) => {{
                let symbol = unsafe { lib.get::<$ty>($name) }.map_err(|_| CudaError::SharedObjectSymbolNotFound)?;
                *symbol
            }};
        }

        let cu_device_get_uuid = unsafe {
            lib.get::<CuDeviceGetUuid>(b"cuDeviceGetUuid_v2\0")
                .or_else(|_| lib.get::<CuDeviceGetUuid>(b"cuDeviceGetUuid\0"))
                .map(|symbol| *symbol)
                .map_err(|_| CudaError::SharedObjectSymbolNotFound)?
        };

        macro_rules! opt_sym {
            ($name:literal, $ty:ty) => {{
                unsafe { lib.get::<$ty>($name) }.ok().map(|symbol| *symbol)
            }};
        }

        Ok(CudaFns {
            cuInit: sym!(b"cuInit\0", CuInit),
            cuDeviceGetCount: sym!(b"cuDeviceGetCount\0", CuDeviceGetCount),
            cuDeviceGet: sym!(b"cuDeviceGet\0", CuDeviceGet),
            cuDeviceGetName: sym!(b"cuDeviceGetName\0", CuDeviceGetName),
            cuDeviceGetUuid: cu_device_get_uuid,
            // Snapshot queries are additive. The rest of the CUDA provider
            // remains usable when these driver entry points are absent.
            cuDriverGetVersion: unsafe {
                lib.get::<CuDriverGetVersion>(b"cuDriverGetVersion\0").ok().map(|symbol| *symbol)
            },
            cuDeviceTotalMem_v2: unsafe {
                lib.get::<CuDeviceTotalMem>(b"cuDeviceTotalMem_v2\0").ok().map(|symbol| *symbol)
            },
            cuDeviceGetAttribute: sym!(b"cuDeviceGetAttribute\0", CuDeviceGetAttribute),
            cuCtxCreate_v2: sym!(b"cuCtxCreate_v2\0", CuCtxCreate),
            cuCtxDestroy_v2: sym!(b"cuCtxDestroy_v2\0", CuCtxDestroy),
            cuCtxGetCurrent: sym!(b"cuCtxGetCurrent\0", CuCtxGetCurrent),
            cuCtxSetCurrent: sym!(b"cuCtxSetCurrent\0", CuCtxSetCurrent),
            cuCtxPushCurrent_v2: unsafe {
                lib.get::<CuCtxPushCurrent>(b"cuCtxPushCurrent_v2\0").ok().map(|symbol| *symbol)
            },
            cuCtxPopCurrent_v2: unsafe {
                lib.get::<CuCtxPopCurrent>(b"cuCtxPopCurrent_v2\0").ok().map(|symbol| *symbol)
            },
            cuModuleLoadData: sym!(b"cuModuleLoadData\0", CuModuleLoadData),
            cuModuleUnload: sym!(b"cuModuleUnload\0", CuModuleUnload),
            cuModuleGetFunction: sym!(b"cuModuleGetFunction\0", CuModuleGetFunction),
            cuLaunchKernel: sym!(b"cuLaunchKernel\0", CuLaunchKernel),
            cuMemAlloc_v2: sym!(b"cuMemAlloc_v2\0", CuMemAlloc),
            cuMemFree_v2: sym!(b"cuMemFree_v2\0", CuMemFree),
            cuMemcpyHtoD_v2: sym!(b"cuMemcpyHtoD_v2\0", CuMemcpyHtoD),
            cuMemcpyDtoH_v2: sym!(b"cuMemcpyDtoH_v2\0", CuMemcpyDtoH),
            cuCtxSynchronize: sym!(b"cuCtxSynchronize\0", CuCtxSynchronize),
            cuMemcpyDtoD_v2: sym!(b"cuMemcpyDtoD_v2\0", CuMemcpyDtoD),
            cuMemsetD8_v2: sym!(b"cuMemsetD8_v2\0", CuMemsetD8),
            cuMemsetD32_v2: sym!(b"cuMemsetD32_v2\0", CuMemsetD32),
            cuModuleLoad: sym!(b"cuModuleLoad\0", CuModuleLoad),
            cuDeviceComputeCapability: sym!(b"cuDeviceComputeCapability\0", CuDeviceComputeCapability),
            cuStreamCreate: sym!(b"cuStreamCreate\0", CuStreamCreate),
            cuStreamDestroy_v2: sym!(b"cuStreamDestroy_v2\0", CuStreamDestroy),
            cuStreamSynchronize: sym!(b"cuStreamSynchronize\0", CuStreamSynchronize),
            cuEventCreate: sym!(b"cuEventCreate\0", CuEventCreate),
            cuMemHostAlloc: sym!(b"cuMemHostAlloc\0", CuMemHostAlloc),
            cuMemFreeHost: sym!(b"cuMemFreeHost\0", CuMemFreeHost),
            cuMemHostGetDevicePointer_v2: sym!(b"cuMemHostGetDevicePointer_v2\0", CuMemHostGetDevicePointer),
            cuEventDestroy_v2: sym!(b"cuEventDestroy_v2\0", CuEventDestroy),
            cuEventRecord: sym!(b"cuEventRecord\0", CuEventRecord),
            cuEventSynchronize: sym!(b"cuEventSynchronize\0", CuEventSynchronize),
            cuEventElapsedTime: sym!(b"cuEventElapsedTime\0", CuEventElapsedTime),
            cuMemcpyHtoDAsync_v2: sym!(b"cuMemcpyHtoDAsync_v2\0", CuMemcpyHtoDAsync),
            cuMemcpyDtoHAsync_v2: sym!(b"cuMemcpyDtoHAsync_v2\0", CuMemcpyDtoHAsync),
            cuImportExternalMemory: opt_sym!(b"cuImportExternalMemory\0", CuImportExternalMemory),
            cuExternalMemoryGetMappedBuffer: opt_sym!(
                b"cuExternalMemoryGetMappedBuffer\0",
                CuExternalMemoryGetMappedBuffer
            ),
            cuDestroyExternalMemory: opt_sym!(b"cuDestroyExternalMemory\0", CuDestroyExternalMemory),
            cuImportExternalSemaphore: opt_sym!(b"cuImportExternalSemaphore\0", CuImportExternalSemaphore),
            cuWaitExternalSemaphoresAsync: opt_sym!(
                b"cuWaitExternalSemaphoresAsync\0",
                CuWaitExternalSemaphoresAsync
            ),
            cuSignalExternalSemaphoresAsync: opt_sym!(
                b"cuSignalExternalSemaphoresAsync\0",
                CuSignalExternalSemaphoresAsync
            ),
            cuDestroyExternalSemaphore: opt_sym!(b"cuDestroyExternalSemaphore\0", CuDestroyExternalSemaphore),
            _lib: lib,
        })
    }

    fn fns() -> CudaResult<&'static CudaFns> {
        CUDA_FNS.get_or_init(load_cuda_fns).as_ref().map_err(|err| *err)
    }

    macro_rules! dispatch {
        ($field:ident ( $($arg:expr),* $(,)? )) => {{
            match fns() {
                Ok(fns) => unsafe { (fns.$field)($($arg),*) },
                Err(err) => err as c_int,
            }
        }};
    }

    pub unsafe fn cuInit(flags: c_uint) -> c_int {
        dispatch!(cuInit(flags))
    }

    pub unsafe fn cuDeviceGetCount(count: *mut c_int) -> c_int {
        dispatch!(cuDeviceGetCount(count))
    }

    pub unsafe fn cuDeviceGet(device: *mut CUdevice, ordinal: c_int) -> c_int {
        dispatch!(cuDeviceGet(device, ordinal))
    }

    pub unsafe fn cuDeviceGetName(name: *mut c_char, len: c_int, dev: CUdevice) -> c_int {
        dispatch!(cuDeviceGetName(name, len, dev))
    }

    pub unsafe fn cuDeviceGetUuid(uuid: *mut CUuuid, dev: CUdevice) -> c_int {
        dispatch!(cuDeviceGetUuid(uuid, dev))
    }

    pub unsafe fn snapshot_device_v1(ordinal: c_int) -> Result<([u8; 16], [u64; 6]), c_int> {
        // CUDA_ERROR_NOT_SUPPORTED, distinct from invalid input.
        let driver = fns().map_err(|err| err as c_int)?;
        let driver_version = driver.cuDriverGetVersion.ok_or(801)?;
        let total_mem = driver.cuDeviceTotalMem_v2.ok_or(801)?;
        fn check(status: c_int) -> Result<(), c_int> {
            if status == 0 { Ok(()) } else { Err(status) }
        }
        let mut count = 0;
        let mut device = 0;
        let mut uuid = CUuuid::default();
        let mut version = 0;
        let mut major = 0;
        let mut minor = 0;
        let mut threads = 0;
        let mut bytes = 0;
        unsafe {
            check((driver.cuInit)(0))?;
            check((driver.cuDeviceGetCount)(&mut count))?;
            if ordinal < 0 || ordinal >= count {
                return Err(101); // CUDA_ERROR_INVALID_DEVICE
            }
            check((driver.cuDeviceGet)(&mut device, ordinal))?;
            check((driver.cuDeviceGetUuid)(&mut uuid, device))?;
            check(driver_version(&mut version))?;
            check((driver.cuDeviceGetAttribute)(&mut major, 75, device))?;
            check((driver.cuDeviceGetAttribute)(&mut minor, 76, device))?;
            check((driver.cuDeviceGetAttribute)(&mut threads, 1, device))?;
            check(total_mem(&mut bytes, device))?;
        }
        let identity = super::cuda_device_uuid_identity(&uuid.bytes);
        if identity == 0 || version <= 0 || major <= 0 || !(0..=9).contains(&minor) ||
            threads <= 0 || bytes == 0 {
            return Err(1);
        }
        Ok((uuid.bytes, [
            identity as u64, version as u64, (major as u64) * 10 + minor as u64,
            threads as u64, count as u64, bytes as u64,
        ]))
    }

    pub unsafe fn cuDeviceGetAttribute(pi: *mut c_int, attrib: c_int, dev: CUdevice) -> c_int {
        dispatch!(cuDeviceGetAttribute(pi, attrib, dev))
    }

    pub unsafe fn cuCtxCreate_v2(pctx: *mut CUcontext, flags: c_uint, dev: CUdevice) -> c_int {
        dispatch!(cuCtxCreate_v2(pctx, flags, dev))
    }

    pub unsafe fn cuCtxDestroy_v2(ctx: CUcontext) -> c_int {
        dispatch!(cuCtxDestroy_v2(ctx))
    }

    pub unsafe fn cuCtxGetCurrent(pctx: *mut CUcontext) -> c_int {
        dispatch!(cuCtxGetCurrent(pctx))
    }

    pub unsafe fn cuCtxSetCurrent(ctx: CUcontext) -> c_int {
        dispatch!(cuCtxSetCurrent(ctx))
    }

    // Optional host stack operations. Numeric selectors are shared with the
    // hosted runtime's simple_cuda_processing_context_stack_v1 adapter.
    pub unsafe fn processing_context_stack_v1(action: i64, context: i64) -> i64 {
        const SUPPORTED: i64 = 0;
        const CURRENT: i64 = 1;
        const PUSH: i64 = 2;
        const POP: i64 = 3;
        let Ok(driver) = fns() else { return -1; };
        let (Some(push), Some(pop)) = (driver.cuCtxPushCurrent_v2, driver.cuCtxPopCurrent_v2)
            else { return -1; };
        let mut current: CUcontext = ptr::null_mut();
        let result = match (action, context) {
            (SUPPORTED, 0) => return 1,
            (CURRENT, 0) => unsafe { (driver.cuCtxGetCurrent)(&mut current) },
            (PUSH, handle) if handle > 0 => unsafe { push(handle as CUcontext) },
            (POP, 0) => unsafe { pop(&mut current) },
            _ => return -1,
        };
        if result != 0 { return -i64::from(result); }
        current as i64
    }

    pub unsafe fn cuModuleLoadData(module: *mut CUmodule, image: *const c_void) -> c_int {
        dispatch!(cuModuleLoadData(module, image))
    }

    pub unsafe fn cuModuleUnload(hmod: CUmodule) -> c_int {
        dispatch!(cuModuleUnload(hmod))
    }

    pub unsafe fn cuModuleGetFunction(hfunc: *mut CUfunction, hmod: CUmodule, name: *const c_char) -> c_int {
        dispatch!(cuModuleGetFunction(hfunc, hmod, name))
    }

    #[allow(clippy::too_many_arguments)]
    pub unsafe fn cuLaunchKernel(
        f: CUfunction,
        gridDimX: c_uint,
        gridDimY: c_uint,
        gridDimZ: c_uint,
        blockDimX: c_uint,
        blockDimY: c_uint,
        blockDimZ: c_uint,
        sharedMemBytes: c_uint,
        hStream: CUstream,
        kernelParams: *mut *mut c_void,
        extra: *mut *mut c_void,
    ) -> c_int {
        dispatch!(cuLaunchKernel(
            f,
            gridDimX,
            gridDimY,
            gridDimZ,
            blockDimX,
            blockDimY,
            blockDimZ,
            sharedMemBytes,
            hStream,
            kernelParams,
            extra
        ))
    }

    pub unsafe fn cuMemAlloc_v2(dptr: *mut CUdeviceptr, bytesize: usize) -> c_int {
        dispatch!(cuMemAlloc_v2(dptr, bytesize))
    }

    pub unsafe fn cuMemFree_v2(dptr: CUdeviceptr) -> c_int {
        dispatch!(cuMemFree_v2(dptr))
    }

    pub unsafe fn cuMemcpyHtoD_v2(dstDevice: CUdeviceptr, srcHost: *const c_void, ByteCount: usize) -> c_int {
        dispatch!(cuMemcpyHtoD_v2(dstDevice, srcHost, ByteCount))
    }

    pub unsafe fn cuMemcpyDtoH_v2(dstHost: *mut c_void, srcDevice: CUdeviceptr, ByteCount: usize) -> c_int {
        dispatch!(cuMemcpyDtoH_v2(dstHost, srcDevice, ByteCount))
    }

    pub unsafe fn cuStreamCreate(phStream: *mut CUstream, Flags: c_uint) -> c_int {
        dispatch!(cuStreamCreate(phStream, Flags))
    }

    pub unsafe fn cuStreamDestroy_v2(hStream: CUstream) -> c_int {
        dispatch!(cuStreamDestroy_v2(hStream))
    }

    pub unsafe fn cuStreamSynchronize(hStream: CUstream) -> c_int {
        dispatch!(cuStreamSynchronize(hStream))
    }

    pub unsafe fn cuEventCreate(phEvent: *mut CUevent, Flags: c_uint) -> c_int {
        dispatch!(cuEventCreate(phEvent, Flags))
    }

    pub unsafe fn cuMemHostAlloc(pp: *mut *mut c_void, bytesize: usize, Flags: c_uint) -> c_int {
        dispatch!(cuMemHostAlloc(pp, bytesize, Flags))
    }

    pub unsafe fn cuMemFreeHost(p: *mut c_void) -> c_int {
        dispatch!(cuMemFreeHost(p))
    }

    pub unsafe fn cuMemHostGetDevicePointer_v2(pdptr: *mut CUdeviceptr, p: *mut c_void, Flags: c_uint) -> c_int {
        dispatch!(cuMemHostGetDevicePointer_v2(pdptr, p, Flags))
    }

    pub unsafe fn cuEventDestroy_v2(hEvent: CUevent) -> c_int {
        dispatch!(cuEventDestroy_v2(hEvent))
    }

    pub unsafe fn cuEventRecord(hEvent: CUevent, hStream: CUstream) -> c_int {
        dispatch!(cuEventRecord(hEvent, hStream))
    }

    pub unsafe fn cuEventSynchronize(hEvent: CUevent) -> c_int {
        dispatch!(cuEventSynchronize(hEvent))
    }

    pub unsafe fn cuEventElapsedTime(pMilliseconds: *mut f32, hStart: CUevent, hEnd: CUevent) -> c_int {
        dispatch!(cuEventElapsedTime(pMilliseconds, hStart, hEnd))
    }

    pub unsafe fn cuMemcpyHtoDAsync_v2(
        dstDevice: CUdeviceptr,
        srcHost: *const c_void,
        ByteCount: usize,
        hStream: CUstream,
    ) -> c_int {
        dispatch!(cuMemcpyHtoDAsync_v2(dstDevice, srcHost, ByteCount, hStream))
    }

    pub unsafe fn cuMemcpyDtoHAsync_v2(
        dstHost: *mut c_void,
        srcDevice: CUdeviceptr,
        ByteCount: usize,
        hStream: CUstream,
    ) -> c_int {
        dispatch!(cuMemcpyDtoHAsync_v2(dstHost, srcDevice, ByteCount, hStream))
    }

    pub unsafe fn cuCtxSynchronize() -> c_int {
        dispatch!(cuCtxSynchronize())
    }

    pub unsafe fn cuMemcpyDtoD_v2(dstDevice: CUdeviceptr, srcDevice: CUdeviceptr, ByteCount: usize) -> c_int {
        dispatch!(cuMemcpyDtoD_v2(dstDevice, srcDevice, ByteCount))
    }

    pub unsafe fn cuMemsetD8_v2(dstDevice: CUdeviceptr, uc: u8, N: usize) -> c_int {
        dispatch!(cuMemsetD8_v2(dstDevice, uc, N))
    }

    pub unsafe fn cuMemsetD32_v2(dstDevice: CUdeviceptr, ui: u32, N: usize) -> c_int {
        dispatch!(cuMemsetD32_v2(dstDevice, ui, N))
    }

    pub unsafe fn cuModuleLoad(module: *mut CUmodule, fname: *const c_char) -> c_int {
        dispatch!(cuModuleLoad(module, fname))
    }

    pub unsafe fn cuDeviceComputeCapability(major: *mut c_int, minor: *mut c_int, dev: CUdevice) -> c_int {
        dispatch!(cuDeviceComputeCapability(major, minor, dev))
    }

    pub fn supports_external_interop_fns() -> bool {
        match fns() {
            Ok(fns) => {
                fns.cuImportExternalMemory.is_some()
                    && fns.cuExternalMemoryGetMappedBuffer.is_some()
                    && fns.cuDestroyExternalMemory.is_some()
                    && fns.cuImportExternalSemaphore.is_some()
                    && fns.cuWaitExternalSemaphoresAsync.is_some()
                    && fns.cuSignalExternalSemaphoresAsync.is_some()
                    && fns.cuDestroyExternalSemaphore.is_some()
            }
            Err(_) => false,
        }
    }

    pub unsafe fn cuImportExternalMemory(
        extMem_out: *mut CUexternalMemory,
        memHandleDesc: *const CudaExternalMemoryHandleDesc,
    ) -> c_int {
        match fns() {
            Ok(fns) => match fns.cuImportExternalMemory {
                Some(f) => f(extMem_out, memHandleDesc),
                None => CudaError::SharedObjectSymbolNotFound as c_int,
            },
            Err(err) => err as c_int,
        }
    }

    pub unsafe fn cuExternalMemoryGetMappedBuffer(
        devPtr: *mut CUdeviceptr,
        extMem: CUexternalMemory,
        bufferDesc: *const CudaExternalMemoryBufferDesc,
    ) -> c_int {
        match fns() {
            Ok(fns) => match fns.cuExternalMemoryGetMappedBuffer {
                Some(f) => f(devPtr, extMem, bufferDesc),
                None => CudaError::SharedObjectSymbolNotFound as c_int,
            },
            Err(err) => err as c_int,
        }
    }

    pub unsafe fn cuDestroyExternalMemory(extMem: CUexternalMemory) -> c_int {
        match fns() {
            Ok(fns) => match fns.cuDestroyExternalMemory {
                Some(f) => f(extMem),
                None => CudaError::SharedObjectSymbolNotFound as c_int,
            },
            Err(err) => err as c_int,
        }
    }

    pub unsafe fn cuImportExternalSemaphore(
        extSem_out: *mut CUexternalSemaphore,
        semHandleDesc: *const CudaExternalSemaphoreHandleDesc,
    ) -> c_int {
        match fns() {
            Ok(fns) => match fns.cuImportExternalSemaphore {
                Some(f) => f(extSem_out, semHandleDesc),
                None => CudaError::SharedObjectSymbolNotFound as c_int,
            },
            Err(err) => err as c_int,
        }
    }

    pub unsafe fn cuWaitExternalSemaphoresAsync(
        extSemArray: *const CUexternalSemaphore,
        paramsArray: *const CudaExternalSemaphoreWaitParams,
        numExtSems: c_uint,
        stream: CUstream,
    ) -> c_int {
        match fns() {
            Ok(fns) => match fns.cuWaitExternalSemaphoresAsync {
                Some(f) => f(extSemArray, paramsArray, numExtSems, stream),
                None => CudaError::SharedObjectSymbolNotFound as c_int,
            },
            Err(err) => err as c_int,
        }
    }

    pub unsafe fn cuSignalExternalSemaphoresAsync(
        extSemArray: *const CUexternalSemaphore,
        paramsArray: *const CudaExternalSemaphoreSignalParams,
        numExtSems: c_uint,
        stream: CUstream,
    ) -> c_int {
        match fns() {
            Ok(fns) => match fns.cuSignalExternalSemaphoresAsync {
                Some(f) => f(extSemArray, paramsArray, numExtSems, stream),
                None => CudaError::SharedObjectSymbolNotFound as c_int,
            },
            Err(err) => err as c_int,
        }
    }

    pub unsafe fn cuDestroyExternalSemaphore(extSem: CUexternalSemaphore) -> c_int {
        match fns() {
            Ok(fns) => match fns.cuDestroyExternalSemaphore {
                Some(f) => f(extSem),
                None => CudaError::SharedObjectSymbolNotFound as c_int,
            },
            Err(err) => err as c_int,
        }
    }
}

#[cfg(feature = "cuda")]
use cuda_driver::*;

// Stub implementations when CUDA is not available
#[cfg(not(feature = "cuda"))]
mod cuda_stubs {
    use super::*;

    pub unsafe fn cuInit(_flags: c_uint) -> c_int {
        CudaError::NotInitialized as c_int
    }

    pub unsafe fn cuDeviceGetCount(count: *mut c_int) -> c_int {
        *count = 0;
        CudaError::Success as c_int
    }

    // Add other stubs as needed...
}

#[cfg(not(feature = "cuda"))]
#[allow(unused_imports)]
use cuda_stubs::*;

/// CUDA runtime initialization
static CUDA_INIT_RESULT: OnceLock<CudaResult<()>> = OnceLock::new();
#[cfg(feature = "cuda")]
static DEFAULT_CONTEXT: OnceLock<Result<usize, CudaError>> = OnceLock::new();

pub const F64_BINARY_PTX: &str = r#".version 7.0
.target sm_50
.address_size 64

.visible .entry f64_add(
    .param .u64 dst,
    .param .u64 left,
    .param .u64 right,
    .param .u64 n
) {
    .reg .pred p;
    .reg .f64 a, b, c;
    .reg .b64 pd, pl, pr, offset, n64, idx64;
    .reg .b32 tid, ntid, ctaid, idx;
    mov.u32 tid, %tid.x;
    mov.u32 ntid, %ntid.x;
    mov.u32 ctaid, %ctaid.x;
    mad.lo.u32 idx, ctaid, ntid, tid;
    ld.param.u64 n64, [n];
    cvt.u64.u32 idx64, idx;
    setp.ge.u64 p, idx64, n64;
    @p bra done_add;
    ld.param.u64 pd, [dst];
    ld.param.u64 pl, [left];
    ld.param.u64 pr, [right];
    shl.b64 offset, idx64, 3;
    add.u64 pd, pd, offset;
    add.u64 pl, pl, offset;
    add.u64 pr, pr, offset;
    ld.global.f64 a, [pl];
    ld.global.f64 b, [pr];
    add.rn.f64 c, a, b;
    st.global.f64 [pd], c;
done_add:
    ret;
}

.visible .entry f64_sub(
    .param .u64 dst,
    .param .u64 left,
    .param .u64 right,
    .param .u64 n
) {
    .reg .pred p;
    .reg .f64 a, b, c;
    .reg .b64 pd, pl, pr, offset, n64, idx64;
    .reg .b32 tid, ntid, ctaid, idx;
    mov.u32 tid, %tid.x;
    mov.u32 ntid, %ntid.x;
    mov.u32 ctaid, %ctaid.x;
    mad.lo.u32 idx, ctaid, ntid, tid;
    ld.param.u64 n64, [n];
    cvt.u64.u32 idx64, idx;
    setp.ge.u64 p, idx64, n64;
    @p bra done_sub;
    ld.param.u64 pd, [dst];
    ld.param.u64 pl, [left];
    ld.param.u64 pr, [right];
    shl.b64 offset, idx64, 3;
    add.u64 pd, pd, offset;
    add.u64 pl, pl, offset;
    add.u64 pr, pr, offset;
    ld.global.f64 a, [pl];
    ld.global.f64 b, [pr];
    sub.rn.f64 c, a, b;
    st.global.f64 [pd], c;
done_sub:
    ret;
}

.visible .entry f64_mul(
    .param .u64 dst,
    .param .u64 left,
    .param .u64 right,
    .param .u64 n
) {
    .reg .pred p;
    .reg .f64 a, b, c;
    .reg .b64 pd, pl, pr, offset, n64, idx64;
    .reg .b32 tid, ntid, ctaid, idx;
    mov.u32 tid, %tid.x;
    mov.u32 ntid, %ntid.x;
    mov.u32 ctaid, %ctaid.x;
    mad.lo.u32 idx, ctaid, ntid, tid;
    ld.param.u64 n64, [n];
    cvt.u64.u32 idx64, idx;
    setp.ge.u64 p, idx64, n64;
    @p bra done_mul;
    ld.param.u64 pd, [dst];
    ld.param.u64 pl, [left];
    ld.param.u64 pr, [right];
    shl.b64 offset, idx64, 3;
    add.u64 pd, pd, offset;
    add.u64 pl, pl, offset;
    add.u64 pr, pr, offset;
    ld.global.f64 a, [pl];
    ld.global.f64 b, [pr];
    mul.rn.f64 c, a, b;
    st.global.f64 [pd], c;
done_mul:
    ret;
}

.visible .entry f64_div(
    .param .u64 dst,
    .param .u64 left,
    .param .u64 right,
    .param .u64 n
) {
    .reg .pred p;
    .reg .f64 a, b, c;
    .reg .b64 pd, pl, pr, offset, n64, idx64;
    .reg .b32 tid, ntid, ctaid, idx;
    mov.u32 tid, %tid.x;
    mov.u32 ntid, %ntid.x;
    mov.u32 ctaid, %ctaid.x;
    mad.lo.u32 idx, ctaid, ntid, tid;
    ld.param.u64 n64, [n];
    cvt.u64.u32 idx64, idx;
    setp.ge.u64 p, idx64, n64;
    @p bra done_div;
    ld.param.u64 pd, [dst];
    ld.param.u64 pl, [left];
    ld.param.u64 pr, [right];
    shl.b64 offset, idx64, 3;
    add.u64 pd, pd, offset;
    add.u64 pl, pl, offset;
    add.u64 pr, pr, offset;
    ld.global.f64 a, [pl];
    ld.global.f64 b, [pr];
    div.rn.f64 c, a, b;
    st.global.f64 [pd], c;
done_div:
    ret;
}
"#;

pub const F64_SUM_PTX: &str = r#".version 7.0
.target sm_50
.address_size 64

.visible .entry f64_sum(
    .param .u64 dst,
    .param .u64 src,
    .param .u64 n
) {
    .reg .pred done;
    .reg .f64 acc, value;
    .reg .b64 pd, ps, n64, i, offset, current, zero;
    ld.param.u64 pd, [dst];
    ld.param.u64 ps, [src];
    ld.param.u64 n64, [n];
    mov.u64 i, 0;
    mov.u64 zero, 0;
    mov.b64 acc, zero;
sum_loop:
    setp.ge.u64 done, i, n64;
    @done bra sum_done;
    shl.b64 offset, i, 3;
    add.u64 current, ps, offset;
    ld.global.f64 value, [current];
    add.rn.f64 acc, acc, value;
    add.u64 i, i, 1;
    bra sum_loop;
sum_done:
    st.global.f64 [pd], acc;
    ret;
}
"#;

pub const F64_MINMAX_PTX: &str = r#".version 7.0
.target sm_50
.address_size 64

.visible .entry f64_min(
    .param .u64 dst,
    .param .u64 src,
    .param .u64 n
) {
    .reg .pred done, update;
    .reg .f64 best, value;
    .reg .b64 pd, ps, n64, i, offset, current;
    ld.param.u64 pd, [dst];
    ld.param.u64 ps, [src];
    ld.param.u64 n64, [n];
    ld.global.f64 best, [ps];
    mov.u64 i, 1;
min_loop:
    setp.ge.u64 done, i, n64;
    @done bra min_done;
    shl.b64 offset, i, 3;
    add.u64 current, ps, offset;
    ld.global.f64 value, [current];
    setp.lt.f64 update, value, best;
    @update mov.f64 best, value;
    add.u64 i, i, 1;
    bra min_loop;
min_done:
    st.global.f64 [pd], best;
    ret;
}

.visible .entry f64_max(
    .param .u64 dst,
    .param .u64 src,
    .param .u64 n
) {
    .reg .pred done, update;
    .reg .f64 best, value;
    .reg .b64 pd, ps, n64, i, offset, current;
    ld.param.u64 pd, [dst];
    ld.param.u64 ps, [src];
    ld.param.u64 n64, [n];
    ld.global.f64 best, [ps];
    mov.u64 i, 1;
max_loop:
    setp.ge.u64 done, i, n64;
    @done bra max_done;
    shl.b64 offset, i, 3;
    add.u64 current, ps, offset;
    ld.global.f64 value, [current];
    setp.gt.f64 update, value, best;
    @update mov.f64 best, value;
    add.u64 i, i, 1;
    bra max_loop;
max_done:
    st.global.f64 [pd], best;
    ret;
}
"#;

pub const F64_SUM_AXIS_PTX: &str = r#".version 7.0
.target sm_50
.address_size 64

.visible .entry f64_sum_axis0(
    .param .u64 dst,
    .param .u64 src,
    .param .u64 rows,
    .param .u64 cols
) {
    .reg .pred done, skip;
    .reg .f64 acc, value;
    .reg .b64 pd, ps, rows64, cols64, col64, row64, src_index, offset, current, zero;
    .reg .b32 tid, ntid, ctaid, idx;
    mov.u32 tid, %tid.x;
    mov.u32 ntid, %ntid.x;
    mov.u32 ctaid, %ctaid.x;
    mad.lo.u32 idx, ctaid, ntid, tid;
    cvt.u64.u32 col64, idx;
    ld.param.u64 cols64, [cols];
    setp.ge.u64 skip, col64, cols64;
    @skip bra axis0_done;
    ld.param.u64 pd, [dst];
    ld.param.u64 ps, [src];
    ld.param.u64 rows64, [rows];
    mov.u64 row64, 0;
    mov.u64 zero, 0;
    mov.b64 acc, zero;
axis0_loop:
    setp.ge.u64 done, row64, rows64;
    @done bra axis0_store;
    mul.lo.u64 src_index, row64, cols64;
    add.u64 src_index, src_index, col64;
    shl.b64 offset, src_index, 3;
    add.u64 current, ps, offset;
    ld.global.f64 value, [current];
    add.rn.f64 acc, acc, value;
    add.u64 row64, row64, 1;
    bra axis0_loop;
axis0_store:
    shl.b64 offset, col64, 3;
    add.u64 pd, pd, offset;
    st.global.f64 [pd], acc;
axis0_done:
    ret;
}

.visible .entry f64_sum_axis1(
    .param .u64 dst,
    .param .u64 src,
    .param .u64 rows,
    .param .u64 cols
) {
    .reg .pred done, skip;
    .reg .f64 acc, value;
    .reg .b64 pd, ps, rows64, cols64, row64, col64, src_index, offset, current, zero;
    .reg .b32 tid, ntid, ctaid, idx;
    mov.u32 tid, %tid.x;
    mov.u32 ntid, %ntid.x;
    mov.u32 ctaid, %ctaid.x;
    mad.lo.u32 idx, ctaid, ntid, tid;
    cvt.u64.u32 row64, idx;
    ld.param.u64 rows64, [rows];
    setp.ge.u64 skip, row64, rows64;
    @skip bra axis1_done;
    ld.param.u64 pd, [dst];
    ld.param.u64 ps, [src];
    ld.param.u64 cols64, [cols];
    mov.u64 col64, 0;
    mov.u64 zero, 0;
    mov.b64 acc, zero;
axis1_loop:
    setp.ge.u64 done, col64, cols64;
    @done bra axis1_store;
    mul.lo.u64 src_index, row64, cols64;
    add.u64 src_index, src_index, col64;
    shl.b64 offset, src_index, 3;
    add.u64 current, ps, offset;
    ld.global.f64 value, [current];
    add.rn.f64 acc, acc, value;
    add.u64 col64, col64, 1;
    bra axis1_loop;
axis1_store:
    shl.b64 offset, row64, 3;
    add.u64 pd, pd, offset;
    st.global.f64 [pd], acc;
axis1_done:
    ret;
}
"#;

pub const F64_SCALAR_DIV_PTX: &str = r#".version 7.0
.target sm_50
.address_size 64

.visible .entry f64_scalar_div(
    .param .u64 dst,
    .param .u64 src,
    .param .u64 n,
    .param .f64 scalar
) {
    .reg .pred p;
    .reg .f64 value, divisor, out;
    .reg .b64 pd, ps, n64, idx64, offset;
    .reg .b32 tid, ntid, ctaid, idx;
    mov.u32 tid, %tid.x;
    mov.u32 ntid, %ntid.x;
    mov.u32 ctaid, %ctaid.x;
    mad.lo.u32 idx, ctaid, ntid, tid;
    cvt.u64.u32 idx64, idx;
    ld.param.u64 n64, [n];
    setp.ge.u64 p, idx64, n64;
    @p bra div_done;
    ld.param.u64 pd, [dst];
    ld.param.u64 ps, [src];
    ld.param.f64 divisor, [scalar];
    shl.b64 offset, idx64, 3;
    add.u64 pd, pd, offset;
    add.u64 ps, ps, offset;
    ld.global.f64 value, [ps];
    div.rn.f64 out, value, divisor;
    st.global.f64 [pd], out;
div_done:
    ret;
}
"#;

pub const F64_SLICE_PTX: &str = r#".version 7.0
.target sm_50
.address_size 64

.visible .entry f64_slice_1d(
    .param .u64 dst,
    .param .u64 src,
    .param .u64 start,
    .param .u64 step,
    .param .u64 n
) {
    .reg .pred p;
    .reg .f64 value;
    .reg .b64 pd, ps, start64, step64, n64, idx64, src_index, offset;
    .reg .b32 tid, ntid, ctaid, idx;
    mov.u32 tid, %tid.x;
    mov.u32 ntid, %ntid.x;
    mov.u32 ctaid, %ctaid.x;
    mad.lo.u32 idx, ctaid, ntid, tid;
    ld.param.u64 n64, [n];
    cvt.u64.u32 idx64, idx;
    setp.ge.u64 p, idx64, n64;
    @p bra done_1d;
    ld.param.u64 pd, [dst];
    ld.param.u64 ps, [src];
    ld.param.u64 start64, [start];
    ld.param.u64 step64, [step];
    mul.lo.u64 src_index, idx64, step64;
    add.u64 src_index, src_index, start64;
    shl.b64 offset, src_index, 3;
    add.u64 ps, ps, offset;
    shl.b64 offset, idx64, 3;
    add.u64 pd, pd, offset;
    ld.global.f64 value, [ps];
    st.global.f64 [pd], value;
done_1d:
    ret;
}

.visible .entry f64_slice_2d(
    .param .u64 dst,
    .param .u64 src,
    .param .u64 source_cols,
    .param .u64 row_start,
    .param .u64 row_step,
    .param .u64 row_count,
    .param .u64 col_start,
    .param .u64 col_step,
    .param .u64 col_count
) {
    .reg .pred p;
    .reg .f64 value;
    .reg .b64 pd, ps, source_cols64, row_start64, row_step64, row_count64;
    .reg .b64 col_start64, col_step64, col_count64, total64, idx64, row64, col64;
    .reg .b64 src_row, src_col, src_index, offset;
    .reg .b32 tid, ntid, ctaid, idx;
    mov.u32 tid, %tid.x;
    mov.u32 ntid, %ntid.x;
    mov.u32 ctaid, %ctaid.x;
    mad.lo.u32 idx, ctaid, ntid, tid;
    ld.param.u64 row_count64, [row_count];
    ld.param.u64 col_count64, [col_count];
    mul.lo.u64 total64, row_count64, col_count64;
    cvt.u64.u32 idx64, idx;
    setp.ge.u64 p, idx64, total64;
    @p bra done_2d;
    ld.param.u64 pd, [dst];
    ld.param.u64 ps, [src];
    ld.param.u64 source_cols64, [source_cols];
    ld.param.u64 row_start64, [row_start];
    ld.param.u64 row_step64, [row_step];
    ld.param.u64 col_start64, [col_start];
    ld.param.u64 col_step64, [col_step];
    div.u64 row64, idx64, col_count64;
    rem.u64 col64, idx64, col_count64;
    mul.lo.u64 src_row, row64, row_step64;
    add.u64 src_row, src_row, row_start64;
    mul.lo.u64 src_col, col64, col_step64;
    add.u64 src_col, src_col, col_start64;
    mul.lo.u64 src_index, src_row, source_cols64;
    add.u64 src_index, src_index, src_col;
    shl.b64 offset, src_index, 3;
    add.u64 ps, ps, offset;
    shl.b64 offset, idx64, 3;
    add.u64 pd, pd, offset;
    ld.global.f64 value, [ps];
    st.global.f64 [pd], value;
done_2d:
    ret;
}
"#;

/// Initialize CUDA driver
fn init_cuda() -> CudaResult<()> {
    *CUDA_INIT_RESULT.get_or_init(|| {
        #[cfg(feature = "cuda")]
        {
            unsafe {
                let err = cuInit(0);
                if err != 0 {
                    Err(std::mem::transmute(err))
                } else {
                    Ok(())
                }
            }
        }

        #[cfg(not(feature = "cuda"))]
        {
            Err(CudaError::NotInitialized)
        }
    })
}

#[cfg(feature = "cuda")]
fn get_or_create_default_context() -> CudaResult<CUcontext> {
    let stored = DEFAULT_CONTEXT.get_or_init(|| {
        if let Err(err) = init_cuda() {
            return Err(err);
        }

        unsafe {
            let mut handle: CUdevice = 0;
            let err = cuDeviceGet(&mut handle, 0);
            if err != 0 {
                return Err(std::mem::transmute(err));
            }

            let mut context: CUcontext = ptr::null_mut();
            let err = cuCtxCreate_v2(&mut context, 0, handle);
            if err != 0 {
                return Err(std::mem::transmute(err));
            }

            Ok(context as usize)
        }
    });

    match stored {
        Ok(ctx) => Ok(*ctx as CUcontext),
        Err(err) => Err(*err),
    }
}

#[cfg(feature = "cuda")]
fn ensure_default_context_current() -> Result<(), c_int> {
    unsafe {
        let mut current: CUcontext = ptr::null_mut();
        let err = cuCtxGetCurrent(&mut current);
        if err != 0 {
            return Err(err);
        }
        if !current.is_null() {
            return Ok(());
        }
    }
    let context = get_or_create_default_context().map_err(|err| err as c_int)?;
    unsafe {
        let err = cuCtxSetCurrent(context);
        if err != 0 {
            return Err(err);
        }
    }
    Ok(())
}

/// CUDA device wrapper
#[derive(Debug)]
pub struct CudaDevice {
    ordinal: i32,
    handle: CUdevice,
    context: CUcontext,
    name: String,
    compute_capability: (i32, i32),
    max_threads_per_block: i32,
    max_block_dims: [i32; 3],
    max_grid_dims: [i32; 3],
    warp_size: i32,
    shared_mem_per_block: i32,
}

impl CudaDevice {
    /// Get device by ordinal
    #[cfg(feature = "cuda")]
    pub fn new(ordinal: i32) -> CudaResult<Self> {
        init_cuda()?;

        unsafe {
            // Get device handle
            let mut handle: CUdevice = 0;
            let err = cuDeviceGet(&mut handle, ordinal);
            if err != 0 {
                return Err(std::mem::transmute(err));
            }

            // Get device name
            let mut name_buf = [0 as c_char; 256];
            let err = cuDeviceGetName(name_buf.as_mut_ptr(), 256, handle);
            if err != 0 {
                return Err(std::mem::transmute(err));
            }
            let name = CStr::from_ptr(name_buf.as_ptr()).to_string_lossy().into_owned();

            // Get compute capability
            let mut major = 0i32;
            let mut minor = 0i32;
            cuDeviceGetAttribute(&mut major, 75, handle); // CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR
            cuDeviceGetAttribute(&mut minor, 76, handle); // CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR

            // Get other attributes
            let mut max_threads_per_block = 0i32;
            let mut max_block_x = 0i32;
            let mut max_block_y = 0i32;
            let mut max_block_z = 0i32;
            let mut max_grid_x = 0i32;
            let mut max_grid_y = 0i32;
            let mut max_grid_z = 0i32;
            let mut warp_size = 0i32;
            let mut shared_mem_per_block = 0i32;

            cuDeviceGetAttribute(&mut max_threads_per_block, 1, handle);
            cuDeviceGetAttribute(&mut max_block_x, 2, handle);
            cuDeviceGetAttribute(&mut max_block_y, 3, handle);
            cuDeviceGetAttribute(&mut max_block_z, 4, handle);
            cuDeviceGetAttribute(&mut max_grid_x, 5, handle);
            cuDeviceGetAttribute(&mut max_grid_y, 6, handle);
            cuDeviceGetAttribute(&mut max_grid_z, 7, handle);
            cuDeviceGetAttribute(&mut warp_size, 10, handle);
            cuDeviceGetAttribute(&mut shared_mem_per_block, 8, handle);

            // Create context
            let mut context: CUcontext = ptr::null_mut();
            let err = cuCtxCreate_v2(&mut context, 0, handle);
            if err != 0 {
                return Err(std::mem::transmute(err));
            }

            Ok(Self {
                ordinal,
                handle,
                context,
                name,
                compute_capability: (major, minor),
                max_threads_per_block,
                max_block_dims: [max_block_x, max_block_y, max_block_z],
                max_grid_dims: [max_grid_x, max_grid_y, max_grid_z],
                warp_size,
                shared_mem_per_block,
            })
        }
    }

    #[cfg(not(feature = "cuda"))]
    pub fn new(_ordinal: i32) -> CudaResult<Self> {
        Err(CudaError::NotInitialized)
    }

    /// Get device name
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Get compute capability
    pub fn compute_capability(&self) -> (i32, i32) {
        self.compute_capability
    }

    /// Get max threads per block
    pub fn max_threads_per_block(&self) -> i32 {
        self.max_threads_per_block
    }

    /// Get warp size
    pub fn warp_size(&self) -> i32 {
        self.warp_size
    }

    /// Load PTX module
    #[cfg(feature = "cuda")]
    pub fn load_ptx(&self, ptx: &str) -> CudaResult<CudaModule> {
        unsafe {
            // Make sure context is current
            let err = cuCtxSetCurrent(self.context);
            if err != 0 {
                return Err(std::mem::transmute(err));
            }

            // Load module from PTX
            let ptx_cstr = CString::new(ptx).map_err(|_| CudaError::InvalidValue)?;
            let mut module: CUmodule = ptr::null_mut();
            let err = cuModuleLoadData(&mut module, ptx_cstr.as_ptr() as *const c_void);
            if err != 0 {
                return Err(std::mem::transmute(err));
            }

            Ok(CudaModule {
                handle: module,
                kernels: HashMap::new(),
            })
        }
    }

    #[cfg(not(feature = "cuda"))]
    pub fn load_ptx(&self, _ptx: &str) -> CudaResult<CudaModule> {
        Err(CudaError::NotInitialized)
    }

    /// Allocate device memory
    #[cfg(feature = "cuda")]
    pub fn malloc(&self, size: usize) -> CudaResult<CudaDevicePtr> {
        unsafe {
            cuCtxSetCurrent(self.context);
            let mut ptr: CUdeviceptr = 0;
            let err = cuMemAlloc_v2(&mut ptr, size);
            if err != 0 {
                return Err(std::mem::transmute(err));
            }
            Ok(CudaDevicePtr { ptr, size })
        }
    }

    #[cfg(not(feature = "cuda"))]
    pub fn malloc(&self, _size: usize) -> CudaResult<CudaDevicePtr> {
        Err(CudaError::NotInitialized)
    }

    /// Synchronize device
    #[cfg(feature = "cuda")]
    pub fn synchronize(&self) -> CudaResult<()> {
        unsafe {
            cuCtxSetCurrent(self.context);
            let err = cuCtxSynchronize();
            if err != 0 {
                return Err(std::mem::transmute(err));
            }
            Ok(())
        }
    }

    #[cfg(not(feature = "cuda"))]
    pub fn synchronize(&self) -> CudaResult<()> {
        Err(CudaError::NotInitialized)
    }
}

impl Drop for CudaDevice {
    fn drop(&mut self) {
        #[cfg(feature = "cuda")]
        unsafe {
            if !self.context.is_null() {
                cuCtxDestroy_v2(self.context);
            }
        }
    }
}

/// CUDA module (loaded PTX)
pub struct CudaModule {
    handle: CUmodule,
    kernels: HashMap<String, CudaKernel>,
}

impl CudaModule {
    /// Get kernel by name
    #[cfg(feature = "cuda")]
    pub fn get_kernel(&mut self, name: &str) -> CudaResult<&CudaKernel> {
        if !self.kernels.contains_key(name) {
            let kernel = self.load_kernel(name)?;
            self.kernels.insert(name.to_string(), kernel);
        }
        Ok(self.kernels.get(name).unwrap())
    }

    #[cfg(not(feature = "cuda"))]
    pub fn get_kernel(&mut self, _name: &str) -> CudaResult<&CudaKernel> {
        Err(CudaError::NotInitialized)
    }

    #[cfg(feature = "cuda")]
    fn load_kernel(&self, name: &str) -> CudaResult<CudaKernel> {
        unsafe {
            let name_cstr = CString::new(name).map_err(|_| CudaError::InvalidValue)?;
            let mut func: CUfunction = ptr::null_mut();
            let err = cuModuleGetFunction(&mut func, self.handle, name_cstr.as_ptr());
            if err != 0 {
                return Err(std::mem::transmute(err));
            }
            Ok(CudaKernel {
                handle: func,
                name: name.to_string(),
            })
        }
    }
}

impl Drop for CudaModule {
    fn drop(&mut self) {
        #[cfg(feature = "cuda")]
        unsafe {
            if !self.handle.is_null() {
                cuModuleUnload(self.handle);
            }
        }
    }
}

/// CUDA kernel function
pub struct CudaKernel {
    handle: CUfunction,
    name: String,
}

impl CudaKernel {
    /// Get kernel name
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Launch kernel with specified grid/block dimensions
    #[cfg(feature = "cuda")]
    pub fn launch(
        &self,
        grid_dim: (u32, u32, u32),
        block_dim: (u32, u32, u32),
        shared_mem: u32,
        args: &mut [*mut c_void],
    ) -> CudaResult<()> {
        unsafe {
            let err = cuLaunchKernel(
                self.handle,
                grid_dim.0,
                grid_dim.1,
                grid_dim.2,
                block_dim.0,
                block_dim.1,
                block_dim.2,
                shared_mem,
                ptr::null_mut(), // default stream
                args.as_mut_ptr(),
                ptr::null_mut(),
            );
            if err != 0 {
                return Err(std::mem::transmute(err));
            }
            Ok(())
        }
    }

    #[cfg(not(feature = "cuda"))]
    pub fn launch(
        &self,
        _grid_dim: (u32, u32, u32),
        _block_dim: (u32, u32, u32),
        _shared_mem: u32,
        _args: &mut [*mut c_void],
    ) -> CudaResult<()> {
        Err(CudaError::NotInitialized)
    }

    /// Launch 1D kernel (convenience method)
    pub fn launch_1d(
        &self,
        global_size: u32,
        local_size: u32,
        shared_mem: u32,
        args: &mut [*mut c_void],
    ) -> CudaResult<()> {
        let grid_dim = (global_size.div_ceil(local_size), 1, 1);
        let block_dim = (local_size, 1, 1);
        self.launch(grid_dim, block_dim, shared_mem, args)
    }
}

/// Device memory pointer
pub struct CudaDevicePtr {
    ptr: CUdeviceptr,
    size: usize,
}

impl CudaDevicePtr {
    /// Get raw pointer value
    pub fn as_ptr(&self) -> u64 {
        self.ptr
    }

    /// Get size
    pub fn size(&self) -> usize {
        self.size
    }

    /// Copy data from host to device
    #[cfg(feature = "cuda")]
    pub fn copy_from_host<T>(&self, data: &[T]) -> CudaResult<()> {
        let byte_size = std::mem::size_of_val(data);
        if byte_size > self.size {
            return Err(CudaError::InvalidValue);
        }
        unsafe {
            let err = cuMemcpyHtoD_v2(self.ptr, data.as_ptr() as *const c_void, byte_size);
            if err != 0 {
                return Err(std::mem::transmute(err));
            }
            Ok(())
        }
    }

    #[cfg(not(feature = "cuda"))]
    pub fn copy_from_host<T>(&self, _data: &[T]) -> CudaResult<()> {
        Err(CudaError::NotInitialized)
    }

    /// Copy data from device to host
    #[cfg(feature = "cuda")]
    pub fn copy_to_host<T>(&self, data: &mut [T]) -> CudaResult<()> {
        let byte_size = std::mem::size_of_val(data);
        if byte_size > self.size {
            return Err(CudaError::InvalidValue);
        }
        unsafe {
            let err = cuMemcpyDtoH_v2(data.as_mut_ptr() as *mut c_void, self.ptr, byte_size);
            if err != 0 {
                return Err(std::mem::transmute(err));
            }
            Ok(())
        }
    }

    #[cfg(not(feature = "cuda"))]
    pub fn copy_to_host<T>(&self, _data: &mut [T]) -> CudaResult<()> {
        Err(CudaError::NotInitialized)
    }
}

impl Drop for CudaDevicePtr {
    fn drop(&mut self) {
        #[cfg(feature = "cuda")]
        unsafe {
            if self.ptr != 0 {
                cuMemFree_v2(self.ptr);
            }
        }
    }
}

/// Get number of CUDA devices
#[cfg(feature = "cuda")]
pub fn get_device_count() -> CudaResult<i32> {
    init_cuda()?;
    unsafe {
        let mut count: c_int = 0;
        let err = cuDeviceGetCount(&mut count);
        if err != 0 {
            return Err(std::mem::transmute(err));
        }
        Ok(count)
    }
}

#[cfg(not(feature = "cuda"))]
pub fn get_device_count() -> CudaResult<i32> {
    Ok(0) // No CUDA devices when feature not enabled
}

// =============================================================================
// SFFI Functions for Runtime
// =============================================================================

/// Initialize CUDA runtime (SFFI)
#[no_mangle]
pub extern "C" fn rt_cuda_init() -> i64 {
    match init_cuda() {
        Ok(()) => 0,
        Err(e) => e as i64,
    }
}

/// Get CUDA device count (SFFI)
#[no_mangle]
pub extern "C" fn rt_cuda_device_count() -> i64 {
    get_device_count().unwrap_or(0) as i64
}

/// Distinct provider entry used by the core C runtime fallback.
#[no_mangle]
pub extern "C" fn rt_cuda_provider_device_count() -> i64 {
    rt_cuda_device_count()
}

/// Check if CUDA is available (SFFI)
#[no_mangle]
pub extern "C" fn rt_cuda_available() -> i64 {
    match get_device_count() {
        Ok(count) if count > 0 => 1,
        _ => 0,
    }
}

/// Distinct provider entry used by the core C runtime fallback.
#[no_mangle]
pub extern "C" fn rt_cuda_provider_available() -> i64 {
    rt_cuda_available()
}

// =============================================================================
// Additional SFFI Functions - Device, Context, Memory, Module, Launch
// =============================================================================

/// Get CUDA device handle by ID
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_device_get(device_id: i64) -> i64 {
    if init_cuda().is_err() {
        return -3; // NotInitialized
    }
    unsafe {
        let mut handle: CUdevice = 0;
        let err = cuDeviceGet(&mut handle, device_id as c_int);
        if err != 0 {
            return -(err as i64);
        }
        handle as i64
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_device_get(_device_id: i64) -> i64 {
    -3
}

#[cfg(feature = "cuda")]
static CUDA_DEVICE_NAMES: OnceLock<Mutex<HashMap<i64, CString>>> = OnceLock::new();

#[cfg(feature = "cuda")]
fn cuda_device_names() -> &'static Mutex<HashMap<i64, CString>> {
    CUDA_DEVICE_NAMES.get_or_init(|| Mutex::new(HashMap::new()))
}

/// Get CUDA device name
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_device_name(device: i64) -> *const c_char {
    if let Ok(names) = cuda_device_names().lock() {
        if let Some(name) = names.get(&device) {
            return name.as_ptr();
        }
    } else {
        return c"Unknown".as_ptr();
    }

    unsafe {
        let mut name_buf = [0 as c_char; 256];
        let err = cuDeviceGetName(name_buf.as_mut_ptr(), 256, device as CUdevice);
        if err != 0 {
            return c"Unknown".as_ptr();
        }
        let name = CStr::from_ptr(name_buf.as_ptr()).to_string_lossy().into_owned();
        let Ok(name) = CString::new(name) else {
            return c"Unknown".as_ptr();
        };
        // Entries are never removed. HashMap growth may move the CString
        // value, but its owned byte allocation (and therefore `as_ptr()`) is
        // stable for the process lifetime.
        let Ok(mut names) = cuda_device_names().lock() else {
            return c"Unknown".as_ptr();
        };
        names.entry(device).or_insert(name).as_ptr()
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_device_name(_device: i64) -> *const c_char {
    c"No CUDA".as_ptr()
}

/// Get compute capability as major*10+minor
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_device_compute_capability(device: i64) -> i64 {
    unsafe {
        let mut major = 0i32;
        let mut minor = 0i32;
        let r_major = cuDeviceGetAttribute(&mut major, 75, device as CUdevice);
        let r_minor = cuDeviceGetAttribute(&mut minor, 76, device as CUdevice);
        // A failing driver call reports -(CUresult) so it can never be read as
        // a packed capability; matches the seed interpreter's dlopen arm.
        if r_major != 0 {
            return -(r_major as i64);
        }
        if r_minor != 0 {
            return -(r_minor as i64);
        }
        (major * 10 + minor) as i64
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_device_compute_capability(_device: i64) -> i64 {
    0
}

/// Get a stable nonzero tagged-i64-safe identity derived from the CUDA device UUID.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_device_identity(device: i64) -> i64 {
    unsafe {
        let mut uuid = CUuuid::default();
        if cuDeviceGetUuid(&mut uuid, device as CUdevice) != 0 {
            return 0;
        }
        cuda_device_uuid_identity(&uuid.bytes)
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_device_identity(_device: i64) -> i64 {
    0
}

/// Versioned optional cold query. The 64-byte little-endian output is written
/// only after all driver operations succeed; no CUDA context or buffer is made.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_processing_device_snapshot_v1(ordinal: i64, output: i64, size: i64) -> i64 {
    let Ok(ordinal) = c_int::try_from(ordinal) else {
        return -1;
    };
    if ordinal < 0 || output <= 0 || size != 64 {
        return -1;
    }
    let (uuid, words) = match unsafe { snapshot_device_v1(ordinal) } {
        Ok(result) => result,
        Err(status) => return -i64::from(status),
    };
    // The caller establishes the exact writable extent of this ABI packet.
    let output = unsafe { std::slice::from_raw_parts_mut(output as *mut u8, 64) };
    output[..16].copy_from_slice(&uuid);
    for (chunk, value) in output[16..].chunks_exact_mut(8).zip(words) {
        chunk.copy_from_slice(&value.to_le_bytes());
    }
    0
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_processing_device_snapshot_v1(_ordinal: i64, _output: i64, _size: i64) -> i64 {
    -3
}

/// Optional provider export used only under a retained hosted CUDA mapping.
/// Both driver stack operations must be available before the host mutates it.
#[no_mangle]
#[cfg(feature = "cuda")]
unsafe extern "C" fn simple_cuda_processing_context_stack_v1(action: i64, context: i64) -> i64 {
    unsafe { processing_context_stack_v1(action, context) }
}

/// The hosted C lane calls this under its retained provider mapping. The
/// Rust lane hosts the same callback in its process-lifetime CUDA runtime.
#[no_mangle]
#[cfg(feature = "cuda")]
pub(crate) unsafe extern "C" fn simple_cuda_processing_buffer_attempt_v1(
    ordinal: i64,
    requested_bytes: i64,
    attempt: *mut CudaProcessingBufferAttemptV1,
) -> i64 {
    let Some(attempt) = (unsafe { attempt.as_mut() }) else { return -1; };
    let mut current: CUcontext = ptr::null_mut();
    if requested_bytes != 0 {
        let (Ok(ordinal), Ok(bytes)) = (c_int::try_from(ordinal), usize::try_from(requested_bytes))
        else { return -1; };
        if bytes == 0 || attempt.context != 0 || attempt.allocation != 0 {
            return -1;
        }
        let Ok((uuid, words)) = (unsafe { snapshot_device_v1(ordinal) }) else { return -3; };
        if uuid != attempt.uuid || bytes as u64 > words[5] {
            return -1;
        }
        let mut device = 0;
        let mut device_uuid = CUuuid::default();
        if unsafe { cuDeviceGet(&mut device, ordinal) } != 0 ||
            unsafe { cuDeviceGetUuid(&mut device_uuid, device) } != 0 ||
            device_uuid.bytes != attempt.uuid ||
            unsafe { cuCtxGetCurrent(&mut current) } != 0 || !current.is_null() {
            return -1;
        }
        let mut owned: CUcontext = ptr::null_mut();
        let create = unsafe { cuCtxCreate_v2(&mut owned, 0, device) };
        attempt.context = owned as u64;
        if create != 0 || owned.is_null() {
            return if create != 0 { -i64::from(create) } else { -1 };
        }
        if unsafe { cuCtxGetCurrent(&mut current) } != 0 || current != owned {
            return -1;
        }
        let allocate = unsafe { cuMemAlloc_v2(&mut attempt.allocation, bytes) };
        let allocated = allocate == 0 && attempt.allocation != 0;
        let cleanup = unsafe { retire_processing_buffer_attempt_v1(attempt) };
        return if cleanup != 0 { cleanup } else if allocated { 0 }
            else if allocate != 0 { -i64::from(allocate) } else { -1 };
    }
    unsafe { retire_processing_buffer_attempt_v1(attempt) }
}

#[cfg(feature = "cuda")]
unsafe fn retire_processing_buffer_attempt_v1(attempt: &mut CudaProcessingBufferAttemptV1) -> i64 {
    let context = attempt.context as CUcontext;
    if context.is_null() {
        return if attempt.allocation == 0 { 0 } else { -1 };
    }
    let mut current: CUcontext = ptr::null_mut();
    let get = unsafe { cuCtxGetCurrent(&mut current) };
    if get != 0 { return -i64::from(get); }
    if !current.is_null() && current != context { return -1; }
    if attempt.allocation != 0 {
        // Allocation cleanup requires the exact owning context current. Leave
        // it on the same caller thread for a later retry if the driver refuses.
        if current != context { return -1; }
        let free = unsafe { cuMemFree_v2(attempt.allocation) };
        if free != 0 { return -i64::from(free); }
        attempt.allocation = 0;
    }
    let destroy = unsafe { cuCtxDestroy_v2(context) };
    if destroy != 0 { return -i64::from(destroy); }
    attempt.context = 0;
    let get = unsafe { cuCtxGetCurrent(&mut current) };
    if get != 0 { return -i64::from(get); }
    if !current.is_null() { return -1; }
    0
}

/// Create CUDA context for device
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_ctx_create(device: i64) -> i64 {
    unsafe {
        let mut ctx: CUcontext = ptr::null_mut();
        let err = cuCtxCreate_v2(&mut ctx, 0, device as CUdevice);
        if err != 0 {
            return -(err as i64);
        }
        ctx as i64
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_ctx_create(_device: i64) -> i64 {
    -3
}

/// Make a retained CUDA context current on this thread.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_ctx_set_current(ctx: i64) -> i64 {
    if ctx <= 0 {
        return -1;
    }
    unsafe {
        let err = cuCtxSetCurrent(ctx as CUcontext);
        if err != 0 {
            return -(err as i64);
        }
    }
    0
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_ctx_set_current(_ctx: i64) -> i64 {
    -3
}

/// Destroy CUDA context
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_ctx_destroy(ctx: i64) -> i64 {
    // 0 is no context and a negative value is the CUresult of a failed
    // create; neither is a handle cuCtxDestroy may be given.
    if ctx <= 0 {
        return -1;
    }
    unsafe {
        let err = cuCtxDestroy_v2(ctx as CUcontext);
        if err != 0 {
            return -(err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_ctx_destroy(_ctx: i64) -> i64 {
    -3
}

/// Synchronize current CUDA context
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_ctx_synchronize() -> i64 {
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let err = cuCtxSynchronize();
        if err != 0 {
            return -(err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_ctx_synchronize() -> i64 {
    -3
}

/// Allocate device memory
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_mem_alloc(size: i64) -> i64 {
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let mut dptr: CUdeviceptr = 0;
        let err = cuMemAlloc_v2(&mut dptr, size as usize);
        if err != 0 {
            return -(err as i64);
        }
        dptr as i64
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_mem_alloc(_size: i64) -> i64 {
    -3
}

/// Free device memory
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_mem_free(ptr: i64) -> i64 {
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let err = cuMemFree_v2(ptr as CUdeviceptr);
        if err != 0 {
            return -(err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_mem_free(_ptr: i64) -> i64 {
    -3
}

/// Copy host to device
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_memcpy_htod(dst: i64, src: i64, size: i64) -> i64 {
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let err = cuMemcpyHtoD_v2(dst as CUdeviceptr, src as *const c_void, size as usize);
        if err != 0 {
            return -(err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_memcpy_htod(_dst: i64, _src: i64, _size: i64) -> i64 {
    -3
}

/// Call-scoped packed-byte upload. The backing address never crosses this ABI.
#[no_mangle]
pub extern "C" fn rt_cuda_memcpy_htod_array(dst: i64, data: RuntimeValue, byte_count: i64) -> i64 {
    let Some(bytes) = byte_array_bytes(data) else {
        return -1;
    };
    let Ok(byte_count) = usize::try_from(byte_count) else {
        return -1;
    };
    if byte_count > bytes.len() {
        return -1;
    }
    rt_cuda_memcpy_htod(dst, bytes.as_ptr() as i64, byte_count as i64)
}

/// Copy device to host
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_memcpy_dtoh(dst: i64, src: i64, size: i64) -> i64 {
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let err = cuMemcpyDtoH_v2(dst as *mut c_void, src as CUdeviceptr, size as usize);
        if err != 0 {
            return -(err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_memcpy_dtoh(_dst: i64, _src: i64, _size: i64) -> i64 {
    -3
}

/// Copy device to device
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_memcpy_dtod(dst: i64, src: i64, size: i64) -> i64 {
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let err = cuMemcpyDtoD_v2(dst as CUdeviceptr, src as CUdeviceptr, size as usize);
        if err != 0 {
            return -(err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_memcpy_dtod(_dst: i64, _src: i64, _size: i64) -> i64 {
    -3
}

/// Memset device memory
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_memset(ptr: i64, value: i64, size: i64) -> i64 {
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let err = cuMemsetD8_v2(ptr as CUdeviceptr, value as u8, size as usize);
        if err != 0 {
            return -(err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_memset(_ptr: i64, _value: i64, _size: i64) -> i64 {
    -3
}

/// Fill device memory with a 32-bit pattern.
///
/// `count` is a number of 32-BIT ELEMENTS (cuMemsetD32_v2's `N`), NOT bytes,
/// and `ptr` must be 4-byte aligned. `pattern` is truncated to its low 32 bits.
/// This is the granularity-correct primitive for i32/f32 fills; the byte-wise
/// rt_cuda_memset replicates its value across all four bytes of each word.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_memset_d32(ptr: i64, pattern: i64, count: i64) -> i64 {
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let err = cuMemsetD32_v2(ptr as CUdeviceptr, pattern as u32, count as usize);
        if err != 0 {
            return -(err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_memset_d32(_ptr: i64, _pattern: i64, _count: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_f64_binary_op(dst: i64, left: i64, right: i64, n: i64, op: i64) -> i64 {
    if dst <= 0 || left <= 0 || right <= 0 || n < 0 {
        return -1;
    }
    if n == 0 {
        return 0;
    }
    let kernel_name = match op {
        0 => "f64_add",
        1 => "f64_sub",
        2 => "f64_mul",
        3 => "f64_div",
        _ => return -1,
    };
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    let ptx = match CString::new(F64_BINARY_PTX) {
        Ok(value) => value,
        Err(_) => return -1,
    };
    let name = match CString::new(kernel_name) {
        Ok(value) => value,
        Err(_) => return -1,
    };
    unsafe {
        let mut module: CUmodule = ptr::null_mut();
        let load_err = cuModuleLoadData(&mut module, ptx.as_ptr() as *const c_void);
        if load_err != 0 {
            return -(load_err as i64);
        }

        let mut func: CUfunction = ptr::null_mut();
        let func_err = cuModuleGetFunction(&mut func, module, name.as_ptr());
        if func_err != 0 {
            cuModuleUnload(module);
            return -(func_err as i64);
        }

        let mut dst_arg = dst as CUdeviceptr;
        let mut left_arg = left as CUdeviceptr;
        let mut right_arg = right as CUdeviceptr;
        let mut n_arg = n as u64;
        let mut params = [
            &mut dst_arg as *mut _ as *mut c_void,
            &mut left_arg as *mut _ as *mut c_void,
            &mut right_arg as *mut _ as *mut c_void,
            &mut n_arg as *mut _ as *mut c_void,
        ];
        let block = 256_i64;
        let grid = ((n + block - 1) / block).max(1);
        let launch_err = cuLaunchKernel(
            func,
            grid as c_uint,
            1,
            1,
            block as c_uint,
            1,
            1,
            0,
            ptr::null_mut(),
            params.as_mut_ptr(),
            ptr::null_mut(),
        );
        if launch_err != 0 {
            cuModuleUnload(module);
            return -(launch_err as i64);
        }
        let sync_err = cuCtxSynchronize();
        cuModuleUnload(module);
        if sync_err != 0 {
            return -(sync_err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_f64_binary_op(_dst: i64, _left: i64, _right: i64, _n: i64, _op: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_f64_sum(dst_host_bits: i64, src: i64, n: i64) -> i64 {
    if dst_host_bits <= 0 || src <= 0 || n < 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    let ptx = match CString::new(F64_SUM_PTX) {
        Ok(value) => value,
        Err(_) => return -1,
    };
    let name = match CString::new("f64_sum") {
        Ok(value) => value,
        Err(_) => return -1,
    };
    unsafe {
        let mut out_dev: CUdeviceptr = 0;
        let alloc_err = cuMemAlloc_v2(&mut out_dev, std::mem::size_of::<f64>());
        if alloc_err != 0 {
            return -(alloc_err as i64);
        }

        let mut module: CUmodule = ptr::null_mut();
        let load_err = cuModuleLoadData(&mut module, ptx.as_ptr() as *const c_void);
        if load_err != 0 {
            cuMemFree_v2(out_dev);
            return -(load_err as i64);
        }

        let mut func: CUfunction = ptr::null_mut();
        let func_err = cuModuleGetFunction(&mut func, module, name.as_ptr());
        if func_err != 0 {
            cuModuleUnload(module);
            cuMemFree_v2(out_dev);
            return -(func_err as i64);
        }

        let mut dst_arg = out_dev;
        let mut src_arg = src as CUdeviceptr;
        let mut n_arg = n as u64;
        let mut params = [
            &mut dst_arg as *mut _ as *mut c_void,
            &mut src_arg as *mut _ as *mut c_void,
            &mut n_arg as *mut _ as *mut c_void,
        ];
        let launch_err = cuLaunchKernel(
            func,
            1,
            1,
            1,
            1,
            1,
            1,
            0,
            ptr::null_mut(),
            params.as_mut_ptr(),
            ptr::null_mut(),
        );
        if launch_err != 0 {
            cuModuleUnload(module);
            cuMemFree_v2(out_dev);
            return -(launch_err as i64);
        }
        let sync_err = cuCtxSynchronize();
        if sync_err != 0 {
            cuModuleUnload(module);
            cuMemFree_v2(out_dev);
            return -(sync_err as i64);
        }
        let copy_err = cuMemcpyDtoH_v2(dst_host_bits as *mut c_void, out_dev, std::mem::size_of::<f64>());
        cuModuleUnload(module);
        cuMemFree_v2(out_dev);
        if copy_err != 0 {
            return -(copy_err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_f64_sum(_dst_host_bits: i64, _src: i64, _n: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_f64_minmax(dst_host_bits: i64, src: i64, n: i64, op: i64) -> i64 {
    if dst_host_bits <= 0 || src <= 0 || n <= 0 {
        return -1;
    }
    let kernel_name = match op {
        0 => "f64_min",
        1 => "f64_max",
        _ => return -1,
    };
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    let ptx = match CString::new(F64_MINMAX_PTX) {
        Ok(value) => value,
        Err(_) => return -1,
    };
    let name = match CString::new(kernel_name) {
        Ok(value) => value,
        Err(_) => return -1,
    };
    unsafe {
        let mut out_dev: CUdeviceptr = 0;
        let alloc_err = cuMemAlloc_v2(&mut out_dev, std::mem::size_of::<f64>());
        if alloc_err != 0 {
            return -(alloc_err as i64);
        }

        let mut module: CUmodule = ptr::null_mut();
        let load_err = cuModuleLoadData(&mut module, ptx.as_ptr() as *const c_void);
        if load_err != 0 {
            cuMemFree_v2(out_dev);
            return -(load_err as i64);
        }

        let mut func: CUfunction = ptr::null_mut();
        let func_err = cuModuleGetFunction(&mut func, module, name.as_ptr());
        if func_err != 0 {
            cuModuleUnload(module);
            cuMemFree_v2(out_dev);
            return -(func_err as i64);
        }

        let mut dst_arg = out_dev;
        let mut src_arg = src as CUdeviceptr;
        let mut n_arg = n as u64;
        let mut params = [
            &mut dst_arg as *mut _ as *mut c_void,
            &mut src_arg as *mut _ as *mut c_void,
            &mut n_arg as *mut _ as *mut c_void,
        ];
        let launch_err = cuLaunchKernel(
            func,
            1,
            1,
            1,
            1,
            1,
            1,
            0,
            ptr::null_mut(),
            params.as_mut_ptr(),
            ptr::null_mut(),
        );
        if launch_err != 0 {
            cuModuleUnload(module);
            cuMemFree_v2(out_dev);
            return -(launch_err as i64);
        }
        let sync_err = cuCtxSynchronize();
        if sync_err != 0 {
            cuModuleUnload(module);
            cuMemFree_v2(out_dev);
            return -(sync_err as i64);
        }
        let copy_err = cuMemcpyDtoH_v2(dst_host_bits as *mut c_void, out_dev, std::mem::size_of::<f64>());
        cuModuleUnload(module);
        cuMemFree_v2(out_dev);
        if copy_err != 0 {
            return -(copy_err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_f64_minmax(_dst_host_bits: i64, _src: i64, _n: i64, _op: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_f64_sum_axis(dst: i64, src: i64, rows: i64, cols: i64, axis: i64) -> i64 {
    if dst <= 0 || src <= 0 || rows <= 0 || cols <= 0 {
        return -1;
    }
    let (kernel_name, n) = match axis {
        0 => ("f64_sum_axis0", cols),
        1 => ("f64_sum_axis1", rows),
        _ => return -1,
    };
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    let ptx = match CString::new(F64_SUM_AXIS_PTX) {
        Ok(value) => value,
        Err(_) => return -1,
    };
    let name = match CString::new(kernel_name) {
        Ok(value) => value,
        Err(_) => return -1,
    };
    unsafe {
        let mut module: CUmodule = ptr::null_mut();
        let load_err = cuModuleLoadData(&mut module, ptx.as_ptr() as *const c_void);
        if load_err != 0 {
            return -(load_err as i64);
        }

        let mut func: CUfunction = ptr::null_mut();
        let func_err = cuModuleGetFunction(&mut func, module, name.as_ptr());
        if func_err != 0 {
            cuModuleUnload(module);
            return -(func_err as i64);
        }

        let mut dst_arg = dst as CUdeviceptr;
        let mut src_arg = src as CUdeviceptr;
        let mut rows_arg = rows as u64;
        let mut cols_arg = cols as u64;
        let mut params = [
            &mut dst_arg as *mut _ as *mut c_void,
            &mut src_arg as *mut _ as *mut c_void,
            &mut rows_arg as *mut _ as *mut c_void,
            &mut cols_arg as *mut _ as *mut c_void,
        ];
        let block = 256_i64;
        let grid = ((n + block - 1) / block).max(1);
        let launch_err = cuLaunchKernel(
            func,
            grid as c_uint,
            1,
            1,
            block as c_uint,
            1,
            1,
            0,
            ptr::null_mut(),
            params.as_mut_ptr(),
            ptr::null_mut(),
        );
        if launch_err != 0 {
            cuModuleUnload(module);
            return -(launch_err as i64);
        }
        let sync_err = cuCtxSynchronize();
        cuModuleUnload(module);
        if sync_err != 0 {
            return -(sync_err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_f64_sum_axis(_dst: i64, _src: i64, _rows: i64, _cols: i64, _axis: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_f64_scalar_div(dst: i64, src: i64, n: i64, scalar_bits: i64) -> i64 {
    if dst <= 0 || src <= 0 || n < 0 {
        return -1;
    }
    if n == 0 {
        return 0;
    }
    let scalar = f64::from_bits(scalar_bits as u64);
    if scalar == 0.0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    let ptx = match CString::new(F64_SCALAR_DIV_PTX) {
        Ok(value) => value,
        Err(_) => return -1,
    };
    let name = match CString::new("f64_scalar_div") {
        Ok(value) => value,
        Err(_) => return -1,
    };
    unsafe {
        let mut module: CUmodule = ptr::null_mut();
        let load_err = cuModuleLoadData(&mut module, ptx.as_ptr() as *const c_void);
        if load_err != 0 {
            return -(load_err as i64);
        }

        let mut func: CUfunction = ptr::null_mut();
        let func_err = cuModuleGetFunction(&mut func, module, name.as_ptr());
        if func_err != 0 {
            cuModuleUnload(module);
            return -(func_err as i64);
        }

        let mut dst_arg = dst as CUdeviceptr;
        let mut src_arg = src as CUdeviceptr;
        let mut n_arg = n as u64;
        let mut scalar_arg = scalar;
        let mut params = [
            &mut dst_arg as *mut _ as *mut c_void,
            &mut src_arg as *mut _ as *mut c_void,
            &mut n_arg as *mut _ as *mut c_void,
            &mut scalar_arg as *mut _ as *mut c_void,
        ];
        let block = 256_i64;
        let grid = ((n + block - 1) / block).max(1);
        let launch_err = cuLaunchKernel(
            func,
            grid as c_uint,
            1,
            1,
            block as c_uint,
            1,
            1,
            0,
            ptr::null_mut(),
            params.as_mut_ptr(),
            ptr::null_mut(),
        );
        if launch_err != 0 {
            cuModuleUnload(module);
            return -(launch_err as i64);
        }
        let sync_err = cuCtxSynchronize();
        cuModuleUnload(module);
        if sync_err != 0 {
            return -(sync_err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_f64_scalar_div(_dst: i64, _src: i64, _n: i64, _scalar_bits: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_f64_slice_1d(dst: i64, src: i64, start: i64, step: i64, n: i64) -> i64 {
    if dst <= 0 || src <= 0 || start < 0 || step == 0 || n < 0 {
        return -1;
    }
    if n == 0 {
        return 0;
    }
    launch_f64_slice_kernel("f64_slice_1d", dst, src, 0, start, step, n, 0, 1, 1)
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_f64_slice_1d(_dst: i64, _src: i64, _start: i64, _step: i64, _n: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_f64_slice_2d(
    dst: i64,
    src: i64,
    source_cols: i64,
    row_start: i64,
    row_step: i64,
    row_count: i64,
    col_start: i64,
    col_step: i64,
    col_count: i64,
) -> i64 {
    if dst <= 0
        || src <= 0
        || source_cols <= 0
        || row_start < 0
        || row_step == 0
        || row_count < 0
        || col_start < 0
        || col_step == 0
        || col_count < 0
    {
        return -1;
    }
    if row_count == 0 || col_count == 0 {
        return 0;
    }
    launch_f64_slice_kernel(
        "f64_slice_2d",
        dst,
        src,
        source_cols,
        row_start,
        row_step,
        row_count,
        col_start,
        col_step,
        col_count,
    )
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_f64_slice_2d(
    _dst: i64,
    _src: i64,
    _source_cols: i64,
    _row_start: i64,
    _row_step: i64,
    _row_count: i64,
    _col_start: i64,
    _col_step: i64,
    _col_count: i64,
) -> i64 {
    -3
}

#[cfg(feature = "cuda")]
#[allow(clippy::too_many_arguments)]
fn launch_f64_slice_kernel(
    kernel_name: &str,
    dst: i64,
    src: i64,
    source_cols: i64,
    row_start: i64,
    row_step: i64,
    row_count: i64,
    col_start: i64,
    col_step: i64,
    col_count: i64,
) -> i64 {
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    let ptx = match CString::new(F64_SLICE_PTX) {
        Ok(value) => value,
        Err(_) => return -1,
    };
    let name = match CString::new(kernel_name) {
        Ok(value) => value,
        Err(_) => return -1,
    };
    unsafe {
        let mut module: CUmodule = ptr::null_mut();
        let load_err = cuModuleLoadData(&mut module, ptx.as_ptr() as *const c_void);
        if load_err != 0 {
            return -(load_err as i64);
        }

        let mut func: CUfunction = ptr::null_mut();
        let func_err = cuModuleGetFunction(&mut func, module, name.as_ptr());
        if func_err != 0 {
            cuModuleUnload(module);
            return -(func_err as i64);
        }

        let mut dst_arg = dst as CUdeviceptr;
        let mut src_arg = src as CUdeviceptr;
        let mut source_cols_arg = source_cols as u64;
        let mut row_start_arg = row_start as u64;
        let mut row_step_arg = row_step as u64;
        let mut row_count_arg = row_count as u64;
        let mut col_start_arg = col_start as u64;
        let mut col_step_arg = col_step as u64;
        let mut col_count_arg = col_count as u64;
        let mut params_1d = [
            &mut dst_arg as *mut _ as *mut c_void,
            &mut src_arg as *mut _ as *mut c_void,
            &mut row_start_arg as *mut _ as *mut c_void,
            &mut row_step_arg as *mut _ as *mut c_void,
            &mut row_count_arg as *mut _ as *mut c_void,
        ];
        let mut params_2d = [
            &mut dst_arg as *mut _ as *mut c_void,
            &mut src_arg as *mut _ as *mut c_void,
            &mut source_cols_arg as *mut _ as *mut c_void,
            &mut row_start_arg as *mut _ as *mut c_void,
            &mut row_step_arg as *mut _ as *mut c_void,
            &mut row_count_arg as *mut _ as *mut c_void,
            &mut col_start_arg as *mut _ as *mut c_void,
            &mut col_step_arg as *mut _ as *mut c_void,
            &mut col_count_arg as *mut _ as *mut c_void,
        ];
        let n = if kernel_name == "f64_slice_1d" {
            row_count
        } else {
            row_count.saturating_mul(col_count)
        };
        let block = 256_i64;
        let grid = ((n + block - 1) / block).max(1);
        let params = if kernel_name == "f64_slice_1d" {
            params_1d.as_mut_ptr()
        } else {
            params_2d.as_mut_ptr()
        };
        let launch_err = cuLaunchKernel(
            func,
            grid as c_uint,
            1,
            1,
            block as c_uint,
            1,
            1,
            0,
            ptr::null_mut(),
            params,
            ptr::null_mut(),
        );
        if launch_err != 0 {
            cuModuleUnload(module);
            return -(launch_err as i64);
        }
        let sync_err = cuCtxSynchronize();
        cuModuleUnload(module);
        if sync_err != 0 {
            return -(sync_err as i64);
        }
        0
    }
}

/// Load CUDA module from file
/// Native codegen passes `text` extern arguments as a raw `(ptr, len)`
/// byte-span pair, not a NUL-terminated C string.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_module_load(path_ptr: *const u8, path_len: u64) -> i64 {
    if path_ptr.is_null() || path_len == 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let bytes = std::slice::from_raw_parts(path_ptr, path_len as usize);
        let Ok(path) = CString::new(bytes) else {
            return -1;
        };
        let mut module: CUmodule = ptr::null_mut();
        let err = cuModuleLoad(&mut module, path.as_ptr());
        if err != 0 {
            return -(err as i64);
        }
        module as i64
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_module_load(_path_ptr: *const u8, _path_len: u64) -> i64 {
    -3
}

/// Load CUDA module from PTX string
/// Native codegen passes `text` extern arguments as a raw `(ptr, len)`
/// byte-span pair, not a NUL-terminated C string.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_module_load_data(ptx_ptr: *const u8, ptx_len: u64) -> i64 {
    if ptx_ptr.is_null() || ptx_len == 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let bytes = std::slice::from_raw_parts(ptx_ptr, ptx_len as usize);
        // The span is not NUL-terminated, but cuModuleLoadData parses PTX as a
        // C string: copy and terminate it, as rt_cuda_module_load_data_bytes does.
        let mut image: Vec<u8> = bytes.to_vec();
        if image.last() != Some(&0) {
            image.push(0);
        }
        let mut module: CUmodule = ptr::null_mut();
        let err = cuModuleLoadData(&mut module, image.as_ptr() as *const c_void);
        if err != 0 {
            return -(err as i64);
        }
        module as i64
    }
}

/// Load CUDA module from a length-tracked PTX byte buffer.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_module_load_data_bytes(ptx_ptr: i64, ptx_len: i64) -> i64 {
    if ptx_ptr == 0 || ptx_len < 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let bytes = std::slice::from_raw_parts(ptx_ptr as *const u8, ptx_len as usize);
        // cuModuleLoadData accepts either NUL-terminated PTX text or a binary cubin/
        // fatbin image (self-describing via its header). CString::new() rejects any
        // buffer containing an interior NUL, which every cubin has — that made this
        // entry point silently return -1 for all binary images. Copy the buffer and
        // append a terminator only if one is not already present; the extra byte is
        // ignored by the cubin/fatbin parsers and is required by the PTX parser.
        let mut image: Vec<u8> = bytes.to_vec();
        if image.last() != Some(&0) {
            image.push(0);
        }
        let mut module: CUmodule = ptr::null_mut();
        let err = cuModuleLoadData(&mut module, image.as_ptr() as *const c_void);
        if err != 0 {
            return -(err as i64);
        }
        module as i64
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_module_load_data_bytes(_ptx_ptr: i64, _ptx_len: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_module_load_data(_ptx_ptr: *const u8, _ptx_len: u64) -> i64 {
    -3
}

/// Call-scoped PTX/cubin input. The owned copy remains live through dispatch.
#[no_mangle]
pub extern "C" fn rt_cuda_module_load_data_array(data: RuntimeValue) -> i64 {
    let Some(bytes) = byte_array_bytes(data) else {
        return -1;
    };
    if bytes.is_empty() {
        return -1;
    }
    rt_cuda_module_load_data_bytes(bytes.as_ptr() as i64, bytes.len() as i64)
}

/// Unload CUDA module
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_module_unload(module: i64) -> i64 {
    if module <= 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let err = cuModuleUnload(module as CUmodule);
        if err != 0 {
            return -(err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_module_unload(_module: i64) -> i64 {
    -3
}

/// Get kernel function from module
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_module_get_function(module: i64, func_name: *const c_char) -> i64 {
    if func_name.is_null() || module <= 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let mut func: CUfunction = ptr::null_mut();
        let err = cuModuleGetFunction(&mut func, module as CUmodule, func_name);
        if err != 0 {
            return -(err as i64);
        }
        func as i64
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_module_get_function(_module: i64, _func_name: *const c_char) -> i64 {
    -3
}

/// Launch CUDA kernel (module handle + function name)
/// Native codegen passes `text` extern arguments as a raw `(ptr, len)`
/// byte-span pair, not a NUL-terminated C string.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_launch_kernel(
    module: i64,
    func_name_ptr: *const u8,
    func_name_len: u64,
    grid_x: i64,
    grid_y: i64,
    grid_z: i64,
    block_x: i64,
    block_y: i64,
    block_z: i64,
    args_ptr: i64,
) -> i64 {
    if func_name_ptr.is_null() || func_name_len == 0 || module <= 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let bytes = std::slice::from_raw_parts(func_name_ptr, func_name_len as usize);
        let Ok(func_name) = CString::new(bytes) else {
            return -1;
        };
        // Get function from module
        let mut func: CUfunction = ptr::null_mut();
        let err = cuModuleGetFunction(&mut func, module as CUmodule, func_name.as_ptr());
        if err != 0 {
            return -(err as i64);
        }

        let err = cuLaunchKernel(
            func,
            grid_x as c_uint,
            grid_y as c_uint,
            grid_z as c_uint,
            block_x as c_uint,
            block_y as c_uint,
            block_z as c_uint,
            0,               // shared memory bytes
            ptr::null_mut(), // default stream
            args_ptr as *mut *mut c_void,
            ptr::null_mut(),
        );
        if err != 0 {
            return -(err as i64);
        }
        0
    }
}

/// Launch CUDA kernel using a length-tracked UTF-8 function name.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_launch_kernel_name(
    module: i64,
    func_name_ptr: i64,
    func_name_len: i64,
    grid_x: i64,
    grid_y: i64,
    grid_z: i64,
    block_x: i64,
    block_y: i64,
    block_z: i64,
    args_ptr: i64,
) -> i64 {
    if func_name_ptr == 0 || func_name_len < 0 {
        return -1;
    }
    rt_cuda_launch_kernel(
        module,
        func_name_ptr as *const u8,
        func_name_len as u64,
        grid_x,
        grid_y,
        grid_z,
        block_x,
        block_y,
        block_z,
        args_ptr,
    )
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_launch_kernel_name(
    _module: i64,
    _func_name_ptr: i64,
    _func_name_len: i64,
    _grid_x: i64,
    _grid_y: i64,
    _grid_z: i64,
    _block_x: i64,
    _block_y: i64,
    _block_z: i64,
    _args_ptr: i64,
) -> i64 {
    -3
}

/// Call-scoped kernel-name input. Embedded NUL is rejected by the raw owner.
#[no_mangle]
pub extern "C" fn rt_cuda_launch_kernel_name_array(
    module: i64,
    name: RuntimeValue,
    grid_x: i64,
    grid_y: i64,
    grid_z: i64,
    block_x: i64,
    block_y: i64,
    block_z: i64,
    args_ptr: i64,
) -> i64 {
    let Some(bytes) = byte_array_bytes(name) else {
        return -1;
    };
    if bytes.is_empty() || bytes.contains(&0) {
        return -1;
    }
    rt_cuda_launch_kernel_name(
        module,
        bytes.as_ptr() as i64,
        bytes.len() as i64,
        grid_x,
        grid_y,
        grid_z,
        block_x,
        block_y,
        block_z,
        args_ptr,
    )
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_launch_kernel(
    _module: i64,
    _func_name_ptr: *const u8,
    _func_name_len: u64,
    _grid_x: i64,
    _grid_y: i64,
    _grid_z: i64,
    _block_x: i64,
    _block_y: i64,
    _block_z: i64,
    _args_ptr: i64,
) -> i64 {
    -3
}

// ============================================================================
// Streams / events / async copies / extended launch (plan E2, 2026-08-25)
//
// Handle contract: success returns the CUstream/CUevent pointer as a positive
// i64; failure returns a NEGATIVE value (-1 bad input, -(CUresult) driver error,
// -3 when built without CUDA). Stream handle 0 is the legacy default stream
// and is accepted everywhere a stream is taken.
// ============================================================================

#[cfg(feature = "cuda")]
fn cuda_status(err: c_int) -> i64 {
    if err == 0 {
        0
    } else {
        -(err as i64)
    }
}

/// Create a CUDA stream. `flags`: 0 = CU_STREAM_DEFAULT, 1 = CU_STREAM_NON_BLOCKING.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_stream_create(flags: i64) -> i64 {
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let mut stream: CUstream = ptr::null_mut();
        let err = cuStreamCreate(&mut stream, flags as c_uint);
        if err != 0 {
            return -(err as i64);
        }
        if stream.is_null() {
            return -1;
        }
        stream as i64
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_stream_create(_flags: i64) -> i64 {
    -3
}

/// Destroy a stream. Handle 0 (default stream) is a no-op success.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_stream_destroy(stream: i64) -> i64 {
    if stream < 0 {
        return -1;
    }
    if stream == 0 {
        return 0;
    }
    cuda_status(unsafe { cuStreamDestroy_v2(stream as CUstream) })
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_stream_destroy(_stream: i64) -> i64 {
    -3
}

/// Wait for every operation queued on `stream` (0 = default stream).
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_stream_synchronize(stream: i64) -> i64 {
    if stream < 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    cuda_status(unsafe { cuStreamSynchronize(stream as CUstream) })
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_stream_synchronize(_stream: i64) -> i64 {
    -3
}

/// Create an event. `flags`: 0 = CU_EVENT_DEFAULT (timing enabled).
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_event_create(flags: i64) -> i64 {
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let mut event: CUevent = ptr::null_mut();
        let err = cuEventCreate(&mut event, flags as c_uint);
        if err != 0 {
            return -(err as i64);
        }
        if event.is_null() {
            return -1;
        }
        event as i64
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_event_create(_flags: i64) -> i64 {
    -3
}

/// Allocate pinned host memory the device can address (`cuMemHostAlloc`).
/// `flags` is the OR of CU_MEMHOSTALLOC_PORTABLE (1), _DEVICEMAP (2) and
/// _WRITECOMBINED (4). Returns the HOST pointer as a positive i64; negative
/// on failure (-1 bad input, -(CUresult), -3 without CUDA).
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_mem_host_alloc(size: i64, flags: i64) -> i64 {
    if size <= 0 || !(0..=7).contains(&flags) {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let mut p: *mut c_void = ptr::null_mut();
        let err = cuMemHostAlloc(&mut p, size as usize, flags as c_uint);
        if err != 0 {
            return -(err as i64);
        }
        if p.is_null() {
            return -1;
        }
        p as i64
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_mem_host_alloc(_size: i64, _flags: i64) -> i64 {
    -3
}

/// Free pinned host memory from `rt_cuda_mem_host_alloc` (`cuMemFreeHost`).
/// Like `rt_cuda_mem_free`, this keeps no allocation table: a pointer that
/// did not come from `rt_cuda_mem_host_alloc` is rejected by the driver
/// (CUDA_ERROR_INVALID_VALUE, surfaced as -(CUresult)), not by this layer.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_mem_host_free(host_ptr: i64) -> i64 {
    if host_ptr <= 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    cuda_status(unsafe { cuMemFreeHost(host_ptr as *mut c_void) })
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_mem_host_free(_host_ptr: i64) -> i64 {
    -3
}

/// Device-side address of a DEVICEMAP host allocation
/// (`cuMemHostGetDevicePointer`; `flags` must be 0). Positive device pointer
/// on success, negative on failure.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_mem_host_get_device_pointer(host_ptr: i64, flags: i64) -> i64 {
    if host_ptr <= 0 || flags != 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let mut dptr: CUdeviceptr = 0;
        let err = cuMemHostGetDevicePointer_v2(&mut dptr, host_ptr as *mut c_void, 0);
        if err != 0 {
            return -(err as i64);
        }
        if dptr == 0 {
            return -1;
        }
        dptr as i64
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_mem_host_get_device_pointer(_host_ptr: i64, _flags: i64) -> i64 {
    -3
}

/// `cuDeviceGetAttribute` for device ordinal `device`. Returns the attribute
/// value (>= 0) on success; negative on failure (-1 bad input, -(CUresult),
/// -3 without CUDA). Attributes with legitimately negative values are not
/// representable through this entry.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_device_get_attribute(device: i64, attribute: i64) -> i64 {
    if device < 0 || attribute <= 0 || attribute > i32::MAX as i64 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let mut dev: CUdevice = 0;
        let err = cuDeviceGet(&mut dev, device as c_int);
        if err != 0 {
            return -(err as i64);
        }
        let mut value: c_int = 0;
        let err = cuDeviceGetAttribute(&mut value, attribute as c_int, dev);
        if err != 0 {
            return -(err as i64);
        }
        if value < 0 {
            return -1;
        }
        value as i64
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_device_get_attribute(_device: i64, _attribute: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_event_destroy(event: i64) -> i64 {
    if event <= 0 {
        return -1;
    }
    cuda_status(unsafe { cuEventDestroy_v2(event as CUevent) })
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_event_destroy(_event: i64) -> i64 {
    -3
}

/// Record `event` on `stream` (0 = default stream).
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_event_record(event: i64, stream: i64) -> i64 {
    if event <= 0 || stream < 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    cuda_status(unsafe { cuEventRecord(event as CUevent, stream as CUstream) })
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_event_record(_event: i64, _stream: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_event_synchronize(event: i64) -> i64 {
    if event <= 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    cuda_status(unsafe { cuEventSynchronize(event as CUevent) })
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_event_synchronize(_event: i64) -> i64 {
    -3
}

/// Elapsed milliseconds between two recorded events; negative on error.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_event_elapsed_ms(start: i64, end: i64) -> f64 {
    if start <= 0 || end <= 0 {
        return -1.0;
    }
    unsafe {
        let mut ms: f32 = 0.0;
        let err = cuEventElapsedTime(&mut ms, start as CUevent, end as CUevent);
        if err != 0 {
            return -(err as f64);
        }
        ms as f64
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_event_elapsed_ms(_start: i64, _end: i64) -> f64 {
    -3.0
}

/// Elapsed nanoseconds (integer) between two recorded events; negative on
/// error. Backs the symbol `gpu_lane/cuda_native_profile.spl` already declares.
#[no_mangle]
pub extern "C" fn rt_cuda_event_elapsed_ns(start: i64, end: i64) -> i64 {
    let ms = rt_cuda_event_elapsed_ms(start, end);
    if ms < 0.0 {
        return ms as i64;
    }
    (ms * 1_000_000.0) as i64
}

/// Async host->device copy on `stream` (0 = default stream). The host buffer
/// must stay alive until the stream is synchronized.
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_memcpy_htod_async(dst: i64, src: i64, size: i64, stream: i64) -> i64 {
    if stream < 0 || size < 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    cuda_status(unsafe {
        cuMemcpyHtoDAsync_v2(
            dst as CUdeviceptr,
            src as *const c_void,
            size as usize,
            stream as CUstream,
        )
    })
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_memcpy_htod_async(_dst: i64, _src: i64, _size: i64, _stream: i64) -> i64 {
    -3
}

/// Async device->host copy on `stream` (0 = default stream).
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_memcpy_dtoh_async(dst: i64, src: i64, size: i64, stream: i64) -> i64 {
    if stream < 0 || size < 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    cuda_status(unsafe {
        cuMemcpyDtoHAsync_v2(
            dst as *mut c_void,
            src as CUdeviceptr,
            size as usize,
            stream as CUstream,
        )
    })
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_memcpy_dtoh_async(_dst: i64, _src: i64, _size: i64, _stream: i64) -> i64 {
    -3
}

/// `rt_cuda_launch_kernel` plus dynamic shared memory and a stream slot.
/// `func_name` is ONE NUL-terminated C string, unlike `rt_cuda_launch_kernel`:
/// this name has no `text_extern_abi.spl` row, so native codegen passes its
/// `text` argument as the single `rt_interp_cstr` word
/// (cuda_launch_kernel_ex_text_abi_unregistered_2026-11-26).
#[no_mangle]
#[cfg(feature = "cuda")]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn rt_cuda_launch_kernel_ex(
    module: i64,
    func_name: *const c_char,
    grid_x: i64,
    grid_y: i64,
    grid_z: i64,
    block_x: i64,
    block_y: i64,
    block_z: i64,
    shared_bytes: i64,
    stream: i64,
    args_ptr: i64,
) -> i64 {
    if func_name.is_null() || module <= 0 || shared_bytes < 0 || stream < 0 {
        return -1;
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let mut func: CUfunction = ptr::null_mut();
        let err = cuModuleGetFunction(&mut func, module as CUmodule, func_name);
        if err != 0 {
            return -(err as i64);
        }
        cuda_status(cuLaunchKernel(
            func,
            grid_x as c_uint,
            grid_y as c_uint,
            grid_z as c_uint,
            block_x as c_uint,
            block_y as c_uint,
            block_z as c_uint,
            shared_bytes as c_uint,
            stream as CUstream,
            args_ptr as *mut *mut c_void,
            ptr::null_mut(),
        ))
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn rt_cuda_launch_kernel_ex(
    _module: i64,
    _func_name: *const c_char,
    _grid_x: i64,
    _grid_y: i64,
    _grid_z: i64,
    _block_x: i64,
    _block_y: i64,
    _block_z: i64,
    _shared_bytes: i64,
    _stream: i64,
    _args_ptr: i64,
) -> i64 {
    -3
}

/// Synchronize device
#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_sync() -> i64 {
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    unsafe {
        let err = cuCtxSynchronize();
        if err != 0 {
            return -(err as i64);
        }
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_sync() -> i64 {
    -3
}

/// Get error string for CUDA error code
#[no_mangle]
pub extern "C" fn rt_cuda_get_error_string(error_code: i64) -> *const c_char {
    match error_code {
        0 => c"CUDA_SUCCESS".as_ptr(),
        -1 => c"CUDA_ERROR_INVALID_VALUE".as_ptr(),
        -2 => c"CUDA_ERROR_OUT_OF_MEMORY".as_ptr(),
        -3 => c"CUDA_ERROR_NOT_INITIALIZED".as_ptr(),
        -100 => c"CUDA_ERROR_NO_DEVICE".as_ptr(),
        -200 => c"CUDA_ERROR_INVALID_IMAGE".as_ptr(),
        -218 => c"CUDA_ERROR_INVALID_PTX".as_ptr(),
        -301 => c"CUDA_ERROR_FILE_NOT_FOUND".as_ptr(),
        -500 => c"CUDA_ERROR_NOT_FOUND".as_ptr(),
        -700 => c"CUDA_ERROR_ILLEGAL_ADDRESS".as_ptr(),
        -701 => c"CUDA_ERROR_LAUNCH_OUT_OF_RESOURCES".as_ptr(),
        _ => c"CUDA_ERROR_UNKNOWN".as_ptr(),
    }
}

// =============================================================================
// External Memory & Semaphore Interop (Vulkan <-> CUDA OPAQUE_FD)
// =============================================================================

#[cfg(feature = "cuda")]
#[derive(Clone, Copy)]
struct CudaExtMemEntry {
    ext_mem: usize,
    dev_ptr: CUdeviceptr,
    #[allow(dead_code)]
    size: u64,
}

#[cfg(feature = "cuda")]
static NEXT_CUDA_EXT_MEM_HANDLE: AtomicI64 = AtomicI64::new(1);
#[cfg(feature = "cuda")]
static CUDA_EXT_MEMS: OnceLock<Mutex<HashMap<i64, CudaExtMemEntry>>> = OnceLock::new();
#[cfg(feature = "cuda")]
static NEXT_CUDA_EXT_SEM_HANDLE: AtomicI64 = AtomicI64::new(1);
#[cfg(feature = "cuda")]
static CUDA_EXT_SEMS: OnceLock<Mutex<HashMap<i64, usize>>> = OnceLock::new();

#[cfg(feature = "cuda")]
fn cuda_ext_mems() -> &'static Mutex<HashMap<i64, CudaExtMemEntry>> {
    CUDA_EXT_MEMS.get_or_init(|| Mutex::new(HashMap::new()))
}

#[cfg(feature = "cuda")]
fn cuda_ext_sems() -> &'static Mutex<HashMap<i64, usize>> {
    CUDA_EXT_SEMS.get_or_init(|| Mutex::new(HashMap::new()))
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_vulkan_interop_supported(cuda_dev: i64) -> i64 {
    if cuda_dev < 0 || init_cuda().is_err() || !supports_external_interop_fns() {
        return 0;
    }
    let mut dev: CUdevice = 0;
    let mut uuid = CUuuid::default();
    unsafe {
        if cuDeviceGet(&mut dev, cuda_dev as c_int) != 0 {
            return 0;
        }
        if cuDeviceGetUuid(&mut uuid, dev) != 0 {
            return 0;
        }
    }
    #[cfg(feature = "vulkan")]
    {
        if let Some((vk_uuid, vk_interop)) = crate::vulkan_graphics_runtime::selected_vulkan_device_uuid_and_interop() {
            if vk_interop && vk_uuid == uuid.bytes {
                return 1;
            }
        }
    }
    0
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_vulkan_interop_supported(_cuda_dev: i64) -> i64 {
    0
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_import_external_memory_fd(fd: i64, size: i64) -> i64 {
    if fd < 0 || size <= 0 || fd > i64::from(c_int::MAX) {
        return -1;
    }
    if !supports_external_interop_fns() {
        return -(CudaError::SharedObjectSymbolNotFound as i64);
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    let handle_desc = CudaExternalMemoryHandleDesc {
        handle_type: CUDA_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_FD,
        fd: fd as c_int,
        size: size as u64,
        flags: 0,
        ..Default::default()
    };
    let mut ext_mem: CUexternalMemory = ptr::null_mut();
    let import_err = unsafe { cuImportExternalMemory(&mut ext_mem, &handle_desc) };
    if import_err != 0 || ext_mem.is_null() {
        return -(import_err.max(1) as i64);
    }
    let buf_desc = CudaExternalMemoryBufferDesc {
        offset: 0,
        size: size as u64,
        flags: 0,
        ..Default::default()
    };
    let mut dev_ptr: CUdeviceptr = 0;
    let map_err = unsafe { cuExternalMemoryGetMappedBuffer(&mut dev_ptr, ext_mem, &buf_desc) };
    if map_err != 0 || dev_ptr == 0 {
        unsafe {
            let _ = cuDestroyExternalMemory(ext_mem);
        }
        return -(map_err.max(1) as i64);
    }
    let handle = NEXT_CUDA_EXT_MEM_HANDLE.fetch_add(1, Ordering::Relaxed);
    let Ok(mut guard) = cuda_ext_mems().lock() else {
        unsafe {
            let _ = cuMemFree_v2(dev_ptr);
            let _ = cuDestroyExternalMemory(ext_mem);
        }
        return -1;
    };
    guard.insert(
        handle,
        CudaExtMemEntry {
            ext_mem: ext_mem as usize,
            dev_ptr,
            size: size as u64,
        },
    );
    handle
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_import_external_memory_fd(_fd: i64, _size: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_external_memory_devptr(handle: i64) -> i64 {
    if handle <= 0 {
        return 0;
    }
    let Ok(guard) = cuda_ext_mems().lock() else {
        return 0;
    };
    guard.get(&handle).map(|entry| entry.dev_ptr as i64).unwrap_or(0)
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_external_memory_devptr(_handle: i64) -> i64 {
    0
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_destroy_external_memory(handle: i64) -> i64 {
    if handle <= 0 {
        return -1;
    }
    let entry = {
        let Ok(mut guard) = cuda_ext_mems().lock() else {
            return -1;
        };
        guard.remove(&handle)
    };
    let Some(entry) = entry else {
        return -1;
    };
    let _ = ensure_default_context_current();
    let free_err = unsafe { cuMemFree_v2(entry.dev_ptr) };
    let destroy_err = unsafe { cuDestroyExternalMemory(entry.ext_mem as CUexternalMemory) };
    if free_err != 0 {
        return -(free_err as i64);
    }
    if destroy_err != 0 {
        return -(destroy_err as i64);
    }
    0
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_destroy_external_memory(_handle: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_import_external_semaphore_fd(fd: i64) -> i64 {
    if fd < 0 || fd > i64::from(c_int::MAX) {
        return -1;
    }
    if !supports_external_interop_fns() {
        return -(CudaError::SharedObjectSymbolNotFound as i64);
    }
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    let handle_desc = CudaExternalSemaphoreHandleDesc {
        handle_type: CUDA_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_FD,
        fd: fd as c_int,
        flags: 0,
        ..Default::default()
    };
    let mut ext_sem: CUexternalSemaphore = ptr::null_mut();
    let err = unsafe { cuImportExternalSemaphore(&mut ext_sem, &handle_desc) };
    if err != 0 || ext_sem.is_null() {
        return -(err.max(1) as i64);
    }
    let handle = NEXT_CUDA_EXT_SEM_HANDLE.fetch_add(1, Ordering::Relaxed);
    let Ok(mut guard) = cuda_ext_sems().lock() else {
        unsafe {
            let _ = cuDestroyExternalSemaphore(ext_sem);
        }
        return -1;
    };
    guard.insert(handle, ext_sem as usize);
    handle
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_import_external_semaphore_fd(_fd: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_wait_external_semaphore(sem_handle: i64, stream: i64) -> i64 {
    if sem_handle <= 0 || stream < 0 {
        return -1;
    }
    let sem_ptr = {
        let Ok(guard) = cuda_ext_sems().lock() else {
            return -1;
        };
        guard.get(&sem_handle).copied()
    };
    let Some(sem_ptr) = sem_ptr else {
        return -1;
    };
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    let sem = sem_ptr as CUexternalSemaphore;
    let params = CudaExternalSemaphoreWaitParams::default();
    let cu_stream = if stream == 0 {
        ptr::null_mut()
    } else {
        stream as CUstream
    };
    let err = unsafe { cuWaitExternalSemaphoresAsync(&sem, &params, 1, cu_stream) };
    if err != 0 {
        -(err as i64)
    } else {
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_wait_external_semaphore(_sem_handle: i64, _stream: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_signal_external_semaphore(sem_handle: i64, stream: i64) -> i64 {
    if sem_handle <= 0 || stream < 0 {
        return -1;
    }
    let sem_ptr = {
        let Ok(guard) = cuda_ext_sems().lock() else {
            return -1;
        };
        guard.get(&sem_handle).copied()
    };
    let Some(sem_ptr) = sem_ptr else {
        return -1;
    };
    if let Err(err) = ensure_default_context_current() {
        return -(err as i64);
    }
    let sem = sem_ptr as CUexternalSemaphore;
    let params = CudaExternalSemaphoreSignalParams::default();
    let cu_stream = if stream == 0 {
        ptr::null_mut()
    } else {
        stream as CUstream
    };
    let err = unsafe { cuSignalExternalSemaphoresAsync(&sem, &params, 1, cu_stream) };
    if err != 0 {
        -(err as i64)
    } else {
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_signal_external_semaphore(_sem_handle: i64, _stream: i64) -> i64 {
    -3
}

#[no_mangle]
#[cfg(feature = "cuda")]
pub extern "C" fn rt_cuda_destroy_external_semaphore(sem_handle: i64) -> i64 {
    if sem_handle <= 0 {
        return -1;
    }
    let sem_ptr = {
        let Ok(mut guard) = cuda_ext_sems().lock() else {
            return -1;
        };
        guard.remove(&sem_handle)
    };
    let Some(sem_ptr) = sem_ptr else {
        return -1;
    };
    let _ = ensure_default_context_current();
    let err = unsafe { cuDestroyExternalSemaphore(sem_ptr as CUexternalSemaphore) };
    if err != 0 {
        -(err as i64)
    } else {
        0
    }
}

#[no_mangle]
#[cfg(not(feature = "cuda"))]
pub extern "C" fn rt_cuda_destroy_external_semaphore(_sem_handle: i64) -> i64 {
    -3
}

#[cfg(test)]
mod tests {
    #[test]
    fn provider_probe_aliases_match_public_cuda_probes() {
        assert_eq!(super::rt_cuda_provider_available(), super::rt_cuda_available());
        assert_eq!(super::rt_cuda_provider_device_count(), super::rt_cuda_device_count());
    }

    use super::*;
    use std::ffi::CString;

    #[test]
    fn test_cuda_error_display() {
        let err = CudaError::OutOfMemory;
        assert!(format!("{}", err).contains("OutOfMemory"));
    }

    #[test]
    fn test_device_count() {
        // This should not panic even without CUDA
        let _ = get_device_count();
    }

    #[test]
    fn cuda_uuid_identity_is_stable_nonzero_and_distinct() {
        let zero = [0_u8; 16];
        let mut first = zero;
        first[0] = 1;
        let mut second = first;
        second[15] = 1;
        let identity = cuda_device_uuid_identity(&first);
        assert_eq!(cuda_device_uuid_identity(&zero), 0);
        assert_eq!(identity, 658_099_427_548_482_596);
        assert!(identity > 0);
        assert!(identity <= (i64::MAX >> 3));
        assert_eq!(identity, cuda_device_uuid_identity(&first));
        assert_ne!(identity, cuda_device_uuid_identity(&second));
    }

    #[test]
    #[cfg(not(feature = "cuda"))]
    fn test_cuda_sffi_stubs_report_not_initialized() {
        let ptx = CString::new(".version 7.0\n.target sm_50\n.address_size 64\n").unwrap();
        assert_eq!(
            rt_cuda_module_load_data(ptx.as_ptr() as *const u8, ptx.as_bytes().len() as u64),
            -3
        );
        assert_eq!(
            rt_cuda_launch_kernel(
                0,
                ptx.as_ptr() as *const u8,
                ptx.as_bytes().len() as u64,
                1,
                1,
                1,
                1,
                1,
                1,
                0
            ),
            -3
        );
        assert_eq!(rt_cuda_f64_binary_op(0, 0, 0, 1, 0), -3);
        assert_eq!(rt_cuda_f64_sum(0, 0, 1), -3);
        assert_eq!(rt_cuda_f64_minmax(0, 0, 1, 0), -3);
        assert_eq!(rt_cuda_f64_sum_axis(0, 0, 2, 2, 0), -3);
        assert_eq!(rt_cuda_f64_scalar_div(0, 0, 1, 1.0_f64.to_bits() as i64), -3);
        assert_eq!(rt_cuda_f64_slice_1d(0, 0, 0, 1, 1), -3);
        assert_eq!(rt_cuda_f64_slice_2d(0, 0, 1, 0, 1, 1, 0, 1, 1), -3);
        assert_eq!(rt_cuda_sync(), -3);
    }

    #[test]
    #[cfg(feature = "cuda")]
    fn test_invalid_ptx_is_rejected_when_cuda_is_available() {
        let Ok(device_count) = get_device_count() else {
            return;
        };
        if device_count <= 0 {
            return;
        }

        let device = match CudaDevice::new(0) {
            Ok(device) => device,
            Err(_) => return,
        };

        let err = match device.load_ptx("this is not valid PTX") {
            Ok(_) => panic!("invalid PTX should not load successfully"),
            Err(err) => err,
        };
        assert!(matches!(
            err,
            CudaError::InvalidPtx | CudaError::InvalidImage | CudaError::InvalidSource
        ));
    }

    #[test]
    #[cfg(feature = "cuda")]
    fn test_raw_sffi_invalid_ptx_is_rejected_when_cuda_is_available() {
        let Ok(device_count) = get_device_count() else {
            return;
        };
        if device_count <= 0 {
            return;
        }

        let ptx = CString::new("this is not valid PTX").unwrap();
        let result = rt_cuda_module_load_data(ptx.as_ptr() as *const u8, ptx.as_bytes().len() as u64);
        assert!(
            matches!(result, -218 | -200 | -300),
            "expected invalid PTX/image/source error, got {result}"
        );
    }

    #[test]
    #[cfg(feature = "cuda")]
    fn test_raw_sffi_can_load_and_launch_noop_kernel_when_cuda_is_available() {
        let Ok(device_count) = get_device_count() else {
            return;
        };
        if device_count <= 0 {
            return;
        }

        let ptx = CString::new(
            ".version 7.0\n\
             .target sm_50\n\
             .address_size 64\n\
             \n\
             .visible .entry noop()\n\
             {\n\
                 ret;\n\
             }\n",
        )
        .unwrap();
        let kernel_name = CString::new("noop").unwrap();

        assert_eq!(rt_cuda_init(), 0);
        let device = rt_cuda_device_get(0);
        assert!(device >= 0, "expected CUDA device handle, got {device}");
        let context = rt_cuda_ctx_create(device);
        assert!(context > 0, "expected CUDA context, got {context}");
        let other_context = rt_cuda_ctx_create(device);
        assert!(other_context > 0, "expected second CUDA context, got {other_context}");
        assert_eq!(rt_cuda_ctx_set_current(context), 0);
        let mut current: CUcontext = ptr::null_mut();
        assert_eq!(unsafe { cuCtxGetCurrent(&mut current) }, 0);
        assert_eq!(current as i64, context);

        let module = rt_cuda_module_load_data(ptx.as_ptr() as *const u8, ptx.as_bytes().len() as u64);
        assert!(module > 0, "expected PTX module to load, got {module}");

        let launch = rt_cuda_launch_kernel(
            module,
            kernel_name.as_ptr() as *const u8,
            kernel_name.as_bytes().len() as u64,
            1,
            1,
            1,
            1,
            1,
            1,
            0,
        );
        assert_eq!(launch, 0, "expected noop kernel launch to succeed, got {launch}");

        let sync = rt_cuda_sync();
        assert_eq!(sync, 0, "expected sync after noop kernel to succeed, got {sync}");

        let unload = rt_cuda_module_unload(module);
        assert_eq!(unload, 0, "expected module unload to succeed, got {unload}");

        let destroy_other = rt_cuda_ctx_destroy(other_context);
        assert_eq!(
            destroy_other, 0,
            "expected second context destroy to succeed, got {destroy_other}"
        );
        let destroy = rt_cuda_ctx_destroy(context);
        assert_eq!(destroy, 0, "expected context destroy to succeed, got {destroy}");
    }

    #[test]
    #[cfg(feature = "cuda")]
    fn test_raw_sffi_f64_binary_kernel_when_cuda_is_available() {
        let Ok(device_count) = get_device_count() else {
            return;
        };
        if device_count <= 0 {
            return;
        }

        let left = [8.0_f64, 6.0, 4.0, 2.0];
        let right = [2.0_f64, 3.0, 4.0, 1.0];
        let bytes = (left.len() * std::mem::size_of::<f64>()) as i64;
        let left_dev = rt_cuda_mem_alloc(bytes);
        let right_dev = rt_cuda_mem_alloc(bytes);
        let out_dev = rt_cuda_mem_alloc(bytes);
        assert!(left_dev > 0, "left device allocation failed: {left_dev}");
        assert!(right_dev > 0, "right device allocation failed: {right_dev}");
        assert!(out_dev > 0, "out device allocation failed: {out_dev}");

        assert_eq!(rt_cuda_memcpy_htod(left_dev, left.as_ptr() as i64, bytes), 0);
        assert_eq!(rt_cuda_memcpy_htod(right_dev, right.as_ptr() as i64, bytes), 0);
        assert_eq!(
            rt_cuda_f64_binary_op(out_dev, left_dev, right_dev, left.len() as i64, 0),
            0
        );

        let mut out = [0.0_f64; 4];
        assert_eq!(rt_cuda_memcpy_dtoh(out.as_mut_ptr() as i64, out_dev, bytes), 0);
        assert_eq!(out, [10.0, 9.0, 8.0, 3.0]);

        assert_eq!(
            rt_cuda_f64_binary_op(out_dev, left_dev, right_dev, left.len() as i64, 3),
            0
        );
        assert_eq!(rt_cuda_memcpy_dtoh(out.as_mut_ptr() as i64, out_dev, bytes), 0);
        assert_eq!(out, [4.0, 2.0, 1.0, 2.0]);

        assert_eq!(rt_cuda_mem_free(left_dev), 0);
        assert_eq!(rt_cuda_mem_free(right_dev), 0);
        assert_eq!(rt_cuda_mem_free(out_dev), 0);
    }

    #[test]
    #[cfg(feature = "cuda")]
    fn test_raw_sffi_f64_sum_kernel_when_cuda_is_available() {
        let Ok(device_count) = get_device_count() else {
            return;
        };
        if device_count <= 0 {
            return;
        }

        let values = [1.25_f64, 2.5, -0.75, 4.0];
        let bytes = (values.len() * std::mem::size_of::<f64>()) as i64;
        let values_dev = rt_cuda_mem_alloc(bytes);
        assert!(values_dev > 0, "device allocation failed: {values_dev}");
        assert_eq!(rt_cuda_memcpy_htod(values_dev, values.as_ptr() as i64, bytes), 0);

        let mut sum = 0.0_f64;
        assert_eq!(
            rt_cuda_f64_sum((&mut sum as *mut f64) as i64, values_dev, values.len() as i64),
            0
        );
        assert_eq!(sum, 7.0);

        assert_eq!(rt_cuda_mem_free(values_dev), 0);
    }

    #[test]
    #[cfg(feature = "cuda")]
    fn test_raw_sffi_f64_minmax_kernels_when_cuda_is_available() {
        let Ok(device_count) = get_device_count() else {
            return;
        };
        if device_count <= 0 {
            return;
        }

        let values = [1.25_f64, -2.5, 0.75, 4.0];
        let bytes = (values.len() * std::mem::size_of::<f64>()) as i64;
        let values_dev = rt_cuda_mem_alloc(bytes);
        assert!(values_dev > 0, "device allocation failed: {values_dev}");
        assert_eq!(rt_cuda_memcpy_htod(values_dev, values.as_ptr() as i64, bytes), 0);

        let mut min = 0.0_f64;
        let mut max = 0.0_f64;
        assert_eq!(
            rt_cuda_f64_minmax((&mut min as *mut f64) as i64, values_dev, values.len() as i64, 0),
            0
        );
        assert_eq!(
            rt_cuda_f64_minmax((&mut max as *mut f64) as i64, values_dev, values.len() as i64, 1),
            0
        );
        assert_eq!(min, -2.5);
        assert_eq!(max, 4.0);

        assert_eq!(rt_cuda_mem_free(values_dev), 0);
    }

    #[test]
    #[cfg(feature = "cuda")]
    fn test_raw_sffi_f64_sum_axis_kernels_when_cuda_is_available() {
        let Ok(device_count) = get_device_count() else {
            return;
        };
        if device_count <= 0 {
            return;
        }

        let values = [1.0_f64, 2.0, 3.0, 4.0, 5.0, 6.0];
        let bytes = (values.len() * std::mem::size_of::<f64>()) as i64;
        let values_dev = rt_cuda_mem_alloc(bytes);
        let axis0_dev = rt_cuda_mem_alloc(3 * std::mem::size_of::<f64>() as i64);
        let axis1_dev = rt_cuda_mem_alloc(2 * std::mem::size_of::<f64>() as i64);
        assert!(values_dev > 0, "values allocation failed: {values_dev}");
        assert!(axis0_dev > 0, "axis0 allocation failed: {axis0_dev}");
        assert!(axis1_dev > 0, "axis1 allocation failed: {axis1_dev}");
        assert_eq!(rt_cuda_memcpy_htod(values_dev, values.as_ptr() as i64, bytes), 0);

        assert_eq!(rt_cuda_f64_sum_axis(axis0_dev, values_dev, 2, 3, 0), 0);
        assert_eq!(rt_cuda_f64_sum_axis(axis1_dev, values_dev, 2, 3, 1), 0);
        let mut axis0 = [0.0_f64; 3];
        let mut axis1 = [0.0_f64; 2];
        assert_eq!(
            rt_cuda_memcpy_dtoh(
                axis0.as_mut_ptr() as i64,
                axis0_dev,
                (axis0.len() * std::mem::size_of::<f64>()) as i64
            ),
            0
        );
        assert_eq!(
            rt_cuda_memcpy_dtoh(
                axis1.as_mut_ptr() as i64,
                axis1_dev,
                (axis1.len() * std::mem::size_of::<f64>()) as i64
            ),
            0
        );
        assert_eq!(axis0, [5.0, 7.0, 9.0]);
        assert_eq!(axis1, [6.0, 15.0]);

        assert_eq!(rt_cuda_mem_free(values_dev), 0);
        assert_eq!(rt_cuda_mem_free(axis0_dev), 0);
        assert_eq!(rt_cuda_mem_free(axis1_dev), 0);
    }

    #[test]
    #[cfg(feature = "cuda")]
    fn test_raw_sffi_f64_scalar_div_kernel_when_cuda_is_available() {
        let Ok(device_count) = get_device_count() else {
            return;
        };
        if device_count <= 0 {
            return;
        }

        let values = [6.0_f64, 15.0];
        let bytes = (values.len() * std::mem::size_of::<f64>()) as i64;
        let values_dev = rt_cuda_mem_alloc(bytes);
        let out_dev = rt_cuda_mem_alloc(bytes);
        assert!(values_dev > 0, "values allocation failed: {values_dev}");
        assert!(out_dev > 0, "output allocation failed: {out_dev}");
        assert_eq!(rt_cuda_memcpy_htod(values_dev, values.as_ptr() as i64, bytes), 0);

        assert_eq!(
            rt_cuda_f64_scalar_div(out_dev, values_dev, values.len() as i64, 3.0_f64.to_bits() as i64),
            0
        );
        let mut out = [0.0_f64; 2];
        assert_eq!(rt_cuda_memcpy_dtoh(out.as_mut_ptr() as i64, out_dev, bytes), 0);
        assert_eq!(out, [2.0, 5.0]);

        assert_eq!(rt_cuda_mem_free(values_dev), 0);
        assert_eq!(rt_cuda_mem_free(out_dev), 0);
    }

    #[test]
    #[cfg(feature = "cuda")]
    fn test_raw_sffi_f64_slice_kernels_when_cuda_is_available() {
        let Ok(device_count) = get_device_count() else {
            return;
        };
        if device_count <= 0 {
            return;
        }

        let values = [1.0_f64, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0];
        let bytes = (values.len() * std::mem::size_of::<f64>()) as i64;
        let values_dev = rt_cuda_mem_alloc(bytes);
        let out_1d_dev = rt_cuda_mem_alloc(3 * std::mem::size_of::<f64>() as i64);
        let out_2d_dev = rt_cuda_mem_alloc(4 * std::mem::size_of::<f64>() as i64);
        assert!(values_dev > 0, "values allocation failed: {values_dev}");
        assert!(out_1d_dev > 0, "1d output allocation failed: {out_1d_dev}");
        assert!(out_2d_dev > 0, "2d output allocation failed: {out_2d_dev}");
        assert_eq!(rt_cuda_memcpy_htod(values_dev, values.as_ptr() as i64, bytes), 0);

        assert_eq!(rt_cuda_f64_slice_1d(out_1d_dev, values_dev, 1, 2, 3), 0);
        let mut out_1d = [0.0_f64; 3];
        assert_eq!(
            rt_cuda_memcpy_dtoh(
                out_1d.as_mut_ptr() as i64,
                out_1d_dev,
                (out_1d.len() * std::mem::size_of::<f64>()) as i64
            ),
            0
        );
        assert_eq!(out_1d, [2.0, 4.0, 6.0]);

        assert_eq!(rt_cuda_f64_slice_1d(out_1d_dev, values_dev, 3, -1, 3), 0);
        assert_eq!(
            rt_cuda_memcpy_dtoh(
                out_1d.as_mut_ptr() as i64,
                out_1d_dev,
                (out_1d.len() * std::mem::size_of::<f64>()) as i64
            ),
            0
        );
        assert_eq!(out_1d, [4.0, 3.0, 2.0]);

        assert_eq!(rt_cuda_f64_slice_2d(out_2d_dev, values_dev, 3, 0, 2, 2, 0, 2, 2), 0);
        let mut out_2d = [0.0_f64; 4];
        assert_eq!(
            rt_cuda_memcpy_dtoh(
                out_2d.as_mut_ptr() as i64,
                out_2d_dev,
                (out_2d.len() * std::mem::size_of::<f64>()) as i64
            ),
            0
        );
        assert_eq!(out_2d, [1.0, 3.0, 7.0, 9.0]);

        assert_eq!(rt_cuda_f64_slice_2d(out_2d_dev, values_dev, 3, 2, -1, 2, 2, -1, 2), 0);
        assert_eq!(
            rt_cuda_memcpy_dtoh(
                out_2d.as_mut_ptr() as i64,
                out_2d_dev,
                (out_2d.len() * std::mem::size_of::<f64>()) as i64
            ),
            0
        );
        assert_eq!(out_2d, [9.0, 8.0, 6.0, 5.0]);

        assert_eq!(rt_cuda_mem_free(values_dev), 0);
        assert_eq!(rt_cuda_mem_free(out_1d_dev), 0);
        assert_eq!(rt_cuda_mem_free(out_2d_dev), 0);
    }

    #[test]
    #[cfg(feature = "cuda")]
    fn ctx_destroy_refuses_failed_create_status() {
        // A negative value is the CUresult of a failed create, never a handle.
        assert_eq!(rt_cuda_ctx_destroy(0), -1);
        assert_eq!(rt_cuda_ctx_destroy(-2), -1);
    }

    #[test]
    fn cuda_external_interop_struct_layouts() {
        assert_eq!(std::mem::size_of::<CudaExternalMemoryHandleDesc>(), 104);
        assert_eq!(std::mem::size_of::<CudaExternalMemoryBufferDesc>(), 88);
        assert_eq!(std::mem::size_of::<CudaExternalSemaphoreHandleDesc>(), 96);
        assert_eq!(std::mem::size_of::<CudaExternalSemaphoreSignalParams>(), 144);
        assert_eq!(std::mem::size_of::<CudaExternalSemaphoreWaitParams>(), 144);
    }

    #[test]
    #[cfg(all(feature = "cuda", feature = "vulkan", unix))]
    fn test_gb10_cuda_vulkan_external_memory_zero_copy_interop() {
        extern "C" {
            fn rt_vulkan_init() -> i64;
            fn rt_vulkan_select_device(id: i64) -> i64;
            fn rt_vulkan_supports_external_interop() -> i64;
            fn rt_vulkan_device_uuid_identity() -> i64;
            fn rt_vulkan_alloc_external_buffer(size: i64, usage: i64) -> i64;
            fn rt_vulkan_export_buffer_fd(handle: i64) -> i64;
            fn rt_vulkan_free_buffer(handle: i64) -> i64;
            fn rt_vulkan_copy_to_buffer_raw(handle: i64, data_ptr: i64, byte_count: i64, offset: i64) -> i64;
            fn rt_vulkan_copy_from_buffer_raw(data_ptr: i64, byte_count: i64, handle: i64, offset: i64) -> i64;
            fn rt_vulkan_create_external_semaphore() -> i64;
            fn rt_vulkan_export_semaphore_fd(sem: i64) -> i64;
            fn rt_vulkan_destroy_semaphore(sem: i64) -> i64;
            fn rt_vulkan_begin_compute() -> i64;
            fn rt_vulkan_end_compute(cmd: i64) -> i64;
            fn rt_vulkan_submit_with_semaphores(cmd: i64, wait_sem: i64, signal_sem: i64) -> i64;
            fn rt_vulkan_wait_fence(fence: i64, timeout_ns: i64) -> i64;
            fn rt_vulkan_destroy_fence(fence: i64) -> i64;
            fn rt_vulkan_wait_idle() -> i64;
            fn rt_vulkan_shutdown() -> i64;
        }

        let Ok(cuda_count) = get_device_count() else {
            return;
        };
        if cuda_count <= 0 {
            return;
        }
        unsafe {
            assert_eq!(rt_vulkan_init(), 1, "Vulkan init failed");
            assert_eq!(rt_vulkan_select_device(0), 1, "Vulkan select_device(0) failed");
            if rt_vulkan_supports_external_interop() != 1 {
                let _ = rt_vulkan_shutdown();
                return;
            }
            assert_eq!(
                rt_cuda_vulkan_interop_supported(0),
                1,
                "CUDA/Vulkan device UUID or interop check failed"
            );
            assert_ne!(rt_vulkan_device_uuid_identity(), 0);
            assert_eq!(rt_vulkan_device_uuid_identity(), rt_cuda_device_identity(0));

            let count = 256usize;
            let byte_size = (count * std::mem::size_of::<u32>()) as i64;
            let vk_buf = rt_vulkan_alloc_external_buffer(byte_size, 0x83);
            assert!(vk_buf > 0, "external buffer alloc failed: {vk_buf}");

            let buf_fd = rt_vulkan_export_buffer_fd(vk_buf);
            assert!(buf_fd >= 0, "export buffer fd failed: {buf_fd}");

            let cuda_mem = rt_cuda_import_external_memory_fd(buf_fd, byte_size);
            assert!(cuda_mem > 0, "CUDA import external memory failed: {cuda_mem}");
            let dev_ptr = rt_cuda_external_memory_devptr(cuda_mem);
            assert!(dev_ptr > 0, "CUDA mapped external devptr invalid: {dev_ptr}");

            let vk_to_cuda_sem = rt_vulkan_create_external_semaphore();
            let cuda_to_vk_sem = rt_vulkan_create_external_semaphore();
            assert!(vk_to_cuda_sem > 0 && cuda_to_vk_sem > 0);
            let vk_to_cuda_fd = rt_vulkan_export_semaphore_fd(vk_to_cuda_sem);
            let cuda_to_vk_fd = rt_vulkan_export_semaphore_fd(cuda_to_vk_sem);
            assert!(vk_to_cuda_fd >= 0 && cuda_to_vk_fd >= 0);

            let cu_wait_sem = rt_cuda_import_external_semaphore_fd(vk_to_cuda_fd);
            let cu_signal_sem = rt_cuda_import_external_semaphore_fd(cuda_to_vk_fd);
            assert!(cu_wait_sem > 0 && cu_signal_sem > 0);

            let input = vec![0x1122_3344_u32; count];
            assert_eq!(
                rt_vulkan_copy_to_buffer_raw(vk_buf, input.as_ptr() as i64, byte_size, 0),
                1,
                "Vulkan initial buffer upload failed"
            );

            let cmd1 = rt_vulkan_begin_compute();
            assert!(cmd1 > 0);
            assert_eq!(rt_vulkan_end_compute(cmd1), 1);
            let fence1 = rt_vulkan_submit_with_semaphores(cmd1, 0, vk_to_cuda_sem);
            assert!(fence1 > 0, "Vulkan signal submit failed: {fence1}");

            assert_eq!(rt_cuda_wait_external_semaphore(cu_wait_sem, 0), 0);
            assert_eq!(rt_cuda_memset_d32(dev_ptr, 0xAABB_CCDD_u32 as i64, count as i64), 0);
            assert_eq!(rt_cuda_signal_external_semaphore(cu_signal_sem, 0), 0);

            let cmd2 = rt_vulkan_begin_compute();
            assert!(cmd2 > 0);
            assert_eq!(rt_vulkan_end_compute(cmd2), 1);
            let fence2 = rt_vulkan_submit_with_semaphores(cmd2, cuda_to_vk_sem, 0);
            assert!(fence2 > 0, "Vulkan wait submit failed: {fence2}");
            assert_eq!(rt_vulkan_wait_fence(fence2, 5_000_000_000), 1);
            assert_eq!(rt_vulkan_wait_fence(fence1, 5_000_000_000), 1);
            assert_eq!(rt_vulkan_destroy_fence(fence1), 1);
            assert_eq!(rt_vulkan_destroy_fence(fence2), 1);
            assert_eq!(rt_vulkan_wait_idle(), 1);

            let mut output = vec![0_u32; count];
            assert_eq!(
                rt_vulkan_copy_from_buffer_raw(output.as_mut_ptr() as i64, byte_size, vk_buf, 0),
                1,
                "Vulkan readback failed"
            );
            assert!(
                output.iter().all(|&px| px == 0xAABB_CCDD_u32),
                "zero-copy CUDA->Vulkan update mismatch: first={:#x}",
                output[0]
            );

            assert_eq!(rt_cuda_destroy_external_semaphore(cu_wait_sem), 0);
            assert_eq!(rt_cuda_destroy_external_semaphore(cu_signal_sem), 0);
            assert_eq!(rt_cuda_destroy_external_memory(cuda_mem), 0);
            assert_eq!(rt_vulkan_destroy_semaphore(vk_to_cuda_sem), 1);
            assert_eq!(rt_vulkan_destroy_semaphore(cuda_to_vk_sem), 1);
            assert_eq!(rt_vulkan_free_buffer(vk_buf), 1);
            assert_eq!(rt_vulkan_shutdown(), 1);
        }
    }
}
