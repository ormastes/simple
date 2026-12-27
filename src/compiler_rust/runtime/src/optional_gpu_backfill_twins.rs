//! Fail-closed Rust twins of the 30 optional-GPU core-C backfills in
//! `src/runtime/runtime_native.c` (compiled into `Engine2D` facade links on
//! Windows MSVC). Mirroring `webgpu_backfill_twins.rs`, these are compiled out
//! under `native-all-provider` / `hosted-webgpu-provider` so real providers
//! own the symbols without collisions, and exist so the `rt_*`
//! dual-implementation ratchet sees both lanes.

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
use crate::value::{rt_string_new, RuntimeValue};

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_cuda_shutdown() -> i64 {
    -3
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_engine2d_pack_args_4(_a: i64, _b: i64, _c: i64, _d: i64) -> i64 {
    0
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_engine2d_pack_args_8(
    _a: i64,
    _b: i64,
    _c: i64,
    _d: i64,
    _e: i64,
    _f: i64,
    _g: i64,
    _h: i64,
) -> i64 {
    0
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_engine2d_upload_pixels(_dst: i64, _pixels: i64, _count: i64) -> i64 {
    -3
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_engine2d_download_pixels(_src: i64, _pixels: i64, _byte_size: i64) -> i64 {
    -3
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_engine2d_upload_host_buf(_dst: i64, _host_buf: i64, _byte_size: i64) -> i64 {
    -3
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_intel_init() -> bool {
    false
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_intel_shutdown() -> bool {
    false
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_intel_is_available() -> bool {
    false
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_intel_driver_count() -> i64 {
    0
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_intel_device_count() -> i64 {
    0
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_intel_command_list_create() -> i64 {
    0
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_intel_kernel_create(_module: i64, _name: i64) -> i64 {
    0
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_intel_launch_kernel(
    _cmd: i64,
    _kernel: i64,
    _gx: i64,
    _gy: i64,
    _gz: i64,
) -> bool {
    false
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_intel_mem_alloc(_size: i64) -> i64 {
    0
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_intel_mem_free(_ptr: i64) -> bool {
    false
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_oneapi_device_name(_device: i64) -> RuntimeValue {
    rt_string_new(core::ptr::null(), 0)
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_oneapi_device_type(_device: i64) -> RuntimeValue {
    rt_string_new(core::ptr::null(), 0)
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_oneapi_device_memory(_device: i64) -> i64 {
    0
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_oneapi_set_device(_device: i64) -> bool {
    false
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_oneapi_get_device() -> i64 {
    -1
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_oneapi_malloc_shared(_size: i64) -> i64 {
    -3
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_oneapi_memcpy_d2h(_dst_data: i64, _src: i64, _size: i64) -> bool {
    false
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_oneapi_memcpy_h2d(_dst: i64, _src_data: i64, _size: i64) -> bool {
    false
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_oneapi_synchronize() -> bool {
    false
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_oneapi_get_last_error() -> RuntimeValue {
    rt_string_new(core::ptr::null(), 0)
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_opengl_get_last_error() -> RuntimeValue {
    RuntimeValue::NIL
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_webgpu_adapter_count() -> i64 {
    0
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_webgpu_adapter_name(_index: i64) -> RuntimeValue {
    rt_string_new(core::ptr::null(), 0)
}

#[cfg(not(any(feature = "native-all-provider", feature = "hosted-webgpu-provider")))]
#[no_mangle]
pub extern "C" fn rt_webgpu_adapter_is_cpu(_index: i64) -> bool {
    false
}
