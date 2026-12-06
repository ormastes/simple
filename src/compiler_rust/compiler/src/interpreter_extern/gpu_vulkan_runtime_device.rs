//! One Vulkan device for the interpreter: route the handle-bound
//! `rt_vulkan_*` family to the runtime crate's device.
//!
//! Without this, the interpreter served Vulkan from two devices. `gpu.rs`
//! answered init / buffers / shaders / pipelines / compute / submit / fences /
//! readback / async sessions from its own dlopen bridge (`VK_STATE`), while
//! the names it does not register (`supports_external_interop`,
//! `alloc_external_buffer`, `export_buffer_fd`, the external-semaphore family,
//! `submit_with_semaphores`, `cmd_compute_barrier`, `device_uuid_identity`,
//! the present family) reached the runtime crate's device through
//! `vulkan.rs`. The runtime device was never initialised by the interpreter,
//! so the interop probe read false, and any handle crossing the split named an
//! object on the other `VkDevice`. The JIT links every name to the runtime
//! crate, which is why the `cuda_vulkan` lane worked there only.
//!
//! With the `vulkan` feature (which enables the runtime crate's real Vulkan
//! bodies) every handle-bound name is re-registered here onto the runtime
//! device. A build without the feature keeps the bridge: there the runtime
//! bodies are 0-returning stubs. Device-independent names stay in `gpu.rs`:
//! `is_available` (loader probe), the dependency-quarantine lock, and the
//! graphics stubs.
//!
//! Integer and text signatures forward to `vulkan::dispatch` (the same typed
//! marshalling every other runtime-served name uses); the declared-`bool`
//! names are returned as `Value::Bool`, as the bridge handlers did. Names
//! that pass or return arrays or text arguments use the runtime's call-scoped
//! `*_raw` pointer entry points, so no `RuntimeValue` crosses the boundary.
//! `compile_glsl` keeps the interpreter's shaderc step (the runtime's
//! `rt_vulkan_compile_glsl` is a stub) and hands the SPIR-V to the runtime.

use super::super::ExternHandler;
use super::{
    arg_bytes_ptr, arg_i64, arg_text, pack_u32_words_le, shaderc_compile_compute_spirv, strict_i64_values,
    CompileError, Value,
};
use std::collections::HashMap;

/// Runtime-served names whose Simple declaration returns `bool`.
const BOOL_NAMES: &[&str] = &[
    "rt_vulkan_init",
    "rt_vulkan_shutdown",
    "rt_vulkan_select_device",
    "rt_vulkan_free_buffer",
    "rt_vulkan_end_compute",
    "rt_vulkan_discard_command",
    "rt_vulkan_bind_buffer",
    "rt_vulkan_bind_descriptors",
    "rt_vulkan_bind_pipeline",
    "rt_vulkan_destroy_descriptor_set",
    "rt_vulkan_destroy_pipeline",
    "rt_vulkan_destroy_shader",
    "rt_vulkan_dispatch",
    "rt_vulkan_submit_and_wait",
    "rt_vulkan_wait_fence",
    "rt_vulkan_destroy_fence",
    "rt_vulkan_wait_idle",
];

fn forward(name: &str, args: &[Value]) -> Result<Value, CompileError> {
    let value = super::super::vulkan::dispatch(name, args)?;
    Ok(match value {
        Value::Int(v) if BOOL_NAMES.contains(&name) => Value::Bool(v != 0),
        other => other,
    })
}

/// Re-register the handle-bound family onto the runtime device. Called last
/// in `init_dispatch_table`, so these rows replace the bridge rows.
pub(in super::super) fn install(m: &mut HashMap<&'static str, ExternHandler>) {
    macro_rules! forward_rows {
        ($($name:literal),* $(,)?) => {
            $(
                m.insert(
                    $name,
                    (|evaluated, _env, _functions, _classes, _enums, _impl_methods| forward($name, evaluated))
                        as ExternHandler,
                );
            )*
        };
    }
    macro_rules! adapter_row {
        ($name:literal, $handler:path) => {
            m.insert(
                $name,
                (|evaluated, _env, _functions, _classes, _enums, _impl_methods| $handler(evaluated)) as ExternHandler,
            );
        };
    }
    forward_rows!(
        "rt_vulkan_init",
        "rt_vulkan_shutdown",
        "rt_vulkan_device_count",
        "rt_vulkan_select_device",
        "rt_vulkan_get_device",
        "rt_vulkan_selected_device_index",
        "rt_vulkan_device_name",
        "rt_vulkan_device_type",
        "rt_vulkan_device_driver_identity",
        "rt_vulkan_selected_device_type",
        "rt_vulkan_selected_device_driver_identity",
        "rt_vulkan_selected_device_driver_identity_hash",
        "rt_vulkan_selected_device_identity_v1",
        "rt_vulkan_selected_device_fp32_controls_v1",
        "rt_vulkan_get_last_error",
        "rt_vulkan_alloc_buffer",
        "rt_vulkan_free_buffer",
        "rt_vulkan_destroy_shader",
        "rt_vulkan_destroy_pipeline",
        "rt_vulkan_create_descriptor_set",
        "rt_vulkan_destroy_descriptor_set",
        "rt_vulkan_bind_buffer",
        "rt_vulkan_bind_descriptors",
        "rt_vulkan_bind_pipeline",
        "rt_vulkan_begin_compute",
        "rt_vulkan_dispatch",
        "rt_vulkan_end_compute",
        "rt_vulkan_discard_command",
        "rt_vulkan_submit_and_wait",
        "rt_vulkan_submit_no_wait",
        "rt_vulkan_submit_and_wait_fence",
        "rt_vulkan_fence_submission_supported",
        "rt_vulkan_accepted_compute_submit_count",
        "rt_vulkan_wait_fence",
        "rt_vulkan_destroy_fence",
        "rt_vulkan_wait_idle",
        "rt_vulkan_readback_u32_array_checksum",
        "rt_vulkan_async_session_supported",
        "rt_vulkan_async_session_create",
        "rt_vulkan_async_session_create_with_wait",
        "rt_vulkan_async_session_acquire",
        "rt_vulkan_async_session_command",
        "rt_vulkan_async_session_submit",
        "rt_vulkan_async_session_poll",
        "rt_vulkan_async_session_retire",
        "rt_vulkan_async_session_receipt",
        "rt_vulkan_async_session_cancel",
        "rt_vulkan_async_session_close",
        "rt_vulkan_async_session_capacity",
        "rt_vulkan_async_session_in_flight",
        "rt_vulkan_async_session_published_sequence",
        "rt_vulkan_async_session_recover",
    );
    adapter_row!("rt_vulkan_compile_glsl", compile_glsl);
    adapter_row!("rt_vulkan_compile_spirv", compile_spirv);
    adapter_row!("rt_vulkan_create_compute_pipeline", create_compute_pipeline);
    adapter_row!("rt_vulkan_copy_to_buffer", copy_to_buffer);
    adapter_row!("rt_vulkan_copy_to_buffer_u32", copy_to_buffer_u32);
    adapter_row!("rt_vulkan_push_constants", push_constants);
    adapter_row!("rt_vulkan_read_buffer_bytes", read_buffer_bytes);
    adapter_row!("rt_vulkan_readback_u32_array", readback_u32_array);
}

/// Call an integer-only runtime `*_raw` entry point; pointer arguments are
/// call-scoped loans of interpreter-owned memory.
fn raw(name: &str, args: &[i64]) -> Result<i64, CompileError> {
    let values: Vec<Value> = args.iter().map(|v| Value::Int(*v)).collect();
    match super::super::vulkan::dispatch(name, &values)? {
        Value::Int(v) => Ok(v),
        other => Err(CompileError::runtime(format!("{name}: expected an integer result, got {other:?}"))),
    }
}

fn compile_spirv_bytes(bytes: &[u8]) -> Result<i64, CompileError> {
    raw("rt_vulkan_compile_spirv_raw", &[bytes.as_ptr() as i64, bytes.len() as i64])
}

/// `rt_vulkan_compile_glsl(glsl_source: text) -> i64`
fn compile_glsl(args: &[Value]) -> Result<Value, CompileError> {
    let src = arg_text(args, 0, "rt_vulkan_compile_glsl", 1)?;
    Ok(Value::Int(match shaderc_compile_compute_spirv(src) {
        Some(spirv) => compile_spirv_bytes(&spirv)?,
        None => 0,
    }))
}

/// `rt_vulkan_compile_spirv(spirv_bytes: [u8]) -> i64`
fn compile_spirv(args: &[Value]) -> Result<Value, CompileError> {
    let (bytes, _ptr) = arg_bytes_ptr(args, 0, "rt_vulkan_compile_spirv", 1)?;
    Ok(Value::Int(compile_spirv_bytes(&bytes)?))
}

/// `rt_vulkan_create_compute_pipeline(shader_module: i64, entry_point: text, push_constant_size: i64) -> i64`
fn create_compute_pipeline(args: &[Value]) -> Result<Value, CompileError> {
    let shader = arg_i64(args, 0, "rt_vulkan_create_compute_pipeline", 3)?;
    let entry = arg_text(args, 1, "rt_vulkan_create_compute_pipeline", 3)?;
    let push_size = arg_i64(args, 2, "rt_vulkan_create_compute_pipeline", 3)?;
    Ok(Value::Int(raw(
        "rt_vulkan_create_compute_pipeline_raw",
        &[shader, entry.as_ptr() as i64, entry.len() as i64, push_size],
    )?))
}

/// `rt_vulkan_copy_to_buffer(handle: i64, data: [u8], offset: i64) -> bool`
fn copy_to_buffer(args: &[Value]) -> Result<Value, CompileError> {
    let handle = arg_i64(args, 0, "rt_vulkan_copy_to_buffer", 3)?;
    let (bytes, _ptr) = arg_bytes_ptr(args, 1, "rt_vulkan_copy_to_buffer", 3)?;
    let offset = arg_i64(args, 2, "rt_vulkan_copy_to_buffer", 3)?;
    let ok = raw(
        "rt_vulkan_copy_to_buffer_raw",
        &[handle, bytes.as_ptr() as i64, bytes.len() as i64, offset],
    )?;
    Ok(Value::Bool(ok != 0))
}

/// `rt_vulkan_copy_to_buffer_u32(handle: i64, words: [u32], offset: i64) -> bool`
fn copy_to_buffer_u32(args: &[Value]) -> Result<Value, CompileError> {
    let handle = arg_i64(args, 0, "rt_vulkan_copy_to_buffer_u32", 3)?;
    let words = strict_i64_values(args, 1, "rt_vulkan_copy_to_buffer_u32", 3)?;
    let offset = arg_i64(args, 2, "rt_vulkan_copy_to_buffer_u32", 3)?;
    let bytes = pack_u32_words_le(&words, "rt_vulkan_copy_to_buffer_u32")?;
    let ok = raw(
        "rt_vulkan_copy_to_buffer_raw",
        &[handle, bytes.as_ptr() as i64, bytes.len() as i64, offset],
    )?;
    Ok(Value::Bool(ok != 0))
}

/// `rt_vulkan_push_constants(cmd: i64, pipe: i64, data: [u8]) -> bool`
fn push_constants(args: &[Value]) -> Result<Value, CompileError> {
    let cmd = arg_i64(args, 0, "rt_vulkan_push_constants", 3)?;
    let pipe = arg_i64(args, 1, "rt_vulkan_push_constants", 3)?;
    let (bytes, _ptr) = arg_bytes_ptr(args, 2, "rt_vulkan_push_constants", 3)?;
    let ok = raw(
        "rt_vulkan_push_constants_raw",
        &[cmd, pipe, bytes.as_ptr() as i64, bytes.len() as i64],
    )?;
    Ok(Value::Bool(ok != 0))
}

/// Download `byte_count` bytes at `offset`; empty on any refusal, as the
/// bridge answered.
fn download(handle: i64, byte_count: i64, offset: i64) -> Result<Vec<u8>, CompileError> {
    let Ok(len) = usize::try_from(byte_count) else {
        return Ok(Vec::new());
    };
    if len == 0 || offset < 0 {
        return Ok(Vec::new());
    }
    let mut bytes = vec![0u8; len];
    let ok = raw(
        "rt_vulkan_copy_from_buffer_raw",
        &[bytes.as_mut_ptr() as i64, byte_count, handle, offset],
    )?;
    Ok(if ok == 0 { Vec::new() } else { bytes })
}

/// `rt_vulkan_read_buffer_bytes(handle: i64, byte_count: i64, offset: i64) -> [u8]`
fn read_buffer_bytes(args: &[Value]) -> Result<Value, CompileError> {
    let handle = arg_i64(args, 0, "rt_vulkan_read_buffer_bytes", 3)?;
    let byte_count = arg_i64(args, 1, "rt_vulkan_read_buffer_bytes", 3)?;
    let offset = arg_i64(args, 2, "rt_vulkan_read_buffer_bytes", 3)?;
    Ok(Value::byte_array(download(handle, byte_count, offset)?))
}

/// `rt_vulkan_readback_u32_array(handle: i64, pixel_count: i64, offset: i64) -> [u32]`
fn readback_u32_array(args: &[Value]) -> Result<Value, CompileError> {
    let handle = arg_i64(args, 0, "rt_vulkan_readback_u32_array", 3)?;
    let pixel_count = arg_i64(args, 1, "rt_vulkan_readback_u32_array", 3)?;
    let offset = arg_i64(args, 2, "rt_vulkan_readback_u32_array", 3)?;
    let Some(byte_count) = pixel_count.checked_mul(4) else {
        return Ok(Value::array(vec![]));
    };
    let words: Vec<Value> = download(handle, byte_count, offset)?
        .chunks_exact(4)
        .map(|c| Value::Int(i64::from(u32::from_le_bytes([c[0], c[1], c[2], c[3]]))))
        .collect();
    Ok(Value::array(words))
}
