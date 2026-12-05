//! Vulkan Graphics SFFI runtime — thin dispatcher that pulls in submodules.
//!
//! See submodules for implementation. Public C symbols (`rt_vulkan_*`) are
//! defined in the submodules and exported directly via `#[no_mangle]`.

#[path = "vulkan_graphics_runtime_core.rs"]
mod vulkan_graphics_runtime_core;

#[path = "vulkan_graphics_runtime_device.rs"]
mod vulkan_graphics_runtime_device;

#[path = "vulkan_graphics_runtime_buffer.rs"]
mod vulkan_graphics_runtime_buffer;

#[path = "vulkan_graphics_runtime_shader.rs"]
mod vulkan_graphics_runtime_shader;

#[path = "vulkan_graphics_runtime_compute.rs"]
mod vulkan_graphics_runtime_compute;

#[path = "vulkan_graphics_runtime_sync.rs"]
mod vulkan_graphics_runtime_sync;

#[path = "vulkan_graphics_runtime_graphics.rs"]
mod vulkan_graphics_runtime_graphics;

#[path = "vulkan_graphics_runtime_swapchain.rs"]
mod vulkan_graphics_runtime_swapchain;

#[path = "vulkan_graphics_runtime_render.rs"]
mod vulkan_graphics_runtime_render;

#[path = "vulkan_graphics_runtime_async.rs"]
mod vulkan_graphics_runtime_async;

pub use vulkan_graphics_runtime_buffer::{
    rt_vulkan_copy_from_buffer_array, rt_vulkan_copy_from_buffer_regions, rt_vulkan_copy_from_buffer_strided,
    rt_vulkan_copy_to_buffer_array,
};
pub use vulkan_graphics_runtime_compute::rt_vulkan_push_constants_array;
pub use vulkan_graphics_runtime_core::{ensure_linux_nvidia_icd_env, ensure_macos_moltenvk_icd_env};
#[cfg(feature = "vulkan")]
pub(crate) use vulkan_graphics_runtime_device::selected_vulkan_device_uuid_and_interop;
pub use vulkan_graphics_runtime_shader::rt_vulkan_compile_spirv_array;
pub use vulkan_graphics_runtime_swapchain::rt_vulkan_present_buffer_regions;
