#ifndef SIMPLE_VULKAN_RUNTIME_PROVIDER_V1_H
#define SIMPLE_VULKAN_RUNTIME_PROVIDER_V1_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#ifdef _WIN32
#define SPL_VK_EXPORT __declspec(dllexport)
#else
#define SPL_VK_EXPORT __attribute__((visibility("default")))
#endif

/* Provider ABI identity */
SPL_VK_EXPORT int64_t rt_simple_gpu_provider_abi_version(void);
SPL_VK_EXPORT int64_t rt_simple_gpu_provider_backend_bits(void);

/* Availability, initialization, and device management */
SPL_VK_EXPORT int64_t rt_vulkan_provider_is_available(void);
SPL_VK_EXPORT int64_t rt_vulkan_is_available(void);
SPL_VK_EXPORT int32_t rt_vk_provider_available(void);
SPL_VK_EXPORT int64_t rt_vulkan_provider_device_count(void);
SPL_VK_EXPORT int64_t rt_vulkan_device_count(void);
SPL_VK_EXPORT int64_t rt_vulkan_init(void);
SPL_VK_EXPORT int64_t rt_vulkan_shutdown(void);
SPL_VK_EXPORT int64_t rt_vulkan_select_device(int64_t id);
SPL_VK_EXPORT int64_t rt_vulkan_get_device(void);
SPL_VK_EXPORT int64_t rt_vulkan_selected_device_index(void);
SPL_VK_EXPORT const char *rt_vulkan_device_name(int64_t id);
SPL_VK_EXPORT const char *rt_vulkan_selected_device_name(void);
SPL_VK_EXPORT const char *rt_vulkan_device_type(int64_t id);
SPL_VK_EXPORT const char *rt_vulkan_selected_device_type(void);
SPL_VK_EXPORT const char *rt_vulkan_device_driver_identity(int64_t id);
SPL_VK_EXPORT const char *rt_vulkan_selected_device_driver_identity(void);
SPL_VK_EXPORT int64_t rt_vulkan_selected_device_driver_identity_hash(void);
SPL_VK_EXPORT int64_t rt_vulkan_device_memory(int64_t id);
SPL_VK_EXPORT uint32_t rt_vulkan_device_api_version_raw(int64_t id);

/* Selected physical device v1 capability and identity queries */
SPL_VK_EXPORT const char *rt_vulkan_selected_device_identity_v1(int64_t expected_token);
SPL_VK_EXPORT int64_t rt_vulkan_selected_device_core_api_versions_v1(int64_t expected_token);
SPL_VK_EXPORT int64_t rt_vulkan_selected_device_compute_queue_v1(int64_t expected_token);
SPL_VK_EXPORT int64_t rt_vulkan_selected_device_compute_limits_v1(int64_t expected_token, int64_t selector);
SPL_VK_EXPORT int64_t rt_vulkan_selected_device_resource_bounds_v1(int64_t expected_token, int64_t selector);
SPL_VK_EXPORT int64_t rt_vulkan_selected_device_fp32_controls_v1(int64_t expected_token);
SPL_VK_EXPORT int64_t rt_vulkan_device_uuid_identity(void);
SPL_VK_EXPORT int64_t rt_vulkan_supports_external_interop(void);
SPL_VK_EXPORT const char *rt_vulkan_get_last_error(void);

/* Buffer allocation and raw transfers */
SPL_VK_EXPORT int64_t rt_vulkan_alloc_buffer(int64_t size, int64_t usage);
SPL_VK_EXPORT int64_t rt_vulkan_alloc_external_buffer(int64_t size, int64_t usage);
SPL_VK_EXPORT int64_t rt_vulkan_export_buffer_fd(int64_t handle);
SPL_VK_EXPORT int64_t rt_vulkan_free_buffer(int64_t handle);
SPL_VK_EXPORT int64_t rt_vulkan_copy_to_buffer_raw(int64_t handle, int64_t data_ptr, int64_t byte_count, int64_t offset);
SPL_VK_EXPORT int64_t rt_vulkan_copy_from_buffer_raw(int64_t data_ptr, int64_t byte_count, int64_t handle, int64_t offset);
SPL_VK_EXPORT int64_t rt_vulkan_copy_from_buffer_strided_raw(
    int64_t data_ptr, int64_t data_len, int64_t handle,
    int64_t src_offset, int64_t row_bytes, int64_t row_count, int64_t src_stride);
SPL_VK_EXPORT int64_t rt_vulkan_copy_from_buffer_regions_raw(
    int64_t data_ptr, int64_t data_len, int64_t handle,
    int64_t regions_ptr, int64_t regions_len);
SPL_VK_EXPORT int64_t rt_vulkan_copy_buffer(int64_t dst, int64_t src, int64_t size);
SPL_VK_EXPORT int64_t rt_vulkan_readback_u32_raw_checksum(
    int64_t data_ptr, int64_t pixel_count, int64_t handle, int64_t offset);
SPL_VK_EXPORT int64_t rt_vulkan_readback_u32_checksum_only(
    int64_t handle, int64_t pixel_count, int64_t offset);

/* SPIR-V shaders, compute pipelines, and descriptor sets */
SPL_VK_EXPORT int64_t rt_vulkan_compile_spirv_raw(int64_t data_ptr, int64_t byte_count);
SPL_VK_EXPORT int64_t rt_vulkan_compile_glsl(int64_t source_ptr);
SPL_VK_EXPORT int64_t rt_vulkan_destroy_shader(int64_t module);
SPL_VK_EXPORT int64_t rt_vulkan_create_compute_pipeline_raw(
    int64_t shader_module, int64_t entry_ptr, int64_t entry_len, int64_t push_constant_size);
SPL_VK_EXPORT int64_t rt_vulkan_destroy_pipeline(int64_t pipe);
SPL_VK_EXPORT int64_t rt_vulkan_create_descriptor_set(int64_t pipe);
SPL_VK_EXPORT int64_t rt_vulkan_bind_buffer(int64_t descriptor_set, int64_t binding, int64_t buf);
SPL_VK_EXPORT int64_t rt_vulkan_destroy_descriptor_set(int64_t descriptor_set);

/* Command recording, barriers, submission, and fences */
SPL_VK_EXPORT int64_t rt_vulkan_begin_compute(void);
SPL_VK_EXPORT int64_t rt_vulkan_bind_pipeline(int64_t cmd, int64_t pipe);
SPL_VK_EXPORT int64_t rt_vulkan_bind_descriptors(int64_t cmd, int64_t descriptor_set);
SPL_VK_EXPORT int64_t rt_vulkan_push_constants_raw(int64_t cmd, int64_t pipe, int64_t data_ptr, int64_t byte_count);
SPL_VK_EXPORT int64_t rt_vulkan_dispatch(int64_t cmd, int64_t x, int64_t y, int64_t z);
SPL_VK_EXPORT int64_t rt_vulkan_dispatch_nobarrier(int64_t cmd, int64_t x, int64_t y, int64_t z);
SPL_VK_EXPORT int64_t rt_vulkan_cmd_compute_barrier(int64_t cmd);
SPL_VK_EXPORT int64_t rt_vulkan_end_compute(int64_t cmd);
SPL_VK_EXPORT int64_t rt_vulkan_discard_command(int64_t cmd);
SPL_VK_EXPORT int64_t rt_vulkan_fence_submission_supported(void);
SPL_VK_EXPORT int64_t rt_vulkan_accepted_compute_submit_count(void);
SPL_VK_EXPORT int64_t rt_vulkan_submit_and_wait(int64_t cmd);
SPL_VK_EXPORT int64_t rt_vulkan_submit_with_semaphores(int64_t cmd, int64_t wait_sem, int64_t signal_sem);
SPL_VK_EXPORT int64_t rt_vulkan_submit_and_wait_fence(int64_t cmd);
SPL_VK_EXPORT int64_t rt_vulkan_submit_no_wait(int64_t cmd);
SPL_VK_EXPORT int64_t rt_vulkan_wait_fence(int64_t fence, int64_t timeout_ns);
SPL_VK_EXPORT int64_t rt_vulkan_destroy_fence(int64_t fence);
SPL_VK_EXPORT int64_t rt_vulkan_create_external_semaphore(void);
SPL_VK_EXPORT int64_t rt_vulkan_export_semaphore_fd(int64_t sem);
SPL_VK_EXPORT int64_t rt_vulkan_destroy_semaphore(int64_t sem);
SPL_VK_EXPORT int64_t rt_vulkan_wait_idle(void);
SPL_VK_EXPORT int64_t rt_vulkan_dependency_quarantine_lock(void);
SPL_VK_EXPORT int64_t rt_vulkan_dependency_quarantine_unlock(void);

/* Bounded asynchronous compute submission session (v1) */
SPL_VK_EXPORT int64_t rt_vulkan_async_session_supported(void);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_create(int64_t capacity);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_create_with_wait(int64_t capacity, int64_t timeout_ns);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_acquire(int64_t session);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_command(int64_t session, int64_t token);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_submit(int64_t session, int64_t token);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_poll(int64_t session, int64_t token);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_retire(int64_t session, int64_t token);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_receipt(int64_t session, int64_t sequence);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_cancel(int64_t session);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_close(int64_t session);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_capacity(int64_t session);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_in_flight(int64_t session);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_published_sequence(int64_t session);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_recover(int64_t session);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_abandon_device(int64_t session);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_snapshot(int64_t session);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_snapshot_word(int64_t session, int64_t snapshot, int64_t index);
SPL_VK_EXPORT int64_t rt_vulkan_async_session_static_origin_v1(int64_t session, int64_t expected_device_token);

/* Presentation / swapchain surface (required by runtime_dynload surface validation) */
SPL_VK_EXPORT int64_t rt_vulkan_init_headless_present(int64_t w, int64_t h, int64_t vsync);
SPL_VK_EXPORT int64_t rt_vulkan_init_window_present(int64_t w, int64_t h, int64_t vsync);
SPL_VK_EXPORT int64_t rt_vulkan_init_external_window_present(
    int64_t kind, int64_t display, int64_t window, int64_t w, int64_t h, int64_t vsync);
SPL_VK_EXPORT int64_t rt_vulkan_present_buffer(
    int64_t sc, int64_t buffer, int64_t w, int64_t h, int64_t content_revision);
SPL_VK_EXPORT int64_t rt_vulkan_present_buffer_regions_raw(
    int64_t sc, int64_t buffer, int64_t w, int64_t h, int64_t content_revision,
    int64_t rects_ptr, int64_t rects_len);
SPL_VK_EXPORT int64_t rt_vulkan_last_present_copy_bytes(int64_t sc);
SPL_VK_EXPORT int64_t rt_vulkan_last_present_copy_rects(int64_t sc);
SPL_VK_EXPORT int64_t rt_vulkan_destroy_swapchain(int64_t sc);

/* Timestamp query pool extension (provider-owned VkQueryPool ABI) */
SPL_VK_EXPORT int64_t spl_vk_timestamp_queries_supported(void);
SPL_VK_EXPORT int64_t spl_vk_timestamp_valid_bits(void);
SPL_VK_EXPORT int64_t spl_vk_timestamp_period_fs(void);
SPL_VK_EXPORT int64_t spl_vk_create_timestamp_pool(int64_t query_count);
SPL_VK_EXPORT int64_t spl_vk_destroy_timestamp_pool(int64_t pool_handle);
SPL_VK_EXPORT int64_t spl_vk_cmd_reset_timestamp_pool(
    int64_t cmd_handle, int64_t pool_handle, int64_t first_query, int64_t query_count);
SPL_VK_EXPORT int64_t spl_vk_cmd_write_timestamp(
    int64_t cmd_handle, int64_t stage_is_bottom, int64_t pool_handle, int64_t query_index);
SPL_VK_EXPORT int64_t spl_vk_read_timestamp_tick(int64_t pool_handle, int64_t query_index);

#ifdef __cplusplus
}
#endif

#endif /* SIMPLE_VULKAN_RUNTIME_PROVIDER_V1_H */
