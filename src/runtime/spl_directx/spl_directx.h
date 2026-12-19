#ifndef SPL_DIRECTX_H
#define SPL_DIRECTX_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(_WIN32)
#  if defined(SPL_DIRECTX_BUILDING_DLL)
#    define SPL_DX_API __declspec(dllexport)
#  else
#    define SPL_DX_API
#  endif
#else
#  define SPL_DX_API
#endif

#define SPL_DX_SUBMISSION_SUBMITTED    1
#define SPL_DX_SUBMISSION_GPU_FINISHED 2
#define SPL_DX_SUBMISSION_COMPLETED    3
#define SPL_DX_SUBMISSION_RETIRED      4

#define SPL_DX_MAX_KERNEL_SLOTS        64
#define SPL_DX_CBUF_MAX_BYTES          4096
#define SPL_DX_CMD_HEADER_WORDS        8
#define SPL_DX_CMD_SLOT_MASK           0x3Fu
#define SPL_DX_CMD_FLAG_AUX_UAV        0x80000000u
#define SPL_DX_CMD_FLAG_FB_UAV_AUX_SRV 0x40000000u

/* Lifecycle & Adapter Enumeration */
SPL_DX_API int64_t spl_dx_init(void);
SPL_DX_API int64_t spl_dx_is_available(void);
SPL_DX_API int64_t spl_dx_adapter_count(void);
SPL_DX_API int64_t spl_dx_create_device(int64_t adapter_idx);
SPL_DX_API int64_t spl_dx_device_identity(int64_t dev);
SPL_DX_API int64_t spl_dx_destroy_device(int64_t dev);
SPL_DX_API int64_t spl_dx_last_error_into(int64_t buf_ptr, int64_t cap);

/* GPU Buffers (StructuredBuffer / RWStructuredBuffer, stride = 4 bytes) */
SPL_DX_API int64_t spl_dx_alloc_rw_buffer(int64_t dev, int64_t byte_len);
SPL_DX_API int64_t spl_dx_upload_buffer(int64_t dev, int64_t buf, int64_t host_ptr, int64_t byte_len);
SPL_DX_API int64_t spl_dx_upload_buffer_offset(int64_t dev, int64_t buf, int64_t dst_byte_off, int64_t host_ptr, int64_t byte_len);
SPL_DX_API int64_t spl_dx_download_buffer(int64_t dev, int64_t buf, int64_t host_ptr, int64_t byte_len);
SPL_DX_API int64_t spl_dx_download_buffer_region(int64_t dev, int64_t buf, int64_t host_ptr, int64_t src_byte_off, int64_t byte_len);
SPL_DX_API int64_t spl_dx_download_buffer_with_checksum(int64_t dev, int64_t buf, int64_t host_ptr, int64_t byte_len);
SPL_DX_API int64_t spl_dx_download_buffer_region_with_checksum(int64_t dev, int64_t buf, int64_t host_ptr, int64_t src_byte_off, int64_t byte_len);
SPL_DX_API int64_t spl_dx_copy_buffer(int64_t dev, int64_t dst_buf, int64_t src_buf, int64_t byte_len);
SPL_DX_API int64_t spl_dx_free_buffer(int64_t buf);

/* Compute Shader Compilation & Dispatch */
SPL_DX_API int64_t spl_dx_compile_cs(int64_t dev, int64_t hlsl_ptr, int64_t hlsl_len, int64_t entry_ptr, int64_t entry_len);
SPL_DX_API int64_t spl_dx_destroy_cs(int64_t cs);
SPL_DX_API int64_t spl_dx_register_kernel_slot(int64_t dev, int64_t slot_id, int64_t cs);
SPL_DX_API int64_t spl_dx_dispatch_1uav_2srv(int64_t dev, int64_t cs, int64_t uav0_buf, int64_t srv0_buf, int64_t srv1_buf, int64_t cbuf_ptr, int64_t cbuf_len, int64_t pack_gxy);
SPL_DX_API int64_t spl_dx_dispatch_font_packed(int64_t dev, int64_t cs, int64_t atlas_srv_buf, int64_t dst_uav_buf, int64_t params_srv_buf, int64_t gx, int64_t gy);
SPL_DX_API int64_t spl_dx_run_packed_frame(int64_t dev, int64_t fb_buf, int64_t cmds_ptr, int64_t word_count, int64_t aux_scratch_buf);

/* Submission Fence Lifecycle */
SPL_DX_API int64_t spl_dx_begin_batch(int64_t dev);
SPL_DX_API int64_t spl_dx_submit_batch(int64_t dev);
SPL_DX_API int64_t spl_dx_poll_submission(int64_t sub_id);
SPL_DX_API int64_t spl_dx_wait_submission(int64_t sub_id);
SPL_DX_API int64_t spl_dx_retire_submission(int64_t sub_id);

/* Standalone Fences & GPU Timestamp Queries (D3D11_QUERY_EVENT / TIMESTAMP) */
SPL_DX_API int64_t spl_dx_fence_supported(int64_t dev);
SPL_DX_API int64_t spl_dx_create_fence(int64_t dev);
SPL_DX_API int64_t spl_dx_wait_fence(int64_t fence, int64_t timeout_ms);
SPL_DX_API int64_t spl_dx_destroy_fence(int64_t fence);

SPL_DX_API int64_t spl_dx_timestamp_queries_supported(int64_t dev);
SPL_DX_API int64_t spl_dx_create_timestamp_query(int64_t dev);
SPL_DX_API int64_t spl_dx_begin_timestamp_query(int64_t ts_q);
SPL_DX_API int64_t spl_dx_end_timestamp_query(int64_t ts_q);
SPL_DX_API int64_t spl_dx_resolve_timestamp_ns(int64_t ts_q, int64_t out_info_ptr);
SPL_DX_API int64_t spl_dx_destroy_timestamp_query(int64_t ts_q);
SPL_DX_API int64_t spl_dx_scale_timestamp_ns(int64_t t0, int64_t t1, int64_t freq, int64_t disjoint);

/* DXGI HWND Swapchain Presentation */
SPL_DX_API int64_t spl_dx_create_swapchain_hwnd(int64_t dev, int64_t hwnd, int64_t w, int64_t h);
SPL_DX_API int64_t spl_dx_resize_swapchain(int64_t sc, int64_t w, int64_t h);
SPL_DX_API int64_t spl_dx_present_buffer(int64_t sc, int64_t fb_buf, int64_t w, int64_t h, int64_t vsync);
SPL_DX_API int64_t spl_dx_destroy_swapchain(int64_t sc);

#ifdef __cplusplus
}
#endif

#endif /* SPL_DIRECTX_H */
