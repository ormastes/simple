#ifndef SPL_D3D12_H
#define SPL_D3D12_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(_WIN32)
#  if defined(SPL_D3D12_BUILDING_DLL)
#    define SPL_D3D12_API __declspec(dllexport)
#  else
#    define SPL_D3D12_API
#  endif
#else
#  define SPL_D3D12_API
#endif

#define SPL_D3D12_SUBMISSION_SUBMITTED    1
#define SPL_D3D12_SUBMISSION_GPU_FINISHED 2
#define SPL_D3D12_SUBMISSION_COMPLETED    3
#define SPL_D3D12_SUBMISSION_RETIRED      4
#define SPL_D3D12_SUBMISSION_DEVICE_LOST  5
#define SPL_D3D12_SUBMISSION_UNKNOWN      6

#define SPL_D3D12_CBUF_MAX_BYTES          4096

/* Lifecycle & Hardware Adapter Enumeration */
SPL_D3D12_API int64_t spl_d3d12_init(void);
SPL_D3D12_API int64_t spl_d3d12_is_available(void);
SPL_D3D12_API int64_t spl_d3d12_adapter_count(void);
SPL_D3D12_API int64_t spl_d3d12_enable_debug_layer(void);
SPL_D3D12_API int64_t spl_d3d12_debug_layer_enabled(void);
SPL_D3D12_API int64_t spl_d3d12_create_device(int64_t adapter_idx);
SPL_D3D12_API int64_t spl_d3d12_device_identity(int64_t dev);
SPL_D3D12_API int64_t spl_d3d12_device_name_into(int64_t dev, int64_t buf_ptr, int64_t cap);
SPL_D3D12_API int64_t spl_d3d12_debug_error_count(int64_t dev);
SPL_D3D12_API int64_t spl_d3d12_destroy_device(int64_t dev);
SPL_D3D12_API int64_t spl_d3d12_last_error_into(int64_t buf_ptr, int64_t cap);

/* GPU Buffers (Default UAV + Upload/Readback Staging) */
SPL_D3D12_API int64_t spl_d3d12_alloc_rw_buffer(int64_t dev, int64_t byte_len);
SPL_D3D12_API int64_t spl_d3d12_upload_buffer(int64_t dev, int64_t buf, int64_t host_ptr, int64_t byte_len);
SPL_D3D12_API int64_t spl_d3d12_download_buffer(int64_t dev, int64_t buf, int64_t host_ptr, int64_t byte_len);
SPL_D3D12_API int64_t spl_d3d12_download_buffer_with_checksum(int64_t dev, int64_t buf, int64_t host_ptr, int64_t byte_len);
SPL_D3D12_API int64_t spl_d3d12_copy_buffer(int64_t dev, int64_t dst_buf, int64_t src_buf, int64_t byte_len);
SPL_D3D12_API int64_t spl_d3d12_free_buffer(int64_t buf);

/* Compute Pipeline Compilation (DXIL/DXBC bytecode or HLSL) & Dispatch (u0 UAV + b0 CBV) */
SPL_D3D12_API int64_t spl_d3d12_compile_cs(int64_t dev, int64_t code_ptr, int64_t code_len, int64_t entry_ptr, int64_t entry_len);
SPL_D3D12_API int64_t spl_d3d12_destroy_cs(int64_t cs);
SPL_D3D12_API int64_t spl_d3d12_dispatch_uav_cbv(int64_t dev, int64_t cs, int64_t uav0_buf, int64_t cbuf_ptr, int64_t cbuf_len, int64_t gx, int64_t gy, int64_t gz);
/* Returns a positive ticket once submitted, including after a queue signal error.
 * One compute ticket per device blocks recording and destruction until retirement.
 * Poll/wait/retire may retry signaling for an UNKNOWN compute ticket. */
SPL_D3D12_API int64_t spl_d3d12_submit_compute_uav_cbv(int64_t dev, int64_t cs, int64_t uav0_buf, int64_t cbuf_ptr, int64_t cbuf_len, int64_t gx, int64_t gy, int64_t gz);

/* Submission Fence Lifecycle */
SPL_D3D12_API int64_t spl_d3d12_begin_batch(int64_t dev);
SPL_D3D12_API int64_t spl_d3d12_submit_batch(int64_t dev);
SPL_D3D12_API int64_t spl_d3d12_poll_submission(int64_t sub_id);
SPL_D3D12_API int64_t spl_d3d12_wait_submission(int64_t sub_id);
/* Returns SUBMITTED or UNKNOWN while completion is unproven, leaving the ticket live. */
SPL_D3D12_API int64_t spl_d3d12_retire_submission(int64_t sub_id);

/* Standalone Fences (ID3D12Fence + Win32 Event HANDLE) */
SPL_D3D12_API int64_t spl_d3d12_fence_supported(int64_t dev);
SPL_D3D12_API int64_t spl_d3d12_create_fence(int64_t dev);
SPL_D3D12_API int64_t spl_d3d12_wait_fence(int64_t fence, int64_t timeout_ms);
SPL_D3D12_API int64_t spl_d3d12_destroy_fence(int64_t fence);

/* Hardware GPU Timestamp Queries (ID3D12QueryHeap TIMESTAMP + GetTimestampFrequency) */
SPL_D3D12_API int64_t spl_d3d12_timestamp_queries_supported(int64_t dev);
SPL_D3D12_API int64_t spl_d3d12_create_timestamp_query(int64_t dev);
SPL_D3D12_API int64_t spl_d3d12_begin_timestamp_query(int64_t ts_q);
SPL_D3D12_API int64_t spl_d3d12_end_timestamp_query(int64_t ts_q);
SPL_D3D12_API int64_t spl_d3d12_resolve_timestamp_ns(int64_t ts_q, int64_t out_info_ptr);
SPL_D3D12_API int64_t spl_d3d12_destroy_timestamp_query(int64_t ts_q);
SPL_D3D12_API int64_t spl_d3d12_scale_timestamp_ns(int64_t t0, int64_t t1, int64_t freq, int64_t disjoint);

#ifdef __cplusplus
}
#endif

#endif /* SPL_D3D12_H */
