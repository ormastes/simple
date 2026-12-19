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
SPL_DX_API int64_t spl_dx_present_buffer_dirty(int64_t sc, int64_t fb_buf, int64_t w, int64_t h, int64_t vsync, int64_t dirty_rects_ptr, int64_t dirty_count);
SPL_DX_API int64_t spl_dx_destroy_swapchain(int64_t sc);

/* Metadata, Synchronization, Generic Compute & Region Readback */
SPL_DX_API int64_t spl_dx_device_name_into(int64_t dev, int64_t buf_ptr, int64_t cap);
SPL_DX_API int64_t spl_dx_driver_identity_into(int64_t dev, int64_t buf_ptr, int64_t cap);
SPL_DX_API int64_t spl_dx_device_memory_bytes(int64_t dev);
SPL_DX_API int64_t spl_dx_device_feature_level(int64_t dev);
SPL_DX_API int64_t spl_dx_wait_idle(int64_t dev);
SPL_DX_API int64_t spl_dx_wait_fence_ns(int64_t fence, int64_t timeout_ns);
SPL_DX_API int64_t spl_dx_alloc_raw_buffer(int64_t dev, int64_t byte_len);
SPL_DX_API int64_t spl_dx_load_cs_dxbc(int64_t dev, int64_t dxbc_ptr, int64_t dxbc_len);
SPL_DX_API int64_t spl_dx_dispatch_compute(int64_t dev, int64_t cs, int64_t uav_ptr, int64_t uav_count, int64_t srv_ptr, int64_t srv_count, int64_t cbuf_ptr, int64_t cbuf_bytes, int64_t gx, int64_t gy, int64_t gz);
SPL_DX_API int64_t spl_dx_dispatch_compute_desc(int64_t dev, int64_t cs, int64_t desc_ptr);
SPL_DX_API int64_t spl_dx_uav_barrier(int64_t dev);
SPL_DX_API int64_t spl_dx_reset_frame_ring(int64_t dev);
SPL_DX_API int64_t spl_dx_download_region_u32(int64_t dev, int64_t buf, int64_t dst_ptr, int64_t buf_width_px, int64_t x, int64_t y, int64_t w, int64_t h);

/* Shared-Device 3D Graphics C ABI (spl_dx3d_*) */
#define SPL_DX3D_BIND_VB  1
#define SPL_DX3D_BIND_IB  2
#define SPL_DX3D_BIND_CB  4
#define SPL_DX3D_BIND_SRV 8
#define SPL_DX3D_BIND_UAV 16
#define SPL_DX3D_BIND_RTV 32
#define SPL_DX3D_BIND_DSV 64

#define SPL_DX3D_FMT_RGBA8_UNORM      0
#define SPL_DX3D_FMT_BGRA8_UNORM      1
#define SPL_DX3D_FMT_RGBA16_FLOAT     2
#define SPL_DX3D_FMT_R32_FLOAT        3
#define SPL_DX3D_FMT_D24_UNORM_S8_UINT 4
#define SPL_DX3D_FMT_D32_FLOAT        5
#define SPL_DX3D_FMT_R8_UNORM         6

#define SPL_DX3D_LAYOUT_NONE                0
#define SPL_DX3D_LAYOUT_POS3                1
#define SPL_DX3D_LAYOUT_POS3_COLOR4         2
#define SPL_DX3D_LAYOUT_POS3_NORM3_UV2      3
#define SPL_DX3D_LAYOUT_POS3_NORM3_UV2_TAN4 4
#define SPL_DX3D_LAYOUT_POS3_NORM3_UV2_INST 5

#define SPL_DX3D_CULL_NONE  0
#define SPL_DX3D_CULL_BACK  1
#define SPL_DX3D_CULL_FRONT 2

#define SPL_DX3D_DEPTH_OFF                0
#define SPL_DX3D_DEPTH_LESS_WRITE         1
#define SPL_DX3D_DEPTH_LESSEQUAL_NOWRITE  2
#define SPL_DX3D_DEPTH_LESSEQUAL_WRITE    3
#define SPL_DX3D_DEPTH_ALWAYS_NOWRITE     4

#define SPL_DX3D_BLEND_OPAQUE   0
#define SPL_DX3D_BLEND_ALPHA    1
#define SPL_DX3D_BLEND_ADDITIVE 2

#define SPL_DX3D_TOPO_TRIANGLE_LIST  0
#define SPL_DX3D_TOPO_TRIANGLE_STRIP 1
#define SPL_DX3D_TOPO_LINE_LIST      2
#define SPL_DX3D_TOPO_POINT_LIST     3

#define SPL_DX3D_OP_BEGIN_PASS             1u
#define SPL_DX3D_OP_END_PASS               2u
#define SPL_DX3D_OP_SET_VIEWPORT           3u
#define SPL_DX3D_OP_SET_SCISSOR            4u
#define SPL_DX3D_OP_SET_PIPELINE           5u
#define SPL_DX3D_OP_BIND_VB                6u
#define SPL_DX3D_OP_BIND_IB                7u
#define SPL_DX3D_OP_BIND_CB                8u
#define SPL_DX3D_OP_BIND_SRV               9u
#define SPL_DX3D_OP_BIND_SAMPLER           10u
#define SPL_DX3D_OP_DRAW                   11u
#define SPL_DX3D_OP_DRAW_INDEXED           12u
#define SPL_DX3D_OP_DRAW_INDEXED_INSTANCED 13u
#define SPL_DX3D_OP_DISPATCH_CS            14u

SPL_DX_API int64_t spl_dx3d_create_buffer(int64_t dev, int64_t byte_len, int64_t bind_flags, int64_t init_ptr);
SPL_DX_API int64_t spl_dx3d_upload_buffer(int64_t dev, int64_t buf, int64_t byte_off, int64_t data_ptr, int64_t byte_len);
SPL_DX_API int64_t spl_dx3d_destroy_buffer(int64_t buf);
SPL_DX_API int64_t spl_dx3d_create_texture2d(int64_t dev, int64_t w, int64_t h, int64_t fmt, int64_t bind_flags, int64_t mip_levels, int64_t init_ptr);
SPL_DX_API int64_t spl_dx3d_create_cubemap(int64_t dev, int64_t size, int64_t fmt, int64_t bind_flags);
SPL_DX_API int64_t spl_dx3d_destroy_texture(int64_t tex);
SPL_DX_API int64_t spl_dx3d_create_sampler(int64_t dev, int64_t filter_mode, int64_t address_mode, int64_t cmp_mode);
SPL_DX_API int64_t spl_dx3d_destroy_sampler(int64_t samp);
SPL_DX_API int64_t spl_dx3d_compile_vs_ps(int64_t dev, int64_t vs_ptr, int64_t vs_len, int64_t vs_entry_ptr, int64_t vs_entry_len, int64_t ps_ptr, int64_t ps_len, int64_t ps_entry_ptr, int64_t ps_entry_len);
SPL_DX_API int64_t spl_dx3d_compile_vs_ps_desc(int64_t dev, int64_t desc_ptr);
SPL_DX_API int64_t spl_dx3d_destroy_shader_pair(int64_t sp);
SPL_DX_API int64_t spl_dx3d_create_pipeline(int64_t dev, int64_t shader_pair, int64_t vertex_layout_id, int64_t cull_mode, int64_t depth_mode, int64_t blend_mode, int64_t topology);
SPL_DX_API int64_t spl_dx3d_destroy_pipeline(int64_t pipe);
SPL_DX_API int64_t spl_dx3d_create_render_target(int64_t dev, int64_t color_tex, int64_t depth_tex);
SPL_DX_API int64_t spl_dx3d_destroy_render_target(int64_t rt);
SPL_DX_API int64_t spl_dx3d_execute_command_stream(int64_t dev, int64_t cmds_ptr, int64_t word_count);
SPL_DX_API int64_t spl_dx3d_readback_texture(int64_t dev, int64_t tex, int64_t dst_ptr, int64_t dst_bytes);
SPL_DX_API int64_t spl_dx3d_present_texture(int64_t sc, int64_t tex, int64_t vsync);

/* SimpleGpuProviderAbiV1 Provider Contract */
struct SimpleGpuProviderAbiV1;
SPL_DX_API const struct SimpleGpuProviderAbiV1 *simple_gpu_provider_v1_entry(void);
SPL_DX_API const struct SimpleGpuProviderAbiV1 *simple_gpu_provider_query_v1(void);
SPL_DX_API int64_t rt_simple_gpu_provider_abi_version(void);
SPL_DX_API int64_t rt_simple_gpu_provider_backend_bits(void);

#ifdef __cplusplus
}
#endif

#endif /* SPL_DIRECTX_H */
