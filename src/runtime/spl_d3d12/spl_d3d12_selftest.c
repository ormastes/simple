#include "spl_d3d12.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(cond, msg)                                                 \
    do {                                                                 \
        if (!(cond)) {                                                   \
            char err_buf[512];                                           \
            spl_d3d12_last_error_into((int64_t)(uintptr_t)err_buf, sizeof(err_buf)); \
            fprintf(stderr, "FAIL [%s:%d]: %s (last_error='%s')\n",      \
                    __FILE__, __LINE__, msg, err_buf);                   \
            return 1;                                                    \
        }                                                                \
    } while (0)

typedef struct DrawParamsCbuf {
    uint32_t canvas_width;
    uint32_t canvas_height;
    uint32_t stride;
    uint32_t rect_x;
    uint32_t rect_y;
    uint32_t rect_width;
    uint32_t rect_height;
    uint32_t pixel_value;
} DrawParamsCbuf;

static const char *kFillRectHlsl =
    "RWStructuredBuffer<uint> output : register(u0);\n"
    "cbuffer DrawParams : register(b0) {\n"
    "    uint canvas_width; uint canvas_height; uint stride; uint rect_x;\n"
    "    uint rect_y; uint rect_width; uint rect_height; uint pixel_value;\n"
    "};\n"
    "[numthreads(16, 16, 1)]\n"
    "void processing_fill_rect_u32(uint3 tid : SV_DispatchThreadID) {\n"
    "    uint px = tid.x; uint py = tid.y;\n"
    "    if (px >= canvas_width || py >= canvas_height) return;\n"
    "    bool inside = px >= rect_x && px < rect_x + rect_width &&\n"
    "                  py >= rect_y && py < rect_y + rect_height;\n"
    "    output[py * stride + px] = inside ? pixel_value : 0u;\n"
    "}\n";

int main(void) {
    int64_t dbg_ok;
    int64_t avail;
    int64_t count;
    int64_t dev;
    int64_t id;
    char dev_name[256];
    int64_t src_buf, dst_buf;
    uint32_t up_words[8] = {10u, 20u, 30u, 40u, 50u, 60u, 70u, 80u};
    uint32_t dl_words[8];
    int64_t checksum;
    int64_t fence;
    int64_t ts_q;
    int64_t ts_info[4] = {0, 0, 0, 0};
    int64_t ts_ns;
    int64_t sub_id;
    int64_t cs;
    uint32_t rb_pixels[48];
    DrawParamsCbuf cbuf;
    uint32_t px, py;
    int mismatches = 0;

    printf("[d3d12-selftest] spl_d3d12_enable_debug_layer...\n");
    dbg_ok = spl_d3d12_enable_debug_layer();
    printf("[d3d12-selftest] debug_layer=%lld\n", (long long)dbg_ok);

    CHECK(spl_d3d12_init() == 1, "spl_d3d12_init failed");
    avail = spl_d3d12_is_available();
    count = spl_d3d12_adapter_count();
    printf("[d3d12-selftest] available=%lld adapter_count=%lld\n", (long long)avail, (long long)count);
    CHECK(avail == 1 && count > 0, "no hardware D3D12 adapter found");

    dev = spl_d3d12_create_device(0);
    CHECK(dev > 0, "spl_d3d12_create_device(0) failed");
    id = spl_d3d12_device_identity(dev);
    CHECK(id > 0, "spl_d3d12_device_identity must be > 0");
    memset(dev_name, 0, sizeof(dev_name));
    spl_d3d12_device_name_into(dev, (int64_t)(uintptr_t)dev_name, sizeof(dev_name));
    printf("[d3d12-selftest] dev=%lld identity=0x%016llx name='%s'\n",
           (long long)dev, (unsigned long long)id, dev_name);

    /* Fail-closed checks */
    CHECK(spl_d3d12_wait_fence(0, 0) == -1, "wait_fence(0) must return -1");
    CHECK(spl_d3d12_wait_fence(-1, 50) == -1, "wait_fence(-1) must return -1");
    CHECK(spl_d3d12_destroy_fence(0) == 0, "destroy_fence(0) must return 0");
    CHECK(spl_d3d12_resolve_timestamp_ns(0, 0) == -1, "resolve_timestamp_ns(0) must return -1");
    CHECK(spl_d3d12_scale_timestamp_ns(1000, 20200, 19200000, 0) == 1000000, "scale 1ms failed");
    CHECK(spl_d3d12_scale_timestamp_ns(1000, 20200, 19200000, 1) == 0, "scale disjoint failed");

    /* Buffer upload / copy / download + checksum */
    src_buf = spl_d3d12_alloc_rw_buffer(dev, sizeof(up_words));
    dst_buf = spl_d3d12_alloc_rw_buffer(dev, sizeof(up_words));
    CHECK(src_buf > 0 && dst_buf > 0, "alloc_rw_buffer failed");
    CHECK(spl_d3d12_upload_buffer(dev, src_buf, (int64_t)(uintptr_t)up_words, sizeof(up_words)) == 1,
          "upload_buffer failed");
    CHECK(spl_d3d12_copy_buffer(dev, src_buf, src_buf, sizeof(up_words)) == 0,
          "self-copy must fail closed");
    CHECK(spl_d3d12_copy_buffer(dev, dst_buf, src_buf, sizeof(up_words)) == 1,
          "copy_buffer failed");
    memset(dl_words, 0, sizeof(dl_words));
    checksum = spl_d3d12_download_buffer_with_checksum(dev, dst_buf, (int64_t)(uintptr_t)dl_words, sizeof(dl_words));
    CHECK(checksum == 360, "download checksum mismatch (expected 360)");
    CHECK(memcmp(up_words, dl_words, sizeof(up_words)) == 0, "downloaded buffer data mismatch");
    CHECK(spl_d3d12_free_buffer(src_buf) == 1, "free src_buf failed");
    CHECK(spl_d3d12_free_buffer(dst_buf) == 1, "free dst_buf failed");
    printf("[d3d12-selftest] buffer upload/copy/download/checksum PASSED\n");

    /* Standalone ID3D12Fence */
    CHECK(spl_d3d12_fence_supported(dev) == 1, "fence_supported must return 1");
    fence = spl_d3d12_create_fence(dev);
    CHECK(fence > 0, "create_fence failed");
    CHECK(spl_d3d12_wait_fence(fence, 5000) == 1, "wait_fence must return 1");
    CHECK(spl_d3d12_destroy_fence(fence) == 1, "destroy_fence failed");
    CHECK(spl_d3d12_wait_fence(fence, 0) == -1, "post-destroy wait_fence must return -1");
    printf("[d3d12-selftest] ID3D12Fence create/wait/destroy PASSED\n");

    /* Hardware GPU Timestamp Query */
    CHECK(spl_d3d12_timestamp_queries_supported(dev) == 1, "timestamp_queries_supported must return 1");
    ts_q = spl_d3d12_create_timestamp_query(dev);
    CHECK(ts_q > 0, "create_timestamp_query failed");
    CHECK(spl_d3d12_begin_timestamp_query(ts_q) == 1, "begin_timestamp_query failed");
    CHECK(spl_d3d12_end_timestamp_query(ts_q) == 1, "end_timestamp_query failed");
    ts_ns = spl_d3d12_resolve_timestamp_ns(ts_q, (int64_t)(uintptr_t)ts_info);
    CHECK(ts_ns >= 0 && ts_info[2] > 0, "resolve_timestamp_ns failed");
    CHECK(spl_d3d12_destroy_timestamp_query(ts_q) == 1, "destroy_timestamp_query failed");
    printf("[d3d12-selftest] GPU timestamps: t0=%lld t1=%lld freq=%lld Hz elapsed=%lld ns PASSED\n",
           (long long)ts_info[0], (long long)ts_info[1], (long long)ts_info[2], (long long)ts_ns);

    /* Submission lifecycle */
    CHECK(spl_d3d12_begin_batch(dev) == 1, "begin_batch failed");
    sub_id = spl_d3d12_submit_batch(dev);
    CHECK(sub_id > 0, "submit_batch failed");
    CHECK(spl_d3d12_wait_submission(sub_id) == SPL_D3D12_SUBMISSION_COMPLETED, "wait_submission failed");
    CHECK(spl_d3d12_retire_submission(sub_id) == SPL_D3D12_SUBMISSION_RETIRED, "retire_submission failed");
    CHECK(spl_d3d12_poll_submission(sub_id) == SPL_D3D12_SUBMISSION_RETIRED, "retired submission poll failed");
    CHECK(spl_d3d12_wait_submission(sub_id) == SPL_D3D12_SUBMISSION_RETIRED, "retired submission wait failed");
    CHECK(spl_d3d12_retire_submission(sub_id) == SPL_D3D12_SUBMISSION_RETIRED, "repeated retire failed");
    printf("[d3d12-selftest] submission lifecycle PASSED\n");

    /* Compute PSO + Dispatch (u0 RWStructuredBuffer<uint> + b0 DrawParams) */
    cs = spl_d3d12_compile_cs(dev, (int64_t)(uintptr_t)kFillRectHlsl, (int64_t)strlen(kFillRectHlsl),
                              (int64_t)(uintptr_t)"processing_fill_rect_u32", 24);
    CHECK(cs > 0, "compile_cs failed");
    dst_buf = spl_d3d12_alloc_rw_buffer(dev, sizeof(rb_pixels));
    CHECK(dst_buf > 0, "alloc compute uav buffer failed");
    cbuf.canvas_width = 8;
    cbuf.canvas_height = 6;
    cbuf.stride = 8;
    cbuf.rect_x = 2;
    cbuf.rect_y = 1;
    cbuf.rect_width = 3;
    cbuf.rect_height = 4;
    cbuf.pixel_value = 0xAABBCCDDu;
    CHECK(spl_d3d12_dispatch_uav_cbv(dev, cs, dst_buf, (int64_t)(uintptr_t)&cbuf, sizeof(cbuf), 1, 1, 1) == 1,
          "dispatch_uav_cbv failed");
    sub_id = spl_d3d12_submit_compute_uav_cbv(dev, cs, dst_buf, (int64_t)(uintptr_t)&cbuf, sizeof(cbuf), 1, 1, 1);
    CHECK(sub_id > 0, "submit_compute_uav_cbv failed");
    CHECK(spl_d3d12_destroy_device(dev) == 0, "live compute ticket must pin device");
    CHECK(spl_d3d12_begin_batch(dev) == 0, "live compute ticket must block batch");
    CHECK(spl_d3d12_wait_submission(sub_id) == SPL_D3D12_SUBMISSION_COMPLETED, "compute ticket wait failed");
    CHECK(spl_d3d12_retire_submission(sub_id) == SPL_D3D12_SUBMISSION_RETIRED, "compute ticket retire failed");
    memset(rb_pixels, 0x55, sizeof(rb_pixels));
    CHECK(spl_d3d12_download_buffer(dev, dst_buf, (int64_t)(uintptr_t)rb_pixels, sizeof(rb_pixels)) == 1,
          "compute readback failed");
    for (py = 0; py < 6; py++) {
        for (px = 0; px < 8; px++) {
            uint32_t expected = (px >= 2 && px < 5 && py >= 1 && py < 5) ? 0xAABBCCDDu : 0u;
            if (rb_pixels[py * 8 + px] != expected) mismatches++;
        }
    }
    CHECK(mismatches == 0, "compute shader readback mismatch vs CPU oracle");
    CHECK(spl_d3d12_free_buffer(dst_buf) == 1, "free compute buffer failed");
    CHECK(spl_d3d12_destroy_cs(cs) == 1, "destroy_cs failed");
    printf("[d3d12-selftest] compute PSO u0+b0 dispatch & readback (mismatch=0) PASSED\n");

    CHECK(spl_d3d12_debug_error_count(dev) == 0, "D3D12 debug layer reported errors");
    CHECK(spl_d3d12_destroy_device(dev) == 1, "destroy_device failed");
    printf("[d3d12-selftest] ALL CHECKS PASSED\n");
    return 0;
}
