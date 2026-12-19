#ifndef _CRT_SECURE_NO_WARNINGS
#define _CRT_SECURE_NO_WARNINGS
#endif

#define WIN32_LEAN_AND_MEAN
#include <windows.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "spl_directx.h"

#define CHECK(cond, msg)                                                       \
    do {                                                                       \
        if (!(cond)) {                                                         \
            char err_buf[512];                                                 \
            err_buf[0] = '\0';                                                 \
            spl_dx_last_error_into((int64_t)(uintptr_t)err_buf, sizeof(err_buf)); \
            fprintf(stderr, "FAIL [%s:%d]: %s (last_err='%s')\n",              \
                    __FILE__, __LINE__, (msg), err_buf);                       \
            return 1;                                                          \
        }                                                                      \
    } while (0)

static const char g_cs_add2[] =
    "cbuffer Params : register(b0) {\n"
    "    uint add_const;\n"
    "    uint count;\n"
    "    uint pad0;\n"
    "    uint pad1;\n"
    "};\n"
    "RWStructuredBuffer<uint> out_buf : register(u0);\n"
    "StructuredBuffer<uint> in0 : register(t0);\n"
    "StructuredBuffer<uint> in1 : register(t1);\n"
    "[numthreads(64, 1, 1)]\n"
    "void cs_add2(uint3 tid : SV_DispatchThreadID) {\n"
    "    if (tid.x < count) {\n"
    "        out_buf[tid.x] = in0[tid.x] + in1[tid.x] + add_const;\n"
    "    }\n"
    "}\n";

static const char g_cs_font_packed[] =
    "cbuffer FontCB : register(b0) {\n"
    "    uint num_groups_x;\n"
    "    uint p1;\n"
    "    uint p2;\n"
    "    uint p3;\n"
    "};\n"
    "RWStructuredBuffer<uint> dst_buf : register(u0);\n"
    "StructuredBuffer<uint> atlas_buf : register(t0);\n"
    "StructuredBuffer<uint> params_buf : register(t1);\n"
    "[numthreads(1, 1, 1)]\n"
    "void cs_font(uint3 gid : SV_GroupID) {\n"
    "    uint idx = gid.y * num_groups_x + gid.x;\n"
    "    dst_buf[idx] = atlas_buf[idx] ^ params_buf[idx] ^ (num_groups_x << 16);\n"
    "}\n";

static const char g_cs_scale[] =
    "cbuffer ScaleCB : register(b0) {\n"
    "    uint mul_val;\n"
    "    uint add_val;\n"
    "    uint count;\n"
    "    uint pad;\n"
    "};\n"
    "RWStructuredBuffer<uint> out_buf : register(u0);\n"
    "StructuredBuffer<uint> in_buf : register(t0);\n"
    "[numthreads(64, 1, 1)]\n"
    "void cs_scale(uint3 tid : SV_DispatchThreadID) {\n"
    "    if (tid.x < count) {\n"
    "        out_buf[tid.x] = in_buf[tid.x] * mul_val + add_val;\n"
    "    }\n"
    "}\n";

static const char g_cs_fill_argb[] =
    "cbuffer FillCB : register(b0) {\n"
    "    uint width;\n"
    "    uint height;\n"
    "    uint color;\n"
    "    uint pad;\n"
    "};\n"
    "RWStructuredBuffer<uint> fb : register(u0);\n"
    "[numthreads(8, 8, 1)]\n"
    "void cs_fill(uint3 tid : SV_DispatchThreadID) {\n"
    "    if (tid.x < width && tid.y < height) {\n"
    "        fb[tid.y * width + tid.x] = color ^ (tid.x + tid.y);\n"
    "    }\n"
    "}\n";

static const char g_cs_clear_4k[] =
    "cbuffer ClearCB : register(b0) {\n"
    "    uint color;\n"
    "    uint count;\n"
    "    uint stride_x;\n"
    "    uint pad;\n"
    "};\n"
    "RWStructuredBuffer<uint> fb : register(u0);\n"
    "[numthreads(256, 1, 1)]\n"
    "void cs_clear_4k(uint3 tid : SV_DispatchThreadID) {\n"
    "    uint idx = tid.y * stride_x + tid.x;\n"
    "    if (idx < count) {\n"
    "        fb[idx] = color;\n"
    "    }\n"
    "}\n";

typedef ATOM(WINAPI *PFN_RegisterClassExW)(const WNDCLASSEXW *);
typedef HWND(WINAPI *PFN_CreateWindowExW)(DWORD, LPCWSTR, LPCWSTR, DWORD, int, int, int, int,
                                          HWND, HMENU, HINSTANCE, LPVOID);
typedef BOOL(WINAPI *PFN_DestroyWindow)(HWND);
typedef LRESULT(WINAPI *PFN_DefWindowProcW)(HWND, UINT, WPARAM, LPARAM);

int main(void) {
    int64_t avail, count, dev, dev_id;
    int64_t buf_a, buf_b, buf_out, buf_copy;
    int64_t cs_add, cs_add_cached, cs_font, cs_scale, cs_fill;
    uint32_t host_a[256], host_b[256], host_out[256], host_region[16];
    char err_buf[512];
    int64_t err_len;
    int i;

    printf("[selftest] spl_dx_init...\n");
    CHECK(spl_dx_init() == 1, "spl_dx_init should succeed");
    avail = spl_dx_is_available();
    count = spl_dx_adapter_count();
    printf("[selftest] available=%lld adapter_count=%lld\n",
           (long long)avail, (long long)count);
    CHECK(avail == 1, "expected at least one hardware D3D11 adapter");
    CHECK(count >= 1, "expected adapter_count >= 1");

    /* Invalid adapter should fail and populate last error */
    CHECK(spl_dx_create_device(-1) == 0, "create_device(-1) must fail");
    CHECK(spl_dx_create_device(count + 10) == 0, "create_device(out of range) must fail");
    err_len = spl_dx_last_error_into((int64_t)(uintptr_t)err_buf, sizeof(err_buf));
    CHECK(err_len > 0, "last_error_into should report error after invalid adapter");

    dev = spl_dx_create_device(0);
    CHECK(dev > 0, "spl_dx_create_device(0) must succeed");
    dev_id = spl_dx_device_identity(dev);
    printf("[selftest] dev=%lld identity=0x%016llx\n",
           (long long)dev, (unsigned long long)dev_id);
    CHECK(dev_id > 0, "device_identity must be positive non-WARP hash");

    /* Buffer alloc, upload, offset upload, copy, download, region download */
    buf_a = spl_dx_alloc_rw_buffer(dev, sizeof(host_a));
    buf_b = spl_dx_alloc_rw_buffer(dev, sizeof(host_b));
    buf_out = spl_dx_alloc_rw_buffer(dev, sizeof(host_out));
    buf_copy = spl_dx_alloc_rw_buffer(dev, sizeof(host_out));
    CHECK(buf_a > 0 && buf_b > 0 && buf_out > 0 && buf_copy > 0, "alloc_rw_buffer failed");

    for (i = 0; i < 256; i++) {
        host_a[i] = (uint32_t)(i * 3 + 10);
        host_b[i] = (uint32_t)(i * 7 + 5);
        host_out[i] = 0;
    }

    CHECK(spl_dx_upload_buffer(dev, buf_a, (int64_t)(uintptr_t)host_a, sizeof(host_a)) == 1,
          "upload_buffer(a) failed");
    CHECK(spl_dx_upload_buffer(dev, buf_b, (int64_t)(uintptr_t)host_b, sizeof(host_b)) == 1,
          "upload_buffer(b) failed");

    /* Partial offset upload check */
    {
        uint32_t patch[4] = { 1000u, 2000u, 3000u, 4000u };
        CHECK(spl_dx_upload_buffer_offset(dev, buf_a, 16 * sizeof(uint32_t),
                                          (int64_t)(uintptr_t)patch, sizeof(patch)) == 1,
              "upload_buffer_offset failed");
        for (i = 0; i < 4; i++) host_a[16 + i] = patch[i];
    }

    /* Compile CS + check bytecode cache hit */
    cs_add = spl_dx_compile_cs(dev, (int64_t)(uintptr_t)g_cs_add2, (int64_t)(sizeof(g_cs_add2) - 1),
                               (int64_t)(uintptr_t)"cs_add2", 7);
    CHECK(cs_add > 0, "compile_cs(cs_add2) failed");
    cs_add_cached = spl_dx_compile_cs(dev, (int64_t)(uintptr_t)g_cs_add2, (int64_t)(sizeof(g_cs_add2) - 1),
                                      (int64_t)(uintptr_t)"cs_add2", 7);
    CHECK(cs_add_cached > 0, "compile_cs(cs_add2 cached) failed");
    CHECK(spl_dx_destroy_cs(cs_add_cached) == 1, "destroy_cs(cached) failed");

    {
        uint32_t cb[4] = { 42u, 256u, 0u, 0u };
        int64_t pack_gxy = (int64_t)((1ULL << 32) | 4ULL); /* gx=4, gy=1 */
        CHECK(spl_dx_dispatch_1uav_2srv(dev, cs_add, buf_out, buf_a, buf_b,
                                        (int64_t)(uintptr_t)cb, sizeof(cb), pack_gxy) == 1,
              "dispatch_1uav_2srv failed");
    }

    /* Copy GPU->GPU and download (twice to exercise LRU staging cache) */
    CHECK(spl_dx_copy_buffer(dev, buf_copy, buf_out, sizeof(host_out)) == 1, "copy_buffer failed");
    CHECK(spl_dx_download_buffer(dev, buf_copy, (int64_t)(uintptr_t)host_out, sizeof(host_out)) == 1,
          "download_buffer #1 failed");
    for (i = 0; i < 256; i++) {
        uint32_t expected = host_a[i] + host_b[i] + 42u;
        CHECK(host_out[i] == expected, "cs_add2 output mismatch");
    }
    memset(host_out, 0, sizeof(host_out));
    CHECK(spl_dx_download_buffer(dev, buf_copy, (int64_t)(uintptr_t)host_out, sizeof(host_out)) == 1,
          "download_buffer #2 (LRU reuse) failed");
    CHECK(host_out[16] == 1000u + host_b[16] + 42u, "download_buffer #2 mismatch");

    /* Region download */
    memset(host_region, 0, sizeof(host_region));
    CHECK(spl_dx_download_buffer_region(dev, buf_copy, (int64_t)(uintptr_t)host_region,
                                        16 * sizeof(uint32_t), sizeof(host_region)) == 1,
          "download_buffer_region failed");
    for (i = 0; i < 16; i++) {
        CHECK(host_region[i] == host_out[16 + i], "download_buffer_region mismatch");
    }

    /* Native C readback checksum tests (full + region + edge cases) */
    {
        uint64_t expected_sum = 0;
        uint64_t expected_reg_sum = 0;
        int64_t ck_full, ck_reg;
        for (i = 0; i < 256; i++) {
            expected_sum += (uint64_t)(host_a[i] + host_b[i] + 42u);
        }
        for (i = 0; i < 16; i++) {
            expected_reg_sum += (uint64_t)host_out[16 + i];
        }
        memset(host_out, 0, sizeof(host_out));
        ck_full = spl_dx_download_buffer_with_checksum(dev, buf_copy, (int64_t)(uintptr_t)host_out, sizeof(host_out));
        CHECK(ck_full == (int64_t)(expected_sum % UINT64_C(2147483647)),
              "download_buffer_with_checksum mismatch");
        CHECK(host_out[0] == host_a[0] + host_b[0] + 42u, "download_buffer_with_checksum pixel 0 mismatch");

        memset(host_region, 0, sizeof(host_region));
        ck_reg = spl_dx_download_buffer_region_with_checksum(
            dev, buf_copy, (int64_t)(uintptr_t)host_region,
            16 * sizeof(uint32_t), sizeof(host_region));
        CHECK(ck_reg == (int64_t)(expected_reg_sum % UINT64_C(2147483647)),
              "download_buffer_region_with_checksum mismatch");
        CHECK(host_region[0] == host_out[16], "download_buffer_region_with_checksum pixel 0 mismatch");

        CHECK(spl_dx_download_buffer_with_checksum(dev, buf_copy, (int64_t)(uintptr_t)host_out, 3) == -1,
              "download_buffer_with_checksum non-multiple-of-4 must return -1");
        CHECK(spl_dx_download_buffer_with_checksum(dev, buf_copy, 0, 0) == 0,
              "download_buffer_with_checksum zero-len must return 0");
        CHECK(spl_dx_download_buffer_with_checksum(dev, 999999, (int64_t)(uintptr_t)host_out, sizeof(host_out)) == -1,
              "download_buffer_with_checksum invalid buf must return -1");
    }

    /* 4K (3840x2160 = 33,177,600 bytes) alloc + cs_clear + download_with_checksum x3 cycles */
    {
        const uint32_t w4k = 3840u;
        const uint32_t h4k = 2160u;
        const size_t pixels_4k = (size_t)w4k * (size_t)h4k;
        const size_t bytes_4k = pixels_4k * sizeof(uint32_t);
        uint32_t *host_4k = (uint32_t *)malloc(bytes_4k);
        int64_t cs_clear_4k;
        int cycle;
        CHECK(host_4k != NULL, "malloc 4K host buffer failed");
        cs_clear_4k = spl_dx_compile_cs(dev, (int64_t)(uintptr_t)g_cs_clear_4k,
                                        (int64_t)(sizeof(g_cs_clear_4k) - 1),
                                        (int64_t)(uintptr_t)"cs_clear_4k", 11);
        CHECK(cs_clear_4k > 0, "compile_cs(cs_clear_4k) failed");

        for (cycle = 0; cycle < 3; cycle++) {
            uint32_t col = 0xFF102030u + (uint32_t)cycle * 0x00112233u;
            uint32_t cb4k[4] = { col, (uint32_t)pixels_4k, 0u, 0u };
            int64_t gxy = (int64_t)((1ULL << 32) | ((uint64_t)(pixels_4k + 255u) / 256u));
            int64_t fb_4k = spl_dx_alloc_rw_buffer(dev, (int64_t)bytes_4k);
            int64_t ck_4k;
            uint64_t exp_sum = (uint64_t)col * (uint64_t)pixels_4k;
            int64_t exp_ck = (int64_t)(exp_sum % UINT64_C(2147483647));

            CHECK(fb_4k > 0, "alloc 4K rw buffer failed");
            CHECK(spl_dx_dispatch_1uav_2srv(dev, cs_clear_4k, fb_4k, 0, 0,
                                            (int64_t)(uintptr_t)cb4k, sizeof(cb4k), gxy) == 1,
                  "dispatch cs_clear_4k failed");
            memset(host_4k, 0, bytes_4k);
            ck_4k = spl_dx_download_buffer_with_checksum(dev, fb_4k, (int64_t)(uintptr_t)host_4k, (int64_t)bytes_4k);
            CHECK(ck_4k == exp_ck, "4K download_buffer_with_checksum mismatch");
            CHECK(host_4k[0] == col && host_4k[pixels_4k - 1] == col,
                  "4K host readback pixel verification failed");
            CHECK(spl_dx_free_buffer(fb_4k) == 1, "free 4K rw buffer failed");
        }
        printf("[selftest] 4K 3840x2160 x3 alloc/clear/checksum/free PASSED\n");
        CHECK(spl_dx_destroy_cs(cs_clear_4k) == 1, "destroy_cs(cs_clear_4k) failed");
        free(host_4k);
    }

    /* Font packed dispatch (validates cb0.x == gx) */
    cs_font = spl_dx_compile_cs(dev, (int64_t)(uintptr_t)g_cs_font_packed,
                                (int64_t)(sizeof(g_cs_font_packed) - 1),
                                (int64_t)(uintptr_t)"cs_font", 7);
    CHECK(cs_font > 0, "compile_cs(cs_font) failed");
    CHECK(spl_dx_dispatch_font_packed(dev, cs_font, buf_a, buf_out, buf_b, 8, 4) == 1,
          "dispatch_font_packed failed");
    CHECK(spl_dx_download_buffer(dev, buf_out, (int64_t)(uintptr_t)host_out, 32 * sizeof(uint32_t)) == 1,
          "download font result failed");
    for (i = 0; i < 32; i++) {
        uint32_t expected = host_a[i] ^ host_b[i] ^ (8u << 16);
        CHECK(host_out[i] == expected, "dispatch_font_packed output mismatch");
    }

    /* Packed frame command stream with kernel slots & aux ping-pong */
    cs_scale = spl_dx_compile_cs(dev, (int64_t)(uintptr_t)g_cs_scale,
                                 (int64_t)(sizeof(g_cs_scale) - 1),
                                 (int64_t)(uintptr_t)"cs_scale", 8);
    CHECK(cs_scale > 0, "compile_cs(cs_scale) failed");
    CHECK(spl_dx_register_kernel_slot(dev, 0, cs_add) == 1, "register slot 0 failed");
    CHECK(spl_dx_register_kernel_slot(dev, 1, cs_scale) == 1, "register slot 1 failed");

    {
        /* Op 0: slot 0 -> fb_buf = buf_a + buf_b + 10 (gx=4, gy=1)
         * Op 1: slot 1 with bit 31 (aux UAV, fb SRV) -> aux = fb * 2 + 5
         * Op 2: slot 1 with bit 30 (fb UAV, aux SRV) -> fb = aux * 3 + 1
         */
        uint32_t cmds[3 * (8 + 4)];
        int k = 0;
        /* Op 0 */
        cmds[k++] = 0u;
        cmds[k++] = 4u;
        cmds[k++] = (uint32_t)((uint64_t)buf_a & 0xFFFFFFFFULL);
        cmds[k++] = (uint32_t)(((uint64_t)buf_a >> 32) & 0xFFFFFFFFULL);
        cmds[k++] = (uint32_t)((uint64_t)buf_b & 0xFFFFFFFFULL);
        cmds[k++] = (uint32_t)(((uint64_t)buf_b >> 32) & 0xFFFFFFFFULL);
        cmds[k++] = 4u;
        cmds[k++] = 1u;
        cmds[k++] = 10u; cmds[k++] = 256u; cmds[k++] = 0u; cmds[k++] = 0u;

        /* Op 1 */
        cmds[k++] = SPL_DX_CMD_FLAG_AUX_UAV | 1u;
        cmds[k++] = 4u;
        cmds[k++] = 0u; cmds[k++] = 0u;
        cmds[k++] = 0u; cmds[k++] = 0u;
        cmds[k++] = 4u;
        cmds[k++] = 1u;
        cmds[k++] = 2u; cmds[k++] = 5u; cmds[k++] = 256u; cmds[k++] = 0u;

        /* Op 2 */
        cmds[k++] = SPL_DX_CMD_FLAG_FB_UAV_AUX_SRV | 1u;
        cmds[k++] = 4u;
        cmds[k++] = 0u; cmds[k++] = 0u;
        cmds[k++] = 0u; cmds[k++] = 0u;
        cmds[k++] = 4u;
        cmds[k++] = 1u;
        cmds[k++] = 3u; cmds[k++] = 1u; cmds[k++] = 256u; cmds[k++] = 0u;

        CHECK(spl_dx_run_packed_frame(dev, buf_out, (int64_t)(uintptr_t)cmds, k, buf_copy) == 3,
              "run_packed_frame should execute 3 ops");
        CHECK(spl_dx_download_buffer(dev, buf_out, (int64_t)(uintptr_t)host_out, sizeof(host_out)) == 1,
              "download packed frame result failed");
        for (i = 0; i < 256; i++) {
            uint32_t v0 = host_a[i] + host_b[i] + 10u;
            uint32_t v1 = v0 * 2u + 5u;
            uint32_t v2 = v1 * 3u + 1u;
            CHECK(host_out[i] == v2, "run_packed_frame ping-pong mismatch");
        }
    }

    /* Submission fence lifecycle */
    {
        int64_t sub, p;
        CHECK(spl_dx_begin_batch(dev) == 1, "begin_batch failed");
        sub = spl_dx_submit_batch(dev);
        CHECK(sub > 0, "submit_batch failed");
        p = spl_dx_poll_submission(sub);
        CHECK(p == SPL_DX_SUBMISSION_SUBMITTED || p == SPL_DX_SUBMISSION_GPU_FINISHED,
              "poll_submission unexpected initial phase");
        CHECK(spl_dx_wait_submission(sub) == SPL_DX_SUBMISSION_COMPLETED,
              "wait_submission should return COMPLETED (3)");
        CHECK(spl_dx_poll_submission(sub) == SPL_DX_SUBMISSION_COMPLETED,
              "poll_submission after wait should return COMPLETED (3)");
        CHECK(spl_dx_retire_submission(sub) == SPL_DX_SUBMISSION_RETIRED,
              "retire_submission should return RETIRED (4)");
        CHECK(spl_dx_poll_submission(sub) == SPL_DX_SUBMISSION_RETIRED,
              "poll_submission on retired id should return RETIRED (4)");
    }

    /* Standalone D3D11 Fence lifecycle & fail-closed invalid-handle checks */
    {
        int64_t fence, wr;
        CHECK(spl_dx_fence_supported(0) == 0, "fence_supported(0) must return 0");
        CHECK(spl_dx_fence_supported(dev) == 1, "fence_supported(dev) must succeed on D3D11");
        CHECK(spl_dx_create_fence(0) == 0, "create_fence(0) must return 0");
        CHECK(spl_dx_wait_fence(0, 0) == -1, "wait_fence(0) must return -1");
        CHECK(spl_dx_wait_fence(-1, 100) == -1, "wait_fence(-1) must return -1");
        CHECK(spl_dx_wait_fence(999999, 100) == -1, "wait_fence(invalid) must return -1");
        CHECK(spl_dx_destroy_fence(0) == 0, "destroy_fence(0) must return 0");

        {
            uint32_t cb[4] = { 7u, 256u, 0u, 0u };
            int64_t pack_gxy = (int64_t)((1ULL << 32) | 4ULL);
            CHECK(spl_dx_dispatch_1uav_2srv(dev, cs_add, buf_out, buf_a, buf_b,
                                            (int64_t)(uintptr_t)cb, sizeof(cb), pack_gxy) == 1,
                  "dispatch before create_fence failed");
        }
        fence = spl_dx_create_fence(dev);
        CHECK(fence > 0, "create_fence(dev) must succeed");
        wr = spl_dx_wait_fence(fence, 5000);
        CHECK(wr == 1, "wait_fence(fence, 5000) must signal 1");
        CHECK(spl_dx_wait_fence(fence, 0) == 1, "wait_fence(fence, 0) after signal must remain 1");
        CHECK(spl_dx_destroy_fence(fence) == 1, "destroy_fence(fence) must return 1");
        CHECK(spl_dx_wait_fence(fence, 0) == -1, "wait_fence on destroyed handle must return -1");
        CHECK(spl_dx_destroy_fence(fence) == 0, "double destroy_fence must return 0");
        printf("[selftest] D3D11 standalone fence create/wait/timeout/invalid-handle PASSED\n");
    }

    /* D3D11 GPU Timestamp Queries (D3D11_QUERY_TIMESTAMP + DISJOINT) */
    {
        int64_t ts_q, ns;
        int64_t ts_info[4] = { 0, 0, 0, 0 };
        int pass;
        CHECK(spl_dx_timestamp_queries_supported(0) == 0, "timestamp_queries_supported(0) must return 0");
        CHECK(spl_dx_timestamp_queries_supported(dev) == 1, "timestamp_queries_supported(dev) must succeed");
        CHECK(spl_dx_create_timestamp_query(0) == 0, "create_timestamp_query(0) must return 0");
        CHECK(spl_dx_begin_timestamp_query(0) == 0, "begin_timestamp_query(0) must return 0");
        CHECK(spl_dx_end_timestamp_query(0) == 0, "end_timestamp_query(0) must return 0");
        CHECK(spl_dx_resolve_timestamp_ns(0, 0) == -1, "resolve_timestamp_ns(0) must return -1");
        CHECK(spl_dx_resolve_timestamp_ns(-1, 0) == -1, "resolve_timestamp_ns(-1) must return -1");

        /* Deterministic scaling & fail-closed disjoint/zero-frequency unit checks */
        CHECK(spl_dx_scale_timestamp_ns(1000, 20200, 19200000, 0) == 1000000,
              "scale_timestamp_ns 1ms exact check failed");
        CHECK(spl_dx_scale_timestamp_ns(1000, 20200, 19200000, 1) == 0,
              "scale_timestamp_ns disjoint=1 must return 0");
        CHECK(spl_dx_scale_timestamp_ns(1000, 20200, 0, 0) == 0,
              "scale_timestamp_ns freq=0 must return 0");
        CHECK(spl_dx_scale_timestamp_ns(20200, 1000, 19200000, 0) == 0,
              "scale_timestamp_ns t1<t0 must return 0");

        ts_q = spl_dx_create_timestamp_query(dev);
        CHECK(ts_q > 0, "create_timestamp_query(dev) must succeed");
        CHECK(spl_dx_end_timestamp_query(ts_q) == 0, "end before begin must fail");
        CHECK(spl_dx_resolve_timestamp_ns(ts_q, 0) == -1, "resolve before end must return -1");

        CHECK(spl_dx_begin_timestamp_query(ts_q) == 1, "begin_timestamp_query failed");
        for (pass = 0; pass < 32; pass++) {
            uint32_t cb[4] = { (uint32_t)pass, 256u, 0u, 0u };
            int64_t pack_gxy = (int64_t)((1ULL << 32) | 4ULL);
            CHECK(spl_dx_dispatch_1uav_2srv(dev, cs_add, buf_out, buf_a, buf_b,
                                            (int64_t)(uintptr_t)cb, sizeof(cb), pack_gxy) == 1,
                  "timestamped dispatch failed");
        }
        CHECK(spl_dx_end_timestamp_query(ts_q) == 1, "end_timestamp_query failed");
        ns = spl_dx_resolve_timestamp_ns(ts_q, (int64_t)(uintptr_t)ts_info);
        CHECK(ns >= 0, "resolve_timestamp_ns must be non-negative");
        CHECK(ts_info[2] > 0, "GPU timestamp frequency must be > 0");
        if (ts_info[3] == 0) {
            CHECK(ts_info[1] >= ts_info[0], "t1 must be >= t0 when non-disjoint");
            CHECK(ns > 0, "32 compute dispatches should produce > 0 GPU ns");
        } else {
            CHECK(ns == 0, "disjoint timestamp query must return 0 ns");
        }
        printf("[selftest] GPU timestamps: t0=%lld t1=%lld freq=%lld Hz disjoint=%lld elapsed=%lld ns\n",
               (long long)ts_info[0], (long long)ts_info[1], (long long)ts_info[2],
               (long long)ts_info[3], (long long)ns);

        CHECK(spl_dx_destroy_timestamp_query(ts_q) == 1, "destroy_timestamp_query failed");
        CHECK(spl_dx_resolve_timestamp_ns(ts_q, 0) == -1, "resolve after destroy must return -1");
        CHECK(spl_dx_destroy_timestamp_query(ts_q) == 0, "double destroy_timestamp_query must return 0");
    }

    /* DXGI HWND Swapchain presentation test (dynamically load user32.dll) */
    {
        HMODULE u32 = LoadLibraryExW(L"user32.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
        CHECK(u32 != NULL, "LoadLibraryExW(user32.dll) failed");
        PFN_RegisterClassExW pReg = (PFN_RegisterClassExW)(void *)GetProcAddress(u32, "RegisterClassExW");
        PFN_CreateWindowExW pCreate = (PFN_CreateWindowExW)(void *)GetProcAddress(u32, "CreateWindowExW");
        PFN_DestroyWindow pDestroy = (PFN_DestroyWindow)(void *)GetProcAddress(u32, "DestroyWindow");
        PFN_DefWindowProcW pDefProc = (PFN_DefWindowProcW)(void *)GetProcAddress(u32, "DefWindowProcW");
        CHECK(pReg && pCreate && pDestroy && pDefProc, "user32 proc lookup failed");

        WNDCLASSEXW wc;
        memset(&wc, 0, sizeof(wc));
        wc.cbSize = sizeof(wc);
        wc.lpfnWndProc = pDefProc;
        wc.hInstance = GetModuleHandleW(NULL);
        wc.lpszClassName = L"SplDxSelftestWnd";
        pReg(&wc);

        HWND hwnd = pCreate(0, L"SplDxSelftestWnd", L"spl_directx selftest",
                            WS_OVERLAPPEDWINDOW, 0, 0, 128, 128,
                            NULL, NULL, wc.hInstance, NULL);
        CHECK(hwnd != NULL, "CreateWindowExW failed");

        int64_t fb_sc = spl_dx_alloc_rw_buffer(dev, 256u * 192u * sizeof(uint32_t));
        CHECK(fb_sc > 0, "alloc swapchain fb failed");
        cs_fill = spl_dx_compile_cs(dev, (int64_t)(uintptr_t)g_cs_fill_argb,
                                    (int64_t)(sizeof(g_cs_fill_argb) - 1),
                                    (int64_t)(uintptr_t)"cs_fill", 7);
        CHECK(cs_fill > 0, "compile_cs(cs_fill) failed");

        {
            uint32_t cb[4] = { 128u, 128u, 0xFF336699u, 0u };
            int64_t gxy = (int64_t)((16ULL << 32) | 16ULL);
            CHECK(spl_dx_dispatch_1uav_2srv(dev, cs_fill, fb_sc, 0, 0,
                                            (int64_t)(uintptr_t)cb, sizeof(cb), gxy) == 1,
                  "dispatch cs_fill failed");
        }

        int64_t sc = spl_dx_create_swapchain_hwnd(dev, (int64_t)(uintptr_t)hwnd, 128, 128);
        CHECK(sc > 0, "create_swapchain_hwnd failed");
        CHECK(spl_dx_present_buffer(sc, fb_sc, 128, 128, 0) == 1, "present_buffer #1 failed");
        CHECK(spl_dx_resize_swapchain(sc, 256, 192) == 1, "resize_swapchain(256, 192) failed");
        {
            uint32_t cb[4] = { 256u, 192u, 0xFF6699CCu, 0u };
            int64_t gxy = (int64_t)((24ULL << 32) | 32ULL);
            CHECK(spl_dx_dispatch_1uav_2srv(dev, cs_fill, fb_sc, 0, 0,
                                            (int64_t)(uintptr_t)cb, sizeof(cb), gxy) == 1,
                  "dispatch cs_fill resized failed");
        }
        CHECK(spl_dx_present_buffer(sc, fb_sc, 256, 192, 0) == 1, "present_buffer #2 failed");
        CHECK(spl_dx_destroy_swapchain(sc) == 1, "destroy_swapchain failed");
        CHECK(spl_dx_destroy_cs(cs_fill) == 1, "destroy_cs(cs_fill) failed");
        CHECK(spl_dx_free_buffer(fb_sc) == 1, "free_buffer(fb_sc) failed");
        pDestroy(hwnd);
    }

    /* Cleanup */
    CHECK(spl_dx_destroy_cs(cs_add) == 1, "destroy_cs(cs_add) failed");
    CHECK(spl_dx_destroy_cs(cs_font) == 1, "destroy_cs(cs_font) failed");
    CHECK(spl_dx_destroy_cs(cs_scale) == 1, "destroy_cs(cs_scale) failed");
    CHECK(spl_dx_free_buffer(buf_a) == 1, "free_buffer(a) failed");
    CHECK(spl_dx_free_buffer(buf_b) == 1, "free_buffer(b) failed");
    CHECK(spl_dx_free_buffer(buf_out) == 1, "free_buffer(out) failed");
    CHECK(spl_dx_free_buffer(buf_copy) == 1, "free_buffer(copy) failed");
    CHECK(spl_dx_destroy_device(dev) == 1, "destroy_device failed");

    printf("[selftest] ALL CHECKS PASSED\n");
    return 0;
}
