#ifndef _CRT_SECURE_NO_WARNINGS
#define _CRT_SECURE_NO_WARNINGS
#endif

#include "spl_d3d12.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

static uint8_t *read_file_all(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    long sz;
    uint8_t *buf;
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    sz = ftell(f);
    if (sz <= 0) { fclose(f); return NULL; }
    if (fseek(f, 0, SEEK_SET) != 0) { fclose(f); return NULL; }
    buf = (uint8_t *)malloc((size_t)sz);
    if (!buf) { fclose(f); return NULL; }
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
        free(buf);
        fclose(f);
        return NULL;
    }
    fclose(f);
    *out_len = (size_t)sz;
    return buf;
}

static int write_ppm_argb(const char *path, const uint32_t *pixels, uint32_t width, uint32_t height, uint32_t stride) {
    FILE *f = fopen(path, "wb");
    uint32_t y, x;
    if (!f) return 0;
    fprintf(f, "P6\n%u %u\n255\n", (unsigned)width, (unsigned)height);
    for (y = 0; y < height; y++) {
        for (x = 0; x < width; x++) {
            uint32_t argb = pixels[y * stride + x];
            uint8_t rgb[3];
            rgb[0] = (uint8_t)((argb >> 16) & 0xFFu);
            rgb[1] = (uint8_t)((argb >> 8) & 0xFFu);
            rgb[2] = (uint8_t)(argb & 0xFFu);
            if (fwrite(rgb, 1, 3, f) != 3) {
                fclose(f);
                return 0;
            }
        }
    }
    fclose(f);
    return 1;
}

int main(int argc, char **argv) {
    const char *dxil_path;
    const char *out_raw_path;
    const char *out_ppm_path;
    uint32_t width, height, stride, rx, ry, rw, rh, pixel_val;
    size_t dxil_len = 0;
    uint8_t *dxil_bytes = NULL;
    int64_t dbg_ok, dev = 0, id = 0, cs = 0, uav_buf = 0, ts_q = 0, sub = 0;
    int64_t dbg_errs = -1, sub_wait = -1, sub_retire = -1;
    int64_t ts_info[4] = {0, 0, 0, 0};
    int64_t ts_ns = 0;
    char adapter_name[256];
    DrawParamsCbuf cbuf;
    size_t elem_count, raw_bytes;
    uint32_t *rb_pixels = NULL;
    uint32_t gx, gy;
    FILE *raw_f;
    int rc = 1;

    if (argc != 12) {
        fprintf(stderr, "usage: d3d12_processing_probe <dxil_path> <w> <h> <stride> <rx> <ry> <rw> <rh> <pixel_u32> <out_raw> <out_ppm>\n");
        return 2;
    }

    dxil_path = argv[1];
    width = (uint32_t)strtoul(argv[2], NULL, 0);
    height = (uint32_t)strtoul(argv[3], NULL, 0);
    stride = (uint32_t)strtoul(argv[4], NULL, 0);
    rx = (uint32_t)strtoul(argv[5], NULL, 0);
    ry = (uint32_t)strtoul(argv[6], NULL, 0);
    rw = (uint32_t)strtoul(argv[7], NULL, 0);
    rh = (uint32_t)strtoul(argv[8], NULL, 0);
    pixel_val = (uint32_t)strtoul(argv[9], NULL, 0);
    out_raw_path = argv[10];
    out_ppm_path = argv[11];

    if (width == 0 || height == 0 || stride < width) {
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=invalid-geometry\n");
        return 2;
    }

    dxil_bytes = read_file_all(dxil_path, &dxil_len);
    if (!dxil_bytes || dxil_len < 4) {
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=dxil-read-failed\n");
        goto cleanup;
    }

    dbg_ok = spl_d3d12_enable_debug_layer();
    if (!spl_d3d12_init() || !spl_d3d12_is_available() || spl_d3d12_adapter_count() <= 0) {
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=d3d12-hardware-unavailable\n");
        goto cleanup;
    }

    dev = spl_d3d12_create_device(0);
    if (dev <= 0) {
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=create-device-failed\n");
        goto cleanup;
    }
    id = spl_d3d12_device_identity(dev);
    memset(adapter_name, 0, sizeof(adapter_name));
    spl_d3d12_device_name_into(dev, (int64_t)(uintptr_t)adapter_name, sizeof(adapter_name));

    cs = spl_d3d12_compile_cs(dev, (int64_t)(uintptr_t)dxil_bytes, (int64_t)dxil_len,
                              (int64_t)(uintptr_t)"processing_fill_rect_u32", 24);
    if (cs <= 0) {
        char err[512];
        spl_d3d12_last_error_into((int64_t)(uintptr_t)err, sizeof(err));
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=pso-create-failed detail=%s\n", err);
        goto cleanup;
    }

    elem_count = (size_t)stride * (size_t)height;
    raw_bytes = elem_count * sizeof(uint32_t);
    uav_buf = spl_d3d12_alloc_rw_buffer(dev, (int64_t)raw_bytes);
    if (uav_buf <= 0) {
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=alloc-uav-failed\n");
        goto cleanup;
    }

    rb_pixels = (uint32_t *)malloc(raw_bytes);
    if (!rb_pixels) goto cleanup;
    if (stride > width) {
        /* The shader writes the canvas, leaving row padding untouched. */
        memset(rb_pixels, 0, raw_bytes);
        if (spl_d3d12_upload_buffer(dev, uav_buf, (int64_t)(uintptr_t)rb_pixels, (int64_t)raw_bytes) != 1) {
            fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=initialize-padding-failed\n");
            goto cleanup;
        }
    }

    ts_q = spl_d3d12_create_timestamp_query(dev);
    if (ts_q <= 0) {
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=ts-create-failed\n");
        goto cleanup;
    }

    cbuf.canvas_width = width;
    cbuf.canvas_height = height;
    cbuf.stride = stride;
    cbuf.rect_x = rx;
    cbuf.rect_y = ry;
    cbuf.rect_width = rw;
    cbuf.rect_height = rh;
    cbuf.pixel_value = pixel_val;

    gx = (width + 15u) / 16u;
    gy = (height + 15u) / 16u;
    if (spl_d3d12_begin_timestamp_query(ts_q) != 1) {
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=ts-begin-failed\n");
        goto cleanup;
    }
    sub = spl_d3d12_submit_compute_uav_cbv(dev, cs, uav_buf, (int64_t)(uintptr_t)&cbuf, sizeof(cbuf), gx, gy, 1);
    if (sub <= 0) {
        char err[512];
        spl_d3d12_last_error_into((int64_t)(uintptr_t)err, sizeof(err));
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=compute-dispatch-failed detail=%s\n", err);
        goto cleanup;
    }

    sub_wait = spl_d3d12_wait_submission(sub);
    if (sub_wait != SPL_D3D12_SUBMISSION_COMPLETED) {
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=compute-completion-unproven submission_id=%lld submission_phase=%lld\n",
                (long long)sub, (long long)sub_wait);
        goto cleanup;
    }
    sub_retire = spl_d3d12_retire_submission(sub);
    if (sub_retire != SPL_D3D12_SUBMISSION_RETIRED || spl_d3d12_end_timestamp_query(ts_q) != 1) {
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=compute-retire-or-ts-end-failed\n");
        goto cleanup;
    }
    ts_ns = spl_d3d12_resolve_timestamp_ns(ts_q, (int64_t)(uintptr_t)ts_info);

    if (spl_d3d12_download_buffer(dev, uav_buf, (int64_t)(uintptr_t)rb_pixels, (int64_t)raw_bytes) != 1) {
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=readback-download-failed\n");
        goto cleanup;
    }

    dbg_errs = spl_d3d12_debug_error_count(dev);
    if (dbg_errs != 0) {
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=debug-layer-errors count=%lld\n", (long long)dbg_errs);
        goto cleanup;
    }

    raw_f = fopen(out_raw_path, "wb");
    if (!raw_f || fwrite(rb_pixels, 1, raw_bytes, raw_f) != raw_bytes) {
        if (raw_f) fclose(raw_f);
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=write-raw-failed\n");
        goto cleanup;
    }
    fclose(raw_f);

    if (!write_ppm_argb(out_ppm_path, rb_pixels, width, height, stride)) {
        fprintf(stderr, "D3D12_PROCESSING_PROBE status=fail reason=write-ppm-failed\n");
        goto cleanup;
    }

    printf("D3D12_PROCESSING_PROBE status=pass adapter_name=%s adapter_identity=%lld debug_layer=%lld debug_errors=%lld queue_type=DIRECT fence_completed=1 submission_kind=retained_compute submission_id=%lld submission_phase=%lld ts_freq_hz=%lld ts_elapsed_ns=%lld width=%u height=%u stride=%u format=R8G8B8A8_UINT readback_source=device_readback_heap raw_bytes=%zu\n",
           adapter_name, (long long)id, (long long)dbg_ok, (long long)dbg_errs,
           (long long)sub, (long long)sub_retire,
           (long long)ts_info[2], (long long)ts_ns,
           (unsigned)width, (unsigned)height, (unsigned)stride, raw_bytes);
    rc = 0;

cleanup:
    if (rb_pixels) free(rb_pixels);
    if (sub > 0 && sub_retire != SPL_D3D12_SUBMISSION_RETIRED) spl_d3d12_retire_submission(sub);
    if (ts_q > 0) spl_d3d12_destroy_timestamp_query(ts_q);
    if (uav_buf > 0) spl_d3d12_free_buffer(uav_buf);
    if (cs > 0) spl_d3d12_destroy_cs(cs);
    if (dev > 0) spl_d3d12_destroy_device(dev);
    if (dxil_bytes) free(dxil_bytes);
    return rc;
}
