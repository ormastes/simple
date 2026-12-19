/*
 * Pixel-exactness gate and timing bench for the box-blur kernel in
 *   src/runtime/runtime_simd_dispatch.c (rt_engine2d_box_blur_rect_u32).
 *
 * The production unit is included so every mean-rows body this build carries
 * (scalar, SSE2, AVX2, NEON, RVV) is driven directly, not only the one the
 * host dispatch would pick.
 *
 * The reference below is written independently of the kernel: sliding 64-bit
 * channel sums with a real division, the shape of oracle_box_blur_h/_v in
 * src/lib/common/gpu/engine2d/scalar_oracle.spl.
 *
 * Build/run via: scripts/check/check-engine2d-simd-c-kernels.shs
 *   <bin>            exactness, exit 0 on 0 differing pixels
 *   <bin> --bench    also time a 3840x2160 radius-4 blur, noisy and flat
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdatomic.h>
#include <string.h>
#include <time.h>
#include "runtime_simd_dispatch.c"

/* The runtime array ABI, as far as the kernel entry needs it. */
typedef struct {
    int64_t len;
    int64_t* data;
} TestArray;

int64_t rt_array_len(SplArray* array) { return ((TestArray*)array)->len; }
int64_t rt_array_data_ptr(SplArray* array) {
    return (int64_t)(uintptr_t)((TestArray*)array)->data;
}
SplArray* rt_array_new_uninit(int64_t cap) {
    TestArray* a = (TestArray*)malloc(sizeof(TestArray));
    a->len = cap;
    a->data = (int64_t*)malloc((size_t)(cap > 0 ? cap : 1) * sizeof(int64_t));
    return (SplArray*)a;
}
int64_t rt_array_header_ptr(SplArray* array) { return (int64_t)(uintptr_t)array; }
int8_t rt_array_set_len_known(int64_t header_ptr, int64_t len) {
    ((TestArray*)(uintptr_t)header_ptr)->len = len;
    return 1;
}
int rt_array_is_byte_packed(SplArray* value) { (void)value; return 0; }
void* rt_alloc(int64_t size) { return malloc((size_t)size); }

static void test_array_free(SplArray* array) {
    if (!array) return;
    free(((TestArray*)array)->data);
    free(array);
}

/* ---- independent reference ------------------------------------------- */

static uint32_t ref_mean(int64_t a, int64_t r, int64_t g, int64_t b, int64_t n) {
    return (uint32_t)(((a / n) << 24) | ((r / n) << 16) | ((g / n) << 8) | (b / n));
}

static void ref_box_blur(uint32_t* out, const uint32_t* src, int64_t src_w,
                         int64_t src_h, int64_t x, int64_t y, int64_t w,
                         int64_t h, int64_t r) {
    const int64_t rows = h + 2 * r;
    uint32_t* hz = (uint32_t*)calloc((size_t)(w * rows), sizeof(uint32_t));
    for (int64_t j = 0; j < rows; j++) {
        const int64_t fy = y + j - r;
        if (fy < 0 || fy >= src_h) continue;
        const uint32_t* row = src + fy * src_w;
        int64_t sa = 0, sr = 0, sg = 0, sb = 0, n = 0;
        for (int64_t k = -r; k <= r; k++) {
            const int64_t fx = x + k;
            if (fx < 0 || fx >= src_w) continue;
            sa += row[fx] >> 24; sr += (row[fx] >> 16) & 255;
            sg += (row[fx] >> 8) & 255; sb += row[fx] & 255; n++;
        }
        hz[j * w] = ref_mean(sa, sr, sg, sb, n);
        for (int64_t px = 1; px < w; px++) {
            const int64_t add = x + px + r, sub = x + px - 1 - r;
            if (add < src_w) {
                sa += row[add] >> 24; sr += (row[add] >> 16) & 255;
                sg += (row[add] >> 8) & 255; sb += row[add] & 255; n++;
            }
            if (sub >= 0) {
                sa -= row[sub] >> 24; sr -= (row[sub] >> 16) & 255;
                sg -= (row[sub] >> 8) & 255; sb -= row[sub] & 255; n--;
            }
            hz[j * w + px] = ref_mean(sa, sr, sg, sb, n);
        }
    }
    int64_t* col = (int64_t*)calloc((size_t)(w * 4), sizeof(int64_t));
    int64_t n = 0;
    for (int64_t py = 0; py < h; py++) {
        for (int64_t j = (py == 0 ? 0 : py + 2 * r); j <= py + 2 * r; j++) {
            const int64_t fy = y - r + j;
            if (fy < 0 || fy >= src_h) continue;
            for (int64_t px = 0; px < w; px++) {
                const uint32_t p = hz[j * w + px];
                col[px * 4] += p >> 24; col[px * 4 + 1] += (p >> 16) & 255;
                col[px * 4 + 2] += (p >> 8) & 255; col[px * 4 + 3] += p & 255;
            }
            n++;
        }
        if (py > 0) {
            const int64_t fy = y - r + py - 1;
            if (fy >= 0 && fy < src_h) {
                for (int64_t px = 0; px < w; px++) {
                    const uint32_t p = hz[(py - 1) * w + px];
                    col[px * 4] -= p >> 24; col[px * 4 + 1] -= (p >> 16) & 255;
                    col[px * 4 + 2] -= (p >> 8) & 255; col[px * 4 + 3] -= p & 255;
                }
                n--;
            }
        }
        for (int64_t px = 0; px < w; px++) {
            out[py * w + px] = ref_mean(col[px * 4], col[px * 4 + 1],
                                        col[px * 4 + 2], col[px * 4 + 3], n);
        }
    }
    free(col);
    free(hz);
}

/* ---- fixtures --------------------------------------------------------- */

static uint32_t g_rng = 0x9E3779B9u;
static uint32_t next_random(void) {
    g_rng ^= g_rng << 13; g_rng ^= g_rng >> 17; g_rng ^= g_rng << 5;
    return g_rng;
}

static void fill_source(uint32_t* packed, int64_t* boxed, int64_t n, int flat) {
    for (int64_t i = 0; i < n; i++) {
        uint32_t p = flat ? 0xFF336699u : next_random();
        /* Force the extremes into the mix: 0 and 255 in every channel. */
        if (!flat && (i % 97) == 0) p = 0xFFFFFFFFu;
        if (!flat && (i % 89) == 0) p = 0u;
        packed[i] = p;
        boxed[i] = engine2d_box_pixel(p);
    }
}

typedef struct {
    const char* name;
    engine2d_mean_rows_fn fn;
} MeanBody;

static int collect_bodies(MeanBody* bodies) {
    int n = 0;
    bodies[n++] = (MeanBody){"scalar", engine2d_mean_rows_scalar};
#if SIMD_HAS_SSE2
    bodies[n++] = (MeanBody){"sse2", engine2d_mean_rows_sse2};
#endif
#if SIMD_CAN_AVX2
    if (rt_simd_has_avx2()) bodies[n++] = (MeanBody){"avx2", engine2d_mean_rows_avx2};
#endif
#if defined(__aarch64__) || defined(_M_ARM64)
    bodies[n++] = (MeanBody){"neon", engine2d_mean_rows_neon};
#endif
#if defined(__riscv) && defined(__riscv_vector)
    bodies[n++] = (MeanBody){"rvv", engine2d_mean_rows_rvv};
#endif
    return n;
}

static long long g_pixels_checked = 0;
static long long g_pixels_differ = 0;

static void check_rect(const MeanBody* body, const uint32_t* packed,
                       const int64_t* boxed, int64_t src_w, int64_t src_h,
                       int64_t x, int64_t y, int64_t w, int64_t h, int64_t r) {
    uint32_t* want = (uint32_t*)malloc((size_t)(w * h) * sizeof(uint32_t));
    int64_t* got = (int64_t*)malloc((size_t)(w * h) * sizeof(int64_t));
    ref_box_blur(want, packed, src_w, src_h, x, y, w, h, r);
    if (engine2d_box_blur_rect_boxed(got, boxed, src_w, src_h, x, y, w, h, r, body->fn) < 0) {
        fprintf(stderr, "  %s: scratch allocation failed\n", body->name);
        g_pixels_differ++;
    } else {
        for (int64_t i = 0; i < w * h; i++) {
            g_pixels_checked++;
            if (engine2d_unbox_pixel(got[i]) != want[i]) {
                if (g_pixels_differ < 10) {
                    fprintf(stderr, "  %s: src %lldx%lld rect %lld,%lld %lldx%lld r=%lld px %lld: got %08x want %08x\n",
                            body->name, (long long)src_w, (long long)src_h,
                            (long long)x, (long long)y, (long long)w, (long long)h,
                            (long long)r, (long long)i,
                            engine2d_unbox_pixel(got[i]), want[i]);
                }
                g_pixels_differ++;
            }
        }
    }
    if (strcmp(body->name, "scalar") == 0) {
        /* The scratch-free fallback, once per rect. */
        engine2d_box_blur_rect_direct(got, boxed, src_w, src_h, x, y, w, h, r);
        for (int64_t i = 0; i < w * h; i++) {
            g_pixels_checked++;
            if (engine2d_unbox_pixel(got[i]) != want[i]) g_pixels_differ++;
        }
    }
    free(got);
    free(want);
}

/* (x * m) >> 16 == x / n for every sum the kernel can form. */
static int test_reciprocal(void) {
    int bad = 0;
    for (uint32_t n = 2; n <= ENGINE2D_BOX_BLUR_MAX_TAPS; n++) {
        const uint32_t m = 65536u / n + 1u;
        if (m > 65535u) bad++;
        for (uint32_t x = 0; x <= 255u * n; x++) {
            if (((x * m) >> 16) != x / n) bad++;
        }
    }
    return bad;
}

static void test_exactness(void) {
    static const int64_t widths[] = {1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 67};
    static const int64_t heights[] = {1, 2, 5, 11};
    MeanBody bodies[6];
    const int nb = collect_bodies(bodies);
    const int64_t src_w = 96, src_h = 40;
    uint32_t* packed = (uint32_t*)malloc((size_t)(src_w * src_h) * sizeof(uint32_t));
    int64_t* boxed = (int64_t*)malloc((size_t)(src_w * src_h) * sizeof(int64_t));
    for (int flat = 0; flat < 2; flat++) {
        fill_source(packed, boxed, src_w * src_h, flat);
        for (int b = 0; b < nb; b++) {
            for (int64_t r = 1; r <= ENGINE2D_BOX_BLUR_MAX_RADIUS; r++) {
                for (size_t wi = 0; wi < sizeof(widths) / sizeof(widths[0]); wi++) {
                    for (size_t hi = 0; hi < sizeof(heights) / sizeof(heights[0]); hi++) {
                        const int64_t w = widths[wi], h = heights[hi];
                        /* Left/top edge, 1..3 px in from it, interior, right/bottom edge. */
                        const int64_t xs[] = {0, 1, 3, 13, src_w - w};
                        const int64_t ys[] = {0, 2, 9, src_h - h};
                        for (int xi = 0; xi < 5; xi++) {
                            for (int yi = 0; yi < 4; yi++) {
                                check_rect(&bodies[b], packed, boxed, src_w, src_h,
                                           xs[xi], ys[yi], w, h, r);
                            }
                        }
                    }
                }
                /* The whole image, and a source narrower than the window. */
                check_rect(&bodies[b], packed, boxed, src_w, src_h, 0, 0, src_w, src_h, r);
                check_rect(&bodies[b], packed, boxed, 3, 5, 0, 0, 3, 5, r);
                check_rect(&bodies[b], packed, boxed, 1, 1, 0, 0, 1, 1, r);
            }
        }
    }
    free(boxed);
    free(packed);
}

static int test_entry(void) {
    int bad = 0;
    const int64_t src_w = 40, src_h = 24;
    uint32_t packed[40 * 24];
    int64_t boxed[40 * 24];
    uint32_t want[20 * 10];
    fill_source(packed, boxed, src_w * src_h, 0);
    TestArray src = {src_w * src_h, boxed};
    rt_simd_engine2d_neon_reset();
    SplArray* out = rt_engine2d_box_blur_rect_u32((SplArray*)&src, src_w,
                                                  (5LL << 32) | 7, (20LL << 32) | 10, 3);
    if (!out || rt_array_len(out) != 200) return 1;
    ref_box_blur(want, packed, src_w, src_h, 5, 7, 20, 10, 3);
    const int64_t* o = (const int64_t*)(uintptr_t)rt_array_data_ptr(out);
    for (int i = 0; i < 200; i++) {
        if (engine2d_unbox_pixel(o[i]) != want[i]) bad++;
    }
    test_array_free(out);
    if (engine2d_mean_rows_vector() && rt_simd_engine2d_neon_hits() != 1) bad++;
    /* A 1x1 source never reaches a vector body: no SIMD hit is recorded. */
    rt_simd_engine2d_neon_reset();
    TestArray one = {1, boxed};
    SplArray* single = rt_engine2d_box_blur_rect_u32((SplArray*)&one, 1, 0, (1LL << 32) | 1, 2);
    if (!single || rt_simd_engine2d_neon_hits() != 0) bad++;
    if (single) test_array_free(single);
    /* Refusals: radius outside 1..4, rect outside the source, ragged source. */
    if (rt_engine2d_box_blur_rect_u32((SplArray*)&src, src_w, 0, (4LL << 32) | 4, 0)) bad++;
    if (rt_engine2d_box_blur_rect_u32((SplArray*)&src, src_w, 0, (4LL << 32) | 4, 5)) bad++;
    if (rt_engine2d_box_blur_rect_u32((SplArray*)&src, src_w, (37LL << 32) | 0, (4LL << 32) | 4, 2)) bad++;
    if (rt_engine2d_box_blur_rect_u32((SplArray*)&src, src_w, (0LL << 32) | 21, (4LL << 32) | 4, 2)) bad++;
    if (rt_engine2d_box_blur_rect_u32((SplArray*)&src, 7, 0, (4LL << 32) | 4, 2)) bad++;
    if (rt_engine2d_box_blur_rect_u32((SplArray*)&src, src_w, 0, 0, 2)) bad++;
    return bad;
}

/* ---- bench ------------------------------------------------------------ */

static double now_ms(void) {
    struct timespec ts;
    timespec_get(&ts, TIME_UTC);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1.0e6;
}

static int cmp_double(const void* a, const void* b) {
    const double x = *(const double*)a, y = *(const double*)b;
    return x < y ? -1 : (x > y ? 1 : 0);
}

static void bench(void) {
    const int64_t w = 3840, h = 2160, r = 4;
    enum { RUNS = 9 };
    MeanBody bodies[6];
    const int nb = collect_bodies(bodies);
    uint32_t* packed = (uint32_t*)malloc((size_t)(w * h) * sizeof(uint32_t));
    int64_t* boxed = (int64_t*)malloc((size_t)(w * h) * sizeof(int64_t));
    int64_t* out = (int64_t*)malloc((size_t)(w * h) * sizeof(int64_t));
    uint32_t* ref = (uint32_t*)malloc((size_t)(w * h) * sizeof(uint32_t));
    for (int flat = 0; flat < 2; flat++) {
        fill_source(packed, boxed, w * h, flat);
        double scalar_p50 = 0.0;
        double sliding_p50 = 0.0;
        double t[RUNS];
        for (int i = 0; i < RUNS; i++) {
            const double t0 = now_ms();
            ref_box_blur(ref, packed, w, h, 0, 0, w, h, r);
            t[i] = now_ms() - t0;
        }
        qsort(t, RUNS, sizeof(double), cmp_double);
        sliding_p50 = t[RUNS / 2];
        printf("bench %s 3840x2160 r=4 %-14s p50 %8.2f ms  min %8.2f ms\n",
               flat ? "flat " : "noisy", "sliding-ref", t[RUNS / 2], t[0]);
        for (int b = 0; b < nb; b++) {
            for (int i = 0; i < RUNS; i++) {
                const double t0 = now_ms();
                engine2d_box_blur_rect_boxed(out, boxed, w, h, 0, 0, w, h, r, bodies[b].fn);
                t[i] = now_ms() - t0;
            }
            qsort(t, RUNS, sizeof(double), cmp_double);
            if (b == 0) scalar_p50 = t[RUNS / 2];
            printf("bench %s 3840x2160 r=4 %-14s p50 %8.2f ms  min %8.2f ms  %.2fx scalar  %.2fx sliding-ref\n",
                   flat ? "flat " : "noisy", bodies[b].name, t[RUNS / 2], t[0],
                   scalar_p50 / t[RUNS / 2], sliding_p50 / t[RUNS / 2]);
        }
    }
    free(ref);
    free(out);
    free(boxed);
    free(packed);
}

int main(int argc, char** argv) {
    const int recip_bad = test_reciprocal();
    test_exactness();
    const int entry_bad = test_entry();
    printf("box blur kernel: %lld pixel(s) checked, %lld differ; reciprocal mismatches %d; entry failures %d\n",
           g_pixels_checked, g_pixels_differ, recip_bad, entry_bad);
    if (argc > 1 && strcmp(argv[1], "--bench") == 0) bench();
    if (g_pixels_checked == 0) return 2;
    return (g_pixels_differ || recip_bad || entry_bad) ? 1 : 0;
}
