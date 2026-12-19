/*
 * Pixel-exactness gate and timing bench for the second CPU SIMD kernel batch
 * in src/runtime/runtime_simd_dispatch.c (plan 03 §4.2):
 *   1. varied-alpha src-over span: the vector translucent-destination lanes
 *      of engine2d_blend_lanes (rt_engine2d_simd_blend_span_u32),
 *   2. rt_engine2d_scale_nearest_row_u32 / rt_engine2d_scale_bilinear_row_u32,
 *   3. rt_engine2d_gradient_ramp_span_u32.
 *
 * The production unit is included so the vector bodies and the oracle-shaped
 * scalar loops are both driven directly. The references below share no code
 * with the kernels: blend_ref_rule (engine2d_simd_blend_reference.h, the
 * Chrome rule of oracle_src_over_chrome), and per-pixel divisions for the
 * scale and ramp oracles of scalar_oracle.spl.
 *
 * Build/run via: scripts/check/check-engine2d-simd-c-kernels.shs
 *   <bin>            exactness, exit 0 on 0 differing pixels
 *   <bin> --bench    also time each kernel, scalar against the vector body
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdatomic.h>
#include <string.h>
#include <time.h>
#include "engine2d_simd_blend_reference.h"
#include "runtime_simd_dispatch.c"

/* The runtime array ABI, as far as the kernel entries need it. */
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

static uint32_t g_rng = 0x9E3779B9u;
static uint32_t next_random(void) {
    g_rng ^= g_rng << 13;
    g_rng ^= g_rng >> 17;
    g_rng ^= g_rng << 5;
    return g_rng;
}

static long long g_checked = 0;
static long long g_differ = 0;

static void check_pixel(const char* what, long long at, uint32_t got, uint32_t want) {
    g_checked++;
    if (got != want) {
        if (g_differ < 10) {
            fprintf(stderr, "  %s: px %lld got %08x want %08x\n", what, at, got, want);
        }
        g_differ++;
    }
}

/* ---- 1. varied-alpha src-over ------------------------------------------ */

static const uint32_t k_alphas[] = {0, 1, 2, 127, 128, 129, 200, 254, 255};

/* Spans of every edge length over every alpha pair, plus random rows. */
static void test_src_over(void) {
    static const int64_t lengths[] = {0, 1, 3, 7, 8, 9, 15, 16, 17, 31, 33, 35, 4096};
    const int na = (int)(sizeof(k_alphas) / sizeof(k_alphas[0]));
    for (size_t li = 0; li < sizeof(lengths) / sizeof(lengths[0]); li++) {
        const int64_t n = lengths[li];
        int64_t* dst = (int64_t*)malloc((size_t)(n + 1) * sizeof(int64_t));
        int64_t* src = (int64_t*)malloc((size_t)(n + 1) * sizeof(int64_t));
        uint32_t* want = (uint32_t*)malloc((size_t)(n + 1) * sizeof(uint32_t));
        for (int pass = 0; pass < na * na + 4; pass++) {
            for (int64_t i = 0; i < n; i++) {
                uint32_t sa, da;
                if (pass < na * na) {
                    sa = k_alphas[pass / na];
                    da = k_alphas[pass % na];
                    /* Mix in other alphas so lanes of one vector differ. */
                    if (i % 5 == 3) sa = next_random() & 255u;
                    if (i % 7 == 2) da = next_random() & 255u;
                } else {
                    sa = next_random() & 255u;
                    da = next_random() & 255u;
                }
                const uint32_t s = (sa << 24) | (next_random() & 0xFFFFFFu);
                const uint32_t d = (da << 24) | (next_random() & 0xFFFFFFu);
                src[i] = engine2d_box_pixel(s);
                dst[i] = engine2d_box_pixel(d);
                want[i] = blend_ref(s, d);
            }
            engine2d_blend_boxed(dst, src, n, 0u, 0, 0);
            for (int64_t i = 0; i < n; i++) {
                check_pixel("src-over", i, engine2d_unbox_pixel(dst[i]), want[i]);
            }
        }
        free(want);
        free(src);
        free(dst);
    }
}

/* Every (sa, da) pair with 1 <= sa, da <= 254 (the vector translucent lanes),
 * channels swept over 0..255 against each other, in rows of 64. */
static void test_src_over_exhaustive_pairs(void) {
    int64_t dst[64], src[64];
    uint32_t want[64];
    for (uint32_t sa = 1; sa <= 254; sa++) {
        for (uint32_t da = 1; da <= 254; da++) {
            for (uint32_t base = 0; base < 256; base += 64) {
                for (int k = 0; k < 64; k++) {
                    const uint32_t c = base + (uint32_t)k;
                    const uint32_t s = (sa << 24) | (c << 16) | ((255u - c) << 8) | ((c * 7u) & 255u);
                    const uint32_t d = (da << 24) | (((c * 13u) & 255u) << 16) | (c << 8) | (255u - c);
                    src[k] = engine2d_box_pixel(s);
                    dst[k] = engine2d_box_pixel(d);
                    want[k] = blend_ref(s, d);
                }
                engine2d_blend_boxed(dst, src, 64, 0u, 0, 0);
                for (int k = 0; k < 64; k++) {
                    check_pixel("src-over pairs", k, engine2d_unbox_pixel(dst[k]), want[k]);
                }
            }
        }
    }
}

/* (x * m) >> 24 == x / d for every divisor and every reachable numerator. */
static int test_recip24(void) {
    int bad = 0;
#if SIMD_CAN_AVX2
    for (uint32_t d = 1; d <= 255; d++) {
        for (uint64_t x = 0; x <= 256u * 255u + 127u; x++) {
            if (((x * engine2d_recip24[d]) >> 24) != x / d) bad++;
        }
    }
#endif
    return bad;
}

/* ---- 2. scale rows ------------------------------------------------------ */

static uint32_t ref_bilinear(const uint32_t* row0, const uint32_t* row1, int64_t src_w,
                             int64_t dst_w, int64_t dx, int64_t wy) {
    const int64_t den = dst_w > 1 ? dst_w - 1 : 1;
    const int64_t fx = dx * (src_w - 1) * 256 / den;
    const int64_t x0 = fx / 256;
    const int64_t x1 = x0 + 1 < src_w ? x0 + 1 : src_w - 1;
    const int64_t wx = fx % 256;
    uint32_t out = 0;
    for (int ch = 0; ch < 4; ch++) {
        const int sh = 8 * ch;
        const int64_t c00 = (row0[x0] >> sh) & 255, c01 = (row0[x1] >> sh) & 255;
        const int64_t c10 = (row1[x0] >> sh) & 255, c11 = (row1[x1] >> sh) & 255;
        const int64_t top = c00 * (256 - wx) + c01 * wx;
        const int64_t bot = c10 * (256 - wx) + c11 * wx;
        out |= (uint32_t)((top * (256 - wy) + bot * wy + 32768) / 65536) << sh;
    }
    return out;
}

static const int64_t k_widths[] = {1, 2, 3, 7, 8, 9, 15, 16, 17, 33, 64, 100, 641, 1920};

static void test_scale(void) {
    const size_t nw = sizeof(k_widths) / sizeof(k_widths[0]);
    for (size_t si = 0; si < nw; si++) {
        const int64_t src_w = k_widths[si], src_h = 3;
        uint32_t* packed = (uint32_t*)malloc((size_t)(src_w * src_h) * sizeof(uint32_t));
        int64_t* boxed = (int64_t*)malloc((size_t)(src_w * src_h) * sizeof(int64_t));
        for (int64_t i = 0; i < src_w * src_h; i++) {
            packed[i] = next_random();
            boxed[i] = engine2d_box_pixel(packed[i]);
        }
        TestArray src = {src_w * src_h, boxed};
        for (size_t di = 0; di < nw; di++) {
            const int64_t dst_w = k_widths[di];
            SplArray* nrow = rt_engine2d_scale_nearest_row_u32((SplArray*)&src, src_w, 1, dst_w);
            if (!nrow || rt_array_len(nrow) != dst_w) { g_differ++; continue; }
            const int64_t* o = (const int64_t*)(uintptr_t)rt_array_data_ptr(nrow);
            for (int64_t dx = 0; dx < dst_w; dx++) {
                check_pixel("nearest", dx, engine2d_unbox_pixel(o[dx]),
                            packed[src_w + dx * src_w / dst_w]);
            }
            test_array_free(nrow);
            static const int64_t weights[] = {0, 1, 127, 128, 255};
            for (size_t wi = 0; wi < 5; wi++) {
                const int64_t wy = weights[wi];
                SplArray* bil = rt_engine2d_scale_bilinear_row_u32((SplArray*)&src, src_w,
                                                                   (0LL << 32) | 2, wy, dst_w);
                if (!bil || rt_array_len(bil) != dst_w) { g_differ++; continue; }
                const int64_t* b = (const int64_t*)(uintptr_t)rt_array_data_ptr(bil);
                for (int64_t dx = 0; dx < dst_w; dx++) {
                    check_pixel("bilinear", dx, engine2d_unbox_pixel(b[dx]),
                                ref_bilinear(packed, packed + 2 * src_w, src_w, dst_w, dx, wy));
                }
                test_array_free(bil);
            }
        }
        free(boxed);
        free(packed);
    }
}

/* ---- 3. gradient ramp --------------------------------------------------- */

static void test_gradient(void) {
    static const uint32_t ends[] = {0x00000000u, 0xFFFFFFFFu, 0x80FF0001u, 0x017F80FEu,
                                    0xFF102030u, 0x10FFEEDDu};
    const size_t ne = sizeof(ends) / sizeof(ends[0]);
    for (size_t li = 0; li < ne; li++) {
        for (size_t ri = 0; ri < ne; ri++) {
            for (size_t wi = 0; wi < sizeof(k_widths) / sizeof(k_widths[0]); wi++) {
                const int64_t count = k_widths[wi];
                const uint32_t left = ends[li], right = ends[ri];
                SplArray* ramp = rt_engine2d_gradient_ramp_span_u32(left, right, count);
                if (!ramp || rt_array_len(ramp) != count) { g_differ++; continue; }
                const int64_t* o = (const int64_t*)(uintptr_t)rt_array_data_ptr(ramp);
                const int64_t div = count > 1 ? count - 1 : 1;
                for (int64_t col = 0; col < count; col++) {
                    uint32_t want = 0;
                    for (int sh = 0; sh < 32; sh += 8) {
                        const int64_t l = (left >> sh) & 255, r = (right >> sh) & 255;
                        /* C99 `/` truncates toward zero, as Simple's does. */
                        want |= (uint32_t)(l + (r - l) * col / div) << sh;
                    }
                    check_pixel("gradient", col, engine2d_unbox_pixel(o[col]), want);
                }
                test_array_free(ramp);
            }
        }
    }
}

static int test_refusals(void) {
    int bad = 0;
    int64_t boxed[12] = {0};
    TestArray src = {12, boxed};
    if (rt_engine2d_scale_nearest_row_u32((SplArray*)&src, 5, 0, 4)) bad++;     /* ragged */
    if (rt_engine2d_scale_nearest_row_u32((SplArray*)&src, 4, 3, 4)) bad++;     /* row out */
    if (rt_engine2d_scale_nearest_row_u32((SplArray*)&src, 4, 0, 0)) bad++;     /* empty */
    if (rt_engine2d_scale_bilinear_row_u32((SplArray*)&src, 4, (0LL << 32) | 3, 0, 4)) bad++;
    if (rt_engine2d_scale_bilinear_row_u32((SplArray*)&src, 4, 0, 256, 4)) bad++;
    if (rt_engine2d_gradient_ramp_span_u32(0, 0, 0)) bad++;
    /* A row narrower than one vector step records no SIMD hit. */
    rt_simd_engine2d_neon_reset();
    SplArray* small = rt_engine2d_scale_nearest_row_u32((SplArray*)&src, 4, 0, 7);
    if (!small || rt_simd_engine2d_neon_hits() != 0) bad++;
    test_array_free(small);
    return bad;
}

/* ---- bench ------------------------------------------------------------- */

static double now_ms(void) {
    struct timespec ts;
    timespec_get(&ts, TIME_UTC);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1.0e6;
}

static int cmp_double(const void* a, const void* b) {
    const double x = *(const double*)a, y = *(const double*)b;
    return x < y ? -1 : (x > y ? 1 : 0);
}

enum { RUNS = 15 };

static void report(const char* name, const char* body, double* t, int reps, double scalar_p50,
                   double per) {
    qsort(t, RUNS, sizeof(double), cmp_double);
    const double p50 = t[RUNS / 2] * 1000.0 / reps;
    printf("bench %-32s %-8s p50 %9.2f us  min %9.2f us  %.2fx scalar\n", name, body,
           p50, t[0] * 1000.0 / reps, scalar_p50 > 0.0 ? scalar_p50 / p50 : 1.0);
    (void)per;
}

static double bench_src_over(int translucent, int vector) {
    const int64_t n = 7680;
    const int reps = 200;
    int64_t* dst = (int64_t*)malloc((size_t)n * sizeof(int64_t));
    int64_t* src = (int64_t*)malloc((size_t)n * sizeof(int64_t));
    uint32_t* d0 = (uint32_t*)malloc((size_t)n * sizeof(uint32_t));
    for (int64_t i = 0; i < n; i++) {
        src[i] = engine2d_box_pixel(next_random());
        d0[i] = translucent ? (next_random() | 0x01000000u) & 0xFEFFFFFFu : (next_random() | 0xFF000000u);
    }
    double t[RUNS];
    for (int run = 0; run < RUNS; run++) {
        for (int64_t i = 0; i < n; i++) dst[i] = engine2d_box_pixel(d0[i]);
        const double t0 = now_ms();
        for (int rep = 0; rep < reps; rep++) {
            if (vector) {
                engine2d_blend_boxed(dst, src, n, 0u, 0, 0);
            } else {
                for (int64_t i = 0; i < n; i++) {
                    dst[i] = engine2d_box_pixel(engine2d_blend_u32(engine2d_unbox_pixel(src[i]),
                                                                   engine2d_unbox_pixel(dst[i]), 0));
                }
            }
        }
        t[run] = now_ms() - t0;
    }
    free(d0);
    free(src);
    free(dst);
    qsort(t, RUNS, sizeof(double), cmp_double);
    const double p50 = t[RUNS / 2] * 1000.0 / reps;
    printf("bench src-over 7680 px %-12s %-8s p50 %9.2f us  min %9.2f us\n",
           translucent ? "translucent" : "opaque", vector ? "vector" : "scalar", p50,
           t[0] * 1000.0 / reps);
    return p50;
}

static void bench(void) {
    for (int translucent = 0; translucent < 2; translucent++) {
        const double s = bench_src_over(translucent, 0);
        const double v = bench_src_over(translucent, 1);
        printf("bench src-over 7680 px %-12s speedup %.2fx\n",
               translucent ? "translucent" : "opaque", s / v);
    }
    /* Scale: one 3840-wide destination row from a 1280-wide source. */
    const int64_t src_w = 1280, dst_w = 3840;
    int64_t* row0 = (int64_t*)malloc((size_t)src_w * sizeof(int64_t));
    int64_t* row1 = (int64_t*)malloc((size_t)src_w * sizeof(int64_t));
    int64_t* out = (int64_t*)malloc((size_t)dst_w * sizeof(int64_t));
    for (int64_t i = 0; i < src_w; i++) {
        row0[i] = engine2d_box_pixel(next_random());
        row1[i] = engine2d_box_pixel(next_random());
    }
    const int reps = 200;
    double t[RUNS];
    double scalar = 0.0;
    for (int body = 0; body < 2; body++) {
        for (int run = 0; run < RUNS; run++) {
            const double t0 = now_ms();
            for (int rep = 0; rep < reps; rep++) {
                const int64_t done = body ? engine2d_scale_nearest_vector(out, row0, src_w, dst_w) : 0;
                engine2d_scale_nearest_tail(out, row0, src_w, dst_w, done);
            }
            t[run] = now_ms() - t0;
        }
        qsort(t, RUNS, sizeof(double), cmp_double);
        if (body == 0) scalar = t[RUNS / 2] * 1000.0 / reps;
        report("scale nearest 1280->3840 row", body ? "vector" : "scalar", t, reps, scalar, 0);
    }
    for (int body = 0; body < 2; body++) {
        for (int run = 0; run < RUNS; run++) {
            const double t0 = now_ms();
            for (int rep = 0; rep < reps; rep++) {
                const int64_t done = body ? engine2d_scale_bilinear_vector(out, row0, row1, src_w, dst_w, 77) : 0;
                engine2d_scale_bilinear_tail(out, row0, row1, src_w, dst_w, 77, done);
            }
            t[run] = now_ms() - t0;
        }
        qsort(t, RUNS, sizeof(double), cmp_double);
        if (body == 0) scalar = t[RUNS / 2] * 1000.0 / reps;
        report("scale bilinear 1280->3840 row", body ? "vector" : "scalar", t, reps, scalar, 0);
    }
    for (int body = 0; body < 2; body++) {
        for (int run = 0; run < RUNS; run++) {
            const double t0 = now_ms();
            for (int rep = 0; rep < reps; rep++) {
                const int64_t done = body ? engine2d_gradient_ramp_vector(out, 0xFF102030u, 0x80F0E0D0u, dst_w) : 0;
                engine2d_gradient_ramp_tail(out, 0xFF102030u, 0x80F0E0D0u, dst_w, done);
            }
            t[run] = now_ms() - t0;
        }
        qsort(t, RUNS, sizeof(double), cmp_double);
        if (body == 0) scalar = t[RUNS / 2] * 1000.0 / reps;
        report("gradient ramp 3840 px", body ? "vector" : "scalar", t, reps, scalar, 0);
    }
    free(out);
    free(row1);
    free(row0);
}

int main(int argc, char** argv) {
    const int recip_bad = test_recip24();
    test_src_over();
    test_src_over_exhaustive_pairs();
    test_scale();
    test_gradient();
    const int refusals_bad = test_refusals();
    printf("row kernels 2: %lld pixel(s) checked, %lld differ; recip24 mismatches %d; refusal failures %d\n",
           g_checked, g_differ, recip_bad, refusals_bad);
    if (argc > 1 && strcmp(argv[1], "--bench") == 0) bench();
    return (g_differ == 0 && recip_bad == 0 && refusals_bad == 0) ? 0 : 1;
}
