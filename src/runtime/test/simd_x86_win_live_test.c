/* Hosted Windows x86-64 physical hardware verification harness.
 * Exercises:
 *   1. Loaded `simple_vector_provider_levelled.dll` via LoadLibraryA + wire ABI
 *      (verifies L4 AVX-512 admission on Zen 5, Bitmap, HTTP, Text parity).
 *   2. Static `runtime_simd_dispatch.c` (`SIMPLE_SIMD_ENGINE2D_FREESTANDING`)
 *      live on physical AVX-512 (`rt_simd_has_avx512() == true`,
 *      `engine2d_fill_u32_avx512`, `engine2d_blend_span_avx512`) vs scalar oracle.
 *   3. Standalone `runtime_simd_lexical.c` + levelled `lexical_mask_kernels.c`
 *      (SSE2, AVX2, AVX-512BW) vs scalar 9-mask oracle across lengths 0..2049.
 */
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>

#include "../runtime_simd_dispatch.h"
#include "../simple_vector_kernel_abi_v1.h"
#include "../providers/vector/lexical_mask_kernel_private.h"
#include "../runtime_simd_lexical.h"

extern bool rt_simd_has_sse(void);
extern bool rt_simd_has_avx(void);
extern bool rt_simd_has_avx2(void);
extern bool rt_x86_avx512_os_state_usable(void);
extern bool rt_simd_has_avx512(void);
extern int64_t rt_simd_engine2d_neon_hits(void);
extern int64_t rt_simd_engine2d_neon_reset(void);

extern void simd_freestanding_engine2d_fill(int64_t *out, int64_t n, int64_t color);
extern void simd_freestanding_engine2d_blend(int64_t *out, const int64_t *dst,
                                             const int64_t *src, int64_t n,
                                             uint32_t const_src, int use_const,
                                             int solid, int shift, uint32_t dst_or);
extern uint32_t simd_freestanding_engine2d_blend_u32(uint32_t s, uint32_t d, int solid);

extern int simple_lexical_classify_l1(const uint8_t *b, size_t n, SimpleLexicalBlockMasksV1 *o, size_t c);
extern int simple_lexical_classify_l3(const uint8_t *b, size_t n, SimpleLexicalBlockMasksV1 *o, size_t c);
extern int simple_lexical_classify_l4(const uint8_t *b, size_t n, SimpleLexicalBlockMasksV1 *o, size_t c);

#define ASSERT_TRUE(cond, msg, a, b) do { \
    if (!(cond)) { \
        fprintf(stderr, "FAIL %s: a=%llu b=%llu\n", (msg), (unsigned long long)(a), (unsigned long long)(b)); \
        return 1; \
    } \
} while (0)

static void wr32(uint8_t *p, uint32_t v) { memcpy(p, &v, 4); }
static void wr64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }
static uint32_t rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static int64_t rdi64(const uint8_t *p) { int64_t v; memcpy(&v, p, 8); return v; }
static uint64_t rdu64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }

static uint32_t oracle_div255r(uint32_t v) {
    v += 128u;
    return (v + (v >> 8)) >> 8;
}

static uint32_t oracle_blend_u32(uint32_t s, uint32_t d, int solid) {
    uint32_t sa = (s >> 24) & 0xFFu;
    if (sa == 255u) return s;
    if (sa == 0u) return d;
    uint32_t da = (d >> 24) & 0xFFu;
    uint32_t inv = 255u - sa;
    if (da == 0u) return s;
    if (da != 255u) {
        uint32_t dw = (da * inv + 127u) / 255u;
        uint32_t oa = sa + dw;
        uint32_t out = oa << 24;
        for (int shift = 16; shift >= 0; shift -= 8) {
            uint32_t p = (((s >> shift) & 0xFFu) * sa + 127u) / 255u
                + (((((d >> shift) & 0xFFu) * da + 127u) / 255u) * inv + 127u) / 255u;
            uint32_t v = (p * 255u + (oa >> 1)) / oa;
            out |= (v > 255u ? 255u : v) << shift;
        }
        return out;
    }
    uint32_t out = 0xFF000000u;
    for (int shift = 16; shift >= 0; shift -= 8) {
        uint32_t sc = (s >> shift) & 0xFFu;
        uint32_t dc = (d >> shift) & 0xFFu;
        uint32_t dterm = solid ? (dc * (inv + 1u)) >> 8 : oracle_div255r(dc * inv);
        out |= ((sc * sa + 127u) / 255u + dterm) << shift;
    }
    return out;
}

static int64_t oracle_http_find(uint32_t op, const uint8_t *p, size_t n, uint8_t needle) {
    for (size_t i = 0; i < n; ++i) {
        if (op == SIMPLE_VECTOR_HTTP_FIND_BYTE && p[i] == needle) return (int64_t)i;
        if (op == SIMPLE_VECTOR_HTTP_FIND_CRLF && n - i >= 2 && p[i] == '\r' && p[i + 1] == '\n')
            return (int64_t)i;
    }
    return -1;
}

typedef int32_t (*query_fn_t)(uint64_t, uint64_t);
typedef int64_t (*apply_fn_t)(int64_t, int64_t, int64_t);
typedef uint64_t (*iters_fn_t)(void);
typedef int32_t (*level_fn_t)(void);
typedef int32_t (*reason_fn_t)(char *, uint64_t);

int main(int argc, char **argv) {
    const char *dll_path = (argc > 1)
        ? argv[1]
        : "build/vector-provider-levelled-win/simple_vector_provider_levelled.dll";

    /* 1. Verify Engine2D AVX-512 live on physical CPU */
    ASSERT_TRUE(rt_simd_has_sse(), "has_sse", 0, 0);
    ASSERT_TRUE(rt_simd_has_avx(), "has_avx", 0, 0);
    ASSERT_TRUE(rt_simd_has_avx2(), "has_avx2", 0, 0);
    ASSERT_TRUE(rt_x86_avx512_os_state_usable(), "xcr0_avx512", 0, 0);
    ASSERT_TRUE(rt_simd_has_avx512(), "has_avx512", 0, 0);

    int64_t out[200], dst[200], src[200];
    uint64_t e2d_cases = 0;
    for (int64_t n = 0; n <= 135; ++n) {
        out[0] = 0x1111111111111111LL;
        for (int64_t i = 0; i < n; ++i) out[1 + i] = 0x7777777777777777LL;
        out[1 + n] = 0x2222222222222222LL;
        int64_t cword = (int64_t)((uint64_t)0xff102030u << 3);
        rt_simd_engine2d_neon_reset();
        simd_freestanding_engine2d_fill(out + 1, n, cword);
        if (n >= 8) ASSERT_TRUE(rt_simd_engine2d_neon_hits() == 1, "e2d_fill_hits", n, rt_simd_engine2d_neon_hits());
        ASSERT_TRUE(out[0] == 0x1111111111111111LL && out[1 + n] == 0x2222222222222222LL, "e2d_fill_canary", n, 0);
        for (int64_t i = 0; i < n; ++i) ASSERT_TRUE(out[1 + i] == cword, "e2d_fill_val", out[1 + i], cword);
        e2d_cases++;
    }

    static const uint32_t alphas[] = {0u, 1u, 127u, 128u, 254u, 255u};
    static const int64_t blens[] = {0, 1, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33, 67, 129};
    for (size_t li = 0; li < sizeof(blens) / sizeof(blens[0]); ++li) {
        int64_t n = blens[li];
        for (int shift = 0; shift <= 3; shift += 3) {
            for (int solid = 0; solid <= 1; ++solid) {
                for (int use_const = 0; use_const <= 1; ++use_const) {
                    uint32_t dst_or = (solid && use_const) ? 0xFF000000u : 0u;
                    for (size_t ai = 0; ai < sizeof(alphas) / sizeof(alphas[0]); ++ai) {
                        uint32_t const_s = (alphas[ai] << 24) | 0x004080C0u;
                        for (int64_t i = 0; i < n; ++i) {
                            uint32_t sa = alphas[(ai + (size_t)i) % 6u];
                            uint32_t da = (i % 5 == 0) ? 128u : 255u;
                            uint32_t sp = (sa << 24) | ((uint32_t)((i * 73 + 11) & 0xFFu) << 16)
                                | ((uint32_t)((i * 41 + 23) & 0xFFu) << 8) | (uint32_t)((i * 19 + 37) & 0xFFu);
                            uint32_t dp = (da << 24) | ((uint32_t)((i * 29 + 5) & 0xFFu) << 16)
                                | ((uint32_t)((i * 61 + 17) & 0xFFu) << 8) | (uint32_t)((i * 89 + 3) & 0xFFu);
                            src[i] = (int64_t)((uint64_t)sp << shift);
                            dst[i] = (int64_t)((uint64_t)dp << shift);
                            out[1 + i] = 0;
                        }
                        out[0] = 0x3333333333333333LL;
                        out[1 + n] = 0x4444444444444444LL;
                        simd_freestanding_engine2d_blend(
                            out + 1, dst, use_const ? NULL : src, n,
                            const_s, use_const, solid, shift, dst_or);
                        ASSERT_TRUE(out[0] == 0x3333333333333333LL && out[1 + n] == 0x4444444444444444LL,
                                    "e2d_blend_canary", n, shift);
                        for (int64_t i = 0; i < n; ++i) {
                            uint32_t sp = use_const ? const_s : (uint32_t)((uint64_t)src[i] >> shift);
                            uint32_t dp = (uint32_t)((uint64_t)dst[i] >> shift) | dst_or;
                            uint32_t want = oracle_blend_u32(sp, dp, solid);
                            uint32_t got_rt = simd_freestanding_engine2d_blend_u32(sp, dp, solid);
                            ASSERT_TRUE(got_rt == want, "e2d_scalar_ref", got_rt, want);
                            int64_t want_slot = (int64_t)((uint64_t)want << shift);
                            ASSERT_TRUE(out[1 + i] == want_slot, "e2d_blend_avx512_parity",
                                        (uint64_t)out[1 + i], (uint64_t)want_slot);
                        }
                        e2d_cases++;
                    }
                }
            }
        }
    }

    /* 2. Load levelled vector provider DLL and verify L4 AVX-512 + wire ABI */
    HMODULE dll = LoadLibraryA(dll_path);
    ASSERT_TRUE(dll != NULL, "LoadLibraryA_vector_dll", GetLastError(), 0);
    query_fn_t qfn = (query_fn_t)(void *)GetProcAddress(dll, "simple_provider_query_v1");
    apply_fn_t afn = (apply_fn_t)(void *)GetProcAddress(dll, "simple_vector_apply_v1");
    iters_fn_t ifn = (iters_fn_t)(void *)GetProcAddress(dll, "simple_vector_executed_iterations_v1");
    level_fn_t lfn = (level_fn_t)(void *)GetProcAddress(dll, "simple_vector_selected_level_v1");
    reason_fn_t rfn = (reason_fn_t)(void *)GetProcAddress(dll, "simple_vector_level_reason_v1");
    ASSERT_TRUE(qfn && afn && ifn && lfn && rfn, "dll_exports", 0, 0);

    int32_t sel_level = lfn();
    char reason[64] = {0};
    rfn(reason, sizeof(reason));
    ASSERT_TRUE(sel_level == 4, "dll_level_4", (uint64_t)sel_level, 4);

    uint8_t qreq[44], qres[84];
    memset(qreq, 0, sizeof(qreq));
    wr32(qreq + 0, 44);
    wr64(qreq + 4, SIMPLE_VECTOR_KERNELS_V1_INTERFACE);
    wr32(qreq + 12, 1);
    wr32(qreq + 16, 0);
    wr64(qreq + 20, 1);
    wr64(qreq + 36, UINT64_C(0xF)); /* AND, OR, FIND_BYTE, FIND_CRLF */
    int32_t qrc = qfn((uint64_t)(uintptr_t)qreq, (uint64_t)(uintptr_t)qres);
    ASSERT_TRUE(qrc == 0 && rd32(qres) == 0, "provider_query_v1", (uint64_t)qrc, rd32(qres));
    int64_t handle = (int64_t)rdu64(qres + 16);

    uint32_t a[192], b[192], o[192];
    for (size_t i = 0; i < 192; ++i) {
        a[i] = (uint32_t)(i * 2654435761u) ^ 0x0f0f0f0fu;
        b[i] = (uint32_t)(i * 40503u) ^ 0xa5a55a5au;
    }
    uint64_t dll_bitmap_cases = 0;
    for (size_t n = 0; n <= 135; ++n) {
        for (uint32_t op = SIMPLE_VECTOR_BITMAP_AND_U32; op <= SIMPLE_VECTOR_BITMAP_OR_U32; ++op) {
            uint8_t req[64], res[24];
            memset(req, 0, sizeof(req));
            wr32(req + 0, 64);
            wr32(req + 4, op);
            wr64(req + 8, n ? (uint64_t)(uintptr_t)a : 0);
            wr64(req + 16, (uint64_t)(n * 4));
            wr64(req + 24, n ? (uint64_t)(uintptr_t)b : 0);
            wr64(req + 32, (uint64_t)(n * 4));
            wr64(req + 40, n ? (uint64_t)(uintptr_t)o : 0);
            wr64(req + 48, (uint64_t)(n * 4));
            uint64_t before = ifn();
            int64_t arc = afn(handle, (int64_t)(uintptr_t)req, (int64_t)(uintptr_t)res);
            uint64_t after = ifn();
            ASSERT_TRUE(arc == 0 && rd32(res + 4) == 0, "dll_bitmap_apply", (uint64_t)arc, rd32(res + 4));
            if (n >= 16) ASSERT_TRUE(after - before == n / 16, "dll_bitmap_l4_iters", after - before, n / 16);
            for (size_t i = 0; i < n; ++i) {
                uint32_t want = op == SIMPLE_VECTOR_BITMAP_AND_U32 ? (a[i] & b[i]) : (a[i] | b[i]);
                ASSERT_TRUE(o[i] == want, "dll_bitmap_parity", o[i], want);
            }
            dll_bitmap_cases++;
        }
    }

    uint8_t hbuf[512];
    uint64_t dll_http_cases = 0;
    static const size_t hlens[] = {0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 257};
    for (size_t li = 0; li < sizeof(hlens) / sizeof(hlens[0]); ++li) {
        size_t n = hlens[li];
        for (size_t off = 0; off < 16; off += 5) {
            uint8_t *p = hbuf + off;
            for (unsigned pat = 0; pat < 6; ++pat) {
                memset(hbuf, 0xA5, sizeof(hbuf));
                for (size_t i = 0; i < n; ++i) p[i] = (uint8_t)('a' + (i % 23));
                p[n] = '\n';
                if (pat == 1 && n > 0) p[n - 1] = '\r';
                if (pat == 2 && n > 1) { p[0] = '\r'; p[1] = '\n'; }
                if (pat == 3 && n > 17) { p[15] = '\r'; p[16] = '\n'; }
                if (pat == 4 && n > 65) { p[63] = '\r'; p[64] = '\n'; }
                if (pat == 5 && n > 2) { p[n - 2] = '\r'; p[n - 1] = '\n'; }

                for (int is_crlf = 0; is_crlf <= 1; ++is_crlf) {
                    uint32_t op = is_crlf ? SIMPLE_VECTOR_HTTP_FIND_CRLF : SIMPLE_VECTOR_HTTP_FIND_BYTE;
                    uint8_t req[64], res[24];
                    memset(req, 0, sizeof(req));
                    wr32(req + 0, 64);
                    wr32(req + 4, op);
                    wr64(req + 8, n ? (uint64_t)(uintptr_t)p : 0);
                    wr64(req + 16, (uint64_t)n);
                    wr64(req + 56, is_crlf ? 0 : (uint64_t)'\r');
                    int64_t arc = afn(handle, (int64_t)(uintptr_t)req, (int64_t)(uintptr_t)res);
                    ASSERT_TRUE(arc == 0 && rd32(res + 4) == 0, "dll_http_apply", (uint64_t)arc, rd32(res + 4));
                    int64_t got = rdi64(res + 16);
                    int64_t want = oracle_http_find(op, p, n, '\r');
                    ASSERT_TRUE(got == want, "dll_http_parity", (uint64_t)got, (uint64_t)want);
                    dll_http_cases++;
                }
            }
        }
    }
    FreeLibrary(dll);

    /* 3. Verify lexical_mask_kernels (SSE2 L1, AVX2 L3, AVX-512BW L4) + runtime_simd_lexical */
    static const char seed[] = "fn f(a: [i64]):\n  val s = \"x\\\"y#z\" # c\n  /* b */ {a, b}\n";
    uint8_t lbuf[2100];
    for (size_t i = 0; i < sizeof(lbuf); ++i) {
        lbuf[i] = (uint8_t)seed[i % (sizeof(seed) - 1)];
    }
    SimpleLexicalBlockMasksV1 ref_m[70], got_m[70], l1_m[70], l3_m[70], l4_m[70];
    uint64_t lex_cases = 0;
    int64_t lex_prov = simple_lexical_provider_id();
    ASSERT_TRUE(lex_prov == SIMPLE_LEX_PROVIDER_AVX2, "lex_provider_avx2", (uint64_t)lex_prov, SIMPLE_LEX_PROVIDER_AVX2);
    static const size_t llens[] = {0, 1, 15, 31, 32, 33, 63, 64, 65, 95, 96, 97, 127, 128, 129, 513, 1024, 2049};
    for (size_t li = 0; li < sizeof(llens) / sizeof(llens[0]); ++li) {
        size_t n = llens[li];
        size_t nb = simple_lexical_block_count(n);
        memset(ref_m, 0xA5, sizeof(ref_m));
        memset(got_m, 0x5A, sizeof(got_m));
        memset(l1_m, 0x5A, sizeof(l1_m));
        memset(l3_m, 0x5A, sizeof(l3_m));
        memset(l4_m, 0x5A, sizeof(l4_m));
        ASSERT_TRUE(simple_lexical_classify_scalar(lbuf, n, ref_m, 70) == 0, "lex_scalar", n, 0);
        int64_t rdisp = simple_lexical_classify_span(lbuf, (int64_t)n, got_m, 70);
        ASSERT_TRUE(rdisp == (int64_t)nb, "lex_disp_blocks", (uint64_t)rdisp, (uint64_t)nb);
        ASSERT_TRUE(simple_lexical_classify_l1(lbuf, n, l1_m, 70) == 0, "lex_l1", n, 0);
        ASSERT_TRUE(simple_lexical_classify_l3(lbuf, n, l3_m, 70) == 0, "lex_l3", n, 0);
        ASSERT_TRUE(simple_lexical_classify_l4(lbuf, n, l4_m, 70) == 0, "lex_l4", n, 0);
        for (size_t b_idx = 0; b_idx < nb; ++b_idx) {
            ASSERT_TRUE(memcmp(&ref_m[b_idx], &got_m[b_idx], sizeof(SimpleLexicalBlockMasksV1)) == 0, "lex_disp_eq", n, b_idx);
            ASSERT_TRUE(memcmp(&ref_m[b_idx], &l1_m[b_idx], sizeof(SimpleLexicalBlockMasksV1)) == 0, "lex_l1_eq", n, b_idx);
            ASSERT_TRUE(memcmp(&ref_m[b_idx], &l3_m[b_idx], sizeof(SimpleLexicalBlockMasksV1)) == 0, "lex_l3_eq", n, b_idx);
            ASSERT_TRUE(memcmp(&ref_m[b_idx], &l4_m[b_idx], sizeof(SimpleLexicalBlockMasksV1)) == 0, "lex_l4_eq", n, b_idx);
        }
        lex_cases++;
    }

    printf("SIMD_X86_WIN_LIVE=pass dll_level=%d reason=%s e2d_cases=%llu dll_bitmap_cases=%llu dll_http_cases=%llu lex_cases=%llu lex_prov=%lld\n",
           sel_level, reason, (unsigned long long)e2d_cases, (unsigned long long)dll_bitmap_cases,
           (unsigned long long)dll_http_cases, (unsigned long long)lex_cases, (long long)lex_prov);
    return 0;
}
