/* Freestanding static x86-64 Linux parity oracle executable (zero libc sysroot).
 * Links directly against the real levelled vector provider dispatcher/kernels
 * (SSE2 L1, SSE4.2 L2, AVX2 L3, AVX-512 L4, text_level_kernels.c) and
 * runtime_simd_dispatch.c (Engine2D fill/blend SSE2/AVX2/AVX-512), then verifies
 * bit-exact parity against independent scalar oracles under qemu-x86_64:
 *   -cpu qemu64   (admits L1 SSE2)
 *   -cpu Haswell  (admits L3 AVX2)
 *   -cpu max      (admits L4 AVX-512)
 */
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

#ifndef SIMPLE_VECTOR_ENABLE_HTTP
#  define SIMPLE_VECTOR_ENABLE_HTTP 1
#endif
#include "../runtime_simd_dispatch.h"
#include "../providers/vector/vector_level_private.h"
#include "../providers/vector/text_kernel_private.h"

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

/* ---- Minimal Linux x86-64 syscalls + freestanding memory helpers ---- */

static long sys_write(int fd, const void *buf, size_t count) {
    long ret;
    __asm__ volatile(
        "syscall"
        : "=a"(ret)
        : "0"(1L), "D"((long)fd), "S"(buf), "d"(count)
        : "rcx", "r11", "memory");
    return ret;
}

__attribute__((noreturn))
static void sys_exit(int code) {
    __asm__ volatile(
        "syscall"
        :
        : "a"(60L), "D"((long)code)
        : "rcx", "r11", "memory");
    __builtin_unreachable();
}

void *memset(void *dst, int c, size_t n) {
    uint8_t *p = (uint8_t *)dst;
    for (size_t i = 0; i < n; ++i) p[i] = (uint8_t)c;
    return dst;
}

void *memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0; i < n; ++i) d[i] = s[i];
    return dst;
}

void *memmove(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    if (d == s || n == 0) return dst;
    if (d < s) {
        for (size_t i = 0; i < n; ++i) d[i] = s[i];
    } else {
        for (size_t i = n; i > 0; --i) d[i - 1] = s[i - 1];
    }
    return dst;
}

static size_t fs_strlen(const char *s) {
    size_t n = 0;
    while (s[n]) ++n;
    return n;
}

static void print_str(const char *s) {
    (void)sys_write(1, s, fs_strlen(s));
}

static void print_u64(uint64_t v) {
    char buf[24];
    size_t i = 0;
    do {
        buf[i++] = (char)('0' + (v % 10u));
        v /= 10u;
    } while (v);
    char rev[24];
    for (size_t j = 0; j < i; ++j) rev[j] = buf[i - 1 - j];
    (void)sys_write(1, rev, i);
}

static void print_i64(int64_t v) {
    if (v < 0) {
        print_str("-");
        print_u64((uint64_t)(-(v + 1)) + 1u);
    } else {
        print_u64((uint64_t)v);
    }
}

static void fail_at(const char *msg, uint64_t a, uint64_t b) {
    print_str("FAIL ");
    print_str(msg);
    print_str(" a=");
    print_u64(a);
    print_str(" b=");
    print_u64(b);
    print_str("\n");
    sys_exit(1);
}

#define ASSERT_EQ(cond, msg, a, b) do { if (!(cond)) fail_at((msg), (uint64_t)(a), (uint64_t)(b)); } while (0)

/* ---- Independent scalar oracles ---- */

static int64_t oracle_http_find(uint32_t op, const uint8_t *p, size_t n, uint8_t needle) {
    for (size_t i = 0; i < n; ++i) {
        if (op == SIMPLE_VECTOR_HTTP_FIND_BYTE && p[i] == needle) return (int64_t)i;
        if (op == SIMPLE_VECTOR_HTTP_FIND_CRLF && n - i >= 2 && p[i] == '\r' && p[i + 1] == '\n')
            return (int64_t)i;
    }
    return -1;
}

static size_t oracle_utf8_wf_len(const uint8_t *p, size_t avail) {
    const uint8_t b = p[0];
    if (b < 0x80) return 1;
    uint8_t lo = 0x80, hi = 0xBF;
    size_t need = 0;
    if (b >= 0xC2 && b <= 0xDF) need = 2;
    else if (b == 0xE0) { need = 3; lo = 0xA0; }
    else if (b == 0xED) { need = 3; hi = 0x9F; }
    else if (b >= 0xE1 && b <= 0xEF) need = 3;
    else if (b == 0xF0) { need = 4; lo = 0x90; }
    else if (b == 0xF4) { need = 4; hi = 0x8F; }
    else if (b >= 0xF1 && b <= 0xF3) need = 4;
    else return 0;
    if (avail < need) return 0;
    if (p[1] < lo || p[1] > hi) return 0;
    for (size_t j = 2; j < need; ++j)
        if (p[j] < 0x80 || p[j] > 0xBF) return 0;
    return need;
}

static int64_t oracle_utf8_find_invalid(const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n;) {
        size_t l = oracle_utf8_wf_len(p + i, n - i);
        if (!l) return (int64_t)i;
        i += l;
    }
    return -1;
}

static int64_t oracle_utf8_count(const uint8_t *p, size_t n) {
    int64_t c = 0;
    for (size_t i = 0; i < n; ++i) c += (p[i] & 0xC0) != 0x80;
    return c;
}

static int64_t oracle_is_ascii(const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; ++i)
        if (p[i] & 0x80) return 0;
    return 1;
}

static int64_t oracle_text_find(const uint8_t *h, size_t hn, const uint8_t *nd, size_t nn, int last) {
    if (nn == 0) return last ? (int64_t)hn : 0;
    if (nn > hn) return -1;
    int64_t res = -1;
    for (size_t i = 0; i + nn <= hn; ++i) {
        size_t j = 0;
        while (j < nn && h[i + j] == nd[j]) ++j;
        if (j == nn) {
            if (!last) return (int64_t)i;
            res = (int64_t)i;
        }
    }
    return res;
}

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

/* ---- Test suites ---- */

static uint64_t run_bitmap_suite(int level) {
    uint32_t a[192], b[192], o[192];
    for (size_t i = 0; i < 192; ++i) {
        a[i] = (uint32_t)(i * 2654435761u) ^ 0x0f0f0f0fu;
        b[i] = (uint32_t)(i * 40503u) ^ 0xa5a55a5au;
    }
    uint64_t cases = 0;
    for (size_t n = 0; n <= 135; ++n) {
        for (size_t off = 0; off < 16; off += 5) {
            for (uint32_t op = SIMPLE_VECTOR_BITMAP_AND_U32; op <= SIMPLE_VECTOR_BITMAP_OR_U32; ++op) {
                uint32_t *out = o + 1 + off;
                out[-1] = 0xdeadbeefu;
                for (size_t i = 0; i < n; ++i) out[i] = 0xcdcdcdcdu;
                out[n] = 0xfeedfaceu;
                uint64_t iters = simple_bitmap_kernel(op, a + off, b + off, out, n);
                ASSERT_EQ(iters != UINT64_MAX, "bitmap status", op, n);
                if (level == 4 && n >= 16) ASSERT_EQ(iters == n / 16, "bitmap L4 iters", iters, n / 16);
                if (level == 3 && n >= 8) ASSERT_EQ(iters == n / 8, "bitmap L3 iters", iters, n / 8);
                if ((level == 1 || level == 2) && n >= 4) ASSERT_EQ(iters == n / 4, "bitmap L1/L2 iters", iters, n / 4);
                for (size_t i = 0; i < n; ++i) {
                    uint32_t want = op == SIMPLE_VECTOR_BITMAP_AND_U32
                        ? (a[off + i] & b[off + i])
                        : (a[off + i] | b[off + i]);
                    ASSERT_EQ(out[i] == want, "bitmap parity", out[i], want);
                }
                ASSERT_EQ(out[-1] == 0xdeadbeefu && out[n] == 0xfeedfaceu, "bitmap canary", n, off);
                ++cases;
            }
        }
    }
    return cases;
}

static uint64_t run_http_suite(void) {
    uint8_t buf[256];
    uint64_t cases = 0;
    static const size_t lens[] = {0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 135};
    for (size_t li = 0; li < sizeof(lens) / sizeof(lens[0]); ++li) {
        size_t n = lens[li];
        for (size_t off = 0; off < 16; off += 5) {
            uint8_t *p = buf + off;
            for (unsigned pat = 0; pat < 6; ++pat) {
                memset(buf, 0xA5, sizeof(buf));
                for (size_t i = 0; i < n; ++i) p[i] = (uint8_t)('a' + (i % 23));
                /* Plant LF right outside span to ensure wide loads never match past end. */
                p[n] = '\n';
                if (pat == 1 && n > 0) p[n - 1] = '\r'; /* CR at last byte, LF outside */
                if (pat == 2 && n > 1) { p[0] = '\r'; p[1] = '\n'; }
                if (pat == 3 && n > 17) { p[15] = '\r'; p[16] = '\n'; }
                if (pat == 4 && n > 65) { p[63] = '\r'; p[64] = '\n'; }
                if (pat == 5 && n > 2) { p[n - 2] = '\r'; p[n - 1] = '\n'; }

                int64_t found_b = -2, found_crlf = -2;
                uint64_t ib = simple_http_kernel(SIMPLE_VECTOR_HTTP_FIND_BYTE, p, n, '\r', &found_b);
                uint64_t ic = simple_http_kernel(SIMPLE_VECTOR_HTTP_FIND_CRLF, p, n, 0, &found_crlf);
                ASSERT_EQ(ib != UINT64_MAX && ic != UINT64_MAX, "http status", n, pat);
                int64_t want_b = oracle_http_find(SIMPLE_VECTOR_HTTP_FIND_BYTE, p, n, '\r');
                int64_t want_crlf = oracle_http_find(SIMPLE_VECTOR_HTTP_FIND_CRLF, p, n, 0);
                ASSERT_EQ(found_b == want_b, "http find_byte", found_b, want_b);
                ASSERT_EQ(found_crlf == want_crlf, "http find_crlf", found_crlf, want_crlf);
                cases += 2;
            }
        }
    }
    return cases;
}

static uint64_t run_text_suite(void) {
    uint8_t buf[300];
    uint8_t out[300];
    uint64_t cases = 0;

    for (size_t n = 0; n <= 135; ++n) {
        for (size_t i = 0; i < n; ++i) buf[i] = (uint8_t)((i & 1) ? ('a' + (i % 26)) : ('A' + (i % 26)));
        int64_t r = 0;
        ASSERT_EQ(simple_text_kernel(SIMPLE_VECTOR_TEXT_ASCII_CHECK, buf, n, NULL, 0, NULL, &r) == 0, "ascii rc", n, 0);
        ASSERT_EQ(r == oracle_is_ascii(buf, n), "ascii val", r, n);

        memset(out, 0xCC, sizeof(out));
        ASSERT_EQ(simple_text_kernel(SIMPLE_VECTOR_TEXT_ASCII_UPPER, buf, n, NULL, 0, out + 1, &r) == 0, "upper rc", n, 0);
        ASSERT_EQ(out[0] == 0xCC && out[n + 1] == 0xCC, "upper canary", n, 0);
        for (size_t i = 0; i < n; ++i) {
            uint8_t want = (buf[i] >= 'a' && buf[i] <= 'z') ? (uint8_t)(buf[i] - 32) : buf[i];
            ASSERT_EQ(out[1 + i] == want, "upper byte", out[1 + i], want);
        }

        ASSERT_EQ(simple_text_kernel(SIMPLE_VECTOR_TEXT_ASCII_LOWER, buf, n, NULL, 0, out + 1, &r) == 0, "lower rc", n, 0);
        for (size_t i = 0; i < n; ++i) {
            uint8_t want = (buf[i] >= 'A' && buf[i] <= 'Z') ? (uint8_t)(buf[i] + 32) : buf[i];
            ASSERT_EQ(out[1 + i] == want, "lower byte", out[1 + i], want);
        }
        cases += 3;
    }

    /* UTF-8 multi-byte crossing 16/32/64-byte boundaries + ill-formed cases. */
    for (size_t pos = 0; pos <= 68; ++pos) {
        size_t n = pos + 4 + 17;
        memset(buf, 'a', n);
        buf[pos + 0] = 0xF0; buf[pos + 1] = 0x9F; buf[pos + 2] = 0x98; buf[pos + 3] = 0x80;
        int64_t v = -1, inv = -2, cnt = -1, asc = -1;
        ASSERT_EQ(simple_text_kernel(SIMPLE_VECTOR_TEXT_UTF8_VALIDATE, buf, n, NULL, 0, NULL, &v) == 0, "u8 val rc", pos, 0);
        ASSERT_EQ(simple_text_kernel(SIMPLE_VECTOR_TEXT_UTF8_FIND_INVALID, buf, n, NULL, 0, NULL, &inv) == 0, "u8 inv rc", pos, 0);
        ASSERT_EQ(simple_text_kernel(SIMPLE_VECTOR_TEXT_UTF8_COUNT, buf, n, NULL, 0, NULL, &cnt) == 0, "u8 cnt rc", pos, 0);
        ASSERT_EQ(simple_text_kernel(SIMPLE_VECTOR_TEXT_ASCII_CHECK, buf, n, NULL, 0, NULL, &asc) == 0, "u8 asc rc", pos, 0);
        int64_t want_inv = oracle_utf8_find_invalid(buf, n);
        ASSERT_EQ(v == (want_inv < 0), "u8 valid", v, want_inv < 0);
        ASSERT_EQ(inv == want_inv, "u8 inv", inv, want_inv);
        ASSERT_EQ(cnt == oracle_utf8_count(buf, n), "u8 cnt", cnt, oracle_utf8_count(buf, n));
        ASSERT_EQ(asc == 0, "u8 asc", asc, 0);

        /* Corrupt continuation byte. */
        buf[pos + 2] = 0x41;
        ASSERT_EQ(simple_text_kernel(SIMPLE_VECTOR_TEXT_UTF8_VALIDATE, buf, n, NULL, 0, NULL, &v) == 0 && v == 0, "u8 bad val", pos, v);
        ASSERT_EQ(simple_text_kernel(SIMPLE_VECTOR_TEXT_UTF8_FIND_INVALID, buf, n, NULL, 0, NULL, &inv) == 0 && inv == (int64_t)pos, "u8 bad inv", inv, pos);
        cases += 6;
    }

    /* Substring FIND / FIND_LAST including Appendix A distinctive + repetitive needles. */
    static const uint8_t nd1[] = "needle-at-end-xy";
    static const uint8_t nd2[] = "aaaaaaaaaaaaaaxa";
    memset(buf, 'a', 256);
    memcpy(buf + 200, nd1, 16);
    int64_t f1 = -2, l1 = -2;
    ASSERT_EQ(simple_text_kernel(SIMPLE_VECTOR_TEXT_FIND, buf, 256, nd1, 16, NULL, &f1) == 0, "find nd1 rc", f1, 0);
    ASSERT_EQ(simple_text_kernel(SIMPLE_VECTOR_TEXT_FIND_LAST, buf, 256, nd1, 16, NULL, &l1) == 0, "find_last nd1 rc", l1, 0);
    ASSERT_EQ(f1 == oracle_text_find(buf, 256, nd1, 16, 0), "find nd1", f1, 200);
    ASSERT_EQ(l1 == oracle_text_find(buf, 256, nd1, 16, 1), "find_last nd1", l1, 200);

    memset(buf, 'a', 256);
    memcpy(buf + 40, nd2, 16);
    memcpy(buf + 180, nd2, 16);
    int64_t f2 = -2, l2 = -2;
    ASSERT_EQ(simple_text_kernel(SIMPLE_VECTOR_TEXT_FIND, buf, 256, nd2, 16, NULL, &f2) == 0, "find nd2 rc", f2, 0);
    ASSERT_EQ(simple_text_kernel(SIMPLE_VECTOR_TEXT_FIND_LAST, buf, 256, nd2, 16, NULL, &l2) == 0, "find_last nd2 rc", l2, 0);
    ASSERT_EQ(f2 == oracle_text_find(buf, 256, nd2, 16, 0), "find nd2", f2, 40);
    ASSERT_EQ(l2 == oracle_text_find(buf, 256, nd2, 16, 1), "find_last nd2", l2, 180);
    cases += 4;
    return cases;
}

static uint64_t run_engine2d_suite(void) {
    int64_t out[160], dst[160], src[160];
    uint64_t cases = 0;

    for (int64_t n = 0; n <= 135; ++n) {
        out[0] = 0x1111111111111111LL;
        for (int64_t i = 0; i < n; ++i) out[1 + i] = 0x7777777777777777LL;
        out[1 + n] = 0x2222222222222222LL;
        int64_t cword = (int64_t)((uint64_t)0xff102030u << 3);
        rt_simd_engine2d_neon_reset();
        simd_freestanding_engine2d_fill(out + 1, n, cword);
        if (n >= 8) ASSERT_EQ(rt_simd_engine2d_neon_hits() == 1, "e2d fill hits", n, rt_simd_engine2d_neon_hits());
        ASSERT_EQ(out[0] == 0x1111111111111111LL && out[1 + n] == 0x2222222222222222LL, "e2d fill canary", n, 0);
        for (int64_t i = 0; i < n; ++i)
            ASSERT_EQ(out[1 + i] == cword, "e2d fill val", out[1 + i], cword);
        ++cases;
    }

    static const uint32_t alphas[] = {0u, 1u, 127u, 128u, 254u, 255u};
    static const int64_t blens[] = {0, 1, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33, 67};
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
                            uint32_t sp = (sa << 24) | (uint32_t)((i * 73 + 11) & 0xFFu) << 16
                                | (uint32_t)((i * 41 + 23) & 0xFFu) << 8 | (uint32_t)((i * 19 + 37) & 0xFFu);
                            uint32_t dp = (da << 24) | (uint32_t)((i * 29 + 5) & 0xFFu) << 16
                                | (uint32_t)((i * 61 + 17) & 0xFFu) << 8 | (uint32_t)((i * 89 + 3) & 0xFFu);
                            src[i] = (int64_t)((uint64_t)sp << shift);
                            dst[i] = (int64_t)((uint64_t)dp << shift);
                            out[1 + i] = 0;
                        }
                        out[0] = 0x3333333333333333LL;
                        out[1 + n] = 0x4444444444444444LL;
                        simd_freestanding_engine2d_blend(
                            out + 1, dst, use_const ? NULL : src, n,
                            const_s, use_const, solid, shift, dst_or);
                        ASSERT_EQ(out[0] == 0x3333333333333333LL && out[1 + n] == 0x4444444444444444LL,
                                  "e2d blend canary", n, shift);
                        for (int64_t i = 0; i < n; ++i) {
                            uint32_t sp = use_const ? const_s : (uint32_t)((uint64_t)src[i] >> shift);
                            uint32_t dp = (uint32_t)((uint64_t)dst[i] >> shift) | dst_or;
                            uint32_t want = oracle_blend_u32(sp, dp, solid);
                            uint32_t got_rt = simd_freestanding_engine2d_blend_u32(sp, dp, solid);
                            ASSERT_EQ(got_rt == want, "e2d scalar ref", got_rt, want);
                            int64_t want_slot = (int64_t)((uint64_t)want << shift);
                            ASSERT_EQ(out[1 + i] == want_slot, "e2d blend parity", out[1 + i], want_slot);
                        }
                        ++cases;
                    }
                }
            }
        }
    }
    return cases;
}

__attribute__((force_align_arg_pointer))
void _start(void) {
    char reason[64];
    int level = simple_vector_selected_level();
    int rcode = simple_vector_level_reason(reason, sizeof(reason));
    (void)rcode;
    int has_sse = rt_simd_has_sse() ? 1 : 0;
    int has_avx = rt_simd_has_avx() ? 1 : 0;
    int has_avx2 = rt_simd_has_avx2() ? 1 : 0;
    int has_xstate512 = rt_x86_avx512_os_state_usable() ? 1 : 0;
    int has_avx512 = rt_simd_has_avx512() ? 1 : 0;

    ASSERT_EQ(has_sse == 1, "sse mandatory", has_sse, 1);
    /* Verify raw CPUID+XCR0 AVX-512 gating predicates across all failure & pass masks. */
    {
        const uint32_t xsave_avx = (1U << 26) | (1U << 27) | (1U << 28);
        const uint32_t avx512_fbw = (1U << 16) | (1U << 30);
        const uint32_t avx512_full = avx512_fbw | (1U << 17) | (1U << 28) | (1U << 31);
        ASSERT_EQ(simd_x86_avx512_features_from_raw(6, xsave_avx, avx512_full, UINT64_C(0xE6)) == 0U, "avx512 leaf<7", 0, 0);
        ASSERT_EQ(simd_x86_avx512_features_from_raw(7, (1U << 26) | (1U << 27), avx512_full, UINT64_C(0xE6)) == 0U, "avx512 no avx", 0, 0);
        ASSERT_EQ(simd_x86_avx512_features_from_raw(7, xsave_avx, avx512_full, UINT64_C(0x06)) == 0U, "avx512 xcr0=0x06", 0, 0);
        ASSERT_EQ(simd_x86_avx512_features_from_raw(7, xsave_avx, avx512_full, UINT64_C(0x66)) == 0U, "avx512 xcr0=0x66", 0, 0);
        ASSERT_EQ(simd_x86_avx512_features_from_raw(7, xsave_avx, (1U << 16), UINT64_C(0xE6)) == 1U, "avx512f only", 1, 1);
        ASSERT_EQ(simd_x86_avx512_features_from_raw(7, xsave_avx, avx512_fbw, UINT64_C(0xE6)) == 3U, "avx512f+bw", 3, 3);
        ASSERT_EQ(simd_x86_avx512_features_from_raw(7, xsave_avx, avx512_full, UINT64_C(0xE6)) == 7U, "avx512 full", 7, 7);
    }
    if (level >= 3) {
        ASSERT_EQ(has_avx == 1 && has_avx2 == 1, "L3 avx2", has_avx2, level);
    }
    if (level == 4) {
        ASSERT_EQ(has_xstate512 == 1 && has_avx512 == 1, "L4 avx512", has_avx512, level);
    }

    uint64_t bcases = run_bitmap_suite(level);
    uint64_t hcases = run_http_suite();
    uint64_t tcases = run_text_suite();
    uint64_t ecases = run_engine2d_suite();

    print_str("SIMD_X86_QEMU_PARITY=pass level=");
    print_i64((int64_t)level);
    print_str(" reason=");
    print_str(reason);
    print_str(" sse=");
    print_i64(has_sse);
    print_str(" avx2=");
    print_i64(has_avx2);
    print_str(" avx512=");
    print_i64(has_avx512);
    print_str(" bitmap_cases=");
    print_u64(bcases);
    print_str(" http_cases=");
    print_u64(hcases);
    print_str(" text_cases=");
    print_u64(tcases);
    print_str(" engine2d_cases=");
    print_u64(ecases);
    print_str("\n");

    sys_exit(0);
}
