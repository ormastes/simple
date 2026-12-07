/* Freestanding static RISC-V Linux RVV 1.0 parity oracle for:
 *   - src/runtime/providers/vector/text_level_kernels.c
 *   - src/runtime/providers/vector/http_rvv.c
 *   - src/runtime/providers/vector/bitmap_rvv.c
 * Zero libc / zero sysroot: provides _start + Linux ecall sys_write/sys_exit.
 */
#define SIMPLE_VECTOR_ENABLE_HTTP 1
#include "../providers/vector/text_kernel_private.h"
#include "../providers/vector/bitmap_kernel_private.h"
#if defined(__riscv) && defined(__riscv_vector)
#include <riscv_vector.h>
#endif

/* ---- Freestanding Linux RISC-V syscalls & runtime helpers ---- */
static long sys_write(int fd, const void *buf, size_t len) {
#if defined(__riscv)
    register long a0 __asm__("a0") = fd;
    register long a1 __asm__("a1") = (long)buf;
    register long a2 __asm__("a2") = (long)len;
    register long a7 __asm__("a7") = 64; /* __NR_write */
    __asm__ volatile("ecall" : "+r"(a0) : "r"(a1), "r"(a2), "r"(a7) : "memory");
    return a0;
#else
    (void)fd; (void)buf; (void)len;
    return -1;
#endif
}

__attribute__((noreturn)) static void sys_exit(int code) {
#if defined(__riscv)
    register long a0 __asm__("a0") = code;
    register long a7 __asm__("a7") = 93; /* __NR_exit */
    __asm__ volatile("ecall" : : "r"(a0), "r"(a7));
#endif
    __builtin_unreachable();
}

/* Provide memcpy/memset in case -O2 emits libcalls under -nostdlib. */
void *memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0; i < n; i++) d[i] = s[i];
    return dst;
}

void *memset(void *dst, int c, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    for (size_t i = 0; i < n; i++) d[i] = (uint8_t)c;
    return dst;
}

static int bytes_cmp(const uint8_t *a, const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) {
        if (a[i] != b[i]) return (int)a[i] - (int)b[i];
    }
    return 0;
}

static size_t cstr_len(const char *s) {
    size_t n = 0;
    while (s[n]) n++;
    return n;
}

static void put_str(const char *s) {
    sys_write(1, s, cstr_len(s));
}

static void put_u64(uint64_t v) {
    char buf[24];
    size_t n = 0;
    do {
        buf[n++] = (char)('0' + (v % 10u));
        v /= 10u;
    } while (v);
    for (size_t i = 0; i < n / 2u; i++) {
        char t = buf[i];
        buf[i] = buf[n - 1u - i];
        buf[n - 1u - i] = t;
    }
    sys_write(1, buf, n);
}

static void put_i64(int64_t v) {
    if (v < 0) {
        put_str("-");
        put_u64((uint64_t)(-(v + 1)) + 1u);
    } else {
        put_u64((uint64_t)v);
    }
}

static uint64_t g_checks = 0;

static void fail_at(const char *msg, uint64_t a, int64_t got, int64_t want) {
    put_str("FAIL: ");
    put_str(msg);
    put_str(" ctx=");
    put_u64(a);
    put_str(" got=");
    put_i64(got);
    put_str(" want=");
    put_i64(want);
    put_str("\n");
    sys_exit(1);
}

/* ---- Independent scalar oracles ---- */
static size_t ref_wf_len(const uint8_t *p, size_t avail) {
    const uint8_t b = p[0];
    if (b < 0x80) return 1u;
    uint8_t lo = 0x80, hi = 0xBF;
    size_t need;
    if (b >= 0xC2 && b <= 0xDF) need = 2u;
    else if (b == 0xE0) { need = 3u; lo = 0xA0; }
    else if (b == 0xED) { need = 3u; hi = 0x9F; }
    else if (b >= 0xE1 && b <= 0xEF) need = 3u;
    else if (b == 0xF0) { need = 4u; lo = 0x90; }
    else if (b == 0xF4) { need = 4u; hi = 0x8F; }
    else if (b >= 0xF1 && b <= 0xF3) need = 4u;
    else return 0u;
    if (avail < need) return 0u;
    if (p[1] < lo || p[1] > hi) return 0u;
    for (size_t j = 2u; j < need; j++) {
        if (p[j] < 0x80 || p[j] > 0xBF) return 0u;
    }
    return need;
}

static int64_t ref_find_invalid(const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n;) {
        size_t l = ref_wf_len(p + i, n - i);
        if (!l) return (int64_t)i;
        i += l;
    }
    return -1;
}

static int64_t ref_utf8_count(const uint8_t *p, size_t n) {
    int64_t c = 0;
    for (size_t i = 0; i < n; i++) c += (p[i] & 0xC0) != 0x80;
    return c;
}

static int64_t ref_ascii_check(const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; i++) if (p[i] >= 0x80) return 0;
    return 1;
}

static uint8_t ref_case_byte(uint8_t c, int upper) {
    if (upper) return (c >= 'a' && c <= 'z') ? (uint8_t)(c - 32u) : c;
    return (c >= 'A' && c <= 'Z') ? (uint8_t)(c + 32u) : c;
}

static int64_t ref_find(const uint8_t *h, size_t hn, const uint8_t *nd, size_t nn, int last) {
    if (nn == 0u) return last ? (int64_t)hn : 0;
    if (nn > hn) return -1;
    int64_t res = -1;
    for (size_t i = 0; i + nn <= hn; i++) {
        if (bytes_cmp(h + i, nd, nn) == 0) {
            if (!last) return (int64_t)i;
            res = (int64_t)i;
        }
    }
    return res;
}

static int64_t ref_http_find(uint32_t op, const uint8_t *p, size_t n, uint8_t needle) {
    if (op == SIMPLE_VECTOR_HTTP_FIND_BYTE) {
        for (size_t i = 0; i < n; i++) if (p[i] == needle) return (int64_t)i;
        return -1;
    }
    if (n < 2u) return -1;
    for (size_t i = 0; i + 1u < n; i++) {
        if (p[i] == 13u && p[i + 1u] == 10u) return (int64_t)i;
    }
    return -1;
}

/* ---- Check helpers ---- */
static void check_text_utf8_ascii(const uint8_t *p, size_t n, const char *tag) {
    int64_t got = -99;
    const int64_t inv = ref_find_invalid(p, n);
    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_UTF8_VALIDATE, p, n, NULL, 0, NULL, &got) != 0)
        fail_at("utf8_validate rc", n, -1, 0);
    if (got != (inv < 0 ? 1 : 0)) fail_at(tag, n, got, inv < 0 ? 1 : 0);

    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_UTF8_FIND_INVALID, p, n, NULL, 0, NULL, &got) != 0)
        fail_at("utf8_find_invalid rc", n, -1, 0);
    if (got != inv) fail_at(tag, n, got, inv);

    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_UTF8_COUNT, p, n, NULL, 0, NULL, &got) != 0)
        fail_at("utf8_count rc", n, -1, 0);
    const int64_t cnt = ref_utf8_count(p, n);
    if (got != cnt) fail_at("utf8_count", n, got, cnt);

    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_ASCII_CHECK, p, n, NULL, 0, NULL, &got) != 0)
        fail_at("ascii_check rc", n, -1, 0);
    const int64_t asc = ref_ascii_check(p, n);
    if (got != asc) fail_at("ascii_check", n, got, asc);

    g_checks += 4u;
}

static void check_text_case(const uint8_t *p, size_t n, uint8_t *out_buf) {
    for (int upper = 0; upper <= 1; upper++) {
        const uint32_t op = upper ? SIMPLE_VECTOR_TEXT_ASCII_UPPER : SIMPLE_VECTOR_TEXT_ASCII_LOWER;
        out_buf[0] = 0xCD;
        out_buf[n + 1u] = 0xCD;
        for (size_t i = 0; i < n; i++) out_buf[1u + i] = 0x55;
        int64_t res = -1;
        if (simple_text_kernel(op, p, n, NULL, 0, out_buf + 1u, &res) != 0 || res != 0)
            fail_at("ascii_case rc", n, res, 0);
        if (out_buf[0] != 0xCD || out_buf[n + 1u] != 0xCD)
            fail_at("ascii_case guard", n, out_buf[0], 0xCD);
        for (size_t i = 0; i < n; i++) {
            const uint8_t want = ref_case_byte(p[i], upper);
            if (out_buf[1u + i] != want) fail_at("ascii_case byte", i, out_buf[1u + i], want);
        }
        g_checks++;
    }
}

static void check_text_find(const uint8_t *h, size_t hn, const uint8_t *nd, size_t nn) {
    int64_t f1 = -99, f2 = -99;
    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_FIND, h, hn, nd, nn, NULL, &f1) != 0)
        fail_at("find rc", hn, -1, 0);
    const int64_t w1 = ref_find(h, hn, nd, nn, 0);
    if (f1 != w1) fail_at("find_first", hn * 1000u + nn, f1, w1);

    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_FIND_LAST, h, hn, nd, nn, NULL, &f2) != 0)
        fail_at("find_last rc", hn, -1, 0);
    const int64_t w2 = ref_find(h, hn, nd, nn, 1);
    if (f2 != w2) fail_at("find_last", hn * 1000u + nn, f2, w2);

    g_checks += 2u;
}

static uint64_t g_rng = 0x9E3779B97F4A7C15ULL;
static uint64_t next_rng(void) {
    g_rng ^= g_rng << 13;
    g_rng ^= g_rng >> 7;
    g_rng ^= g_rng << 17;
    return g_rng;
}

/* ---- Static test buffers (zero heap allocation needed) ---- */
static uint8_t g_buf[4096 + 128];
static uint8_t g_out[4096 + 128];
static uint8_t g_nd[256];
static uint32_t g_bm_a[540];
static uint32_t g_bm_b[540];
static uint32_t g_bm_out[540];

static void test_empty_and_invalid_ops(void) {
    int64_t res = -99;
    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_UTF8_VALIDATE, NULL, 0, NULL, 0, NULL, &res) != 0 || res != 1)
        fail_at("empty utf8_validate", 0, res, 1);
    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_UTF8_FIND_INVALID, NULL, 0, NULL, 0, NULL, &res) != 0 || res != -1)
        fail_at("empty utf8_find_invalid", 0, res, -1);
    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_UTF8_COUNT, NULL, 0, NULL, 0, NULL, &res) != 0 || res != 0)
        fail_at("empty utf8_count", 0, res, 0);
    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_ASCII_CHECK, NULL, 0, NULL, 0, NULL, &res) != 0 || res != 1)
        fail_at("empty ascii_check", 0, res, 1);
    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_ASCII_UPPER, NULL, 0, NULL, 0, NULL, &res) != 0 || res != 0)
        fail_at("empty ascii_upper", 0, res, 0);
    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_ASCII_LOWER, NULL, 0, NULL, 0, NULL, &res) != 0 || res != 0)
        fail_at("empty ascii_lower", 0, res, 0);
    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_FIND, NULL, 0, NULL, 0, NULL, &res) != 0 || res != 0)
        fail_at("empty find", 0, res, 0);
    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_FIND_LAST, NULL, 0, NULL, 0, NULL, &res) != 0 || res != 0)
        fail_at("empty find_last", 0, res, 0);
    if (simple_text_kernel(SIMPLE_VECTOR_TEXT_FIND, NULL, 0, (const uint8_t *)"a", 1, NULL, &res) != 0 || res != -1)
        fail_at("empty hay find", 0, res, -1);
    if (simple_text_kernel(99u, NULL, 0, NULL, 0, NULL, &res) != -1)
        fail_at("invalid text op", 99, 0, -1);

    /* HTTP bounds & op validation */
    int64_t found = 77;
    if (simple_http_kernel(0u, g_buf, 16, 'a', &found) != UINT64_MAX || found != -1)
        fail_at("http op=0", 0, found, -1);
    if (simple_http_kernel(5u, g_buf, 16, 'a', &found) != UINT64_MAX || found != -1)
        fail_at("http op=5", 5, found, -1);
    if (simple_http_kernel(SIMPLE_VECTOR_HTTP_FIND_BYTE, g_buf, 16, 'a', NULL) != UINT64_MAX)
        fail_at("http null found", 0, 0, -1);
    if (simple_http_kernel(SIMPLE_VECTOR_HTTP_FIND_BYTE, NULL, 1, 'a', &found) != UINT64_MAX || found != -1)
        fail_at("http null input", 1, found, -1);
    if (simple_http_kernel(SIMPLE_VECTOR_HTTP_FIND_BYTE, NULL, 0, 'a', &found) != 0u || found != -1)
        fail_at("http empty byte", 0, found, -1);
    if (simple_http_kernel(SIMPLE_VECTOR_HTTP_FIND_CRLF, NULL, 0, 0, &found) != 0u || found != -1)
        fail_at("http empty crlf", 0, found, -1);

    /* Bitmap bounds & op validation */
    if (simple_bitmap_kernel(0u, g_bm_a, g_bm_b, g_bm_out, 4) != UINT64_MAX)
        fail_at("bitmap op=0", 0, 0, -1);
    if (simple_bitmap_kernel(3u, g_bm_a, g_bm_b, g_bm_out, 4) != UINT64_MAX)
        fail_at("bitmap op=3", 3, 0, -1);
    if (simple_bitmap_kernel(SIMPLE_VECTOR_BITMAP_AND_U32, NULL, g_bm_b, g_bm_out, 4) != UINT64_MAX)
        fail_at("bitmap null a", 4, 0, -1);
    if (simple_bitmap_kernel(SIMPLE_VECTOR_BITMAP_OR_U32, NULL, NULL, NULL, 0) != 0u)
        fail_at("bitmap n=0", 0, 0, 0);

    g_checks += 20u;
}

static void test_utf8_and_case_sweep(void) {
    static const struct { const char *b; size_t n; } bad[] = {
        {"\x80", 1}, {"\xBF", 1}, {"\xC0\x80", 2}, {"\xC1\xBF", 2},
        {"\xE0\x80\x80", 3}, {"\xE0\x9F\xBF", 3}, {"\xF0\x80\x80\x80", 4},
        {"\xF0\x8F\xBF\xBF", 4}, {"\xED\xA0\x80", 3}, {"\xED\xBF\xBF", 3},
        {"\xF4\x90\x80\x80", 4}, {"\xF5\x80\x80\x80", 4}, {"\xF8\x88\x80\x80", 4},
        {"\xFE", 1}, {"\xFF", 1}, {"\xC2", 1}, {"\xE2\x82", 2},
        {"\xF0\x9F\x98", 3}, {"\xC2\x41", 2}, {"\xE2\x28\xA1", 3},
        {"\xF0\x9F\x28\x80", 4}, {"\xC3\xC3", 2}
    };
    static const struct { const char *b; size_t n; } good[] = {
        {"\xC2\x80", 2}, {"\xDF\xBF", 2}, {"\xE0\xA0\x80", 3},
        {"\xED\x9F\xBF", 3}, {"\xEE\x80\x80", 3}, {"\xEF\xBF\xBF", 3},
        {"\xF0\x90\x80\x80", 4}, {"\xF4\x8F\xBF\xBF", 4}, {"\xF0\x9F\x98\x80", 4}
    };
    const size_t nbad = sizeof(bad) / sizeof(bad[0]);
    const size_t ngood = sizeof(good) / sizeof(good[0]);

    /* Full n=0..513 sweep across unaligned offsets 0..63 */
    for (size_t n = 0; n <= 513u; n++) {
        const size_t off = (n * 7u) % 64u;
        uint8_t *p = g_buf + off;
        for (size_t i = 0; i < n; i++) p[i] = (uint8_t)((i * 37u + n) & 0x7Fu);
        p[n] = 0xFF; /* past-end guard */
        check_text_utf8_ascii(p, n, "ascii_sweep");
        for (size_t i = 0; i < n; i++) p[i] = (uint8_t)(i * 37u + n);
        check_text_utf8_ascii(p, n, "allbytes_sweep");
        check_text_case(p, n, g_out);
        if (n > 0u) {
            uint8_t want[520];
            for (size_t i = 0; i < n; i++) want[i] = ref_case_byte(p[i], 1);
            int64_t res = -1;
            if (simple_text_kernel(SIMPLE_VECTOR_TEXT_ASCII_UPPER, p, n, NULL, 0, p, &res) != 0 || res != 0)
                fail_at("inplace upper rc", n, res, 0);
            if (bytes_cmp(p, want, n) != 0) fail_at("inplace upper", n, 0, 1);
            for (size_t i = 0; i < n; i++) want[i] = ref_case_byte(p[i], 0);
            if (simple_text_kernel(SIMPLE_VECTOR_TEXT_ASCII_LOWER, p, n, NULL, 0, p, &res) != 0 || res != 0)
                fail_at("inplace lower rc", n, res, 0);
            if (bytes_cmp(p, want, n) != 0) fail_at("inplace lower", n, 0, 1);
            g_checks += 2u;
        }
    }

    /* Multi-byte valid straddles & invalid classes across vector boundaries */
    static const size_t lens[] = {1, 2, 3, 4, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 257, 513};
    const size_t nlens = sizeof(lens) / sizeof(lens[0]);
    for (size_t li = 0; li < nlens; li++) {
        const size_t n = lens[li];
        const size_t off = (li * 13u) % 64u;
        uint8_t *p = g_buf + off;
        for (int bg = 0; bg < 2; bg++) {
            for (size_t i = 0; i < n; i++) {
                p[i] = bg ? (uint8_t)((i % 3u == 2u) ? 'm' : (i % 3u == 0u ? 0xC3 : 0xA9)) : 'a';
            }
            if (bg && (n % 3u) == 1u) p[n - 1u] = 'z';
            p[n] = 0xFF;
            check_text_utf8_ascii(p, n, "bg_utf8");

            for (size_t pos = 0; pos < n; pos += (n > 65u ? 7u : 1u)) {
                for (size_t k = 0; k < nbad; k++) {
                    uint8_t save[4];
                    memcpy(save, p + pos, 4u);
                    for (size_t j = 0; j < bad[k].n && pos + j < n; j++) {
                        p[pos + j] = (uint8_t)bad[k].b[j];
                    }
                    check_text_utf8_ascii(p, n, "bad_utf8");
                    memcpy(p + pos, save, 4u);
                }
                for (size_t k = 0; k < ngood && !bg; k++) {
                    uint8_t save[4];
                    memcpy(save, p + pos, 4u);
                    for (size_t j = 0; j < good[k].n && pos + j < n; j++) {
                        p[pos + j] = (uint8_t)good[k].b[j];
                    }
                    check_text_utf8_ascii(p, n, "good_utf8");
                    memcpy(p + pos, save, 4u);
                }
            }
        }
    }
}

static void test_text_search_sweep(void) {
    /* 1. Unaligned haystack n=0..513 with distinctive/trapped/past-end needles */
    static const size_t nlens[] = {0, 1, 2, 3, 4, 7, 15, 16, 17, 31, 32, 33, 63, 64, 65, 128};
    const size_t num_nlens = sizeof(nlens) / sizeof(nlens[0]);
    for (size_t ni = 0; ni < num_nlens; ni++) {
        const size_t nn = nlens[ni];
        for (size_t i = 0; i < nn; i++) g_nd[i] = (uint8_t)('A' + (i % 23u));
        for (size_t hn = 0; hn <= 513u; hn += (hn < 70u ? 1u : (hn < 260u ? 7u : 19u))) {
            uint8_t *h = g_buf + (hn % 61u);
            memset(h, 'z', hn + nn + 4u);
            check_text_find(h, hn, g_nd, nn);
            if (nn > 0u) {
                memcpy(h + hn, g_nd, nn); /* just past span */
                check_text_find(h, hn, g_nd, nn);
                memset(h + hn, 'z', nn);
            }
            if (nn > 0u && nn <= hn) {
                /* Start, middle, end, and 1-byte interior trap */
                const size_t positions[3] = {0u, (hn - nn) / 2u, hn - nn};
                for (size_t pi = 0; pi < 3u; pi++) {
                    const size_t pos = positions[pi];
                    memcpy(h + pos, g_nd, nn);
                    if (nn >= 3u) {
                        h[pos + nn / 2u] ^= 1u;
                        check_text_find(h, hn, g_nd, nn);
                        h[pos + nn / 2u] ^= 1u;
                    }
                    check_text_find(h, hn, g_nd, nn);
                    memset(h + pos, 'z', nn);
                }
            }
        }
    }

    /* 2. Uniform needles ('a' x N) across multi-block VLEN boundaries (128/256/512/1024) */
    uint8_t same_nd[130];
    memset(same_nd, 'a', sizeof(same_nd));
    static const size_t same_nlens[] = {1, 2, 15, 16, 17, 32, 64, 65, 128, 129};
    for (size_t si = 0; si < sizeof(same_nlens) / sizeof(same_nlens[0]); si++) {
        const size_t nn = same_nlens[si];
        for (size_t off = 0; off < 17u; off += 4u) {
            uint8_t *h = g_buf + off;
            const size_t hn = 513u;
            for (size_t i = 0; i < hn; i++) {
                h[i] = (nn > 1u && (i % nn) == (nn - 1u)) ? 'x' : 'a';
            }
            check_text_find(h, hn, same_nd, nn);
            memset(h + hn - nn, 'a', nn);
            check_text_find(h, hn, same_nd, nn);
            memset(h, 'a', nn);
            check_text_find(h, hn, same_nd, nn);
            /* Run crossing 64/128/256 boundaries */
            memset(h, 'x', hn);
            if (hn >= 200u + nn) {
                memset(h + 120u, 'a', nn);
                check_text_find(h, hn, same_nd, nn);
            }
        }
    }

    /* 3. Appendix A patterns on 4096-byte haystack */
    const uint8_t c1[] = "needle-at-end-xy";
    const uint8_t c2[] = "aaaaaaaaaaaaaaxa";
    const uint8_t c3[] = "aaaaaaaaaaaaaaaa";
    memset(g_buf, 'a', 4096u);
    check_text_find(g_buf, 4096u, c1, 16u);
    check_text_find(g_buf, 4096u, c2, 16u);
    memcpy(g_buf + 4096u - 16u, c1, 16u);
    check_text_find(g_buf, 4096u, c1, 16u);
    memset(g_buf, 'a', 4096u);
    memcpy(g_buf + 4096u - 16u, c2, 16u);
    check_text_find(g_buf, 4096u, c2, 16u);
    memset(g_buf, 'a', 4096u);
    memcpy(g_buf + 100u, c2, 16u);
    memcpy(g_buf + 3900u, c2, 16u);
    check_text_find(g_buf, 4096u, c2, 16u);

    /* Uniform 16-byte needle on (15*'a' + 'x') near-miss haystack */
    for (size_t i = 0; i < 4096u; i++) g_buf[i] = ((i % 16u) == 15u) ? 'x' : 'a';
    check_text_find(g_buf, 4096u, c3, 16u);
    memcpy(g_buf + 1020u, c3, 16u);
    check_text_find(g_buf, 4096u, c3, 16u);

    /* 4. Density fallback & Two-Way periodic fallback (>64 cmp_misses, nlen > 8) */
    for (size_t i = 0; i < 4096u; i++) g_buf[i] = (i & 1u) ? 'b' : 'a';
    uint8_t per[64];
    for (size_t i = 0; i < 64u; i++) per[i] = (i & 1u) ? 'b' : 'a';
    per[33] = 'c';
    check_text_find(g_buf, 4096u, per, 64u);
    memcpy(g_buf + 500u, per, 64u);
    memcpy(g_buf + 3500u, per, 64u);
    check_text_find(g_buf, 4096u, per, 64u);
    /* Second periodic case where only the very first/last byte matches after 100 misses */
    for (size_t i = 0; i < 4096u; i++) g_buf[i] = (i % 3u == 0u) ? 'a' : ((i % 3u == 1u) ? 'b' : 'c');
    uint8_t per2[19];
    for (size_t i = 0; i < 19u; i++) per2[i] = (i % 3u == 0u) ? 'a' : ((i % 3u == 1u) ? 'b' : 'c');
    per2[9] = 'z';
    check_text_find(g_buf, 4096u, per2, 19u);
    memcpy(g_buf + 3900u, per2, 19u);
    check_text_find(g_buf, 4096u, per2, 19u);

    /* 5. Random pseudo-fuzz across unaligned offsets */
    for (int c = 0; c < 300; c++) {
        const size_t off = (size_t)(next_rng() % 64u);
        const size_t hn = (size_t)(next_rng() % 514u);
        uint8_t *h = g_buf + off;
        for (size_t i = 0; i < hn; i++) h[i] = (uint8_t)('a' + (next_rng() % 4u));
        if (hn > 0u) {
            const size_t s = (size_t)(next_rng() % hn);
            const size_t rem = hn - s;
            const size_t nn = 1u + (size_t)(next_rng() % (rem < 40u ? rem : 40u));
            memcpy(g_nd, h + s, nn);
            check_text_find(h, hn, g_nd, nn);
        }
    }
}

static void test_http_sweep(void) {
    for (size_t n = 0; n <= 513u; n++) {
        const size_t off = (n * 5u) % 64u;
        uint8_t *p = g_buf + off;
        for (size_t i = 0; i < n; i++) p[i] = (uint8_t)('A' + (i % 26u));
        p[n] = '\n'; /* past-end guard: must never match CRLF split across span end */

        /* Absent byte & absent CRLF */
        int64_t f = 0;
        uint64_t it = simple_http_kernel(SIMPLE_VECTOR_HTTP_FIND_BYTE, p, n, ':', &f);
        if (it == UINT64_MAX || f != -1) fail_at("http byte absent", n, f, -1);
        it = simple_http_kernel(SIMPLE_VECTOR_HTTP_FIND_CRLF, p, n, 0, &f);
        if (it == UINT64_MAX || f != -1) fail_at("http crlf absent", n, f, -1);
        g_checks += 2u;

        /* Trailing bare '\r' at p[n-1] with '\n' at p[n] must NOT match */
        if (n > 0u) {
            p[n - 1u] = '\r';
            it = simple_http_kernel(SIMPLE_VECTOR_HTTP_FIND_CRLF, p, n, 0, &f);
            if (it == UINT64_MAX || f != -1) fail_at("http crlf past-end", n, f, -1);
            p[n - 1u] = 'Z';
            g_checks++;
        }

        /* Place needle / CRLF at key offsets including vl splits (15, 31, 63, 127, 255) */
        const size_t probes[] = {0u, 1u, 15u, 16u, 31u, 32u, 63u, 64u, 127u, 128u, 255u, 256u, n > 0u ? n - 1u : 0u, n > 1u ? n - 2u : 0u};
        for (size_t pi = 0; pi < sizeof(probes) / sizeof(probes[0]); pi++) {
            const size_t pos = probes[pi];
            if (pos < n) {
                const uint8_t sv = p[pos];
                p[pos] = ':';
                it = simple_http_kernel(SIMPLE_VECTOR_HTTP_FIND_BYTE, p, n, ':', &f);
                const int64_t want = ref_http_find(SIMPLE_VECTOR_HTTP_FIND_BYTE, p, n, ':');
                if (it == UINT64_MAX || f != want) fail_at("http byte hit", n, f, want);
                p[pos] = sv;
                g_checks++;
            }
            if (pos + 1u < n) {
                const uint8_t s0 = p[pos], s1 = p[pos + 1u];
                /* Also put a decoy '\r' right before pos if pos >= 2 */
                uint8_t s_decoy = 0;
                if (pos >= 2u) { s_decoy = p[pos - 2u]; p[pos - 2u] = '\r'; }
                p[pos] = '\r';
                p[pos + 1u] = '\n';
                it = simple_http_kernel(SIMPLE_VECTOR_HTTP_FIND_CRLF, p, n, 0, &f);
                const int64_t want = ref_http_find(SIMPLE_VECTOR_HTTP_FIND_CRLF, p, n, 0);
                if (it == UINT64_MAX || f != want) fail_at("http crlf hit", n, f, want);
                p[pos] = s0;
                p[pos + 1u] = s1;
                if (pos >= 2u) p[pos - 2u] = s_decoy;
                g_checks++;
            }
        }
    }
}

static void test_bitmap_sweep(void) {
    for (size_t n = 0; n <= 513u; n++) {
        const size_t off_a = (n * 3u) % 8u;
        const size_t off_b = (n * 5u) % 8u;
        const size_t off_o = (n * 7u) % 8u;
        uint32_t *a = g_bm_a + off_a;
        uint32_t *b = g_bm_b + off_b;
        uint32_t *out = g_bm_out + 1u + off_o;

        for (size_t i = 0; i < n; i++) {
            a[i] = (uint32_t)(0xA5A50001u ^ (uint32_t)(i * 2654435761u + n));
            b[i] = (uint32_t)(0x5A5AFF00u ^ (uint32_t)(i * 2246822519u + n));
        }

        for (int is_or = 0; is_or <= 1; is_or++) {
            const uint32_t op = is_or ? SIMPLE_VECTOR_BITMAP_OR_U32 : SIMPLE_VECTOR_BITMAP_AND_U32;
            out[-1] = 0xDEADBEEFu;
            out[n] = 0xCAFEBABEu;
            for (size_t i = 0; i < n; i++) out[i] = 0x11111111u;

            const uint64_t it = simple_bitmap_kernel(op, a, b, out, n);
            if (it == UINT64_MAX) fail_at("bitmap rc", n, -1, 0);
            if (out[-1] != 0xDEADBEEFu || out[n] != 0xCAFEBABEu)
                fail_at("bitmap guard", n, (int64_t)out[n], (int64_t)0xCAFEBABEu);
            for (size_t i = 0; i < n; i++) {
                const uint32_t want = is_or ? (a[i] | b[i]) : (a[i] & b[i]);
                if (out[i] != want) fail_at("bitmap word", i, (int64_t)out[i], (int64_t)want);
            }
            g_checks++;
        }
    }
}

static int run_all(void) {
    test_empty_and_invalid_ops();
    test_utf8_and_case_sweep();
    test_text_search_sweep();
    test_http_sweep();
    test_bitmap_sweep();

    put_str("PASS ");
#if defined(__riscv) && defined(__riscv_vector)
    put_str("vlmax_e8=");
    put_u64((uint64_t)__riscv_vsetvlmax_e8m1());
    put_str(" ");
#endif
    put_str("rvv_oracle_checks=");
    put_u64(g_checks);
    put_str("\n");
    return 0;
}

#if defined(__riscv)
__attribute__((noreturn)) void _start(void) {
    sys_exit(run_all());
}
#else
int main(void) {
    return run_all();
}
#endif
