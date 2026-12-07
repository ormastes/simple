/* Text kernels, one object per SIMD level: UTF-8 validate / find-invalid /
 * codepoint count, ASCII check and case fold, substring search (first/last).
 *
 * Moved from the static runtime (runtime_simd_utf8.c / _case.c / _search.c,
 * which now keep only portable scalar code): the per-ISA block primitives are
 * the old SSE2 / AVX2 / NEON kernels' bodies, written once against a block
 * width W, and the algorithms are the old ones (the AVX2 ASCII-block skip with
 * a scalar walk that finishes the crossing sequence, now for every op and
 * level; Keiser-Lemire lead-byte count; Mula first+last byte filter). Two
 * deliberate changes: the walk checks Unicode Table 3-7 byte ranges instead
 * of decoding (same verdicts), and FIND_LAST walks blocks from the end
 * instead of scanning the whole haystack forward. AVX-512 (L4) is new: the
 * static runtime never had it. The ISA is chosen by the -march this TU is
 * compiled with, never by target attributes or CPUID here:
 *   __AVX512BW__ (x86-64-v4)  W=64   __AVX2__ (x86-64-v3) W=32
 *   __SSE2__ (x86-64, -v2)    W=16   aarch64 NEON W=16 (+SVE count/ascii)
 *   otherwise portable C that the compiler vectorizes (RVV).
 * Libc-free (the compile lane has no sysroot). No load leaves the span. */
#include "text_kernel_private.h"

typedef uint64_t mask_t;
static inline unsigned ctzm(mask_t m) { return (unsigned)__builtin_ctzll(m); }
static inline unsigned topm(mask_t m) { return 63u - (unsigned)__builtin_clzll(m); }

#if defined(__AVX512BW__)
#include <immintrin.h>
#define W 64u
static inline __m512i ld(const uint8_t *p) { return _mm512_loadu_si512((const void *)p); }
static inline mask_t eq_mask(const uint8_t *p, uint8_t c) {
    return (mask_t)_mm512_cmpeq_epi8_mask(ld(p), _mm512_set1_epi8((char)c));
}
static inline int block_ascii(const uint8_t *p) { return _mm512_movepi8_mask(ld(p)) == 0; }
static inline unsigned block_leads(const uint8_t *p) {
    const __mmask64 cont = _mm512_cmpeq_epi8_mask(
        _mm512_and_si512(ld(p), _mm512_set1_epi8((char)0xC0)), _mm512_set1_epi8((char)0x80));
    return 64u - (unsigned)__builtin_popcountll((uint64_t)cont);
}
static inline void block_case(const uint8_t *s, uint8_t *d, uint8_t first, int upper) {
    const __m512i x = ld(s);
    const __mmask64 in = _mm512_cmp_epu8_mask(_mm512_sub_epi8(x, _mm512_set1_epi8((char)first)),
        _mm512_set1_epi8(26), _MM_CMPINT_LT);
    const __m512i bit5 = _mm512_set1_epi8(0x20);
    const __m512i y = upper ? _mm512_andnot_si512(bit5, x) :_mm512_or_si512(x, bit5);
    _mm512_storeu_si512((void *)d, _mm512_mask_blend_epi8(in, x, y));
}
#elif defined(__AVX2__)
#include <immintrin.h>
#define W 32u
static inline __m256i ld(const uint8_t *p) { return _mm256_loadu_si256((const __m256i *)p); }
static inline mask_t eq_mask(const uint8_t *p, uint8_t c) {
    return (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(ld(p), _mm256_set1_epi8((char)c)));
}
static inline int block_ascii(const uint8_t *p) { return _mm256_movemask_epi8(ld(p)) == 0; }
static inline unsigned block_leads(const uint8_t *p) {
    const __m256i hi = _mm256_and_si256(ld(p), _mm256_set1_epi8((char)0xC0));
    const __m256i cont = _mm256_cmpeq_epi8(hi, _mm256_set1_epi8((char)0x80));
    return 32u - (unsigned)__builtin_popcount((unsigned)_mm256_movemask_epi8(cont));
}
static inline void block_case(const uint8_t *s, uint8_t *d, uint8_t first, int upper) {
    const __m256i x = ld(s);
    const __m256i ge = _mm256_cmpgt_epi8(x, _mm256_set1_epi8((char)(first - 1)));
    const __m256i le = _mm256_cmpgt_epi8(_mm256_set1_epi8((char)(first + 26)), x);
    const __m256i bit5 = _mm256_and_si256(_mm256_and_si256(ge, le), _mm256_set1_epi8(0x20));
    const __m256i y = upper ? _mm256_andnot_si256(bit5, x) : _mm256_or_si256(x, bit5);
    _mm256_storeu_si256((__m256i *)d, y);
}
#elif defined(__SSE2__)
#include <immintrin.h>
#define W 16u
static inline __m128i ld(const uint8_t *p) { return _mm_loadu_si128((const __m128i *)p); }
static inline mask_t eq_mask(const uint8_t *p, uint8_t c) {
    return (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(ld(p), _mm_set1_epi8((char)c)));
}
static inline int block_ascii(const uint8_t *p) { return _mm_movemask_epi8(ld(p)) == 0; }
static inline unsigned block_leads(const uint8_t *p) {
    const __m128i hi = _mm_and_si128(ld(p), _mm_set1_epi8((char)0xC0));
    const __m128i cont = _mm_cmpeq_epi8(hi, _mm_set1_epi8((char)0x80));
    return 16u - (unsigned)__builtin_popcount((unsigned)_mm_movemask_epi8(cont));
}
static inline void block_case(const uint8_t *s, uint8_t *d, uint8_t first, int upper) {
    const __m128i x = ld(s);
    const __m128i ge = _mm_cmpgt_epi8(x, _mm_set1_epi8((char)(first - 1)));
    const __m128i le = _mm_cmplt_epi8(x, _mm_set1_epi8((char)(first + 26)));
    const __m128i bit5 = _mm_and_si128(_mm_and_si128(ge, le), _mm_set1_epi8(0x20));
    const __m128i y = upper ? _mm_andnot_si128(bit5, x) : _mm_or_si128(x, bit5);
    _mm_storeu_si128((__m128i *)d, y);
}
#elif defined(__aarch64__) && defined(__ARM_NEON)
#include <arm_neon.h>
#define W 16u
static inline mask_t eq_mask(const uint8_t *p, uint8_t c) {
    /* Moved neon_movemask: bit k = lane k. */
    static const uint8_t bits[16] = {1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128};
    uint8x16_t m = vandq_u8(vceqq_u8(vld1q_u8(p), vdupq_n_u8(c)), vld1q_u8(bits));
    m = vpaddq_u8(m, m);
    m = vpaddq_u8(m, m);
    m = vpaddq_u8(m, m);
    return (mask_t)vgetq_lane_u8(m, 0) | ((mask_t)vgetq_lane_u8(m, 1) << 8);
}
static inline mask_t eq3_mask(const uint8_t *p0, uint8_t c0,
        const uint8_t *p1, uint8_t c1, const uint8_t *p2, uint8_t c2) {
    const uint8x16_t eq = vandq_u8(
        vandq_u8(vceqq_u8(vld1q_u8(p0), vdupq_n_u8(c0)),
                 vceqq_u8(vld1q_u8(p1), vdupq_n_u8(c1))),
        vceqq_u8(vld1q_u8(p2), vdupq_n_u8(c2)));
    if (!vget_lane_u64(vreinterpret_u64_u8(vshrn_n_u16(vreinterpretq_u16_u8(eq), 4)), 0))
        return 0;
    static const uint8_t bits[16] = {1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128};
    uint8x16_t m = vandq_u8(eq, vld1q_u8(bits));
    m = vpaddq_u8(m, m);
    m = vpaddq_u8(m, m);
    m = vpaddq_u8(m, m);
    return (mask_t)vgetq_lane_u8(m, 0) | ((mask_t)vgetq_lane_u8(m, 1) << 8);
}
static inline int eq_any4(const uint8_t *p, uint8_t c) {
    const uint8x16_t vc = vdupq_n_u8(c);
    const uint8x16_t e0 = vceqq_u8(vld1q_u8(p), vc);
    const uint8x16_t e1 = vceqq_u8(vld1q_u8(p + 16), vc);
    const uint8x16_t e2 = vceqq_u8(vld1q_u8(p + 32), vc);
    const uint8x16_t e3 = vceqq_u8(vld1q_u8(p + 48), vc);
    const uint8x16_t any = vorrq_u8(vorrq_u8(e0, e1), vorrq_u8(e2, e3));
    return vget_lane_u64(vreinterpret_u64_u8(vshrn_n_u16(vreinterpretq_u16_u8(any), 4)), 0) != 0;
}
#define TEXT_EQ3_CUSTOM 1
static inline int block_ascii(const uint8_t *p) { return vmaxvq_u8(vld1q_u8(p)) < 0x80; }
#if !defined(__ARM_FEATURE_SVE) /* SVE levels count with whole-vector predicates */
static inline unsigned block_leads(const uint8_t *p) {
    const uint8x16_t cont = vceqq_u8(vandq_u8(vld1q_u8(p), vdupq_n_u8(0xC0)), vdupq_n_u8(0x80));
    return vaddvq_u8(vandq_u8(vmvnq_u8(cont), vdupq_n_u8(1)));
}
#endif
static inline void block_case(const uint8_t *s, uint8_t *d, uint8_t first, int upper) {
    const uint8x16_t x = vld1q_u8(s);
    const uint8x16_t in = vandq_u8(vcgeq_u8(x, vdupq_n_u8(first)), vcleq_u8(x, vdupq_n_u8((uint8_t)(first + 25))));
    const uint8x16_t bit5 = vandq_u8(in, vdupq_n_u8(0x20));
    vst1q_u8(d, upper ? vbicq_u8(x, bit5) : vorrq_u8(x, bit5));
}
#if defined(__ARM_FEATURE_SVE)
#include <arm_sve.h>
#define TEXT_SVE_SPAN 1
#endif
#else
/* Portable: fixed-trip loops the vectorizer turns into the level's ISA. */
#define W 16u
static inline mask_t eq_mask(const uint8_t *p, uint8_t c) {
    mask_t m = 0;
    for (unsigned j = 0; j < W; ++j) m |= (mask_t)(p[j] == c) << j;
    return m;
}
static inline int block_ascii(const uint8_t *p) {
    uint8_t acc = 0;
    for (unsigned j = 0; j < W; ++j) acc |= p[j];
    return acc < 0x80;
}
static inline unsigned block_leads(const uint8_t *p) {
    unsigned c = 0;
    for (unsigned j = 0; j < W; ++j) c += (p[j] & 0xC0) != 0x80;
    return c;
}
static inline void block_case(const uint8_t *s, uint8_t *d, uint8_t first, int upper) {
    for (unsigned j = 0; j < W; ++j) {
        const uint8_t c = s[j];
        const uint8_t bit5 = (uint8_t)((uint8_t)(c - first) < 26 ? 0x20 : 0);
        d[j] = upper ? (uint8_t)(c & ~bit5) : (uint8_t)(c | bit5);
    }
}
#endif

/* Walk complete sequences from a proven boundary through `end`; the last one
 * may cross `end`. Returns the first invalid offset, or -1 with *next set. */
static int64_t walk_utf8(const uint8_t *d, size_t len, size_t pos, size_t end, size_t *next) {
    /* Unicode Table 3-7: the second byte's range encodes the overlong
     * (E0/F0), surrogate (ED) and > U+10FFFF (F4) rules; same verdicts as
     * decoding the codepoint, without the shifts. */
    while (pos < end && pos < len) {
        const uint8_t b = d[pos];
        if (b < 0x80) { pos++; continue; }
        size_t need;
        uint8_t lo = 0x80, hi = 0xBF;
        if (b < 0xC2) return (int64_t)pos;
        else if (b < 0xE0) need = 2;
        else if (b < 0xF0) { need = 3; if (b == 0xE0) lo = 0xA0; else if (b == 0xED) hi = 0x9F; }
        else if (b < 0xF5) { need = 4; if (b == 0xF0) lo = 0x90; else if (b == 0xF4) hi = 0x8F; }
        else return (int64_t)pos;
        if (len - pos < need || d[pos + 1] < lo || d[pos + 1] > hi) return (int64_t)pos;
        if (need > 2 && (d[pos + 2] & 0xC0) != 0x80) return (int64_t)pos;
        if (need > 3 && (d[pos + 3] & 0xC0) != 0x80) return (int64_t)pos;
        pos += need;
    }
    *next = pos;
    return -1;
}

static int64_t utf8_find_invalid(const uint8_t *d, size_t len) {
    size_t i = 0;
    while (len - i >= W) {
        if (block_ascii(d + i)) { i += W; continue; }
        const int64_t bad = walk_utf8(d, len, i, i + W, &i);
        if (bad >= 0) return bad;
    }
    return walk_utf8(d, len, i, len, &i);
}

static int64_t utf8_count(const uint8_t *d, size_t len) {
    int64_t count = 0;
    size_t i = 0;
#if defined(TEXT_SVE_SPAN)
    for (; i < len; i += svcntb()) {
        const svbool_t pg = svwhilelt_b8_u64(i, len);
        const svuint8_t hi = svand_n_u8_x(pg, svld1_u8(pg, d + i), 0xC0);
        count += (int64_t)(svcntp_b8(pg, pg) - svcntp_b8(pg, svcmpeq_n_u8(pg, hi, 0x80)));
    }
#else
    for (; len - i >= W; i += W) count += block_leads(d + i);
#endif
    for (; i < len; i++) count += (d[i] & 0xC0) != 0x80;
    return count;
}

static int ascii_check(const uint8_t *d, size_t len) {
    size_t i = 0;
#if defined(TEXT_SVE_SPAN)
    for (; i < len; i += svcntb()) {
        const svbool_t pg = svwhilelt_b8_u64(i, len);
        if (svptest_any(pg, svcmpge_n_u8(pg, svld1_u8(pg, d + i), 0x80))) return 0;
    }
#else
    for (; len - i >= W; i += W) if (!block_ascii(d + i)) return 0;
#endif
    for (; i < len; i++) if (d[i] >= 0x80) return 0;
    return 1;
}

static void ascii_case(const uint8_t *s, uint8_t *d, size_t len, int upper) {
    const uint8_t first = upper ? 'a' : 'A';
    size_t i = 0;
    for (; len - i >= W; i += W) block_case(s + i, d + i, first, upper);
    for (; i < len; i++) {
        const uint8_t c = s[i];
        const uint8_t bit5 = (uint8_t)((uint8_t)(c - first) < 26 ? 0x20 : 0);
        d[i] = upper ? (uint8_t)(c & ~bit5) : (uint8_t)(c | bit5);
    }
}

#define FULL_MASK ((W == 64u) ? ~(mask_t)0 : (((mask_t)1 << W) - 1))

#if !defined(TEXT_EQ3_CUSTOM)
static inline mask_t eq3_mask(const uint8_t *p0, uint8_t c0,
        const uint8_t *p1, uint8_t c1, const uint8_t *p2, uint8_t c2) {
    return eq_mask(p0, c0) & eq_mask(p1, c1) & eq_mask(p2, c2);
}
static inline int eq_any4(const uint8_t *p, uint8_t c) {
    return (eq_mask(p, c) | eq_mask(p + W, c) | eq_mask(p + 2u * W, c) | eq_mask(p + 3u * W, c)) != 0;
}
#endif

static int bytes_equal(const uint8_t *a, const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) if (a[i] != b[i]) return 0;
    return 1;
}

/* Select a third interior discriminating index `mid` (0 < mid < span when nlen >= 3).
 * Sets *has_diff = 0 when all bytes in the needle are identical. */
static size_t pick_mid(const uint8_t *n, size_t nlen, int last, int *has_diff) {
    if (nlen <= 1u) { *has_diff = 0; return 0; }
    if (nlen == 2u) { *has_diff = (n[0] != n[1]); return 0; }
    const size_t span = nlen - 1u;
    const uint8_t a = n[0], b = n[span];
    if (!last) {
        for (size_t k = span - 1u; k >= 1u; k--) {
            if (n[k] != a && n[k] != b) { *has_diff = 1; return k; }
        }
    } else {
        for (size_t k = 1u; k < span; k++) {
            if (n[k] != a && n[k] != b) { *has_diff = 1; return k; }
        }
    }
    if (a == b) {
        *has_diff = 0;
        return 0;
    }
    *has_diff = 1;
    if (!last) {
        for (size_t k = span - 1u; k >= 1u; k--) {
            if (n[k] != a) return k;
        }
        return span - 1u;
    }
    for (size_t k = 1u; k < span; k++) {
        if (n[k] != b) return k;
    }
    return 1u;
}

/* O(N) consecutive-run scan when all needle bytes equal `c` (has_diff == 0). */
static int64_t find_first_same(const uint8_t *h, size_t hlen, uint8_t c, size_t nlen) {
    size_t run = 0;
    size_t i = 0;
    for (; hlen - i >= W; i += W) {
        const mask_t eq = eq_mask(h + i, c);
        if (eq == FULL_MASK) {
            run += W;
            if (run >= nlen) return (int64_t)(i + W - run);
        } else if (eq == 0) {
            run = 0;
        } else {
            const unsigned lead = ctzm((~eq) & FULL_MASK);
            if (run + lead >= nlen) return (int64_t)(i - run);
            run = 0;
            unsigned pos = lead;
            mask_t m = eq >> lead;
            while (m) {
                const unsigned z = ctzm(m);
                pos += z;
                m >>= z;
                const unsigned ones = ctzm(~m);
                if (ones >= nlen) return (int64_t)(i + pos);
                if (pos + ones == W) { run = ones; break; }
                pos += ones;
                m >>= ones;
            }
        }
    }
    for (; i < hlen; i++) {
        if (h[i] == c) {
            run++;
            if (run >= nlen) return (int64_t)(i + 1u - run);
        } else {
            run = 0;
        }
    }
    return -1;
}

static int64_t find_last_same(const uint8_t *h, size_t hlen, uint8_t c, size_t nlen) {
    size_t run = 0;
    size_t e = hlen;
    while (e >= W) {
        const size_t b = e - W;
        const mask_t eq = eq_mask(h + b, c);
        if (eq == FULL_MASK) {
            run += W;
            if (run >= nlen) return (int64_t)(b + run - nlen);
        } else if (eq == 0) {
            run = 0;
        } else {
            const unsigned top_zero = topm((~eq) & FULL_MASK);
            const unsigned tail_ones = (W - 1u) - top_zero;
            if (run + tail_ones >= nlen) return (int64_t)(b + W + run - nlen);
            run = 0;
            mask_t m = eq & (((mask_t)1 << top_zero) - 1u);
            while (m) {
                const unsigned hi = topm(m);
                const mask_t span_mask = ((mask_t)1 << (hi + 1u)) - 1u;
                const mask_t inv = (~m) & span_mask;
                if (inv == 0) {
                    const unsigned ones = hi + 1u;
                    if (ones >= nlen) return (int64_t)(b + ones - nlen);
                    run = ones;
                    break;
                }
                const unsigned z = topm(inv);
                const unsigned ones = hi - z;
                if (ones >= nlen) return (int64_t)(b + hi + 1u - nlen);
                m &= ((mask_t)1 << z) - 1u;
            }
        }
        e = b;
    }
    while (e-- > 0) {
        if (h[e] == c) {
            run++;
            if (run >= nlen) return (int64_t)e;
        } else {
            run = 0;
        }
    }
    return -1;
}

/* Libc-free Crochemore-Perrin Two-Way O(N) fallback for pathological high-density candidates. */
static inline uint8_t tw_at(const uint8_t *p, size_t len, size_t i, int rev) {
    return rev ? p[len - 1u - i] : p[i];
}
static size_t tw_max_suf(const uint8_t *x, size_t m, int rev, int gt, size_t *p_out) {
    size_t ms1 = 0, j = 0, k = 1u, p = 1u;
    while (j + k < m) {
        const uint8_t a = tw_at(x, m, j + k, rev);
        const uint8_t b = tw_at(x, m, ms1 + k - 1u, rev);
        if (gt ? (a > b) : (a < b)) {
            j += k;
            k = 1u;
            p = j + 1u - ms1;
        } else if (a == b) {
            if (k != p) k++;
            else { j += p; k = 1u; }
        } else {
            ms1 = j + 1u;
            j = ms1;
            k = 1u;
            p = 1u;
        }
    }
    *p_out = p;
    return ms1;
}
static int64_t twoway_find(const uint8_t *h, size_t hlen, const uint8_t *n, size_t nlen, int rev) {
    if (nlen > hlen) return -1;
    size_t p1 = 0, p2 = 0;
    const size_t l1 = tw_max_suf(n, nlen, rev, 0, &p1);
    const size_t l2 = tw_max_suf(n, nlen, rev, 1, &p2);
    size_t ell, p;
    if (l1 > l2) { ell = l1; p = p1; } else { ell = l2; p = p2; }
    int periodic = 1;
    if (ell > nlen / 2u || p > nlen - ell) {
        periodic = 0;
    } else {
        for (size_t i = 0; i < ell; i++) {
            if (tw_at(n, nlen, i, rev) != tw_at(n, nlen, i + p, rev)) { periodic = 0; break; }
        }
    }
    if (periodic) {
        size_t pos = 0, mem = 0;
        while (pos + nlen <= hlen) {
            size_t i = ell > mem ? ell : mem;
            while (i < nlen && tw_at(n, nlen, i, rev) == tw_at(h, hlen, pos + i, rev)) i++;
            if (i < nlen) {
                pos += i - ell + 1u;
                mem = 0;
            } else {
                i = ell;
                while (i > mem && tw_at(n, nlen, i - 1u, rev) == tw_at(h, hlen, pos + i - 1u, rev)) i--;
                if (i <= mem) return (int64_t)(rev ? (hlen - nlen - pos) : pos);
                pos += p;
                mem = nlen - p;
            }
        }
    } else {
        const size_t q = (ell > nlen - ell ? ell : nlen - ell) + 1u;
        size_t pos = 0;
        while (pos + nlen <= hlen) {
            size_t i = ell;
            while (i < nlen && tw_at(n, nlen, i, rev) == tw_at(h, hlen, pos + i, rev)) i++;
            if (i < nlen) {
                pos += i - ell + 1u;
            } else {
                i = ell;
                while (i > 0 && tw_at(n, nlen, i - 1u, rev) == tw_at(h, hlen, pos + i - 1u, rev)) i--;
                if (i == 0) return (int64_t)(rev ? (hlen - nlen - pos) : pos);
                pos += q;
            }
        }
    }
    return -1;
}

/* Three-byte selective SIMD filter (first, last, discriminating interior byte),
 * sparse-byte 4*W fast prefilter with density fallback, O(N) run-scan for
 * uniform needles, and Two-Way fallback for pathological periodic misses. */
static int64_t find_first(const uint8_t *h, size_t hlen, const uint8_t *n, size_t nlen) {
    if (nlen == 0) return 0;
    if (nlen > hlen) return -1;
    int has_diff = 0;
    const size_t mid = pick_mid(n, nlen, 0, &has_diff);
    if (!has_diff) return find_first_same(h, hlen, n[0], nlen);
    const size_t span = nlen - 1u;
    const uint8_t c0 = n[0], c1 = n[span], cm = n[mid];
    size_t i = 0, blocks = 0, mid_hits = 0, cmp_misses = 0;
    for (; hlen - i >= span + 4u * W; i += 4u * W) {
        blocks++;
        if (eq_any4(h + i + mid, cm)) {
            mid_hits++;
            for (size_t k = 0; k < 4u; k++) {
                const size_t base = i + k * W;
                mask_t m = eq3_mask(h + base, c0, h + base + span, c1, h + base + mid, cm);
                while (m) {
                    const unsigned bit = ctzm(m);
                    if (nlen <= 2u || bytes_equal(h + base + bit + 1u, n + 1, nlen - 2u))
                        return (int64_t)(base + bit);
                    cmp_misses++;
                    if (nlen > 8u && cmp_misses >= 64u) {
                        const size_t start = base + bit + 1u;
                        const int64_t r = twoway_find(h + start, hlen - start, n, nlen, 0);
                        return r >= 0 ? (int64_t)start + r : -1;
                    }
                    m &= m - 1u;
                }
            }
            if (blocks >= 32u && mid_hits * 4u > blocks) { i += 4u * W; break; }
        }
    }
    for (; hlen - i >= span + W; i += W) {
        mask_t m = eq3_mask(h + i, c0, h + i + span, c1, h + i + mid, cm);
        while (m) {
            const unsigned bit = ctzm(m);
            if (nlen <= 2u || bytes_equal(h + i + bit + 1u, n + 1, nlen - 2u))
                return (int64_t)(i + bit);
            cmp_misses++;
            if (nlen > 8u && cmp_misses >= 64u) {
                const size_t start = i + bit + 1u;
                const int64_t r = twoway_find(h + start, hlen - start, n, nlen, 0);
                return r >= 0 ? (int64_t)start + r : -1;
            }
            m &= m - 1u;
        }
    }
    for (; hlen - i >= nlen; i++)
        if (h[i] == c0 && h[i + span] == c1 && h[i + mid] == cm &&
                (nlen <= 2u || bytes_equal(h + i + 1u, n + 1, nlen - 2u)))
            return (int64_t)i;
    return -1;
}

/* Same three-byte filter and O(N) fallbacks walking candidate blocks from the end. */
static int64_t find_last(const uint8_t *h, size_t hlen, const uint8_t *n, size_t nlen) {
    if (nlen == 0) return (int64_t)hlen;
    if (nlen > hlen) return -1;
    int has_diff = 0;
    const size_t mid = pick_mid(n, nlen, 1, &has_diff);
    if (!has_diff) return find_last_same(h, hlen, n[0], nlen);
    const size_t span = nlen - 1u;
    const uint8_t c0 = n[0], c1 = n[span], cm = n[mid];
    size_t e = hlen - span; /* candidate starts are [0, e) */
    size_t blocks = 0, mid_hits = 0, cmp_misses = 0;
    while (e >= 4u * W) {
        const size_t b4 = e - 4u * W;
        blocks++;
        if (eq_any4(h + b4 + mid, cm)) {
            mid_hits++;
            for (size_t k = 4u; k-- > 0;) {
                const size_t b = b4 + k * W;
                mask_t m = eq3_mask(h + b, c0, h + b + span, c1, h + b + mid, cm);
                while (m) {
                    const unsigned bit = topm(m);
                    if (nlen <= 2u || bytes_equal(h + b + bit + 1u, n + 1, nlen - 2u))
                        return (int64_t)(b + bit);
                    cmp_misses++;
                    if (nlen > 8u && cmp_misses >= 64u)
                        return twoway_find(h, b + bit + span, n, nlen, 1);
                    m &= ~((mask_t)1 << bit);
                }
            }
            if (blocks >= 32u && mid_hits * 4u > blocks) { e = b4; break; }
        }
        e = b4;
    }
    while (e >= W) {
        const size_t b = e - W;
        mask_t m = eq3_mask(h + b, c0, h + b + span, c1, h + b + mid, cm);
        while (m) {
            const unsigned bit = topm(m);
            if (nlen <= 2u || bytes_equal(h + b + bit + 1u, n + 1, nlen - 2u))
                return (int64_t)(b + bit);
            cmp_misses++;
            if (nlen > 8u && cmp_misses >= 64u)
                return twoway_find(h, b + bit + span, n, nlen, 1);
            m &= ~((mask_t)1 << bit);
        }
        e = b;
    }
    while (e-- > 0)
        if (h[e] == c0 && h[e + span] == c1 && h[e + mid] == cm &&
                (nlen <= 2u || bytes_equal(h + e + 1u, n + 1, nlen - 2u)))
            return (int64_t)e;
    return -1;
}

int simple_text_kernel(uint32_t op, const uint8_t *a, size_t n,
        const uint8_t *b, size_t bn, uint8_t *out, int64_t *result) {
    switch (op) {
    case SIMPLE_VECTOR_TEXT_UTF8_VALIDATE: *result = utf8_find_invalid(a, n) < 0; return 0;
    case SIMPLE_VECTOR_TEXT_UTF8_FIND_INVALID: *result = utf8_find_invalid(a, n); return 0;
    case SIMPLE_VECTOR_TEXT_UTF8_COUNT: *result = utf8_count(a, n); return 0;
    case SIMPLE_VECTOR_TEXT_ASCII_CHECK: *result = ascii_check(a, n); return 0;
    case SIMPLE_VECTOR_TEXT_ASCII_UPPER:
    case SIMPLE_VECTOR_TEXT_ASCII_LOWER:
        ascii_case(a, out, n, op == SIMPLE_VECTOR_TEXT_ASCII_UPPER);
        *result = 0; return 0;
    case SIMPLE_VECTOR_TEXT_FIND: *result = find_first(a, n, b, bn); return 0;
    case SIMPLE_VECTOR_TEXT_FIND_LAST: *result = find_last(a, n, b, bn); return 0;
    default: return -1;
    }
}
