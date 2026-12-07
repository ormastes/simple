/* Baseline-ISA dynamic dispatcher for freestanding lexical candidate masks.
 *
 * Compiles cleanly with -std=c11 -ffreestanding at architecture baseline:
 *   - x86-64: -march=x86-64 (CPUID + XCR0 runtime gating for AVX2 / SSE2)
 *   - ARM64 : -march=armv8-a (mandatory NEON)
 *   - RISC-V: -march=rv64gc (getauxval AT_HWCAP 'V' + prctl RVV probe)
 *
 * Zero static constructors (.init_array / .ctors / .CRT$X*), zero TLS,
 * zero libc headers beyond <stdint.h>, <stddef.h>, <stdatomic.h>. */
#include "runtime_simd_lexical.h"
#include <stdatomic.h>

#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
#include <cpuid.h>
#endif
#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
#include <intrin.h>
#endif

#if defined(__riscv) && defined(__linux__) && !defined(SIMPLE_LEXICAL_FREESTANDING)
extern unsigned long getauxval(unsigned long type);
extern int prctl(int option, ...);
#endif

/* ============================================================================
 * Scalar oracle (always compiled, baseline-safe)
 * ============================================================================ */

static inline void lex_classify_block_scalar_one(
        const uint8_t *p, size_t block_len, SimpleLexicalBlockMasksV1 *out) {
    uint32_t sq = 0u, dq = 0u, bs = 0u, hash = 0u;
    uint32_t nl = 0u, slash = 0u, star = 0u, braces = 0u, structural = 0u;

    for (size_t i = 0u; i < block_len; ++i) {
        const uint8_t b = p[i];
        const uint32_t bit = UINT32_C(1) << (unsigned)i;
        if (b == 39u) sq |= bit;
        else if (b == 34u) dq |= bit;
        else if (b == 92u) bs |= bit;
        else if (b == 35u) hash |= bit;
        else if (b == 10u) nl |= bit;
        else if (b == 47u) slash |= bit;
        else if (b == 42u) star |= bit;
        else if (b == 123u || b == 125u) {
            braces |= bit;
            structural |= bit;
        } else if (b == 40u || b == 41u || b == 91u || b == 93u ||
                   b == 44u || b == 58u) {
            structural |= bit;
        }
    }

    out->single_quote = sq;
    out->double_quote = dq;
    out->backslash = bs;
    out->hash = hash;
    out->newline = nl;
    out->slash = slash;
    out->star = star;
    out->braces = braces;
    out->structural_delimiters = structural;
    out->byte_count = (uint32_t)block_len;
}

static int lex_classify_scalar_span(
        const uint8_t *bytes, size_t len, SimpleLexicalBlockMasksV1 *out_blocks) {
    const size_t nblocks = simple_lexical_block_count(len);
    for (size_t b = 0u; b < nblocks; ++b) {
        const size_t offset = b * SIMPLE_LEX_BLOCK_WIDTH;
        const size_t rem = len - offset;
        const size_t blen = rem > SIMPLE_LEX_BLOCK_WIDTH ? SIMPLE_LEX_BLOCK_WIDTH : rem;
        lex_classify_block_scalar_one(bytes + offset, blen, &out_blocks[b]);
    }
    return 0;
}

#if !defined(SIMPLE_LEXICAL_LEVELLED) && !defined(SIMPLE_LEXICAL_NO_SELF_SCALAR)
int simple_lexical_classify_scalar(
        const uint8_t *bytes,
        size_t len,
        SimpleLexicalBlockMasksV1 *out_blocks,
        size_t out_blocks_cap) {
    if (len > 0u && !bytes) return -1;
    const size_t nblocks = simple_lexical_block_count(len);
    if (nblocks > 0u && (!out_blocks || out_blocks_cap < nblocks)) return -1;
    if (len == 0u) return 0;
    return lex_classify_scalar_span(bytes, len, out_blocks);
}
#endif

/* ============================================================================
 * Levelled external kernel declarations OR standalone baseline-safe kernels
 * ============================================================================ */

#if defined(SIMPLE_LEXICAL_LEVELLED)

#if defined(__x86_64__) || defined(_M_X64)
int simple_lexical_classify_l1(const uint8_t *, size_t, SimpleLexicalBlockMasksV1 *, size_t);
int simple_lexical_classify_l3(const uint8_t *, size_t, SimpleLexicalBlockMasksV1 *, size_t);
#else
int simple_lexical_classify_l1(const uint8_t *, size_t, SimpleLexicalBlockMasksV1 *, size_t);
#endif

#else /* Standalone mode: target-isolated SIMD kernels inside this baseline TU */

#if defined(__x86_64__) || defined(_M_X64)
#include <emmintrin.h>

static inline uint32_t lex_sse2_mask32(const __m128i lo, const __m128i hi) {
    const uint32_t m0 = (uint32_t)_mm_movemask_epi8(lo) & UINT32_C(0xFFFF);
    const uint32_t m1 = (uint32_t)_mm_movemask_epi8(hi) & UINT32_C(0xFFFF);
    return m0 | (m1 << 16);
}

static void lex_classify_span_sse2(
        const uint8_t *bytes, size_t len, SimpleLexicalBlockMasksV1 *out_blocks) {
    size_t offset = 0u;
    size_t b = 0u;
    while (len - offset >= 32u) {
        const uint8_t *p = bytes + offset;
        const __m128i v0 = _mm_loadu_si128((const __m128i *)(const void *)p);
        const __m128i v1 = _mm_loadu_si128((const __m128i *)(const void *)(p + 16));

        const __m128i br0 = _mm_or_si128(
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(123)),
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(125)));
        const __m128i br1 = _mm_or_si128(
            _mm_cmpeq_epi8(v1, _mm_set1_epi8(123)),
            _mm_cmpeq_epi8(v1, _mm_set1_epi8(125)));

        const __m128i p0 = _mm_or_si128(
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(40)),
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(41)));
        const __m128i p1 = _mm_or_si128(
            _mm_cmpeq_epi8(v1, _mm_set1_epi8(40)),
            _mm_cmpeq_epi8(v1, _mm_set1_epi8(41)));
        const __m128i k0 = _mm_or_si128(
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(91)),
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(93)));
        const __m128i k1 = _mm_or_si128(
            _mm_cmpeq_epi8(v1, _mm_set1_epi8(91)),
            _mm_cmpeq_epi8(v1, _mm_set1_epi8(93)));
        const __m128i c0 = _mm_or_si128(
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(44)),
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(58)));
        const __m128i c1 = _mm_or_si128(
            _mm_cmpeq_epi8(v1, _mm_set1_epi8(44)),
            _mm_cmpeq_epi8(v1, _mm_set1_epi8(58)));

        const __m128i st0 = _mm_or_si128(br0, _mm_or_si128(_mm_or_si128(p0, k0), c0));
        const __m128i st1 = _mm_or_si128(br1, _mm_or_si128(_mm_or_si128(p1, k1), c1));

        out_blocks[b].single_quote = lex_sse2_mask32(
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(39)), _mm_cmpeq_epi8(v1, _mm_set1_epi8(39)));
        out_blocks[b].double_quote = lex_sse2_mask32(
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(34)), _mm_cmpeq_epi8(v1, _mm_set1_epi8(34)));
        out_blocks[b].backslash = lex_sse2_mask32(
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(92)), _mm_cmpeq_epi8(v1, _mm_set1_epi8(92)));
        out_blocks[b].hash = lex_sse2_mask32(
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(35)), _mm_cmpeq_epi8(v1, _mm_set1_epi8(35)));
        out_blocks[b].newline = lex_sse2_mask32(
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(10)), _mm_cmpeq_epi8(v1, _mm_set1_epi8(10)));
        out_blocks[b].slash = lex_sse2_mask32(
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(47)), _mm_cmpeq_epi8(v1, _mm_set1_epi8(47)));
        out_blocks[b].star = lex_sse2_mask32(
            _mm_cmpeq_epi8(v0, _mm_set1_epi8(42)), _mm_cmpeq_epi8(v1, _mm_set1_epi8(42)));
        out_blocks[b].braces = lex_sse2_mask32(br0, br1);
        out_blocks[b].structural_delimiters = lex_sse2_mask32(st0, st1);
        out_blocks[b].byte_count = 32u;

        offset += 32u;
        b += 1u;
    }
    if (offset < len) {
        lex_classify_block_scalar_one(bytes + offset, len - offset, &out_blocks[b]);
    }
}

#if !(defined(__clang__) && defined(_MSC_VER)) && !defined(SIMPLE_RUNTIME_DISABLE_AVX2)
#include <immintrin.h>
#define SIMPLE_LEX_CAN_AVX2 1
#if (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
#define SIMPLE_LEX_TARGET_AVX2 __attribute__((target("avx2")))
#else
#define SIMPLE_LEX_TARGET_AVX2
#endif

SIMPLE_LEX_TARGET_AVX2
static void lex_classify_span_avx2(
        const uint8_t *bytes, size_t len, SimpleLexicalBlockMasksV1 *out_blocks) {
    size_t offset = 0u;
    size_t b = 0u;
    while (len - offset >= 32u) {
        const __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)(bytes + offset));
        const __m256i braces_v = _mm256_or_si256(
            _mm256_cmpeq_epi8(v, _mm256_set1_epi8(123)),
            _mm256_cmpeq_epi8(v, _mm256_set1_epi8(125)));
        const __m256i p_lr = _mm256_or_si256(
            _mm256_cmpeq_epi8(v, _mm256_set1_epi8(40)),
            _mm256_cmpeq_epi8(v, _mm256_set1_epi8(41)));
        const __m256i b_lr = _mm256_or_si256(
            _mm256_cmpeq_epi8(v, _mm256_set1_epi8(91)),
            _mm256_cmpeq_epi8(v, _mm256_set1_epi8(93)));
        const __m256i c_co = _mm256_or_si256(
            _mm256_cmpeq_epi8(v, _mm256_set1_epi8(44)),
            _mm256_cmpeq_epi8(v, _mm256_set1_epi8(58)));
        const __m256i struct_v = _mm256_or_si256(
            braces_v, _mm256_or_si256(_mm256_or_si256(p_lr, b_lr), c_co));

        out_blocks[b].single_quote = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(39)));
        out_blocks[b].double_quote = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(34)));
        out_blocks[b].backslash = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(92)));
        out_blocks[b].hash = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(35)));
        out_blocks[b].newline = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(10)));
        out_blocks[b].slash = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(47)));
        out_blocks[b].star = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(42)));
        out_blocks[b].braces = (uint32_t)_mm256_movemask_epi8(braces_v);
        out_blocks[b].structural_delimiters = (uint32_t)_mm256_movemask_epi8(struct_v);
        out_blocks[b].byte_count = 32u;

        offset += 32u;
        b += 1u;
    }
    if (offset < len) {
        lex_classify_block_scalar_one(bytes + offset, len - offset, &out_blocks[b]);
    }
}
#else
#define SIMPLE_LEX_CAN_AVX2 0
#endif

#elif defined(__ARM_NEON)
#include <arm_neon.h>

static inline uint32_t lex_neon_mask32(const uint8x16_t m0, const uint8x16_t m1) {
    static const uint8_t bits[16] = {
        1u, 2u, 4u, 8u, 16u, 32u, 64u, 128u,
        1u, 2u, 4u, 8u, 16u, 32u, 64u, 128u
    };
    const uint8x16_t vbits = vld1q_u8(bits);
    const uint8x16_t p0 = vandq_u8(m0, vbits);
    const uint8x16_t p1 = vandq_u8(m1, vbits);
    const uint8x16_t a = vpaddq_u8(p0, p1);
    const uint8x16_t b = vpaddq_u8(a, a);
    const uint8x16_t c = vpaddq_u8(b, b);
#if defined(__AARCH64EB__)
    return (uint32_t)vgetq_lane_u8(c, 0) |
           ((uint32_t)vgetq_lane_u8(c, 1) << 8) |
           ((uint32_t)vgetq_lane_u8(c, 2) << 16) |
           ((uint32_t)vgetq_lane_u8(c, 3) << 24);
#else
    return vgetq_lane_u32(vreinterpretq_u32_u8(c), 0);
#endif
}

static void lex_classify_span_neon(
        const uint8_t *bytes, size_t len, SimpleLexicalBlockMasksV1 *out_blocks) {
    size_t offset = 0u;
    size_t b = 0u;
    while (len - offset >= 32u) {
        const uint8_t *p = bytes + offset;
        const uint8x16_t v0 = vld1q_u8(p);
        const uint8x16_t v1 = vld1q_u8(p + 16);

        const uint8x16_t br0 = vorrq_u8(vceqq_u8(v0, vdupq_n_u8(123u)), vceqq_u8(v0, vdupq_n_u8(125u)));
        const uint8x16_t br1 = vorrq_u8(vceqq_u8(v1, vdupq_n_u8(123u)), vceqq_u8(v1, vdupq_n_u8(125u)));

        const uint8x16_t p0 = vorrq_u8(vceqq_u8(v0, vdupq_n_u8(40u)), vceqq_u8(v0, vdupq_n_u8(41u)));
        const uint8x16_t p1 = vorrq_u8(vceqq_u8(v1, vdupq_n_u8(40u)), vceqq_u8(v1, vdupq_n_u8(41u)));
        const uint8x16_t k0 = vorrq_u8(vceqq_u8(v0, vdupq_n_u8(91u)), vceqq_u8(v0, vdupq_n_u8(93u)));
        const uint8x16_t k1 = vorrq_u8(vceqq_u8(v1, vdupq_n_u8(91u)), vceqq_u8(v1, vdupq_n_u8(93u)));
        const uint8x16_t c0 = vorrq_u8(vceqq_u8(v0, vdupq_n_u8(44u)), vceqq_u8(v0, vdupq_n_u8(58u)));
        const uint8x16_t c1 = vorrq_u8(vceqq_u8(v1, vdupq_n_u8(44u)), vceqq_u8(v1, vdupq_n_u8(58u)));

        const uint8x16_t st0 = vorrq_u8(br0, vorrq_u8(vorrq_u8(p0, k0), c0));
        const uint8x16_t st1 = vorrq_u8(br1, vorrq_u8(vorrq_u8(p1, k1), c1));

        out_blocks[b].single_quote = lex_neon_mask32(
            vceqq_u8(v0, vdupq_n_u8(39u)), vceqq_u8(v1, vdupq_n_u8(39u)));
        out_blocks[b].double_quote = lex_neon_mask32(
            vceqq_u8(v0, vdupq_n_u8(34u)), vceqq_u8(v1, vdupq_n_u8(34u)));
        out_blocks[b].backslash = lex_neon_mask32(
            vceqq_u8(v0, vdupq_n_u8(92u)), vceqq_u8(v1, vdupq_n_u8(92u)));
        out_blocks[b].hash = lex_neon_mask32(
            vceqq_u8(v0, vdupq_n_u8(35u)), vceqq_u8(v1, vdupq_n_u8(35u)));
        out_blocks[b].newline = lex_neon_mask32(
            vceqq_u8(v0, vdupq_n_u8(10u)), vceqq_u8(v1, vdupq_n_u8(10u)));
        out_blocks[b].slash = lex_neon_mask32(
            vceqq_u8(v0, vdupq_n_u8(47u)), vceqq_u8(v1, vdupq_n_u8(47u)));
        out_blocks[b].star = lex_neon_mask32(
            vceqq_u8(v0, vdupq_n_u8(42u)), vceqq_u8(v1, vdupq_n_u8(42u)));
        out_blocks[b].braces = lex_neon_mask32(br0, br1);
        out_blocks[b].structural_delimiters = lex_neon_mask32(st0, st1);
        out_blocks[b].byte_count = 32u;

        offset += 32u;
        b += 1u;
    }
    if (offset < len) {
        lex_classify_block_scalar_one(bytes + offset, len - offset, &out_blocks[b]);
    }
}

#elif defined(__riscv) && defined(__riscv_vector)
#include <riscv_vector.h>

static inline uint32_t lex_rvv_store_mask(vbool8_t m, size_t vl) {
    uint8_t raw[4] = {0u, 0u, 0u, 0u};
    __riscv_vsm_v_b8(raw, m, vl);
    uint32_t w = (uint32_t)raw[0] | ((uint32_t)raw[1] << 8) |
                 ((uint32_t)raw[2] << 16) | ((uint32_t)raw[3] << 24);
    if (vl < 32u) {
        w &= (UINT32_C(1) << (unsigned)vl) - 1u;
    }
    return w;
}

static void lex_classify_span_rvv(
        const uint8_t *bytes, size_t len, SimpleLexicalBlockMasksV1 *out_blocks) {
    const size_t nblocks = simple_lexical_block_count(len);
    for (size_t b = 0u; b < nblocks; ++b) {
        const size_t offset = b * SIMPLE_LEX_BLOCK_WIDTH;
        const size_t rem = len - offset;
        const size_t blen = rem > SIMPLE_LEX_BLOCK_WIDTH ? SIMPLE_LEX_BLOCK_WIDTH : rem;
        const uint8_t *p = bytes + offset;

        uint32_t sq = 0u, dq = 0u, bs = 0u, hash = 0u;
        uint32_t nl = 0u, slash = 0u, star = 0u, braces = 0u, structural = 0u;
        size_t pos = 0u;
        while (pos < blen) {
            const size_t vl = __riscv_vsetvl_e8m1(blen - pos);
            if (!vl) break;
            const vuint8m1_t v = __riscv_vle8_v_u8m1(p + pos, vl);
            const vbool8_t m_br = __riscv_vmor_mm_b8(
                __riscv_vmseq_vx_u8m1_b8(v, 123u, vl),
                __riscv_vmseq_vx_u8m1_b8(v, 125u, vl), vl);
            const vbool8_t m_p = __riscv_vmor_mm_b8(
                __riscv_vmseq_vx_u8m1_b8(v, 40u, vl),
                __riscv_vmseq_vx_u8m1_b8(v, 41u, vl), vl);
            const vbool8_t m_k = __riscv_vmor_mm_b8(
                __riscv_vmseq_vx_u8m1_b8(v, 91u, vl),
                __riscv_vmseq_vx_u8m1_b8(v, 93u, vl), vl);
            const vbool8_t m_c = __riscv_vmor_mm_b8(
                __riscv_vmseq_vx_u8m1_b8(v, 44u, vl),
                __riscv_vmseq_vx_u8m1_b8(v, 58u, vl), vl);
            const vbool8_t m_st = __riscv_vmor_mm_b8(
                m_br, __riscv_vmor_mm_b8(__riscv_vmor_mm_b8(m_p, m_k, vl), m_c, vl), vl);

            sq |= lex_rvv_store_mask(__riscv_vmseq_vx_u8m1_b8(v, 39u, vl), vl) << (unsigned)pos;
            dq |= lex_rvv_store_mask(__riscv_vmseq_vx_u8m1_b8(v, 34u, vl), vl) << (unsigned)pos;
            bs |= lex_rvv_store_mask(__riscv_vmseq_vx_u8m1_b8(v, 92u, vl), vl) << (unsigned)pos;
            hash |= lex_rvv_store_mask(__riscv_vmseq_vx_u8m1_b8(v, 35u, vl), vl) << (unsigned)pos;
            nl |= lex_rvv_store_mask(__riscv_vmseq_vx_u8m1_b8(v, 10u, vl), vl) << (unsigned)pos;
            slash |= lex_rvv_store_mask(__riscv_vmseq_vx_u8m1_b8(v, 47u, vl), vl) << (unsigned)pos;
            star |= lex_rvv_store_mask(__riscv_vmseq_vx_u8m1_b8(v, 42u, vl), vl) << (unsigned)pos;
            braces |= lex_rvv_store_mask(m_br, vl) << (unsigned)pos;
            structural |= lex_rvv_store_mask(m_st, vl) << (unsigned)pos;
            pos += vl;
        }
        out_blocks[b].single_quote = sq;
        out_blocks[b].double_quote = dq;
        out_blocks[b].backslash = bs;
        out_blocks[b].hash = hash;
        out_blocks[b].newline = nl;
        out_blocks[b].slash = slash;
        out_blocks[b].star = star;
        out_blocks[b].braces = braces;
        out_blocks[b].structural_delimiters = structural;
        out_blocks[b].byte_count = (uint32_t)blen;
    }
}
#endif

#endif /* SIMPLE_LEXICAL_LEVELLED */

/* ============================================================================
 * CPU / OS Capability Probe & Cached Selection (Zero Constructors / Zero TLS)
 * ============================================================================ */

enum {
    LEX_REASON_OK = 0,
    LEX_REASON_CPU_MISSING_AVX2 = 1,
    LEX_REASON_XCR0_MISSING_YMM = 2,
    LEX_REASON_RVV_UNAVAILABLE = 3,
    LEX_REASON_RVV_DISABLED_PRCTL = 4,
    LEX_REASON_NO_SIMD = 5
};

static atomic_int g_lex_provider = -1;
static atomic_int g_lex_reason_code = 0;

#if defined(__x86_64__) || defined(_M_X64)
static int probe_x86_avx2(int *reason_code) {
#if defined(SIMPLE_RUNTIME_FORCE_NO_AVX2)
    *reason_code = LEX_REASON_CPU_MISSING_AVX2;
    return 0;
#elif defined(_MSC_VER)
    int info[4];
    __cpuid(info, 0);
    if (info[0] < 7) { *reason_code = LEX_REASON_CPU_MISSING_AVX2; return 0; }
    __cpuid(info, 1);
    const uint32_t osxsave_avx = (1u << 26) | (1u << 27) | (1u << 28);
    if (((uint32_t)info[2] & osxsave_avx) != osxsave_avx) {
        *reason_code = LEX_REASON_XCR0_MISSING_YMM;
        return 0;
    }
    if ((_xgetbv(0) & 0x6u) != 0x6u) {
        *reason_code = LEX_REASON_XCR0_MISSING_YMM;
        return 0;
    }
    __cpuidex(info, 7, 0);
    if (((uint32_t)info[1] & (1u << 5)) == 0u) {
        *reason_code = LEX_REASON_CPU_MISSING_AVX2;
        return 0;
    }
    *reason_code = LEX_REASON_OK;
    return 1;
#elif defined(__GNUC__) || defined(__clang__)
    const unsigned max_leaf = __get_cpuid_max(0, 0);
    if (max_leaf < 7u) { *reason_code = LEX_REASON_CPU_MISSING_AVX2; return 0; }
    unsigned eax = 0u, ebx = 0u, ecx = 0u, edx = 0u;
    if (!__get_cpuid(1, &eax, &ebx, &ecx, &edx)) {
        *reason_code = LEX_REASON_CPU_MISSING_AVX2;
        return 0;
    }
    const unsigned osxsave_avx = (1u << 26) | (1u << 27) | (1u << 28);
    if ((ecx & osxsave_avx) != osxsave_avx) {
        *reason_code = LEX_REASON_XCR0_MISSING_YMM;
        return 0;
    }
    unsigned xlo = 0u, xhi = 0u;
    __asm__ volatile("xgetbv" : "=a"(xlo), "=d"(xhi) : "c"(0));
    const uint64_t xcr0 = ((uint64_t)xhi << 32) | xlo;
    if ((xcr0 & UINT64_C(0x6)) != UINT64_C(0x6)) {
        *reason_code = LEX_REASON_XCR0_MISSING_YMM;
        return 0;
    }
    if (!__get_cpuid_count(7, 0, &eax, &ebx, &ecx, &edx) || (ebx & (1u << 5)) == 0u) {
        *reason_code = LEX_REASON_CPU_MISSING_AVX2;
        return 0;
    }
    *reason_code = LEX_REASON_OK;
    return 1;
#else
    *reason_code = LEX_REASON_CPU_MISSING_AVX2;
    return 0;
#endif
}
#endif

#if defined(__riscv) && __riscv_xlen == 64
#if defined(__linux__) && defined(SIMPLE_LEXICAL_FREESTANDING)
static unsigned long rvv_fs_read_hwcap(void) {
    /* __NR_openat = 56, __NR_read = 63, __NR_close = 57, AT_FDCWD = -100 */
    static const char auxv_path[] = "/proc/self/auxv";
    register long a0 __asm__("a0") = -100L;
    register long a1 __asm__("a1") = (long)auxv_path;
    register long a2 __asm__("a2") = 0L; /* O_RDONLY */
    register long a3 __asm__("a3") = 0L;
    register long a7 __asm__("a7") = 56L;
    __asm__ volatile("ecall" : "+r"(a0) : "r"(a1), "r"(a2), "r"(a3), "r"(a7) : "memory");
    if (a0 < 0) return 0UL;
    const long fd = a0;
    unsigned long hwcap = 0UL;
    uint64_t pairs[16];
    for (;;) {
        register long r0 __asm__("a0") = fd;
        register long r1 __asm__("a1") = (long)pairs;
        register long r2 __asm__("a2") = (long)sizeof(pairs);
        register long r7 __asm__("a7") = 63L;
        __asm__ volatile("ecall" : "+r"(r0) : "r"(r1), "r"(r2), "r"(r7) : "memory");
        if (r0 <= 0) break;
        const size_t n = (size_t)r0 / (2u * sizeof(uint64_t));
        for (size_t i = 0u; i < n; ++i) {
            if (pairs[i * 2u] == 0u) goto done;
            if (pairs[i * 2u] == 16u) { hwcap = (unsigned long)pairs[i * 2u + 1u]; goto done; }
        }
    }
done:
    {
        register long c0 __asm__("a0") = fd;
        register long c7 __asm__("a7") = 57L;
        __asm__ volatile("ecall" : "+r"(c0) : "r"(c7) : "memory");
    }
    return hwcap;
}
static int rvv_fs_prctl_get_v(void) {
    /* __NR_prctl = 167, PR_RISCV_V_GET_CONTROL = 70 */
    register long a0 __asm__("a0") = 70L;
    register long a1 __asm__("a1") = 0L;
    register long a2 __asm__("a2") = 0L;
    register long a3 __asm__("a3") = 0L;
    register long a4 __asm__("a4") = 0L;
    register long a7 __asm__("a7") = 167L;
    __asm__ volatile("ecall" : "+r"(a0) : "r"(a1), "r"(a2), "r"(a3), "r"(a4), "r"(a7) : "memory");
    return (int)a0;
}
#endif

static int probe_riscv_rvv(int *reason_code) {
#if defined(__linux__) && defined(SIMPLE_LEXICAL_FREESTANDING)
    const unsigned long hwcap0 = rvv_fs_read_hwcap();
    if ((hwcap0 & (1UL << ('V' - 'A'))) == 0UL) {
        *reason_code = LEX_REASON_RVV_UNAVAILABLE;
        return 0;
    }
    const int control = rvv_fs_prctl_get_v();
    if (control >= 0 && (control & 3) == 1) {
        *reason_code = LEX_REASON_RVV_DISABLED_PRCTL;
        return 0;
    }
    *reason_code = LEX_REASON_OK;
    return 1;
#elif defined(__linux__)
    const unsigned long hwcap0 = getauxval(16);
    if ((hwcap0 & (1UL << ('V' - 'A'))) == 0UL) {
        *reason_code = LEX_REASON_RVV_UNAVAILABLE;
        return 0;
    }
    const int control = prctl(70, 0, 0, 0, 0);
    if (control >= 0 && (control & 3) == 1) {
        *reason_code = LEX_REASON_RVV_DISABLED_PRCTL;
        return 0;
    }
    *reason_code = LEX_REASON_OK;
    return 1;
#else
    *reason_code = LEX_REASON_RVV_UNAVAILABLE;
    return 0;
#endif
}
#endif

static int select_lexical_provider(int *reason_code) {
#if defined(__x86_64__) || defined(_M_X64)
    int rc = LEX_REASON_OK;
    if (probe_x86_avx2(&rc)) {
#if defined(SIMPLE_LEXICAL_LEVELLED) || SIMPLE_LEX_CAN_AVX2
        *reason_code = LEX_REASON_OK;
        return SIMPLE_LEX_PROVIDER_AVX2;
#else
        *reason_code = LEX_REASON_CPU_MISSING_AVX2;
        return SIMPLE_LEX_PROVIDER_SSE2;
#endif
    }
    *reason_code = rc;
    return SIMPLE_LEX_PROVIDER_SSE2;
#elif defined(__aarch64__) || defined(_M_ARM64) || defined(__ARM_NEON)
    *reason_code = LEX_REASON_OK;
    return SIMPLE_LEX_PROVIDER_NEON;
#elif defined(__riscv) && __riscv_xlen == 64
    int rc = LEX_REASON_RVV_UNAVAILABLE;
    if (probe_riscv_rvv(&rc)) {
#if defined(SIMPLE_LEXICAL_LEVELLED) || defined(__riscv_vector)
        *reason_code = LEX_REASON_OK;
        return SIMPLE_LEX_PROVIDER_RVV;
#else
        *reason_code = LEX_REASON_RVV_UNAVAILABLE;
        return SIMPLE_LEX_PROVIDER_SCALAR;
#endif
    }
    *reason_code = rc;
    return SIMPLE_LEX_PROVIDER_SCALAR;
#else
    *reason_code = LEX_REASON_NO_SIMD;
    return SIMPLE_LEX_PROVIDER_SCALAR;
#endif
}

int64_t simple_lexical_provider_id(void) {
    int p = atomic_load_explicit(&g_lex_provider, memory_order_acquire);
    if (p >= 0) return (int64_t)p;
    int rc = LEX_REASON_OK;
    p = select_lexical_provider(&rc);
    atomic_store_explicit(&g_lex_reason_code, rc, memory_order_relaxed);
    atomic_store_explicit(&g_lex_provider, p, memory_order_release);
    return (int64_t)p;
}

uint64_t simple_lexical_abi_version(void) {
    return SIMPLE_LEXICAL_ABI_VERSION;
}

int64_t simple_lexical_last_dispatch_provider(int64_t len) {
    if (len < (int64_t)SIMPLE_LEX_SMALL_INPUT_MIN) {
        return (int64_t)SIMPLE_LEX_PROVIDER_SCALAR;
    }
    return simple_lexical_provider_id();
}

const char *simple_lexical_provider_name(int64_t provider_id) {
    switch (provider_id) {
    case SIMPLE_LEX_PROVIDER_SSE2: return "sse2";
    case SIMPLE_LEX_PROVIDER_AVX2: return "avx2";
    case SIMPLE_LEX_PROVIDER_AVX512: return "avx512";
    case SIMPLE_LEX_PROVIDER_NEON: return "neon";
    case SIMPLE_LEX_PROVIDER_RVV: return "rvv";
    default: return "scalar";
    }
}

static const char *lex_reason_string(int64_t provider, int reason_code) {
    if (provider == SIMPLE_LEX_PROVIDER_NEON) return "neon";
    if (provider == SIMPLE_LEX_PROVIDER_AVX2) return "avx2";
    if (provider == SIMPLE_LEX_PROVIDER_AVX512) return "avx512";
    if (provider == SIMPLE_LEX_PROVIDER_RVV) return "rvv";
    if (provider == SIMPLE_LEX_PROVIDER_SSE2) {
        if (reason_code == LEX_REASON_XCR0_MISSING_YMM) return "sse2:xcr0-missing-ymm";
        if (reason_code == LEX_REASON_CPU_MISSING_AVX2) return "sse2:cpu-missing-avx2";
        return "sse2";
    }
    if (reason_code == LEX_REASON_RVV_DISABLED_PRCTL) return "scalar:rvv-disabled-prctl";
    if (reason_code == LEX_REASON_RVV_UNAVAILABLE) return "scalar:rvv-unavailable";
    return "scalar";
}

int64_t simple_lexical_provider_reason(char *buf, int64_t size) {
    const int64_t p = simple_lexical_provider_id();
    const int rc = atomic_load_explicit(&g_lex_reason_code, memory_order_relaxed);
    const char *msg = lex_reason_string(p, rc);
    int64_t len = 0;
    while (msg[len]) {
        if (buf && size > 0 && len + 1 < size) {
            buf[len] = msg[len];
        }
        len++;
    }
    if (buf && size > 0) {
        const int64_t term = (len < size) ? len : (size - 1);
        buf[term] = '\0';
    }
    return len;
}

int64_t simple_lexical_provider_reason_bytes(char *buf, int64_t cap, int64_t *out_len) {
    if (!out_len || cap < 0) return -1;
    const int64_t p = simple_lexical_provider_id();
    const int rc = atomic_load_explicit(&g_lex_reason_code, memory_order_relaxed);
    const char *msg = lex_reason_string(p, rc);
    int64_t len = 0;
    while (msg[len]) {
        if (buf && len < cap) {
            buf[len] = msg[len];
        }
        len++;
    }
    *out_len = (len <= cap) ? len : cap;
    return p;
}

int64_t simple_lexical_classify_span(
        const uint8_t *bytes,
        int64_t len,
        SimpleLexicalBlockMasksV1 *out_blocks,
        int64_t out_blocks_cap) {
    if (len < 0 || out_blocks_cap < 0) return -1;
    const size_t ulen = (size_t)len;
    if (ulen > 0u && !bytes) return -1;
    const size_t nblocks = simple_lexical_block_count(ulen);
    if (nblocks > 0u && (!out_blocks || (size_t)out_blocks_cap < nblocks)) return -1;
    if (ulen == 0u) return 0;

    /* Small-input bypass: skip SIMD/dispatch setup for < 64 B spans. */
    if (ulen < SIMPLE_LEX_SMALL_INPUT_MIN) {
        (void)lex_classify_scalar_span(bytes, ulen, out_blocks);
        return (int64_t)nblocks;
    }

    const int64_t p = simple_lexical_provider_id();
#if defined(SIMPLE_LEXICAL_LEVELLED)
    switch (p) {
#if defined(__x86_64__) || defined(_M_X64)
    case SIMPLE_LEX_PROVIDER_AVX2:
        if (simple_lexical_classify_l3(bytes, ulen, out_blocks, (size_t)out_blocks_cap) != 0) return -1;
        return (int64_t)nblocks;
#endif
    case SIMPLE_LEX_PROVIDER_SSE2:
    case SIMPLE_LEX_PROVIDER_NEON:
    case SIMPLE_LEX_PROVIDER_RVV:
        if (simple_lexical_classify_l1(bytes, ulen, out_blocks, (size_t)out_blocks_cap) != 0) return -1;
        return (int64_t)nblocks;
    default:
        (void)lex_classify_scalar_span(bytes, ulen, out_blocks);
        return (int64_t)nblocks;
    }
#else
    switch (p) {
#if defined(__x86_64__) || defined(_M_X64)
#if SIMPLE_LEX_CAN_AVX2
    case SIMPLE_LEX_PROVIDER_AVX2:
        lex_classify_span_avx2(bytes, ulen, out_blocks);
        return (int64_t)nblocks;
#endif
    case SIMPLE_LEX_PROVIDER_SSE2:
        lex_classify_span_sse2(bytes, ulen, out_blocks);
        return (int64_t)nblocks;
#elif defined(__ARM_NEON)
    case SIMPLE_LEX_PROVIDER_NEON:
        lex_classify_span_neon(bytes, ulen, out_blocks);
        return (int64_t)nblocks;
#elif defined(__riscv) && defined(__riscv_vector)
    case SIMPLE_LEX_PROVIDER_RVV:
        lex_classify_span_rvv(bytes, ulen, out_blocks);
        return (int64_t)nblocks;
#endif
    default:
        (void)lex_classify_scalar_span(bytes, ulen, out_blocks);
        return (int64_t)nblocks;
    }
#endif
}

int64_t simple_lexical_classify_span_ptr(
        int64_t bytes_addr,
        int64_t len,
        int64_t out_addr,
        int64_t out_blocks_cap) {
    if (len > 0 && bytes_addr <= 0) return -1;
    if (len > 0 && out_addr <= 0) return -1;
    const uint8_t *bytes = (bytes_addr > 0) ? (const uint8_t *)(uintptr_t)bytes_addr : 0;
    SimpleLexicalBlockMasksV1 *out_blocks =
        (out_addr > 0) ? (SimpleLexicalBlockMasksV1 *)(uintptr_t)out_addr : 0;
    return simple_lexical_classify_span(bytes, len, out_blocks, out_blocks_cap);
}
