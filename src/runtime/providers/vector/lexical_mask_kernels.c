/* Freestanding C11 32-byte block lexical candidate-mask kernels.
 *
 * Classifies bytes into the exact 9 published candidate masks matching
 * `lexical_candidate_resolution_v1.spl`:
 *   single_quote ('), double_quote ("), backslash (\), hash (#),
 *   newline (\n), slash (/), star (*), braces ({ | }),
 *   structural_delimiters (( | ) | [ | ] | { | } | , | :).
 *
 * Small inputs (len < 64) bypass SIMD setup and take the direct scalar path.
 * Partial tail blocks (1..31 bytes) never read past `bytes + len` and always
 * zero unused high bits [byte_count..31].
 *
 * Compile with -std=c11 -ffreestanding; zero libc, zero TLS, zero ctors. */
#include "lexical_mask_kernel_private.h"

static inline void simple_lexical_classify_block_scalar_one(
        const uint8_t *p, size_t block_len, SimpleLexicalBlockMasksV1 *out) {
    uint32_t sq = 0u;
    uint32_t dq = 0u;
    uint32_t bs = 0u;
    uint32_t hash = 0u;
    uint32_t nl = 0u;
    uint32_t slash = 0u;
    uint32_t star = 0u;
    uint32_t braces = 0u;
    uint32_t structural = 0u;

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

#if !defined(SIMPLE_LEXICAL_OMIT_SCALAR)
int simple_lexical_classify_scalar(
        const uint8_t *bytes,
        size_t len,
        SimpleLexicalBlockMasksV1 *out_blocks,
        size_t out_blocks_cap) {
    if (len > 0u && !bytes) return -1;
    const size_t nblocks = simple_lexical_block_count(len);
    if (nblocks > 0u && (!out_blocks || out_blocks_cap < nblocks)) return -1;
    if (len == 0u) return 0;

    for (size_t b = 0u; b < nblocks; ++b) {
        const size_t offset = b * SIMPLE_LEX_BLOCK_WIDTH;
        const size_t rem = len - offset;
        const size_t blen = rem > SIMPLE_LEX_BLOCK_WIDTH ? SIMPLE_LEX_BLOCK_WIDTH : rem;
        simple_lexical_classify_block_scalar_one(bytes + offset, blen, &out_blocks[b]);
    }
    return 0;
}
#endif

static int simple_lexical_classify_small_scalar(
        const uint8_t *bytes, size_t len, SimpleLexicalBlockMasksV1 *out_blocks) {
    const size_t nblocks = simple_lexical_block_count(len);
    for (size_t b = 0u; b < nblocks; ++b) {
        const size_t offset = b * SIMPLE_LEX_BLOCK_WIDTH;
        const size_t rem = len - offset;
        const size_t blen = rem > SIMPLE_LEX_BLOCK_WIDTH ? SIMPLE_LEX_BLOCK_WIDTH : rem;
        simple_lexical_classify_block_scalar_one(bytes + offset, blen, &out_blocks[b]);
    }
    return 0;
}

#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX512BW__)
#include <immintrin.h>

static inline void simple_lexical_block64_avx512(
        const uint8_t *p, SimpleLexicalBlockMasksV1 *out0, SimpleLexicalBlockMasksV1 *out1) {
    const __m512i v = _mm512_loadu_si512((const void *)p);
    const uint64_t sq = (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(39));
    const uint64_t dq = (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(34));
    const uint64_t bs = (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(92));
    const uint64_t hash = (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(35));
    const uint64_t nl = (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(10));
    const uint64_t slash = (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(47));
    const uint64_t star = (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(42));
    const uint64_t braces =
        (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(123)) |
        (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(125));
    const uint64_t structural = braces |
        (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(40)) |
        (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(41)) |
        (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(91)) |
        (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(93)) |
        (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(44)) |
        (uint64_t)_mm512_cmpeq_epi8_mask(v, _mm512_set1_epi8(58));

    out0->single_quote = (uint32_t)sq;
    out0->double_quote = (uint32_t)dq;
    out0->backslash = (uint32_t)bs;
    out0->hash = (uint32_t)hash;
    out0->newline = (uint32_t)nl;
    out0->slash = (uint32_t)slash;
    out0->star = (uint32_t)star;
    out0->braces = (uint32_t)braces;
    out0->structural_delimiters = (uint32_t)structural;
    out0->byte_count = 32u;

    out1->single_quote = (uint32_t)(sq >> 32);
    out1->double_quote = (uint32_t)(dq >> 32);
    out1->backslash = (uint32_t)(bs >> 32);
    out1->hash = (uint32_t)(hash >> 32);
    out1->newline = (uint32_t)(nl >> 32);
    out1->slash = (uint32_t)(slash >> 32);
    out1->star = (uint32_t)(star >> 32);
    out1->braces = (uint32_t)(braces >> 32);
    out1->structural_delimiters = (uint32_t)(structural >> 32);
    out1->byte_count = 32u;
}

static inline void simple_lexical_block32_avx512_or_avx2(
        const uint8_t *p, SimpleLexicalBlockMasksV1 *out) {
    const __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)p);
#if defined(__AVX512VL__)
    out->single_quote = (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(39));
    out->double_quote = (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(34));
    out->backslash = (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(92));
    out->hash = (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(35));
    out->newline = (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(10));
    out->slash = (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(47));
    out->star = (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(42));
    const uint32_t braces =
        (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(123)) |
        (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(125));
    out->braces = braces;
    out->structural_delimiters = braces |
        (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(40)) |
        (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(41)) |
        (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(91)) |
        (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(93)) |
        (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(44)) |
        (uint32_t)_mm256_cmpeq_epi8_mask(v, _mm256_set1_epi8(58));
#else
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
    out->single_quote = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(39)));
    out->double_quote = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(34)));
    out->backslash = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(92)));
    out->hash = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(35)));
    out->newline = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(10)));
    out->slash = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(47)));
    out->star = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(42)));
    out->braces = (uint32_t)_mm256_movemask_epi8(braces_v);
    out->structural_delimiters = (uint32_t)_mm256_movemask_epi8(struct_v);
#endif
    out->byte_count = 32u;
}

int simple_lexical_kernel_provider_id(void) { return SIMPLE_LEX_PROVIDER_AVX512; }

int simple_lexical_classify_kernel(
        const uint8_t *bytes,
        size_t len,
        SimpleLexicalBlockMasksV1 *out_blocks,
        size_t out_blocks_cap) {
    if (len > 0u && !bytes) return -1;
    const size_t nblocks = simple_lexical_block_count(len);
    if (nblocks > 0u && (!out_blocks || out_blocks_cap < nblocks)) return -1;
    if (len == 0u) return 0;
    if (len < SIMPLE_LEX_SMALL_INPUT_MIN) {
        return simple_lexical_classify_small_scalar(bytes, len, out_blocks);
    }

    size_t offset = 0u;
    size_t b = 0u;
    while (len - offset >= 64u) {
        simple_lexical_block64_avx512(bytes + offset, &out_blocks[b], &out_blocks[b + 1u]);
        offset += 64u;
        b += 2u;
    }
    if (len - offset >= 32u) {
        simple_lexical_block32_avx512_or_avx2(bytes + offset, &out_blocks[b]);
        offset += 32u;
        b += 1u;
    }
    if (offset < len) {
        simple_lexical_classify_block_scalar_one(bytes + offset, len - offset, &out_blocks[b]);
    }
    return 0;
}

#elif (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
#include <immintrin.h>

static inline void simple_lexical_block32_avx2(
        const uint8_t *p, SimpleLexicalBlockMasksV1 *out) {
    const __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)p);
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

    out->single_quote = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(39)));
    out->double_quote = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(34)));
    out->backslash = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(92)));
    out->hash = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(35)));
    out->newline = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(10)));
    out->slash = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(47)));
    out->star = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(42)));
    out->braces = (uint32_t)_mm256_movemask_epi8(braces_v);
    out->structural_delimiters = (uint32_t)_mm256_movemask_epi8(struct_v);
    out->byte_count = 32u;
}

int simple_lexical_kernel_provider_id(void) { return SIMPLE_LEX_PROVIDER_AVX2; }

int simple_lexical_classify_kernel(
        const uint8_t *bytes,
        size_t len,
        SimpleLexicalBlockMasksV1 *out_blocks,
        size_t out_blocks_cap) {
    if (len > 0u && !bytes) return -1;
    const size_t nblocks = simple_lexical_block_count(len);
    if (nblocks > 0u && (!out_blocks || out_blocks_cap < nblocks)) return -1;
    if (len == 0u) return 0;
    if (len < SIMPLE_LEX_SMALL_INPUT_MIN) {
        return simple_lexical_classify_small_scalar(bytes, len, out_blocks);
    }

    size_t offset = 0u;
    size_t b = 0u;
    while (len - offset >= 32u) {
        simple_lexical_block32_avx2(bytes + offset, &out_blocks[b]);
        offset += 32u;
        b += 1u;
    }
    if (offset < len) {
        simple_lexical_classify_block_scalar_one(bytes + offset, len - offset, &out_blocks[b]);
    }
    return 0;
}

#elif (defined(__x86_64__) || defined(_M_X64)) && defined(__SSE2__)
#include <emmintrin.h>

static inline uint32_t simple_lexical_sse2_mask32(const __m128i lo, const __m128i hi) {
    const uint32_t m0 = (uint32_t)_mm_movemask_epi8(lo) & UINT32_C(0xFFFF);
    const uint32_t m1 = (uint32_t)_mm_movemask_epi8(hi) & UINT32_C(0xFFFF);
    return m0 | (m1 << 16);
}

static inline void simple_lexical_block32_sse2(
        const uint8_t *p, SimpleLexicalBlockMasksV1 *out) {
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

    out->single_quote = simple_lexical_sse2_mask32(
        _mm_cmpeq_epi8(v0, _mm_set1_epi8(39)), _mm_cmpeq_epi8(v1, _mm_set1_epi8(39)));
    out->double_quote = simple_lexical_sse2_mask32(
        _mm_cmpeq_epi8(v0, _mm_set1_epi8(34)), _mm_cmpeq_epi8(v1, _mm_set1_epi8(34)));
    out->backslash = simple_lexical_sse2_mask32(
        _mm_cmpeq_epi8(v0, _mm_set1_epi8(92)), _mm_cmpeq_epi8(v1, _mm_set1_epi8(92)));
    out->hash = simple_lexical_sse2_mask32(
        _mm_cmpeq_epi8(v0, _mm_set1_epi8(35)), _mm_cmpeq_epi8(v1, _mm_set1_epi8(35)));
    out->newline = simple_lexical_sse2_mask32(
        _mm_cmpeq_epi8(v0, _mm_set1_epi8(10)), _mm_cmpeq_epi8(v1, _mm_set1_epi8(10)));
    out->slash = simple_lexical_sse2_mask32(
        _mm_cmpeq_epi8(v0, _mm_set1_epi8(47)), _mm_cmpeq_epi8(v1, _mm_set1_epi8(47)));
    out->star = simple_lexical_sse2_mask32(
        _mm_cmpeq_epi8(v0, _mm_set1_epi8(42)), _mm_cmpeq_epi8(v1, _mm_set1_epi8(42)));
    out->braces = simple_lexical_sse2_mask32(br0, br1);
    out->structural_delimiters = simple_lexical_sse2_mask32(st0, st1);
    out->byte_count = 32u;
}

int simple_lexical_kernel_provider_id(void) { return SIMPLE_LEX_PROVIDER_SSE2; }

int simple_lexical_classify_kernel(
        const uint8_t *bytes,
        size_t len,
        SimpleLexicalBlockMasksV1 *out_blocks,
        size_t out_blocks_cap) {
    if (len > 0u && !bytes) return -1;
    const size_t nblocks = simple_lexical_block_count(len);
    if (nblocks > 0u && (!out_blocks || out_blocks_cap < nblocks)) return -1;
    if (len == 0u) return 0;
    if (len < SIMPLE_LEX_SMALL_INPUT_MIN) {
        return simple_lexical_classify_small_scalar(bytes, len, out_blocks);
    }

    size_t offset = 0u;
    size_t b = 0u;
    while (len - offset >= 32u) {
        simple_lexical_block32_sse2(bytes + offset, &out_blocks[b]);
        offset += 32u;
        b += 1u;
    }
    if (offset < len) {
        simple_lexical_classify_block_scalar_one(bytes + offset, len - offset, &out_blocks[b]);
    }
    return 0;
}

#elif defined(__ARM_NEON)
#include <arm_neon.h>

static inline uint32_t simple_lexical_neon_mask32(const uint8x16_t m0, const uint8x16_t m1) {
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

static inline void simple_lexical_block32_neon(
        const uint8_t *p, SimpleLexicalBlockMasksV1 *out) {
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

    out->single_quote = simple_lexical_neon_mask32(
        vceqq_u8(v0, vdupq_n_u8(39u)), vceqq_u8(v1, vdupq_n_u8(39u)));
    out->double_quote = simple_lexical_neon_mask32(
        vceqq_u8(v0, vdupq_n_u8(34u)), vceqq_u8(v1, vdupq_n_u8(34u)));
    out->backslash = simple_lexical_neon_mask32(
        vceqq_u8(v0, vdupq_n_u8(92u)), vceqq_u8(v1, vdupq_n_u8(92u)));
    out->hash = simple_lexical_neon_mask32(
        vceqq_u8(v0, vdupq_n_u8(35u)), vceqq_u8(v1, vdupq_n_u8(35u)));
    out->newline = simple_lexical_neon_mask32(
        vceqq_u8(v0, vdupq_n_u8(10u)), vceqq_u8(v1, vdupq_n_u8(10u)));
    out->slash = simple_lexical_neon_mask32(
        vceqq_u8(v0, vdupq_n_u8(47u)), vceqq_u8(v1, vdupq_n_u8(47u)));
    out->star = simple_lexical_neon_mask32(
        vceqq_u8(v0, vdupq_n_u8(42u)), vceqq_u8(v1, vdupq_n_u8(42u)));
    out->braces = simple_lexical_neon_mask32(br0, br1);
    out->structural_delimiters = simple_lexical_neon_mask32(st0, st1);
    out->byte_count = 32u;
}

int simple_lexical_kernel_provider_id(void) { return SIMPLE_LEX_PROVIDER_NEON; }

int simple_lexical_classify_kernel(
        const uint8_t *bytes,
        size_t len,
        SimpleLexicalBlockMasksV1 *out_blocks,
        size_t out_blocks_cap) {
    if (len > 0u && !bytes) return -1;
    const size_t nblocks = simple_lexical_block_count(len);
    if (nblocks > 0u && (!out_blocks || out_blocks_cap < nblocks)) return -1;
    if (len == 0u) return 0;
    if (len < SIMPLE_LEX_SMALL_INPUT_MIN) {
        return simple_lexical_classify_small_scalar(bytes, len, out_blocks);
    }

    size_t offset = 0u;
    size_t b = 0u;
    while (len - offset >= 32u) {
        simple_lexical_block32_neon(bytes + offset, &out_blocks[b]);
        offset += 32u;
        b += 1u;
    }
    if (offset < len) {
        simple_lexical_classify_block_scalar_one(bytes + offset, len - offset, &out_blocks[b]);
    }
    return 0;
}

#elif defined(__riscv) && defined(__riscv_vector)
#include <riscv_vector.h>

static inline uint32_t simple_lexical_rvv_store_mask(vbool8_t m, size_t vl) {
    uint8_t raw[4] = {0u, 0u, 0u, 0u};
    __riscv_vsm_v_b8(raw, m, vl);
    uint32_t w = (uint32_t)raw[0] | ((uint32_t)raw[1] << 8) |
                 ((uint32_t)raw[2] << 16) | ((uint32_t)raw[3] << 24);
    if (vl < 32u) {
        w &= (UINT32_C(1) << (unsigned)vl) - 1u;
    }
    return w;
}

static inline void simple_lexical_block_rvv(
        const uint8_t *p, size_t blen, SimpleLexicalBlockMasksV1 *out) {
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

        sq |= simple_lexical_rvv_store_mask(__riscv_vmseq_vx_u8m1_b8(v, 39u, vl), vl) << (unsigned)pos;
        dq |= simple_lexical_rvv_store_mask(__riscv_vmseq_vx_u8m1_b8(v, 34u, vl), vl) << (unsigned)pos;
        bs |= simple_lexical_rvv_store_mask(__riscv_vmseq_vx_u8m1_b8(v, 92u, vl), vl) << (unsigned)pos;
        hash |= simple_lexical_rvv_store_mask(__riscv_vmseq_vx_u8m1_b8(v, 35u, vl), vl) << (unsigned)pos;
        nl |= simple_lexical_rvv_store_mask(__riscv_vmseq_vx_u8m1_b8(v, 10u, vl), vl) << (unsigned)pos;
        slash |= simple_lexical_rvv_store_mask(__riscv_vmseq_vx_u8m1_b8(v, 47u, vl), vl) << (unsigned)pos;
        star |= simple_lexical_rvv_store_mask(__riscv_vmseq_vx_u8m1_b8(v, 42u, vl), vl) << (unsigned)pos;
        braces |= simple_lexical_rvv_store_mask(m_br, vl) << (unsigned)pos;
        structural |= simple_lexical_rvv_store_mask(m_st, vl) << (unsigned)pos;
        pos += vl;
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
    out->byte_count = (uint32_t)blen;
}

int simple_lexical_kernel_provider_id(void) { return SIMPLE_LEX_PROVIDER_RVV; }

int simple_lexical_classify_kernel(
        const uint8_t *bytes,
        size_t len,
        SimpleLexicalBlockMasksV1 *out_blocks,
        size_t out_blocks_cap) {
    if (len > 0u && !bytes) return -1;
    const size_t nblocks = simple_lexical_block_count(len);
    if (nblocks > 0u && (!out_blocks || out_blocks_cap < nblocks)) return -1;
    if (len == 0u) return 0;
    if (len < SIMPLE_LEX_SMALL_INPUT_MIN) {
        return simple_lexical_classify_small_scalar(bytes, len, out_blocks);
    }

    for (size_t b = 0u; b < nblocks; ++b) {
        const size_t offset = b * SIMPLE_LEX_BLOCK_WIDTH;
        const size_t rem = len - offset;
        const size_t blen = rem > SIMPLE_LEX_BLOCK_WIDTH ? SIMPLE_LEX_BLOCK_WIDTH : rem;
        simple_lexical_block_rvv(bytes + offset, blen, &out_blocks[b]);
    }
    return 0;
}

#else

int simple_lexical_kernel_provider_id(void) { return SIMPLE_LEX_PROVIDER_SCALAR; }

int simple_lexical_classify_kernel(
        const uint8_t *bytes,
        size_t len,
        SimpleLexicalBlockMasksV1 *out_blocks,
        size_t out_blocks_cap) {
    if (len > 0u && !bytes) return -1;
    const size_t nblocks = simple_lexical_block_count(len);
    if (nblocks > 0u && (!out_blocks || out_blocks_cap < nblocks)) return -1;
    if (len == 0u) return 0;
    return simple_lexical_classify_small_scalar(bytes, len, out_blocks);
}

#endif
