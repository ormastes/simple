/* Baseline x86_64 SSE2 HTTP FIND_BYTE / FIND_CRLF kernel TU.
 * No wide load crosses the borrowed span: CRLF uses 16 candidate starts only
 * with >= 17 bytes remaining, so the shifted LF load stays within bounds.
 * Zero static constructors, zero TLS, zero libc. */
#include "bitmap_kernel_private.h"
#if defined(__x86_64__) || defined(_M_X64)
#include <emmintrin.h>

#if defined(_MSC_VER) && !defined(__clang__)
#include <intrin.h>
static inline unsigned simple_http_sse2_ctz32(uint32_t mask) {
    unsigned long idx = 0;
    _BitScanForward(&idx, mask);
    return (unsigned)idx;
}
#else
static inline unsigned simple_http_sse2_ctz32(uint32_t mask) {
    return (unsigned)__builtin_ctz(mask);
}
#endif

uint64_t simple_http_kernel(uint32_t op, const uint8_t *input, size_t bytes,
        uint8_t needle, int64_t *found) {
    *found = -1;
    size_t i = 0;
    uint64_t iterations = 0;
    if (op == SIMPLE_VECTOR_HTTP_FIND_BYTE) {
        const __m128i target = _mm_set1_epi8((char)needle);
        for (; bytes - i >= 16; i += 16) {
            const __m128i data = _mm_loadu_si128((const __m128i *)(const void *)(input + i));
            const uint32_t hits = (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(data, target));
            ++iterations;
            if (hits) {
                *found = (int64_t)(i + (size_t)simple_http_sse2_ctz32(hits));
                return iterations;
            }
        }
        for (; i < bytes; ++i) {
            if (input[i] == needle) {
                *found = (int64_t)i;
                break;
            }
        }
    } else if (op == SIMPLE_VECTOR_HTTP_FIND_CRLF) {
        const __m128i cr = _mm_set1_epi8('\r');
        const __m128i lf = _mm_set1_epi8('\n');
        for (; bytes - i >= 17; i += 16) {
            const __m128i first = _mm_loadu_si128((const __m128i *)(const void *)(input + i));
            const __m128i second = _mm_loadu_si128((const __m128i *)(const void *)(input + i + 1));
            const uint32_t hits = (uint32_t)(
                _mm_movemask_epi8(_mm_cmpeq_epi8(first, cr)) &
                _mm_movemask_epi8(_mm_cmpeq_epi8(second, lf)));
            ++iterations;
            if (hits) {
                *found = (int64_t)(i + (size_t)simple_http_sse2_ctz32(hits));
                return iterations;
            }
        }
        for (; bytes - i >= 2; ++i) {
            if (input[i] == '\r' && input[i + 1] == '\n') {
                *found = (int64_t)i;
                break;
            }
        }
    } else {
        return UINT64_MAX;
    }
    return iterations;
}

#elif defined(SIMPLE_VECTOR_LEVELLED)
#error "http_sse2.c requires an x86_64 target"
#else /* Non-x86_64 syntax-check stub: the build compiles this TU only for x86_64. */
typedef int simple_http_sse2_unused_tu_anchor;
#endif
