/* Optional x86_64 AVX2 HTTP FIND_BYTE / FIND_CRLF kernel TU.
 * No wide load crosses the borrowed span: CRLF uses 32 candidate starts only
 * with >= 33 bytes remaining, so the shifted LF load stays within bounds.
 * Zero static constructors, zero TLS, zero libc. */
#include "bitmap_kernel_private.h"
#if ((defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)) || \
     (defined(_M_X64) && defined(_MSC_VER) && (!defined(__clang__) || defined(__AVX2__))))
#include <immintrin.h>

#if (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
#  define SIMPLE_VECTOR_TARGET_AVX2 __attribute__((target("avx2")))
#else
#  define SIMPLE_VECTOR_TARGET_AVX2
#endif

#if defined(_MSC_VER) && !defined(__clang__)
#include <intrin.h>
static inline unsigned simple_http_avx2_ctz32(uint32_t mask) {
    unsigned long idx = 0;
    _BitScanForward(&idx, mask);
    return (unsigned)idx;
}
#else
static inline unsigned simple_http_avx2_ctz32(uint32_t mask) {
    return (unsigned)__builtin_ctz(mask);
}
#endif

SIMPLE_VECTOR_TARGET_AVX2
uint64_t simple_http_kernel(uint32_t op, const uint8_t *input, size_t bytes,
        uint8_t needle, int64_t *found) {
    *found = -1;
    size_t i = 0;
    uint64_t iterations = 0;
    if (op == SIMPLE_VECTOR_HTTP_FIND_BYTE) {
        const __m256i target = _mm256_set1_epi8((char)needle);
        for (; bytes - i >= 32; i += 32) {
            const __m256i data = _mm256_loadu_si256((const __m256i *)(const void *)(input + i));
            const uint32_t hits = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(data, target));
            ++iterations;
            if (hits) {
                *found = (int64_t)(i + (size_t)simple_http_avx2_ctz32(hits));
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
        const __m256i cr = _mm256_set1_epi8('\r');
        const __m256i lf = _mm256_set1_epi8('\n');
        for (; bytes - i >= 33; i += 32) {
            const __m256i first = _mm256_loadu_si256((const __m256i *)(const void *)(input + i));
            const __m256i second = _mm256_loadu_si256((const __m256i *)(const void *)(input + i + 1));
            const uint32_t hits = (uint32_t)(
                _mm256_movemask_epi8(_mm256_cmpeq_epi8(first, cr)) &
                _mm256_movemask_epi8(_mm256_cmpeq_epi8(second, lf)));
            ++iterations;
            if (hits) {
                *found = (int64_t)(i + (size_t)simple_http_avx2_ctz32(hits));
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
#error "http_avx2.c requires an x86_64 GCC/Clang or MSVC target"
#else /* Non-x86_64 syntax-check stub: the build compiles this TU only for x86_64. */
typedef int simple_http_avx2_unused_tu_anchor;
#endif
