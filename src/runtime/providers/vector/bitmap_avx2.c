/* Optional x86_64 AVX2 bitmap kernel TU. The baseline dispatcher checks CPU
 * and OS XCR0 state before calling this target-attributed function.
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

SIMPLE_VECTOR_TARGET_AVX2
uint64_t simple_bitmap_kernel(uint32_t op, const uint32_t *left,
        const uint32_t *right, uint32_t *output, size_t words) {
    if (op != SIMPLE_VECTOR_BITMAP_AND_U32 &&
            op != SIMPLE_VECTOR_BITMAP_OR_U32)
        return UINT64_MAX;

    size_t i = 0;
    uint64_t vector_iterations = 0;
    if (op == SIMPLE_VECTOR_BITMAP_AND_U32) {
        for (; words - i >= 8; i += 8) {
            const __m256i a = _mm256_loadu_si256((const __m256i *)(const void *)(left + i));
            const __m256i b = _mm256_loadu_si256((const __m256i *)(const void *)(right + i));
            _mm256_storeu_si256((__m256i *)(void *)(output + i), _mm256_and_si256(a, b));
            ++vector_iterations;
        }
        for (; i < words; ++i)
            output[i] = left[i] & right[i];
    } else {
        for (; words - i >= 8; i += 8) {
            const __m256i a = _mm256_loadu_si256((const __m256i *)(const void *)(left + i));
            const __m256i b = _mm256_loadu_si256((const __m256i *)(const void *)(right + i));
            _mm256_storeu_si256((__m256i *)(void *)(output + i), _mm256_or_si256(a, b));
            ++vector_iterations;
        }
        for (; i < words; ++i)
            output[i] = left[i] | right[i];
    }
    return vector_iterations;
}

#elif defined(SIMPLE_VECTOR_LEVELLED)
#error "bitmap_avx2.c requires an x86_64 GCC/Clang or MSVC target"
#else /* Non-x86_64 syntax-check stub: the build compiles this TU only for x86_64. */
typedef int simple_bitmap_avx2_unused_tu_anchor;
#endif
