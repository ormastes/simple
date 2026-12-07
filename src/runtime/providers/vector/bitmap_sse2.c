/* Baseline x86_64 SSE2 bitmap kernel TU. Compile with -march=x86-64 or
 * -march=x86-64-v2; zero static constructors, zero TLS, zero libc. */
#include "bitmap_kernel_private.h"
#if defined(__x86_64__) || defined(_M_X64)
#include <emmintrin.h>

uint64_t simple_bitmap_kernel(uint32_t op, const uint32_t *left,
        const uint32_t *right, uint32_t *output, size_t words) {
    if (op != SIMPLE_VECTOR_BITMAP_AND_U32 &&
            op != SIMPLE_VECTOR_BITMAP_OR_U32)
        return UINT64_MAX;

    size_t i = 0;
    uint64_t vector_iterations = 0;
    if (op == SIMPLE_VECTOR_BITMAP_AND_U32) {
        for (; words - i >= 4; i += 4) {
            const __m128i a = _mm_loadu_si128((const __m128i *)(const void *)(left + i));
            const __m128i b = _mm_loadu_si128((const __m128i *)(const void *)(right + i));
            _mm_storeu_si128((__m128i *)(void *)(output + i), _mm_and_si128(a, b));
            ++vector_iterations;
        }
        for (; i < words; ++i)
            output[i] = left[i] & right[i];
    } else {
        for (; words - i >= 4; i += 4) {
            const __m128i a = _mm_loadu_si128((const __m128i *)(const void *)(left + i));
            const __m128i b = _mm_loadu_si128((const __m128i *)(const void *)(right + i));
            _mm_storeu_si128((__m128i *)(void *)(output + i), _mm_or_si128(a, b));
            ++vector_iterations;
        }
        for (; i < words; ++i)
            output[i] = left[i] | right[i];
    }
    return vector_iterations;
}

#elif defined(SIMPLE_VECTOR_LEVELLED)
#error "bitmap_sse2.c requires an x86_64 target"
#else /* Non-x86_64 syntax-check stub: the build compiles this TU only for x86_64. */
typedef int simple_bitmap_sse2_unused_tu_anchor;
#endif
