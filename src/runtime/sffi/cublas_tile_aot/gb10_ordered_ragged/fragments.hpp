#pragma once
#include <stdint.h>
#include <string.h>

#ifdef __CUDACC__
#define INLINE_TILE __host__ __device__ __forceinline__
#else
#define INLINE_TILE inline
#endif

namespace ragged {
constexpr int m = 33;
constexpr int n = 47;
constexpr int k = 29;
constexpr int x_tiles = m;
constexpr int y_tiles = 1;
constexpr int lanes = 64;
constexpr int warp_lanes = 32;

INLINE_TILE uint16_t load_a(const uint16_t* a, int row, int lane) {
    return lane < k ? a[row*k + lane] : 0u;
}

INLINE_TILE uint16_t load_b(const uint16_t* b, int depth, int col) {
    return col < n ? b[depth*n + col] : 0u;
}

// Implement the ordered negative clamp on raw FP32. Both zero signs and all
// NaN payload/sign bits survive the epilogue. Negative infinity is negative.
INLINE_TILE uint32_t relu_bits(uint32_t bits) {
    return bits > 0x80000000u && bits <= 0xff800000u ? 0u : bits;
}

INLINE_TILE float relu(float value) {
#if defined(__CUDA_ARCH__)
    return __uint_as_float(relu_bits(__float_as_uint(value)));
#else
    uint32_t bits;
    memcpy(&bits, &value, sizeof(bits));
    bits = relu_bits(bits);
    memcpy(&value, &bits, sizeof(value));
    return value;
#endif
}

template<bool Clamp>
INLINE_TILE void store(float* out, int row, int col, float value) {
    if (col < n)
        out[row*n + col] = Clamp ? relu(value) : value;
}
}
#undef INLINE_TILE
