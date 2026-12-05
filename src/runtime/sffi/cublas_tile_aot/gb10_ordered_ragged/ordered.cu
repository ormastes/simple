#include "fragments.hpp"

__device__ __forceinline__ float widen(uint16_t bits) {
    float value;
    asm("cvt.f32.f16 %0, %1;" : "=f"(value) : "h"(bits));
    return value;
}

// One CTA owns one output row. Each of its two warps contributes one
// coalesced run of B/C columns. Every lane participates in A's broadcasts.
template<bool Clamp>
__device__ __forceinline__ void ordered_row(const uint16_t* a, const uint16_t* b, float* out) {
    const int row = blockIdx.x;
    const int col = threadIdx.x;
    const int lane = col & (ragged::warp_lanes - 1);
    const float own_a = widen(ragged::load_a(a, row, lane));
    float sum = 0.0f;
#pragma unroll
    for (int depth = 0; depth < ragged::k; ++depth) {
        const float lhs = __shfl_sync(0xffffffffu, own_a, depth);
        const float rhs = widen(ragged::load_b(b, depth, col));
        const float rounded_product = __fmul_rn(lhs, rhs);
        sum = __fadd_rn(sum, rounded_product);
    }
    ragged::store<Clamp>(out, row, col, sum);
}

extern "C" __global__ __launch_bounds__(64)
void processing_exact_33x47x29_ordered_f16_f32(const uint16_t* __restrict__ a,
        const uint16_t* __restrict__ b, float* __restrict__ out) {
    ordered_row<false>(a,b,out);
}

extern "C" __global__ __launch_bounds__(64)
void processing_exact_33x47x29_ordered_relu_f16_f32(const uint16_t* __restrict__ a,
        const uint16_t* __restrict__ b, float* __restrict__ out) {
    ordered_row<true>(a,b,out);
}

extern "C" __global__ __launch_bounds__(32)
void processing_exact_relu_bits_probe(const uint32_t* input, uint32_t* output, unsigned count) {
    if (threadIdx.x < count)
        output[threadIdx.x] = ragged::relu_bits(input[threadIdx.x]);
}
