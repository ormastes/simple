#pragma once

#include "cuda_tile_row_reduce_f16_word_state.h"

#ifdef __CUDACC__
#define SIMPLE_SELECTION_TILE_FN __host__ __device__ inline
#else
#define SIMPLE_SELECTION_TILE_FN inline
#endif

namespace simple_cuda_selection_tile_k1 {

using simple_cuda_tile_row_reduce::as_float;
using simple_cuda_tile_row_reduce::half_lane;
using simple_cuda_tile_row_reduce::widen_bits;

constexpr uint32_t lanes = 128;
constexpr uint32_t max_rows = 65536;
constexpr uint32_t max_cols = 256;
constexpr uint32_t max_outputs = 16777216;

struct shape {
    uint32_t rows;
    uint32_t output_cols;
    uint32_t relu;
};

SIMPLE_SELECTION_TILE_FN bool valid_shape(shape abi) {
    return abi.rows > 0 && abi.rows <= max_rows && abi.output_cols > 0 &&
           abi.output_cols <= max_cols && abi.relu <= 1 &&
           abi.rows <= max_outputs / abi.output_cols;
}

SIMPLE_SELECTION_TILE_FN uint32_t groups(shape abi) {
    return (abi.rows * abi.output_cols + lanes - 1) / lanes;
}

SIMPLE_SELECTION_TILE_FN float widen(uint32_t bits) {
#ifdef __CUDA_ARCH__
    float value;
    asm("cvt.f32.f16 %0, %1;" : "=f"(value) : "h"(static_cast<uint16_t>(bits)));
    return value;
#else
    return as_float(widen_bits(bits));
#endif
}

SIMPLE_SELECTION_TILE_FN float dot_k1(uint32_t a, uint32_t b, bool relu) {
#ifdef __CUDA_ARCH__
    const float product = __fmul_rn(widen(a), widen(b));
    const float result = __fadd_rn(0.0f, product);
#else
    const volatile float product = widen(a) * widen(b);
    const volatile float result = 0.0f + product;
#endif
    return relu && result < 0.0f ? 0.0f : result;
}

SIMPLE_SELECTION_TILE_FN void execute_lane(const uint32_t *row_ids, const uint32_t *packed, float *output,
                                          shape abi, uint32_t count, uint32_t index) {
    if (count > abi.rows || index >= count * abi.output_cols) return;
    const uint32_t selected = index / abi.output_cols;
    const uint32_t column = index % abi.output_cols;
    const uint32_t source = row_ids[selected];
    if (source >= abi.rows) return;
    const uint32_t left = half_lane(packed, source);
    const uint32_t right = half_lane(packed, abi.rows + column);
    output[index] = dot_k1(left, right, abi.relu != 0);
}

} // namespace simple_cuda_selection_tile_k1

#undef SIMPLE_SELECTION_TILE_FN
