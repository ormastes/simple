#pragma once

#include "cuda_tile_row_prefix_max_f16_word_state.h"

#ifdef __CUDACC__
#define SIMPLE_ROW_MIN_FN __host__ __device__ inline
#else
#define SIMPLE_ROW_MIN_FN inline
#endif

namespace simple_cuda_tile_row_min {

using simple_cuda_tile_row_reduce::absent;
using simple_cuda_tile_row_reduce::canonical_nan;
using simple_cuda_tile_row_reduce::half_lane;
using simple_cuda_tile_row_reduce::lanes;
using simple_cuda_tile_row_reduce::layout;
using simple_cuda_tile_row_reduce::widen_bits;
using simple_cuda_tile_row_prefix_max::strictly_greater;

constexpr uint32_t minimum_kind = 2;

SIMPLE_ROW_MIN_FN bool valid_minimum_layout(layout abi) {
    if (abi.kind != minimum_kind) return false;
    // Validate the unchanged six-word envelope independently of its selector.
    abi.kind = simple_cuda_tile_row_reduce::maximum;
    return simple_cuda_tile_row_reduce::valid_layout(abi);
}

SIMPLE_ROW_MIN_FN uint32_t minimum_row(const uint32_t* words, layout abi, uint32_t row) {
    if (abi.packed_words == 0 || row >= abi.valid_rows) return absent;
    const uint32_t start = row * abi.valid_cols;
    uint32_t lowest = widen_bits(half_lane(words, start));
    if (lowest == canonical_nan) return canonical_nan;
    for (uint32_t col = 1; col < abi.valid_cols; ++col) {
        const uint32_t next = widen_bits(half_lane(words, start + col));
        if (next == canonical_nan) return canonical_nan;
        if (strictly_greater(lowest, next)) lowest = next;
    }
    return lowest;
}

}

#undef SIMPLE_ROW_MIN_FN
