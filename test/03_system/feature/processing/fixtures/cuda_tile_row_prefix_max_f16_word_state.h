#pragma once

#include "cuda_tile_row_prefix_f16_word_state.h"

#ifdef __CUDACC__
#define SIMPLE_PREFIX_MAX_FN __host__ __device__ inline
#else
#define SIMPLE_PREFIX_MAX_FN inline
#endif

namespace simple_cuda_tile_row_prefix_max {

using simple_cuda_tile_row_prefix::absent;
using simple_cuda_tile_row_prefix::bitmap_bit;
using simple_cuda_tile_row_prefix::canonical_nan;
using simple_cuda_tile_row_prefix::half_lane;
using simple_cuda_tile_row_prefix::has_mask;
using simple_cuda_tile_row_prefix::has_segments;
using simple_cuda_tile_row_prefix::layout;
using simple_cuda_tile_row_prefix::participation_words;
using simple_cuda_tile_row_prefix::widen_bits;

// Compare non-NaN IEEE representations in numeric order. Both zero encodings
// are equal, so the earlier zero survives regardless of its sign.
SIMPLE_PREFIX_MAX_FN bool strictly_greater(uint32_t candidate, uint32_t carry) {
    constexpr uint32_t sign = 0x80000000u;
    if (((candidate | carry) & ~sign) == 0) return false;
    const uint32_t left = candidate & sign ? ~candidate : candidate ^ sign;
    const uint32_t right = carry & sign ? ~carry : carry ^ sign;
    return left > right;
}

template <bool minimum>
SIMPLE_PREFIX_MAX_FN void prefix_extreme_row(uint32_t* words, layout abi, uint32_t row) {
    uint32_t* output = words + abi.output_offset + row * abi.cols;
    const uint32_t start = row * abi.valid_cols;
    const uint32_t segment_base = abi.packed_words + participation_words(abi);
    uint32_t carry = absent;
    for (uint32_t col = 0; col < abi.cols; ++col) {
        if (row >= abi.valid_rows || col >= abi.valid_cols) {
            output[col] = absent;
            continue;
        }
        const uint32_t valid = start + col;
        if ((abi.flags & has_segments) && bitmap_bit(words, segment_base, valid)) carry = absent;
        if ((abi.flags & has_mask) && !bitmap_bit(words, abi.packed_words, valid)) {
            output[col] = absent;
            continue;
        }
        if (carry != canonical_nan) {
            const uint32_t next = widen_bits(half_lane(words, valid));
            if (carry == absent || next == canonical_nan ||
                    (minimum ? strictly_greater(carry, next) : strictly_greater(next, carry))) carry = next;
        }
        output[col] = carry;
    }
}

SIMPLE_PREFIX_MAX_FN void prefix_max_row(uint32_t* words, layout abi, uint32_t row) {
    prefix_extreme_row<false>(words, abi, row);
}

}

#undef SIMPLE_PREFIX_MAX_FN
