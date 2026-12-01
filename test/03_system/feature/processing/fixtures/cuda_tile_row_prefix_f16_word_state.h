#pragma once

#include "cuda_tile_row_reduce_f16_word_state.h"

#ifdef __CUDACC__
#define SIMPLE_ROW_PREFIX_FN __host__ __device__ inline
#else
#define SIMPLE_ROW_PREFIX_FN inline
#endif

namespace simple_cuda_tile_row_prefix {

using simple_cuda_tile_row_reduce::absent;
using simple_cuda_tile_row_reduce::add_rn;
using simple_cuda_tile_row_reduce::canonical_nan;
using simple_cuda_tile_row_reduce::half_lane;
using simple_cuda_tile_row_reduce::widen_bits;

constexpr uint32_t lanes = 128;
constexpr uint32_t max_rows = 65536;
constexpr uint32_t max_cols = 4096;
constexpr uint32_t max_words = 16777216;
constexpr uint32_t has_mask = 1;
constexpr uint32_t has_segments = 4;
constexpr uint32_t supported_flags = has_mask | has_segments;

struct layout {
    uint32_t rows;
    uint32_t cols;
    uint32_t valid_rows;
    uint32_t valid_cols;
    uint32_t flags;
    uint32_t packed_words;
    uint32_t output_offset;
};

SIMPLE_ROW_PREFIX_FN uint32_t bitmap_words(uint32_t half_count) {
    return (half_count + 31) / 32;
}

SIMPLE_ROW_PREFIX_FN uint32_t participation_words(layout abi) {
    return (abi.flags & has_mask) ? bitmap_words(abi.valid_rows * abi.valid_cols) : 0;
}

SIMPLE_ROW_PREFIX_FN bool bitmap_bit(const uint32_t* words, uint32_t base, uint32_t index) {
    return ((words[base + index / 32] >> (index % 32)) & 1) != 0;
}

SIMPLE_ROW_PREFIX_FN bool valid_layout(layout abi) {
    if (abi.rows == 0 || abi.rows > max_rows || abi.cols == 0 || abi.cols > max_cols ||
        abi.valid_rows > abi.rows || abi.valid_cols > abi.cols || (abi.flags & ~supported_flags) != 0) {
        return false;
    }
    const uint32_t output_words = abi.rows * abi.cols;
    if (output_words > max_words) return false;
    const uint32_t half_count = abi.valid_rows * abi.valid_cols;
    const uint32_t packed = (half_count + 1) / 2;
    const uint32_t segments = (abi.flags & has_segments) ? bitmap_words(half_count) : 0;
    return abi.packed_words == packed && abi.output_offset == packed + participation_words(abi) + segments &&
           abi.output_offset <= max_words - output_words;
}

SIMPLE_ROW_PREFIX_FN void prefix_row(uint32_t *words, layout abi, uint32_t row) {
    uint32_t *output = words + abi.output_offset + row * abi.cols;
    const uint32_t compact_start = row * abi.valid_cols;
    const uint32_t segment_base = abi.packed_words + participation_words(abi);
    uint32_t carry = 0;
    bool seeded = false;
    for (uint32_t col = 0; col < abi.cols; ++col) {
        if (row >= abi.valid_rows || col >= abi.valid_cols) {
            output[col] = absent;
            continue;
        }
        const uint32_t index = compact_start + col;
        if ((abi.flags & has_segments) && bitmap_bit(words, segment_base, index)) seeded = false;
        if ((abi.flags & has_mask) && !bitmap_bit(words, abi.packed_words, index)) {
            output[col] = absent;
            continue;
        }
        if (!seeded) {
            carry = widen_bits(half_lane(words, index));
            seeded = true;
        } else if (carry != canonical_nan) {
            const uint32_t item = widen_bits(half_lane(words, index));
            carry = item == canonical_nan ? item : add_rn(carry, item);
            if ((carry & 0x7fffffffu) > 0x7f800000u) carry = canonical_nan;
        }
        output[col] = carry;
    }
}

} // namespace simple_cuda_tile_row_prefix

#undef SIMPLE_ROW_PREFIX_FN
