#ifndef SIMPLE_CUDA_TILE_TWO_SLOT_WORD_STATE_H
#define SIMPLE_CUDA_TILE_TWO_SLOT_WORD_STATE_H

#include <cstdint>
#include <cstring>

#ifdef __CUDACC__
#define SIMPLE_CUDA_TILE_FN __host__ __device__ __forceinline__
#else
#define SIMPLE_CUDA_TILE_FN inline
#endif

namespace simple_cuda_tile_two_slot {

constexpr uint32_t lanes = 4;
constexpr uint32_t stages = 2;
constexpr uint32_t max_groups = 131072;
constexpr uint32_t max_elements = 16777216;

struct layout {
    uint32_t rows;
    uint32_t cols;
    uint32_t inner;
    uint32_t right_word;
    uint32_t output_word;
    uint32_t inner_step;
    uint32_t relu;
    uint32_t tile_rows;
    uint32_t tile_cols;
};

SIMPLE_CUDA_TILE_FN uint32_t group_count(const layout& abi) {
    return ((abi.rows + 1u) / 2u) * ((abi.cols + 1u) / 2u);
}

// The host allocator verifies output_word + rows*cols against the buffer size.
SIMPLE_CUDA_TILE_FN bool valid_layout(const layout& abi) {
    if (abi.tile_rows != 2 || abi.tile_cols != 2 || abi.inner_step != 2 || abi.relu > 1 ||
        abi.rows == 0 || abi.cols == 0 || abi.rows > max_elements / abi.cols ||
        abi.inner > max_elements / abi.rows || abi.inner > max_elements / abi.cols) {
        return false;
    }
    const uint32_t left_words = (abi.rows * abi.inner + 1) / 2;
    const uint32_t right_words = (abi.inner * abi.cols + 1) / 2;
    return abi.right_word == left_words && abi.output_word == left_words + right_words &&
        group_count(abi) <= max_groups;
}

SIMPLE_CUDA_TILE_FN float from_bits(uint32_t bits) {
#ifdef __CUDA_ARCH__
    return __uint_as_float(bits);
#else
    float value;
    std::memcpy(&value, &bits, sizeof(value));
    return value;
#endif
}

SIMPLE_CUDA_TILE_FN uint32_t to_bits(float value) {
#ifdef __CUDA_ARCH__
    return __float_as_uint(value);
#else
    uint32_t bits;
    std::memcpy(&bits, &value, sizeof(bits));
    return bits;
#endif
}

SIMPLE_CUDA_TILE_FN float read_half(const uint32_t* words, uint32_t base, uint32_t index) {
    const uint32_t bits = (words[base + index / 2] >> (16 * (index % 2))) & 0xffffu;
    const uint32_t sign = (bits & 0x8000u) << 16;
    const uint32_t exponent = (bits >> 10) & 31u;
    uint32_t fraction = bits & 1023u;
    if (exponent == 0) {
        if (fraction == 0) return from_bits(sign);
        uint32_t widened = 113;
        while (fraction < 0x400u) {
            fraction <<= 1;
            --widened;
        }
        return from_bits(sign | (widened << 23) | ((fraction & 1023u) << 13));
    }
    if (exponent == 31) {
        const uint32_t payload = fraction == 0 ? 0u : (fraction << 13) | 0x400000u;
        return from_bits(sign | 0x7f800000u | payload);
    }
    return from_bits(sign | ((exponent + 112u) << 23) | (fraction << 13));
}

struct panels {
    float left[stages][lanes];
    float right[stages][lanes];
};

static_assert(sizeof(panels) == 64, "stable workgroup storage");

struct tile_cell {
    uint32_t row;
    uint32_t col;
};

SIMPLE_CUDA_TILE_FN tile_cell group_origin(const layout& abi, uint32_t group) {
    const uint32_t column_tiles = (abi.cols + 1u) / 2u;
    return {(group / column_tiles) * 2, (group % column_tiles) * 2};
}

SIMPLE_CUDA_TILE_FN tile_cell lane_cell(tile_cell origin, uint32_t lane) {
    return {origin.row + lane / 2, origin.col + lane % 2};
}

// Each lane owns one position in both panels. The consumer separately clips K.
SIMPLE_CUDA_TILE_FN void issue(panels& staged, const layout& abi, const uint32_t* words,
                              uint32_t slot, uint32_t first_k, uint32_t lane, tile_cell cell) {
    const uint32_t left_k = first_k + lane % 2;
    const uint32_t right_k = first_k + lane / 2;
    staged.left[slot][lane] = cell.row < abi.rows && left_k < abi.inner
        ? read_half(words, 0, cell.row * abi.inner + left_k) : 0.0f;
    staged.right[slot][lane] = cell.col < abi.cols && right_k < abi.inner
        ? read_half(words, abi.right_word, right_k * abi.cols + cell.col) : 0.0f;
}

SIMPLE_CUDA_TILE_FN float consume(const panels& staged, uint32_t slot, uint32_t valid_k,
                                 uint32_t lane, float sum) {
    for (uint32_t k = 0; k < 2; ++k) {
        if (k >= valid_k) break;
        const float a = staged.left[slot][(lane / 2) * 2 + k];
        const float b = staged.right[slot][k * 2 + lane % 2];
#ifdef __CUDA_ARCH__
        sum = __fadd_rn(sum, __fmul_rn(a, b));
#else
        const float product = a * b;
        sum = sum + product;
#endif
    }
    return sum;
}

}

#undef SIMPLE_CUDA_TILE_FN
#endif
