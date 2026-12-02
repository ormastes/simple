#include "cuda_tile_two_slot_word_state.h"

namespace {

using simple_cuda_tile_two_slot::layout;
using simple_cuda_tile_two_slot::max_elements;
using simple_cuda_tile_two_slot::max_groups;
using simple_cuda_tile_two_slot::read_half;
using simple_cuda_tile_two_slot::to_bits;

constexpr uint32_t lanes = 128;
constexpr uint32_t extent = 16;
constexpr uint32_t depth = 8;
constexpr uint32_t stages = 2;

struct panels {
    float left[stages][lanes];
    float right[stages][lanes];
};
static_assert(sizeof(panels) == 2048, "paired A and B staging footprint");

__device__ __forceinline__ uint32_t wide_group_count(const layout& abi) {
    return ((abi.rows + extent - 1) / extent) * ((abi.cols + extent - 1) / extent);
}

__device__ __forceinline__ bool wide_valid_layout(const layout& abi) {
    if (abi.tile_rows != extent || abi.tile_cols != extent || abi.inner_step != depth || abi.relu > 1 ||
        abi.rows == 0 || abi.cols == 0 || abi.rows > max_elements / abi.cols ||
        abi.inner > max_elements / abi.rows || abi.inner > max_elements / abi.cols) {
        return false;
    }
    const uint32_t left_words = (abi.rows * abi.inner + 1) / 2;
    const uint32_t right_words = (abi.inner * abi.cols + 1) / 2;
    return abi.right_word == left_words && abi.output_word == left_words + right_words &&
        wide_group_count(abi) <= max_groups;
}

__device__ __forceinline__ void issue(panels& staged, const layout& abi, const uint32_t* words,
        uint32_t slot, uint32_t first_k, uint32_t row_origin, uint32_t col_origin, uint32_t lane) {
    const uint32_t row = row_origin + lane / depth;
    const uint32_t col = col_origin + lane % extent;
    const uint32_t left_k = first_k + lane % depth;
    const uint32_t right_k = first_k + lane / extent;
    staged.left[slot][lane] = row < abi.rows && left_k < abi.inner
        ? read_half(words, 0, row * abi.inner + left_k) : 0.0f;
    staged.right[slot][lane] = col < abi.cols && right_k < abi.inner
        ? read_half(words, abi.right_word, right_k * abi.cols + col) : 0.0f;
}

}

extern "C" __global__ __launch_bounds__(lanes)
void tile_gemm_two_slot_16x16x8_f16_v1(uint32_t* words, uint32_t rows, uint32_t cols, uint32_t inner,
        uint32_t right_word, uint32_t output_word, uint32_t inner_step, uint32_t relu,
        uint32_t tile_rows, uint32_t tile_cols) {
    const layout abi{rows, cols, inner, right_word, output_word, inner_step, relu, tile_rows, tile_cols};
    if (words == nullptr || !wide_valid_layout(abi) || blockDim.x != lanes || blockDim.y != 1 || blockDim.z != 1 ||
        gridDim.x != wide_group_count(abi) || gridDim.y != 1 || gridDim.z != 1) {
        return;
    }

    __shared__ panels staged;
    const uint32_t lane = threadIdx.x;
    const uint32_t col_tiles = (cols + extent - 1) / extent;
    const uint32_t row_origin = (blockIdx.x / col_tiles) * extent;
    const uint32_t col_origin = (blockIdx.x % col_tiles) * extent;
    const uint32_t local_row = lane / extent;
    const uint32_t local_col = lane % extent;
    const uint32_t row = row_origin + local_row;
    const uint32_t col = col_origin + local_col;
    const bool low = row < rows && col < cols;
    const bool high = row + 8 < rows && col < cols;
    const uint32_t count = (inner + depth - 1) / depth;
    float sum_low = 0.0f;
    float sum_high = 0.0f;
    if (count > 0) {
        issue(staged, abi, words, 0, 0, row_origin, col_origin, lane);
        if (count > 1) issue(staged, abi, words, 1, depth, row_origin, col_origin, lane);
        __syncthreads();
        for (uint32_t ordinal = 0; ordinal < count; ++ordinal) {
            const uint32_t slot = ordinal % stages;
            const uint32_t remaining = inner - ordinal * depth;
            const uint32_t valid = remaining < depth ? remaining : depth;
            if (low || high) {
#pragma unroll 1
                for (uint32_t k = 0; k < valid; ++k) {
                    const float b = staged.right[slot][k * extent + local_col];
                    if (low) sum_low = __fadd_rn(sum_low, __fmul_rn(staged.left[slot][local_row * depth + k], b));
                    if (high) sum_high = __fadd_rn(sum_high, __fmul_rn(staged.left[slot][(local_row + 8) * depth + k], b));
                }
            }
            __syncthreads();
            if (count - ordinal > stages) {
                issue(staged, abi, words, slot, depth * (ordinal + stages), row_origin, col_origin, lane);
                __syncthreads();
            }
        }
    }
    if (low) {
        if (relu != 0 && sum_low < 0.0f) sum_low = 0.0f;
        words[output_word + row * cols + col] = to_bits(sum_low);
    }
    if (high) {
        if (relu != 0 && sum_high < 0.0f) sum_high = 0.0f;
        words[output_word + (row + 8) * cols + col] = to_bits(sum_high);
    }
}
