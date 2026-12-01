#include "cuda_tile_row_prefix_max_f16_word_state.h"

using namespace simple_cuda_tile_row_prefix;

extern "C" __global__ __launch_bounds__(lanes)
void tile_row_prefix_min_f16_v1(uint32_t* words, uint32_t rows, uint32_t cols,
        uint32_t valid_rows, uint32_t valid_cols, uint32_t flags, uint32_t packed_words, uint32_t output_offset) {
    const layout abi{rows, cols, valid_rows, valid_cols, flags, packed_words, output_offset};
    if (words == nullptr || !valid_layout(abi) || blockDim.x != lanes || blockDim.y != 1 || blockDim.z != 1 ||
        gridDim.x != (rows + lanes - 1) / lanes || gridDim.y != 1 || gridDim.z != 1) {
        return;
    }
    const uint32_t row = blockIdx.x * lanes + threadIdx.x;
    if (row < rows) simple_cuda_tile_row_prefix_max::prefix_extreme_row<true>(words, abi, row);
}
