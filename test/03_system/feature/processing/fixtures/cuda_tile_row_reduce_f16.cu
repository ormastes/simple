#include "cuda_tile_row_reduce_f16_word_state.h"

using namespace simple_cuda_tile_row_reduce;

extern "C" __global__ __launch_bounds__(lanes)
void tile_row_reduce_f16_v1(uint32_t *words, uint32_t rows, uint32_t valid_rows,
                            uint32_t valid_cols, uint32_t minimum, uint32_t kind,
                            uint32_t packed_words) {
    const layout abi{rows, valid_rows, valid_cols, minimum, kind, packed_words};
    if (!valid_layout(abi) || blockDim.x != lanes || blockDim.y != 1 || blockDim.z != 1 ||
        gridDim.x != (rows + lanes - 1) / lanes || gridDim.y != 1 || gridDim.z != 1) {
        return;
    }
    const uint32_t row = blockIdx.x * lanes + threadIdx.x;
    if (row < rows) words[packed_words + row] = reduce_row(words, abi, row);
}
