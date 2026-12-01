#include "cuda_selection_tile_f16_k1_word_state.h"

using namespace simple_cuda_selection_tile_k1;

extern "C" __global__ __launch_bounds__(lanes)
void selection_tile_f16_k1_v1(const uint32_t *count, const uint32_t *row_ids,
                               const uint32_t *packed, float *output,
                               uint32_t rows, uint32_t output_cols, uint32_t relu) {
    const shape abi{rows, output_cols, relu};
    if (!valid_shape(abi) || blockDim.x != lanes || blockDim.y != 1 || blockDim.z != 1 ||
        gridDim.x != groups(abi) || gridDim.y != 1 || gridDim.z != 1) {
        return;
    }
    const uint32_t index = blockIdx.x * lanes + threadIdx.x;
    execute_lane(row_ids, packed, output, abi, *count, index);
}
