#include "cuda_db_rank_u32_word_state.h"

using namespace simple_cuda_rank_u32;

extern "C" __global__ __launch_bounds__(lanes)
void rank_optional_u32_v1(uint32_t *words, uint32_t rows, uint32_t flags, uint32_t width,
                          uint32_t src_offset, uint32_t dst_offset) {
    const layout abi{rows};
    if (blockDim.x != lanes || blockDim.y != 1 || blockDim.z != 1 ||
        gridDim.x != (rows + lanes - 1) / lanes || gridDim.y != 1 || gridDim.z != 1 ||
        !valid_pass(abi, flags, width, src_offset, dst_offset)) {
        return;
    }

    const uint32_t lane = threadIdx.x;
    const uint32_t row = blockIdx.x * lanes + lane;
    if (width != 0) {
        if (row < rows) {
            words[dst_offset + row] = merge_at(words, abi, flags, words + src_offset, width, row);
        }
        return;
    }

    __shared__ uint32_t tile[lanes];
    tile[lane] = row < rows ? row : sentinel;
    __syncthreads();
    for (uint32_t extent = 2; extent <= lanes; extent <<= 1) {
        for (uint32_t step = extent >> 1; step > 0; step >>= 1) {
            const uint32_t partner = lane ^ step;
            if (lane < partner) {
                const uint32_t left = tile[lane];
                const uint32_t right = tile[partner];
                if (swap_bitonic_pair(words, abi, flags, left, right, (lane & extent) == 0)) {
                    tile[lane] = right;
                    tile[partner] = left;
                }
            }
            __syncthreads();
        }
    }
    if (row < rows) {
        words[dst_offset + row] = tile[lane];
    }
}
