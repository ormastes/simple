#include "cuda_tile_two_slot_word_state.h"

using namespace simple_cuda_tile_two_slot;

extern "C" __global__ __launch_bounds__(lanes)
void tile_gemm_two_slot_f16_v1(uint32_t* words, uint32_t rows, uint32_t cols, uint32_t inner,
        uint32_t right_word, uint32_t output_word, uint32_t inner_step, uint32_t relu,
        uint32_t tile_rows, uint32_t tile_cols) {
    const layout abi{rows, cols, inner, right_word, output_word, inner_step, relu, tile_rows, tile_cols};
    if (words == nullptr || !valid_layout(abi) || blockDim.x != lanes || blockDim.y != 1 || blockDim.z != 1 ||
        gridDim.x != group_count(abi) || gridDim.y != 1 || gridDim.z != 1) {
        return;
    }

    __shared__ panels staged;
    const uint32_t lane = threadIdx.x;
    const tile_cell cell = lane_cell(group_origin(abi, blockIdx.x), lane);
    const bool output_valid = cell.row < rows && cell.col < cols;
    const uint32_t count = (inner + 1u) / 2u;
    float sum = 0.0f;
    if (count > 0) {
        issue(staged, abi, words, 0, 0, lane, cell);
        if (count > 1) issue(staged, abi, words, 1, 2, lane, cell);
        __syncthreads(); // Publish both initial slot generations.
        for (uint32_t ordinal = 0; ordinal < count; ++ordinal) {
            const uint32_t slot = ordinal % stages;
            const uint32_t remaining = inner - ordinal * 2;
            const uint32_t valid_k = remaining < 2 ? remaining : 2;
            if (output_valid) sum = consume(staged, slot, valid_k, lane, sum);
            __syncthreads(); // Retire all consumers, including at a clipped tile edge.
            if (count - ordinal > stages) {
                issue(staged, abi, words, slot, (ordinal + stages) * 2, lane, cell);
                __syncthreads(); // Publish the replacement generation.
            }
        }
    }
    if (output_valid) {
        if (relu != 0 && sum < 0.0f) sum = 0.0f;
        words[output_word + cell.row * cols + cell.col] = to_bits(sum);
    }
}
