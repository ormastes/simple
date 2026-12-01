#include "cuda_db_inner_join_u32_word_state.h"

using namespace simple_cuda_inner_join_u32;

namespace {

__device__ uint32_t inclusive_sum(uint32_t *prefix, uint32_t lane, uint32_t count) {
    prefix[lane] = count;
    __syncthreads();
    for (uint32_t step = 1; step < lanes; step <<= 1) {
        const uint32_t previous = lane >= step ? prefix[lane - step] : 0;
        __syncthreads();
        prefix[lane] += previous;
        __syncthreads();
    }
    return prefix[lane];
}

__device__ void scatter_pair(uint32_t *words, layout abi, uint32_t index, joined_pair pair) {
    words[abi.pairs + index * 2] = pair.left;
    words[abi.pairs + index * 2 + 1] = pair.right;
}

__device__ void execute_full(uint32_t *words, layout abi, uint32_t phase, uint32_t *prefix) {
    const uint32_t lane = threadIdx.x;
    const uint32_t index = blockIdx.x * lanes + lane;
    const uint32_t private_prefix = abi.header - 1;
    uint32_t suffix = 0;
    if (phase == full_right_scatter_phase) {
        if (words[abi.header] != abi.expected || words[private_prefix] > abi.expected) return;
        suffix = abi.expected - words[private_prefix];
    }
    const uint32_t blocks = full_phase_groups(abi, phase, suffix);
    if (blocks == 0 || gridDim.x != blocks) return;

    if (phase == full_left_match_phase) {
        if (index < abi.r) words[abi.marks() + index] = 0;
        if (index == 0) {
            words[private_prefix] = invalid_row;
            words[abi.header] = invalid_row;
        }
        layout left = abi;
        left.flags |= outer;
        const auto match = index < abi.l ? right_matches(words, left, index) : match_range{0, 0};
        const uint32_t through = inclusive_sum(prefix, lane, match.count);
        if (index < abi.l) {
            words[abi.first + index] = match.first;
            words[abi.local_base + index] = through - match.count;
        }
        if (lane == lanes - 1 && blockIdx.x < abi.left_groups()) words[abi.group_base + blockIdx.x] = through;
    } else if (phase == full_left_count_phase) {
        const uint32_t count = lane < abi.left_groups() ? words[abi.group_base + lane] : 0;
        const uint32_t through = inclusive_sum(prefix, lane, count);
        if (lane < abi.left_groups()) words[abi.group_base + lane] = through - count;
        if (lane == lanes - 1) {
            words[private_prefix] = through;
            // Until combined count publishes, zero marks a verified prefix.
            words[abi.header] = through == abi.expected ? 0 : invalid_row;
        }
    } else if (phase == full_left_scatter_phase) {
        if (index >= abi.expected || words[private_prefix] != abi.expected) return;
        layout left = abi;
        left.flags |= outer;
        const auto pair = pair_at(words, left, index);
        if (pair.right < abi.r) atomicExch(words + abi.marks() + pair.right, 1u);
        scatter_pair(words, abi, index, pair);
    } else if (phase == full_right_match_phase) {
        if (words[abi.header] != 0) return;
        const uint32_t count = index < abi.r && words[abi.marks() + index] == 0 ? 1 : 0;
        const uint32_t through = inclusive_sum(prefix, lane, count);
        if (index < abi.r) words[abi.marks() + index] = through - count;
        if (lane == lanes - 1) words[abi.group_base + blockIdx.x] = through;
    } else if (phase == full_right_count_phase) {
        if (words[abi.header] != 0) return;
        const uint32_t count = lane < abi.right_groups() ? words[abi.group_base + lane] : 0;
        const uint32_t through = inclusive_sum(prefix, lane, count);
        if (lane < abi.right_groups()) words[abi.group_base + lane] = through - count;
        if (lane == lanes - 1) words[abi.header] = words[private_prefix] + through;
    } else if (phase == full_right_scatter_phase && index < suffix) {
        scatter_pair(words, abi, words[private_prefix] + index, {invalid_row, full_right_at(words, abi, index)});
    }
}

} // namespace

extern "C" __global__ __launch_bounds__(lanes)
void join_inner_optional_u32_v1(uint32_t *words, uint32_t phase, uint32_t left_rows,
                                uint32_t right_rows, uint32_t flags, uint32_t ranked,
                                uint32_t left_values, uint32_t left_mask, uint32_t first,
                                uint32_t local_base, uint32_t group_base, uint32_t header,
                                uint32_t pairs, uint32_t expected) {
    const layout abi{left_rows, right_rows, flags, ranked, left_values, left_mask,
                     first, local_base, group_base, header, pairs, expected};
    if (blockDim.x != lanes || blockDim.y != 1 || blockDim.z != 1 ||
        gridDim.y != 1 || gridDim.z != 1) {
        return;
    }
    __shared__ uint32_t prefix[lanes];
    if (phase >= full_left_match_phase) {
        if (valid_full_layout(abi, phase)) execute_full(words, abi, phase, prefix);
        return;
    }
    if (!valid_layout(abi, phase)) return;
    const uint32_t blocks = phase_groups(abi, phase);
    if (blocks == 0 || gridDim.x != blocks) return;
    const uint32_t lane = threadIdx.x;
    const uint32_t index = blockIdx.x * lanes + lane;
    if (phase == 2 || phase == existence_scatter_phase) {
        if (index < expected && words[header] == expected) {
            const auto pair = phase == 2 ? pair_at(words, abi, index)
                                         : joined_pair{probe_at(words, abi, index).row, invalid_row};
            scatter_pair(words, abi, index, pair);
        }
        return;
    }

    if (phase == 0 || phase == semi_phase || phase == anti_phase) {
        match_range matching{0, 0};
        if (index < abi.l) {
            matching = phase == 0 ? right_matches(words, abi, index) :
                match_range{0, uint32_t(right_exists(words, abi, index) != (phase == anti_phase))};
        }
        const uint32_t through = inclusive_sum(prefix, lane, matching.count);
        if (index < abi.l) {
            if (phase == 0) words[first + index] = matching.first;
            words[local_base + index] = through - matching.count;
        }
        if (lane == lanes - 1) words[group_base + blockIdx.x] = through;
    } else {
        const uint32_t count = lane < abi.left_groups() ? words[group_base + lane] : 0;
        const uint32_t through = inclusive_sum(prefix, lane, count);
        if (lane < abi.left_groups()) words[group_base + lane] = through - count;
        if (lane == lanes - 1) words[header] = through;
    }
}
