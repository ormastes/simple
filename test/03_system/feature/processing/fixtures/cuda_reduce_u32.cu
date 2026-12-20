// Shared 128-row partials and singleton final reduction for optional U32 summaries.
#include <stdint.h>

#ifdef __CUDACC__
#define REDUCE_INLINE __host__ __device__ __forceinline__
#else
#define REDUCE_INLINE inline
#endif

namespace {
constexpr uint32_t lanes = 128;
constexpr uint32_t max_rows = 65536;
constexpr uint32_t record_words = 5;

struct Summary {
    uint64_t sum;
    uint32_t count;
    uint32_t minimum;
    uint32_t maximum;
};

REDUCE_INLINE Summary empty_summary() {
    return {0, 0, UINT32_MAX, 0};
}

REDUCE_INLINE Summary summarize_row(const uint32_t* words, uint32_t rows, uint32_t row) {
    if (row >= rows || ((words[rows + row / 32] >> (row % 32)) & 1u) == 0)
        return empty_summary();
    const uint32_t value = words[row];
    return {value, 1, value, value};
}

REDUCE_INLINE Summary merge_summary(Summary a, Summary b) {
    a.sum += b.sum;
    a.count += b.count;
    a.minimum = a.minimum < b.minimum ? a.minimum : b.minimum;
    a.maximum = a.maximum > b.maximum ? a.maximum : b.maximum;
    return a;
}

REDUCE_INLINE Summary unpack_summary(const uint32_t* words) {
    return {(uint64_t{words[2]} << 32) | words[1], words[0], words[3], words[4]};
}

REDUCE_INLINE void pack_summary(uint32_t* words, Summary summary) {
    words[0] = summary.count;
    words[1] = static_cast<uint32_t>(summary.sum);
    words[2] = static_cast<uint32_t>(summary.sum >> 32);
    words[3] = summary.minimum;
    words[4] = summary.maximum;
}
}  // namespace

#ifdef __CUDACC__
extern "C" __global__ __launch_bounds__(lanes)
void reduce_optional_u32_v1(uint32_t* words, uint32_t rows, uint32_t groups, uint32_t partial_offset,
                            uint32_t output_offset, uint32_t phase) {
    if (blockDim.x != lanes || blockDim.y != 1 || blockDim.z != 1 ||
        gridDim.y != 1 || gridDim.z != 1 || phase > 1 ||
        rows == 0 || rows > max_rows || groups != (rows + lanes - 1) / lanes ||
        partial_offset != rows + (rows + 31) / 32 ||
        output_offset != partial_offset + groups * record_words ||
        gridDim.x != (phase == 0 ? groups : 1))
        return;

    __shared__ Summary tile[lanes];
    const uint32_t lane = threadIdx.x;
    Summary result = empty_summary();
    if (phase == 0) {
        result = summarize_row(words, rows, blockIdx.x * lanes + lane);
    } else {
        for (uint32_t group = lane; group < groups; group += lanes)
            result = merge_summary(result, unpack_summary(words + partial_offset + group * record_words));
    }
    tile[lane] = result;
    __syncthreads();
    for (uint32_t step = lanes / 2; step != 0; step /= 2) {
        if (lane < step)
            tile[lane] = merge_summary(tile[lane], tile[lane + step]);
        __syncthreads();
    }
    if (lane == 0) {
        const uint32_t offset = phase == 0 ? partial_offset + blockIdx.x * record_words : output_offset;
        pack_summary(words + offset, tile[0]);
    }
}
#endif
