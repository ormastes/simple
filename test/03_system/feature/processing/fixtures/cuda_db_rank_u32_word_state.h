#pragma once

#include <cstdint>

#ifdef __CUDACC__
#define SIMPLE_RANK_FN __host__ __device__ inline
#else
#define SIMPLE_RANK_FN inline
#endif

namespace simple_cuda_rank_u32 {

constexpr uint32_t lanes = 128;
constexpr uint32_t max_rows = 4096;
constexpr uint32_t sentinel = UINT32_MAX;
constexpr uint32_t descending = 1;
constexpr uint32_t missing_last = 2;

struct layout {
    uint32_t rows;
    SIMPLE_RANK_FN uint32_t run_a() const { return rows + (rows + 31) / 32; }
    SIMPLE_RANK_FN uint32_t run_b() const { return run_a() + rows; }
};

SIMPLE_RANK_FN bool valid_pass(layout abi, uint32_t flags, uint32_t width,
                              uint32_t src_offset, uint32_t dst_offset) {
    if (abi.rows == 0 || abi.rows > max_rows || (flags & ~(descending | missing_last))) {
        return false;
    }
    if (width == 0) {
        return dst_offset == abi.run_a();
    }
    return width >= lanes && width < abi.rows && (width & (width - 1)) == 0 &&
           ((src_offset == abi.run_a() && dst_offset == abi.run_b()) ||
            (src_offset == abi.run_b() && dst_offset == abi.run_a()));
}

SIMPLE_RANK_FN bool present(const uint32_t *words, layout abi, uint32_t row) {
    return (words[abi.rows + row / 32] >> (row % 32)) & 1;
}

SIMPLE_RANK_FN bool precedes(const uint32_t *words, layout abi, uint32_t flags,
                            uint32_t left, uint32_t right) {
    if (left >= abi.rows) return false;
    if (right >= abi.rows) return true;
    const bool left_present = present(words, abi, left);
    const bool right_present = present(words, abi, right);
    if (left_present != right_present) {
        return (flags & missing_last) ? left_present : right_present;
    }
    if (left_present && words[left] != words[right]) {
        return (flags & descending) ? words[left] > words[right] : words[left] < words[right];
    }
    return left < right;
}

SIMPLE_RANK_FN bool swap_bitonic_pair(const uint32_t *words, layout abi, uint32_t flags,
                                     uint32_t left, uint32_t right, bool forward) {
    return forward ? precedes(words, abi, flags, right, left)
                   : precedes(words, abi, flags, left, right);
}

SIMPLE_RANK_FN uint32_t min_word(uint32_t left, uint32_t right) {
    return left < right ? left : right;
}

SIMPLE_RANK_FN uint32_t merge_at(const uint32_t *words, layout abi, uint32_t flags,
                               const uint32_t *source, uint32_t width, uint32_t rank) {
    const uint32_t start = rank / (2 * width) * (2 * width);
    const uint32_t middle = min_word(start + width, abi.rows);
    const uint32_t end = min_word(middle + width, abi.rows);
    const uint32_t left_size = middle - start;
    const uint32_t right_size = end - middle;
    const uint32_t offset = rank - start;
    uint32_t low = offset > right_size ? offset - right_size : 0;
    uint32_t high = min_word(offset, left_size);
    while (low < high) {
        const uint32_t left = low + (high - low) / 2;
        const uint32_t right = offset - left;
        // Too few left ordinals contribute if the next left ordinal precedes
        // the last right ordinal included in this partition.
        if (right > 0 && precedes(words, abi, flags, source[start + left], source[middle + right - 1])) {
            low = left + 1;
        } else {
            high = left;
        }
    }
    const uint32_t right = offset - low;
    const uint32_t a = low < left_size ? source[start + low] : sentinel;
    const uint32_t b = right < right_size ? source[middle + right] : sentinel;
    return precedes(words, abi, flags, a, b) ? a : b;
}

} // namespace simple_cuda_rank_u32

#undef SIMPLE_RANK_FN
