#pragma once

#include <cstdint>
#include <cstring>

#ifdef __CUDACC__
#define SIMPLE_ROW_REDUCE_FN __host__ __device__ inline
#else
#define SIMPLE_ROW_REDUCE_FN inline
#endif

namespace simple_cuda_tile_row_reduce {

constexpr uint32_t lanes = 128;
constexpr uint32_t max_rows = 65536;
constexpr uint32_t max_active_cols = 4096;
constexpr uint32_t max_input_lanes = 16777216;
constexpr uint32_t maximum = 0;
constexpr uint32_t sum = 1;
constexpr uint32_t absent = UINT32_MAX;
constexpr uint32_t canonical_nan = 0x7fc00000u;

struct layout {
    uint32_t rows;
    uint32_t valid_rows;
    uint32_t valid_cols;
    uint32_t minimum;
    uint32_t kind;
    uint32_t packed_words;
};

SIMPLE_ROW_REDUCE_FN bool valid_layout(layout abi) {
    if (abi.rows == 0 || abi.rows > max_rows || abi.valid_rows > abi.rows || abi.kind > sum) {
        return false;
    }
    if (abi.valid_rows == 0 || abi.valid_cols == 0 || abi.valid_cols < abi.minimum) {
        return abi.packed_words == 0;
    }
    if (abi.valid_cols > max_active_cols || abi.valid_rows > max_input_lanes / abi.valid_cols) {
        return false;
    }
    return abi.packed_words == (abi.valid_rows * abi.valid_cols + 1) / 2;
}

SIMPLE_ROW_REDUCE_FN uint32_t half_lane(const uint32_t *words, uint32_t index) {
    return (words[index / 2] >> ((index % 2) * 16)) & 0xffffu;
}

SIMPLE_ROW_REDUCE_FN uint32_t widen_bits(uint32_t half) {
    const uint32_t sign = (half & 0x8000u) << 16;
    const uint32_t exponent = (half >> 10) & 31u;
    uint32_t fraction = half & 0x3ffu;
    if (exponent == 31) {
        return fraction == 0 ? sign | 0x7f800000u : canonical_nan;
    }
    if (exponent != 0) {
        return sign | ((exponent + 112) << 23) | (fraction << 13);
    }
    if (fraction == 0) return sign;
    uint32_t widened_exponent = 113;
    while ((fraction & 0x400u) == 0) {
        fraction <<= 1;
        --widened_exponent;
    }
    return sign | (widened_exponent << 23) | ((fraction & 0x3ffu) << 13);
}

SIMPLE_ROW_REDUCE_FN float as_float(uint32_t bits) {
#ifdef __CUDA_ARCH__
    return __uint_as_float(bits);
#else
    float value;
    std::memcpy(&value, &bits, sizeof(value));
    return value;
#endif
}

SIMPLE_ROW_REDUCE_FN uint32_t as_word(float value) {
#ifdef __CUDA_ARCH__
    return __float_as_uint(value);
#else
    uint32_t bits;
    std::memcpy(&bits, &value, sizeof(bits));
    return bits;
#endif
}

SIMPLE_ROW_REDUCE_FN uint32_t add_rn(uint32_t left, uint32_t right) {
#ifdef __CUDA_ARCH__
    return as_word(__fadd_rn(as_float(left), as_float(right)));
#else
    const volatile float rounded = as_float(left) + as_float(right);
    return as_word(rounded);
#endif
}

SIMPLE_ROW_REDUCE_FN uint32_t reduce_row(const uint32_t *words, layout abi, uint32_t row) {
    if (abi.packed_words == 0 || row >= abi.valid_rows) return absent;
    const uint32_t start = row * abi.valid_cols;
    uint32_t result = widen_bits(half_lane(words, start));
    if (result == canonical_nan) return result;
    for (uint32_t col = 1; col < abi.valid_cols; ++col) {
        const uint32_t next = widen_bits(half_lane(words, start + col));
        if (next == canonical_nan) return next;
        if (abi.kind == maximum) {
            // Strict greater-than keeps the first representation of a tie.
            if (as_float(next) > as_float(result)) result = next;
        } else {
            result = add_rn(result, next);
            if ((result & 0x7fffffffu) > 0x7f800000u) return canonical_nan;
        }
    }
    return result;
}

} // namespace simple_cuda_tile_row_reduce

#undef SIMPLE_ROW_REDUCE_FN
