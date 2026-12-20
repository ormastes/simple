#include "cuda_selection_tile_f16_k1_word_state.h"

#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <limits>
#include <numeric>
#include <random>
#include <vector>

namespace {

using namespace simple_cuda_selection_tile_k1;
using simple_cuda_tile_row_reduce::as_word;

constexpr uint32_t canary_word = 0xdeadbeefu;

float reference_half(uint16_t value) {
    const int mantissa = value & 1023;
    const int exponent = (value >> 10) & 31;
    float magnitude;
    if (exponent == 31) {
        magnitude = mantissa == 0 ? std::numeric_limits<float>::infinity()
                                  : std::numeric_limits<float>::quiet_NaN();
    } else if (exponent == 0) {
        magnitude = std::ldexp(static_cast<float>(mantissa), -24);
    } else {
        magnitude = std::ldexp(static_cast<float>(1024 + mantissa), exponent - 25);
    }
    return std::copysign(magnitude, value & 0x8000 ? -1.0f : 1.0f);
}

float reference_dot(uint16_t left, uint16_t right, bool relu) {
    const volatile float product = reference_half(left) * reference_half(right);
    const volatile float accumulated = 0.0f + product;
    return relu && accumulated < 0.0f ? 0.0f : accumulated;
}

std::vector<uint32_t> packed_operands(const std::vector<uint16_t> &left, const std::vector<uint16_t> &right) {
    std::vector<uint16_t> joined(left);
    joined.insert(joined.end(), right.begin(), right.end());
    std::vector<uint32_t> packed;
    for (uint32_t index = 0; index < joined.size(); index += 2) {
        const uint32_t high = index + 1 < joined.size() ? joined[index + 1] : 0x7e55u;
        packed.push_back((high << 16) | joined[index]);
    }
    return packed;
}

void run(const std::vector<uint16_t> &left, const std::vector<uint16_t> &right,
         const std::vector<uint32_t> &selected, bool relu) {
    const shape abi{static_cast<uint32_t>(left.size()), static_cast<uint32_t>(right.size()), relu};
    assert(valid_shape(abi));
    const auto packed = packed_operands(left, right);
    const uint32_t capacity = abi.rows * abi.output_cols;
    const uint32_t count = selected.size();
    std::vector<float> guarded(capacity + 2, as_float(canary_word));
    float *output = guarded.data() + 1;
    for (uint32_t index = groups(abi) * lanes; index > 0; --index) {
        execute_lane(selected.data(), packed.data(), output, abi, count, index - 1);
    }
    for (uint32_t index = 0; index < capacity; ++index) {
        const uint32_t row = index / abi.output_cols;
        if (row >= count || selected[row] >= abi.rows) {
            assert(as_word(output[index]) == canary_word);
            continue;
        }
        const float expected = reference_dot(left[selected[row]], right[index % abi.output_cols], relu);
        if (std::isnan(expected)) assert(std::isnan(output[index]));
        else assert(as_word(output[index]) == as_word(expected));
    }
    assert(as_word(guarded.front()) == canary_word && as_word(guarded.back()) == canary_word);
}

} // namespace

int main() {
    assert(std::fesetround(FE_TONEAREST) == 0);
    assert(!valid_shape({0, 4, 0}));
    assert(!valid_shape({1, 0, 1}));
    assert(!valid_shape({65537, 1, 1}));
    assert(!valid_shape({1, 257, 0}));
    assert(!valid_shape({1, 2, 2}));
    assert(valid_shape({65536, 256, 1}));
    assert(groups({65536, 256, 1}) == 131072);
    float canary_value = as_float(canary_word);
    execute_lane(nullptr, nullptr, &canary_value, {1, 1, 0}, UINT32_MAX, 0);
    execute_lane(nullptr, nullptr, &canary_value, {1, 1, 1}, 0, 0);
    const uint32_t bad_row = UINT32_MAX;
    execute_lane(&bad_row, nullptr, &canary_value, {1, 1, 0}, 1, 0);
    assert(as_word(canary_value) == canary_word);

    std::vector<uint16_t> all_halves(65536);
    std::vector<uint32_t> all_rows(65536);
    std::iota(all_halves.begin(), all_halves.end(), uint32_t{0});
    std::iota(all_rows.begin(), all_rows.end(), uint32_t{0});
    run(all_halves, {0x3c00, 0xfc00, 0x8000}, all_rows, false);
    run(all_halves, {0x3c00, 0xfc00, 0x8000}, all_rows, true);
    assert(as_word(dot_k1(0x8000, 0x3c00, false)) == 0);
    assert(std::isnan(dot_k1(0x0000, 0xfc00, true)));
    run({0x3c00, 0x4c00, 0x4200, 0xc000}, {0x4000}, {0, 2, 3}, true);
    run({0x7c00, 0x8000, 0xfc01, 0xfc00, 0x0001}, {0x4000, 0xbc00, 0x8000}, {0, 2, 3, 4}, false);
    run({0x3c00, 0x4c00, 0x4200}, {0x4000, 0xbc00}, {}, false);
    run({0x3c00, 0x4c00, 0x4200}, {0x4000, 0xbc00}, {0, UINT32_MAX, 2}, false);
    std::mt19937 random(989);
    for (uint32_t rows : {1u, 31u, 127u, 128u, 129u, 513u}) {
        for (uint32_t cols : {1u, 2u, 9u, 129u, 256u}) {
            std::vector<uint16_t> left(rows), right(cols);
            std::vector<uint32_t> selection;
            for (uint32_t row = 0; row < rows; ++row) {
                left[row] = static_cast<uint16_t>(random());
                if (random() % 3 != 0) selection.push_back(row);
            }
            for (auto &value : right) value = static_cast<uint16_t>(random());
            run(left, right, selection, false);
            run(left, right, selection, true);
        }
    }
    std::puts("PASS CUDA Selection to K=1 Tile exact FP32 and device-ordinal word oracle");
}
