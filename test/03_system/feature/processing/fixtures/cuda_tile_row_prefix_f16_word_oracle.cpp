#include "cuda_tile_row_prefix_f16_word_state.h"

#include <algorithm>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <limits>
#include <random>
#include <vector>

namespace {

using namespace simple_cuda_tile_row_prefix;

constexpr uint32_t canary = 0x5f128a4bu;
constexpr uint32_t poison = 0x7fc0deadu;

float reference_half(uint16_t word) {
    const auto mantissa = word & 1023;
    const int exponent = (word >> 10) & 31;
    float magnitude;
    if (exponent == 31) {
        magnitude = mantissa == 0 ? std::numeric_limits<float>::infinity()
                                  : std::numeric_limits<float>::quiet_NaN();
    } else if (exponent == 0) {
        magnitude = std::ldexp(static_cast<float>(mantissa), -24);
    } else {
        magnitude = std::ldexp(static_cast<float>(1024 + mantissa), exponent - 25);
    }
    return std::copysign(magnitude, word & 0x8000 ? -1.0f : 1.0f);
}

uint32_t word_of(float f) {
    uint32_t bits;
    std::memcpy(&bits, &f, sizeof(bits));
    return bits;
}

std::vector<uint32_t> reference(layout abi, const std::vector<uint16_t> &halves,
                                 const std::vector<bool> &participation) {
    std::vector<uint32_t> output(abi.rows * abi.cols, absent);
    for (uint32_t row = 0; row < abi.valid_rows; ++row) {
        bool present = false;
        float carry = 0.0f;
        for (uint32_t col = 0; col < abi.valid_cols; ++col) {
            const uint32_t index = row * abi.valid_cols + col;
            if (abi.flags && !participation[index]) continue;
            const float next = reference_half(halves[index]);
            if (!present) {
                carry = next;
                present = true;
            } else {
                const volatile float rounded = carry + next;
                carry = rounded;
            }
            output[row * abi.cols + col] = std::isnan(carry) ? canonical_nan : word_of(carry);
        }
    }
    return output;
}

layout describe(uint32_t rows, uint32_t cols, uint32_t vr, uint32_t vc, bool masked) {
    const uint32_t valid = vr * vc;
    const uint32_t packed = (valid + 1) / 2;
    return {rows, cols, vr, vc, masked ? has_mask : 0, packed,
            packed + (masked ? (valid + 31) / 32 : 0)};
}

void run(layout abi, const std::vector<uint16_t> &halves, const std::vector<bool> &mask = {}) {
    assert(valid_layout(abi));
    assert(halves.size() == abi.valid_rows * abi.valid_cols);
    assert((abi.flags == 0 && mask.empty()) || mask.size() == halves.size());
    const uint32_t total = abi.output_offset + abi.rows * abi.cols;
    std::vector<uint32_t> guarded(total + 2, poison);
    guarded.front() = guarded.back() = canary;
    uint32_t *words = guarded.data() + 1;
    for (uint32_t index = 0; index < halves.size(); index += 2) {
        const uint32_t high = index + 1 < halves.size() ? halves[index + 1] : 0x7e55u;
        words[index / 2] = (high << 16) | halves[index];
    }
    if (abi.flags) {
        std::fill(words + abi.packed_words, words + abi.output_offset, 0u);
        for (uint32_t index = 0; index < mask.size(); ++index) {
            if (mask[index]) words[abi.packed_words + index / 32] |= 1u << (index % 32);
        }
    }
    const std::vector<uint32_t> input(words, words + abi.output_offset);
    const uint32_t blocks = (abi.rows + lanes - 1) / lanes;
    for (uint32_t row = 0; row < blocks * lanes; ++row) {
        if (row < abi.rows) prefix_row(words, abi, row);
    }
    const auto expected = reference(abi, halves, mask);
    assert(std::equal(expected.begin(), expected.end(), words + abi.output_offset));
    assert(std::equal(input.begin(), input.end(), words));
    assert(guarded.front() == canary && guarded.back() == canary);
}

} // namespace

int main() {
    assert(std::fesetround(FE_TONEAREST) == 0);
    assert(!valid_layout(describe(0, 1, 0, 0, false)));
    assert(!valid_layout(describe(2, 0, 1, 0, false)));
    assert(!valid_layout(describe(65537, 1, 0, 0, false)));
    assert(!valid_layout(describe(1, 4097, 0, 0, false)));
    assert(!valid_layout(describe(1, 1, 2, 0, false)));
    assert(!valid_layout(describe(1, 1, 0, 2, false)));
    assert(!valid_layout(describe(65536, 257, 0, 0, false)));
    assert(valid_layout(describe(65536, 256, 0, 0, false)));
    assert(!valid_layout(describe(65536, 256, 1, 1, true)));
    auto bad = describe(4, 9, 3, 7, true);
    bad.flags = 2;
    assert(!valid_layout(bad));
    bad = describe(4, 9, 3, 7, true);
    bad.packed_words--;
    assert(!valid_layout(bad));
    bad = describe(4, 9, 3, 7, true);
    bad.output_offset--;
    assert(!valid_layout(bad));
    bad = describe(4, 9, 3, 7, false);
    bad.output_offset++;
    assert(!valid_layout(bad));

    std::vector<uint16_t> halves(65536);
    for (uint32_t half = 0; half < halves.size(); ++half) halves[half] = static_cast<uint16_t>(half);
    run(describe(65536, 1, 65536, 1, false), halves);
    run(describe(129, 5, 0, 4, true), {});
    run(describe(129, 5, 126, 0, false), {});

    const std::vector<uint16_t> edges{
        0xfc01, 0x8000, 0x8000, 0x0000, 0x7e55, 0x8000, 0x8000,
        0x7c00, 0x7e55, 0xfc00, 0x8000, 0x0001, 0x4400, 0x3c00,
        0x7bff, 0x0001, 0xfbff, 0x0001, 0x8001, 0x4400, 0xfc01
    };
    run(describe(131, 9, 3, 7, true), edges,
        {false, true, false, false, false, true, true,
         true, false, true, false, true, false, true,
         true, true, true, true, false, true, true});
    run(describe(131, 9, 3, 7, true), edges, std::vector<bool>(edges.size(), false));
    run(describe(131, 9, 3, 7, false), edges);

    std::vector<uint16_t> ordered(4096, 0x0001);
    ordered.front() = 0x7bff;
    ordered.back() = 0xfbff;
    run(describe(1, 4096, 1, 4096, false), ordered);
    assert(reference(describe(1, 4096, 1, 4096, false), ordered, {}).back() == 0u);

    std::mt19937 random(6589);
    for (uint32_t cols : {1u, 3u, 31u, 32u, 33u, 127u, 128u, 129u, 513u}) {
        std::vector<uint16_t> data(33 * cols);
        std::vector<bool> mask(data.size());
        for (uint32_t i = 0; i < data.size(); ++i) {
            mask[i] = random() % 3 != 0;
            data[i] = mask[i] ? static_cast<uint16_t>(random() % 0x7c00u) : 0x7e55u;
        }
        run(describe(131, cols + 2, 33, cols, true), data, mask);
    }
    std::puts("PASS CUDA Tile FP16 RowPrefix raw-word oracle, compact masks, carry and exact rounding");
}
