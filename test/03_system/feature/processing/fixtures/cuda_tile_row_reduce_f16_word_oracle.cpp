#include "cuda_tile_row_reduce_f16_word_state.h"

#include <algorithm>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <limits>
#include <random>
#include <vector>

namespace {

using namespace simple_cuda_tile_row_reduce;

constexpr uint32_t canary = 0x4f7d9a21u;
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

uint32_t reference_row(const std::vector<uint16_t> &input, layout abi, uint32_t row) {
    if (row >= abi.valid_rows || abi.valid_cols == 0 || abi.valid_cols < abi.minimum) return absent;
    const uint32_t start = row * abi.valid_cols;
    float result = reference_half(input[start]);
    if (std::isnan(result)) return canonical_nan;
    for (uint32_t col = 1; col < abi.valid_cols; ++col) {
        const float other = reference_half(input[start + col]);
        if (std::isnan(other)) return canonical_nan;
        if (abi.kind == maximum) {
            result = std::max(result, other);
        } else {
            const volatile float next = result + other;
            result = next;
        }
    }
    return std::isnan(result) ? canonical_nan : as_word(result);
}

void run(layout abi, const std::vector<uint16_t> &input) {
    assert(valid_layout(abi));
    assert(abi.packed_words == (input.size() + 1) / 2);
    std::vector<uint32_t> guarded(2 + abi.packed_words + abi.rows, poison);
    guarded.front() = guarded.back() = canary;
    uint32_t *words = guarded.data() + 1;
    for (uint32_t offset = 0; offset < input.size(); offset += 2) {
        const uint32_t high = offset + 1 < input.size() ? input[offset + 1] : 0x7e55u;
        words[offset / 2] = (high << 16) | input[offset];
    }
    const std::vector<uint32_t> packed(words, words + abi.packed_words);
    const uint32_t dispatch_rows = (abi.rows + lanes - 1) / lanes * lanes;
    for (uint32_t row = 0; row < dispatch_rows; ++row) {
        if (row < abi.rows) words[abi.packed_words + row] = reduce_row(words, abi, row);
    }
    for (uint32_t row = 0; row < abi.rows; ++row) {
        assert(words[abi.packed_words + row] == reference_row(input, abi, row));
    }
    assert(std::equal(packed.begin(), packed.end(), words));
    assert(guarded.front() == canary && guarded.back() == canary);
}

} // namespace

int main() {
    assert(std::fesetround(FE_TONEAREST) == 0);
    assert(!valid_layout({0, 0, 0, 0, sum, 0}));
    assert(!valid_layout({65537, 0, 0, 0, sum, 0}));
    assert(!valid_layout({7, 8, 1, 0, sum, 4}));
    assert(!valid_layout({7, 7, 1, 0, 2, 4}));
    assert(!valid_layout({7, 7, 1, 0, sum, 3}));
    assert(!valid_layout({7, 7, 1, 2, sum, 4}));
    assert(!valid_layout({2, 2, 4097, 0, sum, 4097}));
    assert(!valid_layout({4097, 4097, 4096, 0, sum, 8390656}));
    assert(valid_layout({65536, 4096, 4096, 4096, sum, 8388608}));

    std::vector<uint16_t> all_halves(65536);
    for (uint32_t half = 0; half < all_halves.size(); ++half) {
        all_halves[half] = static_cast<uint16_t>(half);
    }
    run({65536, 65536, 1, 1, sum, 32768}, all_halves);
    run({129, 129, 0, 0, sum, 0}, {});
    run({129, 0, 2, 0, maximum, 0}, {});
    run({129, 127, 9, 10, maximum, 0}, {});

    const std::vector<uint16_t> edges{
        0x8000, 0x0000, 0x8000, // Earliest zero representation wins maximum.
        0x0000, 0x8000, 0x0000,
        0x8000, 0x8000, 0x8000, // All-negative-zero seed.
        0x7c00, 0xfc00, 0x0000, // Opposing infinities.
        0xfc01, 0x7e55, 0x7c00, // Signaling and quiet NaN.
        0x8001, 0x0001, 0x8000, // Both subnormal signs.
        0x7bff, 0xfbff, 0x0001  // Seed and ordered addition.
    };
    run({9, 7, 3, 3, maximum, 11}, edges);
    run({9, 7, 3, 3, sum, 11}, edges);

    std::vector<uint16_t> ordered(4096, 0x0001);
    ordered.front() = 0x7bff;
    ordered.back() = 0xfbff;
    run({1, 1, 4096, 0, sum, 2048}, ordered);
    assert(reference_row(ordered, {1, 1, 4096, 0, sum, 2048}, 0) == 0u);

    std::mt19937 random(2627);
    for (uint32_t cols : {1u, 2u, 31u, 32u, 33u, 127u, 128u, 129u, 513u}) {
        std::vector<uint16_t> halves(33 * cols);
        for (auto &half : halves) half = static_cast<uint16_t>(random() % 0x7c00u);
        run({131, 33, cols, cols, maximum, (33 * cols + 1) / 2}, halves);
        run({131, 33, cols, cols, sum, (33 * cols + 1) / 2}, halves);
    }
    std::puts("PASS CUDA Tile FP16 row max/sum raw-word oracle with all half inputs and signed numeric edges");
}
