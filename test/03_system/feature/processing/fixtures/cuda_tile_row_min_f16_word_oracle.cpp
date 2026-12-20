#include "cuda_tile_row_min_f16_word_state.h"

#include <bit>
#include <cmath>
#include <cstdio>
#include <random>
#include <stdexcept>
#include <vector>

namespace {
using namespace simple_cuda_tile_row_min;
constexpr uint32_t poison = 0x7fc0deadu;
constexpr uint32_t guard = 0x4badc0deu;

void require(bool good, const char* error) {
    if (!good) throw std::runtime_error(error);
}

layout describe(uint32_t rows, uint32_t vr, uint32_t vc, uint32_t minimum) {
    const uint32_t packed = vr != 0 && vc != 0 && vc >= minimum ? (vr * vc + 1) / 2 : 0;
    return {rows, vr, vc, minimum, minimum_kind, packed};
}

std::vector<uint32_t> run(layout abi, const std::vector<uint16_t>& half, uint32_t groups, uint32_t width) {
    std::vector<uint32_t> buffer(abi.packed_words + abi.rows + 2, poison);
    buffer.front() = buffer.back() = guard;
    auto* words = buffer.data() + 1;
    if (abi.packed_words > 0) {
        for (size_t index = 0; index < half.size(); index += 2) {
            const uint16_t high = index + 1 < half.size() ? half[index + 1] : uint16_t{0x7e55};
            words[index / 2] = half[index] | (uint32_t{high} << 16);
        }
    }
    auto expected = buffer;
    if (valid_minimum_layout(abi) && groups == (abi.rows + lanes - 1) / lanes && width == lanes) {
        for (uint32_t row = 0; row < abi.rows; ++row) {
            words[abi.packed_words + row] = minimum_row(words, abi, row);
            if (row >= abi.valid_rows || abi.valid_cols == 0 || abi.valid_cols < abi.minimum) {
                expected[1 + abi.packed_words + row] = absent;
                continue;
            }
            float lowest = static_cast<float>(std::bit_cast<_Float16>(half[row * abi.valid_cols]));
            for (uint32_t col = 1; col < abi.valid_cols; ++col) {
                const float next = static_cast<float>(std::bit_cast<_Float16>(half[row * abi.valid_cols + col]));
                if (!std::isnan(lowest) && (std::isnan(next) || next < lowest)) lowest = next;
            }
            expected[1 + abi.packed_words + row] = std::isnan(lowest) ? canonical_nan : std::bit_cast<uint32_t>(lowest);
        }
    }
    require(buffer == expected, "wrong minimum word or write beyond output");
    return {words + abi.packed_words, words + abi.packed_words + abi.rows};
}
}

int main() try {
    std::vector<uint16_t> encodings(65536);
    for (size_t i = 0; i < encodings.size(); ++i) encodings[i] = static_cast<uint16_t>(i);
    run(describe(65536, 65536, 1, 1), encodings, 512, lanes);
    const std::vector<uint16_t> edges{0x8000, 0, 0x4000, 0, 0x8000, 0x3c00,
        0x7c00, 0x7c00, 0xfc00, 0x7c00, 0x7c01, 0xfc00};
    const auto observed = run(describe(131, 4, 3, 1), edges, 2, lanes);
    require(observed[0] == 0x80000000u && observed[1] == 0u && observed[2] == 0xff800000u &&
        observed[3] == canonical_nan && observed[130] == absent, "signed ties or geometry contract changed");
    require(run(describe(129, 4, 3, 4), edges, 2, lanes).front() == absent, "suppressed row read a lane");
    require(run(describe(129, 129, 0, 0), {}, 2, lanes).front() == absent, "zero width must stay shaped");
    auto invalid = describe(3, 1, 3, 1);
    invalid.kind = simple_cuda_tile_row_reduce::sum;
    require(!valid_minimum_layout(invalid), "wrong artifact accepted sum selector");
    require(!valid_minimum_layout(describe(1, 1, 4097, 1)), "active column cap ignored");
    require(!valid_minimum_layout(describe(65537, 0, 0, 0)), "nominal row cap ignored");
    require(!valid_minimum_layout(describe(0, 0, 1, 1)), "zero rows must be host NoWork");
    std::mt19937 random(20261130);
    for (uint32_t cols = 1; cols < 48; ++cols) {
        std::vector<uint16_t> data(11 * cols);
        for (auto& word : data) word = static_cast<uint16_t>(random());
        run(describe(131, 11, cols, cols), data, 2, lanes);
        const auto untouched = run(describe(131, 11, cols, cols), data, 3, lanes);
        require(untouched.front() == poison && untouched.back() == poison, "wrong grid wrote results");
    }
    std::puts("PASS ordered Tile row minimum scalar oracle, mask thresholds, signed ties and poison");
} catch (const std::exception& error) {
    std::fprintf(stderr, "%s\n", error.what());
    return 1;
}
