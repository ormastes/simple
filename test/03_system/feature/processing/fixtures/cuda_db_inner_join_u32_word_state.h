#pragma once

#include <cstdint>

#ifdef __CUDACC__
#define SIMPLE_JOIN_FN __host__ __device__ inline
#else
#define SIMPLE_JOIN_FN inline
#endif

namespace simple_cuda_inner_join_u32 {

constexpr uint32_t lanes = 128;
constexpr uint32_t max_rows = 4096;
constexpr uint32_t max_pairs = 16384;
constexpr uint32_t invalid_row = UINT32_MAX;
constexpr uint32_t include_missing = 1;
constexpr uint32_t mirror = 2;
constexpr uint32_t outer = 4;
constexpr uint32_t semi_phase = 3;
constexpr uint32_t anti_phase = 4;
constexpr uint32_t existence_count_phase = 5;
constexpr uint32_t existence_scatter_phase = 6;
constexpr uint32_t full_left_match_phase = 7;
constexpr uint32_t full_left_count_phase = 8;
constexpr uint32_t full_left_scatter_phase = 9;
constexpr uint32_t full_right_match_phase = 10;
constexpr uint32_t full_right_count_phase = 11;
constexpr uint32_t full_right_scatter_phase = 12;

struct layout {
    // For a mirrored outer join these are still probe and build dimensions.
    uint32_t l;
    uint32_t r;
    uint32_t flags;
    uint32_t ranked;
    uint32_t left_values;
    uint32_t left_mask;
    uint32_t first;
    uint32_t local_base;
    uint32_t group_base;
    uint32_t header;
    uint32_t pairs;
    uint32_t expected;

    SIMPLE_JOIN_FN uint32_t left_groups() const { return (l + lanes - 1) / lanes; }
    SIMPLE_JOIN_FN uint32_t right_groups() const { return (r + lanes - 1) / lanes; }
    SIMPLE_JOIN_FN uint32_t marks() const { return local_base + l; }
};

SIMPLE_JOIN_FN uint32_t min_word(uint32_t a, uint32_t b) {
    return a < b ? a : b;
}

SIMPLE_JOIN_FN bool valid_full_layout(layout abi, uint32_t phase) {
    if (phase < full_left_match_phase || phase > full_right_scatter_phase ||
        abi.l > max_rows || abi.r > max_rows || (abi.l == 0 && abi.r == 0) ||
        abi.flags > include_missing || abi.expected > max_pairs) return false;
    if (abi.l == 0 || abi.r == 0) {
        const uint32_t count = phase <= full_left_scatter_phase ? abi.l : abi.l + abi.r;
        if (abi.expected != count) return false;
    } else if (phase <= full_left_scatter_phase) {
        if (abi.expected < abi.l || abi.expected > abi.l * abi.r) return false;
    } else if (abi.expected < abi.l || abi.expected < abi.r || abi.expected > abi.l * abi.r + abi.r) {
        return false;
    }
    const uint32_t ranked_rows = abi.l > 0 ? abi.r : 0;
    const uint32_t run_a = ranked_rows + (ranked_rows + 31) / 32;
    const uint32_t run_b = run_a + ranked_rows;
    uint32_t final_run = run_a;
    for (uint32_t width = lanes; width < ranked_rows; width <<= 1) {
        final_run = final_run == run_a ? run_b : run_a;
    }
    const uint32_t group_count = abi.left_groups() > abi.right_groups() ? abi.left_groups() : abi.right_groups();
    return abi.ranked == final_run && abi.left_values == run_b + ranked_rows &&
           abi.left_mask == abi.left_values + abi.l &&
           abi.first == abi.left_mask + (abi.l + 31) / 32 &&
           abi.local_base == abi.first + abi.l && abi.group_base == abi.marks() + abi.r &&
           abi.header == abi.group_base + group_count + 1 && abi.pairs == abi.header + 1;
}

SIMPLE_JOIN_FN uint32_t full_phase_groups(layout abi, uint32_t phase, uint32_t suffix_count) {
    if (phase == full_left_match_phase) {
        return abi.left_groups() > abi.right_groups() ? abi.left_groups() : abi.right_groups();
    }
    if (phase == full_left_count_phase || phase == full_right_count_phase) return 1;
    if (phase == full_left_scatter_phase) return (abi.expected + lanes - 1) / lanes;
    if (phase == full_right_match_phase) return abi.right_groups();
    if (phase == full_right_scatter_phase) return (suffix_count + lanes - 1) / lanes;
    return 0;
}

SIMPLE_JOIN_FN bool valid_layout(layout abi, uint32_t phase = 0) {
    const bool existence = phase >= semi_phase;
    const bool is_outer = (abi.flags & outer) != 0;
    if (phase > existence_scatter_phase || abi.l == 0 || abi.l > max_rows ||
        abi.r > max_rows || abi.expected > max_pairs) {
        return false;
    }
    if (existence) {
        if (abi.flags > include_missing || abi.expected > abi.l || (abi.r == 0 &&
            ((phase == semi_phase && abi.expected != 0) ||
             (phase == anti_phase && abi.expected != abi.l)))) return false;
    } else {
        if (abi.flags > (outer | mirror | include_missing) ||
            (!is_outer && (abi.flags > include_missing || abi.r == 0))) return false;
        const uint32_t build_bound = abi.r == 0 ? 1 : abi.r;
        if (abi.expected > abi.l * build_bound || (is_outer && abi.expected < abi.l)) return false;
    }
    const uint32_t masks = (abi.r + 31) / 32;
    const uint32_t a = abi.r + masks;
    const uint32_t b = a + abi.r;
    uint32_t final_run = a;
    for (uint32_t width = lanes; width < abi.r; width <<= 1) {
        final_run = final_run == a ? b : a;
    }
    return abi.ranked == final_run && abi.left_values == b + abi.r &&
           abi.left_mask == abi.left_values + abi.l &&
           abi.first == abi.left_mask + (abi.l + 31) / 32 &&
           abi.local_base == abi.first + abi.l && abi.group_base == abi.local_base + abi.l &&
           abi.header == abi.group_base + abi.left_groups() && abi.pairs == abi.header + 1;
}

SIMPLE_JOIN_FN uint32_t phase_groups(layout abi, uint32_t phase) {
    if (phase == 0 || phase == semi_phase || phase == anti_phase) return abi.left_groups();
    if (phase == 1 || phase == existence_count_phase) return 1;
    if (phase == 2 || phase == existence_scatter_phase) return (abi.expected + lanes - 1) / lanes;
    return 0;
}

SIMPLE_JOIN_FN bool present(const uint32_t *mask, uint32_t row) {
    return (mask[row / 32] >> (row % 32)) & 1;
}

SIMPLE_JOIN_FN bool right_below(const uint32_t *words, layout abi, uint32_t sorted_index,
                                bool has_key, uint32_t key, bool upper) {
    const uint32_t row = words[abi.ranked + sorted_index];
    if (row >= abi.r) return false;
    const bool right_has_key = present(words + abi.r, row);
    if (right_has_key != has_key) return !right_has_key;
    if (!has_key) return upper;
    return upper ? words[row] <= key : words[row] < key;
}

SIMPLE_JOIN_FN uint32_t right_boundary(const uint32_t *words, layout abi, bool has_key,
                                       uint32_t key, bool upper, uint32_t low) {
    uint32_t high = abi.r;
    while (low < high) {
        const uint32_t middle = low + (high - low) / 2;
        if (right_below(words, abi, middle, has_key, key, upper)) {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    return low;
}

struct match_range {
    uint32_t first;
    uint32_t count;
};

SIMPLE_JOIN_FN match_range right_matches(const uint32_t *words, layout abi, uint32_t left_row) {
    const match_range no_match = (abi.flags & outer) != 0 ? match_range{invalid_row, 1} : match_range{0, 0};
    if (abi.r == 0) return no_match;
    const bool has_key = present(words + abi.left_mask, left_row);
    if (!has_key && (abi.flags & include_missing) == 0) return no_match;
    const uint32_t key = has_key ? words[abi.left_values + left_row] : 0;
    const uint32_t low = right_boundary(words, abi, has_key, key, false, 0);
    const uint32_t high = right_boundary(words, abi, has_key, key, true, low);
    return high == low && (abi.flags & outer) != 0 ? no_match : match_range{low, high - low};
}

SIMPLE_JOIN_FN bool right_exists(const uint32_t *words, layout abi, uint32_t left_row) {
    if (abi.r == 0) return false;
    const bool has_key = present(words + abi.left_mask, left_row);
    if (!has_key && (abi.flags & include_missing) == 0) return false;
    const uint32_t key = has_key ? words[abi.left_values + left_row] : 0;
    const uint32_t low = right_boundary(words, abi, has_key, key, false, 0);
    return low < abi.r && right_below(words, abi, low, has_key, key, true);
}

// The first base is zero for any valid nonempty range. Equal bases mark
// zero-count entries, so choose the last base that does not exceed the rank.
SIMPLE_JOIN_FN uint32_t owner_of(const uint32_t *offsets, uint32_t size, uint32_t rank) {
    uint32_t low = 0, high = size;
    while (low + 1 < high) {
        const uint32_t middle = low + (high - low) / 2;
        if (offsets[middle] <= rank) {
            low = middle;
        } else {
            high = middle;
        }
    }
    return low;
}

struct joined_pair {
    uint32_t left;
    uint32_t right;
};

SIMPLE_JOIN_FN joined_pair order_pair(layout abi, uint32_t probe, uint32_t build) {
    return (abi.flags & mirror) != 0 ? joined_pair{build, probe} : joined_pair{probe, build};
}

struct probe_position {
    uint32_t row;
    uint32_t suffix;
};

SIMPLE_JOIN_FN probe_position probe_at(const uint32_t *words, layout abi, uint32_t rank) {
    const uint32_t group = owner_of(words + abi.group_base, abi.left_groups(), rank);
    const uint32_t group_rank = rank - words[abi.group_base + group];
    const uint32_t left_start = group * lanes;
    const uint32_t left_count = min_word(lanes, abi.l - left_start);
    const uint32_t row = owner_of(words + abi.local_base + left_start, left_count, group_rank) + left_start;
    const uint32_t suffix = group_rank - words[abi.local_base + row];
    return {row, suffix};
}

SIMPLE_JOIN_FN joined_pair pair_at(const uint32_t *words, layout abi, uint32_t rank) {
    const auto probe = probe_at(words, abi, rank);
    const uint32_t first = words[abi.first + probe.row];
    if (first == invalid_row && probe.suffix == 0 && (abi.flags & outer) != 0) {
        return order_pair(abi, probe.row, invalid_row);
    }
    if (first >= abi.r || probe.suffix >= abi.r - first) return {invalid_row, invalid_row};
    const uint32_t right = words[abi.ranked + first + probe.suffix];
    if (right >= abi.r) return {invalid_row, invalid_row};
    return order_pair(abi, probe.row, right);
}

SIMPLE_JOIN_FN uint32_t full_right_at(const uint32_t *words, layout abi, uint32_t rank) {
    layout suffix = abi;
    suffix.l = abi.r;
    suffix.local_base = abi.marks();
    return probe_at(words, suffix, rank).row;
}

} // namespace simple_cuda_inner_join_u32

#undef SIMPLE_JOIN_FN
