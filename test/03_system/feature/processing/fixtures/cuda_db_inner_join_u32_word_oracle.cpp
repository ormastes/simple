#include "cuda_db_inner_join_u32_word_state.h"

#include <algorithm>
#include <cassert>
#include <cstdio>
#include <numeric>
#include <random>
#include <vector>

namespace {

using namespace simple_cuda_inner_join_u32;

constexpr uint32_t canary = 0xf0ad9a2bu;

struct row {
    uint32_t key;
    bool has_key;
};

layout descriptor(uint32_t l, uint32_t r, uint32_t flags, uint32_t expected) {
    const uint32_t run_a = r + (r + 31) / 32;
    const uint32_t run_b = run_a + r;
    uint32_t ranked = run_a;
    for (uint32_t width = lanes; width < r; width <<= 1) ranked = ranked == run_a ? run_b : run_a;
    const uint32_t values = run_b + r;
    const uint32_t mask = values + l;
    const uint32_t first = mask + (l + 31) / 32;
    const uint32_t local = first + l;
    const uint32_t groups = local + l;
    const uint32_t header = groups + (l + lanes - 1) / lanes;
    return {l, r, flags, ranked, values, mask, first,
            local, groups, header, header + 1, expected};
}

std::vector<joined_pair> reference(const std::vector<row> &left, const std::vector<row> &right,
                                   uint32_t flags) {
    std::vector<joined_pair> result;
    for (uint32_t l = 0; l < left.size(); ++l) {
        const auto before = result.size();
        for (uint32_t r = 0; r < right.size(); ++r) {
            const bool present_match = left[l].has_key && right[r].has_key && left[l].key == right[r].key;
            const bool missing_match = (flags & include_missing) && !left[l].has_key && !right[r].has_key;
            if (present_match || missing_match) {
                result.push_back((flags & mirror) ? joined_pair{r, l} : joined_pair{l, r});
            }
        }
        if (result.size() == before && (flags & outer)) {
            result.push_back((flags & mirror) ? joined_pair{invalid_row, l} : joined_pair{l, invalid_row});
        }
    }
    return result;
}

std::vector<joined_pair> reference_existence(const std::vector<row> &probe, const std::vector<row> &build,
                                             bool missing, bool anti) {
    std::vector<joined_pair> result;
    for (uint32_t i = 0; i < probe.size(); ++i) {
        const auto source = probe[i];
        const bool found = std::any_of(build.begin(), build.end(), [=](row candidate) {
            if (source.has_key && candidate.has_key) return source.key == candidate.key;
            return missing && !source.has_key && !candidate.has_key;
        });
        if (found != anti) result.push_back({i, invalid_row});
    }
    return result;
}

void write_column(uint32_t *values, uint32_t *mask, const std::vector<row> &rows) {
    std::fill_n(mask, (rows.size() + 31) / 32, 0);
    for (uint32_t i = 0; i < rows.size(); ++i) {
        values[i] = rows[i].key;
        if (rows[i].has_key) mask[i / 32] |= 1u << (i % 32);
    }
}

void run(const std::vector<row> &left, const std::vector<row> &right, uint32_t flags,
         bool wrong_count = false, uint32_t match_phase = 0) {
    const bool existence = match_phase != 0;
    const bool anti = match_phase == anti_phase;
    const auto expected = existence ? reference_existence(left, right, flags & include_missing, anti)
                                    : reference(left, right, flags);
    const uint32_t capacity = static_cast<uint32_t>(expected.size()) + static_cast<uint32_t>(wrong_count);
    const layout abi = descriptor(left.size(), right.size(), flags, capacity);
    if (left.empty() || (!existence && right.empty() && !(flags & outer)) || capacity > max_pairs) {
        assert(!valid_layout(abi, match_phase));
        return;
    }
    assert(valid_layout(abi, match_phase));
    assert(phase_groups(abi, match_phase) == (left.size() + 127) / 128);
    assert(phase_groups(abi, existence ? existence_count_phase : 1) == 1);
    assert(phase_groups(abi, existence ? existence_scatter_phase : 2) == (capacity + 127) / 128);
    assert(phase_groups(abi, 7) == 0);
    std::vector<uint32_t> guarded(2 + abi.pairs + 2 * abi.expected, canary);
    uint32_t *words = guarded.data() + 1;
    write_column(words, words + abi.r, right);
    write_column(words + abi.left_values, words + abi.left_mask, left);
    uint32_t *ranked = words + abi.ranked;
    std::iota(ranked, ranked + abi.r, 0);
    std::stable_sort(ranked, ranked + abi.r, [&](uint32_t a, uint32_t b) {
        if (right[a].has_key != right[b].has_key) return !right[a].has_key;
        return right[a].has_key && right[a].key < right[b].key;
    });
    const std::vector<uint32_t> original(words, words + abi.first);

    for (uint32_t group = 0; group < abi.left_groups(); ++group) {
        uint32_t sum = 0;
        const uint32_t begin = group * lanes;
        for (uint32_t row = begin; row < min_word(begin + lanes, abi.l); ++row) {
            words[abi.local_base + row] = sum;
            if (existence) {
                sum += right_exists(words, abi, row) != anti;
            } else {
                const auto matches = right_matches(words, abi, row);
                words[abi.first + row] = matches.first;
                sum += matches.count;
            }
        }
        words[abi.group_base + group] = sum;
    }
    uint32_t total = 0;
    for (uint32_t group = 0; group < abi.left_groups(); ++group) {
        const auto count = words[abi.group_base + group];
        words[abi.group_base + group] = total;
        total += count;
    }
    words[abi.header] = total;
    assert(total == expected.size());
    if (words[abi.header] == abi.expected) {
        for (uint32_t index = abi.expected; index > 0; --index) {
            const uint32_t ordinal = index - 1;
            const auto pair = existence ? joined_pair{probe_at(words, abi, ordinal).row, invalid_row}
                                        : pair_at(words, abi, ordinal);
            words[abi.pairs + ordinal * 2] = pair.left;
            words[abi.pairs + ordinal * 2 + 1] = pair.right;
        }
    }
    if (existence) {
        assert(std::all_of(words + abi.first, words + abi.local_base,
                           [](uint32_t word) { return word == canary; }));
    }
    for (uint32_t index = 0; index < abi.expected; ++index) {
        assert(words[abi.pairs + index * 2] == (wrong_count ? canary : expected[index].left));
        assert(words[abi.pairs + index * 2 + 1] == (wrong_count ? canary : expected[index].right));
    }
    assert(std::equal(original.begin(), original.end(), words));
    assert(guarded.front() == canary && guarded.back() == canary);
}

layout full_descriptor(uint32_t l, uint32_t r, uint32_t flags, uint32_t expected) {
    const auto base = descriptor(l, l == 0 ? 0 : r, flags, expected);
    const uint32_t group = base.local_base + l + r;
    const uint32_t groups = (std::max(l, r) + lanes - 1) / lanes;
    return {l, r, flags, base.ranked, base.left_values, base.left_mask, base.first,
            base.local_base, group, group + groups + 1, group + groups + 2, expected};
}

void run_full(const std::vector<row> &left, const std::vector<row> &right, uint32_t flags,
              bool bad_prefix = false, bool bad_total = false) {
    auto expected = reference(left, right, flags | outer);
    const uint32_t prefix_count = expected.size();
    std::vector<bool> matched(right.size(), false);
    for (const auto pair : expected) {
        if (pair.right < matched.size()) matched[pair.right] = true;
    }
    for (uint32_t r = 0; r < right.size(); ++r) {
        if (!matched[r]) expected.push_back({invalid_row, r});
    }
    const uint32_t total = static_cast<uint32_t>(expected.size()) + static_cast<uint32_t>(bad_total);
    auto abi = full_descriptor(left.size(), right.size(), flags, total);
    if ((left.empty() && right.empty()) || total > max_pairs) {
        assert(!valid_full_layout(abi, full_right_count_phase));
        return;
    }
    const uint32_t requested_prefix = prefix_count + static_cast<uint32_t>(bad_prefix);
    auto prefix_abi = abi;
    prefix_abi.expected = requested_prefix;
    assert(valid_full_layout(prefix_abi, full_left_match_phase));
    assert(valid_full_layout(prefix_abi, full_left_count_phase));
    assert(valid_full_layout(abi, full_right_count_phase));
    assert(full_phase_groups(abi, full_left_match_phase, 0) == (std::max(left.size(), right.size()) + 127) / 128);
    assert(full_phase_groups(abi, full_right_match_phase, 0) == (right.size() + 127) / 128);
    assert(full_phase_groups(abi, full_right_scatter_phase, total - requested_prefix) ==
           (total - requested_prefix + 127) / 128);

    std::vector<uint32_t> guarded(2 + abi.pairs + 2 * abi.expected, canary);
    uint32_t *words = guarded.data() + 1;
    if (!left.empty() && !right.empty()) {
        write_column(words, words + abi.r, right);
        uint32_t *ranked = words + abi.ranked;
        std::iota(ranked, ranked + abi.r, 0);
        std::stable_sort(ranked, ranked + abi.r, [&](uint32_t a, uint32_t b) {
            if (right[a].has_key != right[b].has_key) return !right[a].has_key;
            return right[a].has_key && right[a].key < right[b].key;
        });
    }
    write_column(words + abi.left_values, words + abi.left_mask, left);
    const std::vector<uint32_t> input(words, words + abi.first);

    // Phase 7 clears every original-right mark, including right-only groups.
    std::fill_n(words + abi.marks(), abi.r, 0u);
    const uint32_t private_prefix = abi.header - 1;
    words[private_prefix] = words[abi.header] = invalid_row;
    auto left_layout = abi;
    left_layout.flags |= outer;
    for (uint32_t group = 0; group < abi.left_groups(); ++group) {
        uint32_t count = 0;
        const uint32_t start = group * lanes;
        for (uint32_t row = start; row < min_word(start + lanes, abi.l); ++row) {
            const auto match = right_matches(words, left_layout, row);
            words[abi.first + row] = match.first;
            words[abi.local_base + row] = count;
            count += match.count;
        }
        words[abi.group_base + group] = count;
    }

    // Phase 8 records the observed prefix, independent of the requested count.
    uint32_t prefix = 0;
    for (uint32_t group = 0; group < abi.left_groups(); ++group) {
        const uint32_t count = words[abi.group_base + group];
        words[abi.group_base + group] = prefix;
        prefix += count;
    }
    words[private_prefix] = prefix;
    words[abi.header] = prefix == requested_prefix ? 0 : invalid_row;
    assert(prefix == prefix_count);
    if (words[abi.header] == 0) {
        // Phase 9 may encounter several matches referring to one original row.
        for (uint32_t index = prefix; index > 0; --index) {
            const auto pair = pair_at(words, left_layout, index - 1);
            words[abi.pairs + (index - 1) * 2] = pair.left;
            words[abi.pairs + (index - 1) * 2 + 1] = pair.right;
            if (pair.right < abi.r) words[abi.marks() + pair.right] = 1;
        }
        // Phase 10 builds local suffix offsets in the reused mark array.
        for (uint32_t group = 0; group < abi.right_groups(); ++group) {
            uint32_t count = 0;
            const uint32_t begin = group * lanes;
            for (uint32_t row = begin; row < min_word(begin + lanes, abi.r); ++row) {
                const uint32_t keep = words[abi.marks() + row] == 0;
                words[abi.marks() + row] = count;
                count += keep;
            }
            words[abi.group_base + group] = count;
        }
        uint32_t suffix = 0;
        for (uint32_t group = 0; group < abi.right_groups(); ++group) {
            const uint32_t count = words[abi.group_base + group];
            words[abi.group_base + group] = suffix;
            suffix += count;
        }
        words[abi.header] = prefix + suffix;
        assert(words[abi.header] == expected.size());
        // Phase 12 is gated by both the accepted prefix and combined count.
        if (words[abi.header] == abi.expected) {
            for (uint32_t index = 0; index < suffix; ++index) {
                words[abi.pairs + (prefix + index) * 2] = invalid_row;
                words[abi.pairs + (prefix + index) * 2 + 1] = full_right_at(words, abi, index);
            }
        }
    }
    if (bad_prefix) assert(words[abi.header] == invalid_row);

    for (uint32_t i = 0; i < total; ++i) {
        if (bad_prefix || (bad_total && i >= prefix_count)) {
            assert(words[abi.pairs + i * 2] == canary && words[abi.pairs + i * 2 + 1] == canary);
        } else {
            assert(words[abi.pairs + i * 2] == expected[i].left);
            assert(words[abi.pairs + i * 2 + 1] == expected[i].right);
        }
    }
    assert(std::equal(input.begin(), input.end(), words));
    assert(guarded.front() == canary && guarded.back() == canary);
}

} // namespace

int main() {
    using namespace simple_cuda_inner_join_u32;
    assert(!valid_layout(descriptor(4097, 1, false, 0)));
    assert(!valid_layout(descriptor(1, 4097, false, 0)));
    assert(!valid_layout(descriptor(1, 1, false, 2)));
    auto overlap = descriptor(129, 257, true, 0);
    overlap.group_base -= 1;
    assert(!valid_layout(overlap));
    for (uint32_t flags : {2u, 3u, 8u, 15u, UINT32_MAX}) {
        assert(!valid_layout(descriptor(1, 1, flags, 1)));
    }
    assert(!valid_layout(descriptor(3, 0, outer, 2)));
    assert(!valid_layout(descriptor(3, 0, outer | mirror, 4)));
    assert(!valid_layout(descriptor(3, 1, outer, 4)));
    auto bad_empty_prefix = descriptor(3, 0, outer, 3);
    bad_empty_prefix.ranked = 1;
    assert(!valid_layout(bad_empty_prefix));
    auto bad_empty_base = descriptor(3, 0, outer, 3);
    bad_empty_base.left_values = 1;
    assert(!valid_layout(bad_empty_base));
    for (uint32_t phase : {semi_phase, anti_phase, existence_count_phase, existence_scatter_phase}) {
        assert(!valid_layout(descriptor(1, 1, outer, 1), phase));
        assert(!valid_layout(descriptor(1, 2, 0, 2), phase));
    }
    assert(!valid_layout(descriptor(3, 0, 0, 1), semi_phase));
    assert(!valid_layout(descriptor(3, 0, 1, 2), anti_phase));
    assert(!valid_layout(descriptor(1, 1, 0, 1), 7));
    assert(!valid_full_layout(full_descriptor(1, 1, outer, 1), full_left_count_phase));
    assert(!valid_full_layout(full_descriptor(1, 1, 0, 0), full_left_count_phase));
    assert(!valid_full_layout(full_descriptor(0, 4097, 0, 4097), full_right_count_phase));
    auto bad_full_prefix = full_descriptor(0, 17, 0, 17);
    bad_full_prefix.ranked = 1;
    assert(!valid_full_layout(bad_full_prefix, full_right_count_phase));
    auto bad_full_marks = full_descriptor(129, 17, 0, 130);
    bad_full_marks.group_base -= 1;
    assert(!valid_full_layout(bad_full_marks, full_right_count_phase));

    run({}, {{0, true}}, false);
    run({{0, true}}, {}, false);
    run({{7, false}, {UINT32_MAX, true}, {UINT32_MAX, true}, {1, false}},
        {{UINT32_MAX, true}, {63, false}, {0, true}, {UINT32_MAX, true}, {1, false}}, true);
    run({{0, true}, {1, true}}, {{0, true}, {2, true}}, false, true);
    run(std::vector<row>(128, {UINT32_MAX, true}), std::vector<row>(128, {UINT32_MAX, true}), true);
    run(std::vector<row>(129, {UINT32_MAX, true}), std::vector<row>(128, {UINT32_MAX, true}), true);
    run(std::vector<row>(4096, {1, true}), std::vector<row>(4096, {2, true}), false);
    std::vector<row> striped(4096, {42, true});
    for (uint32_t index : {128, 129, 254, 256, 1023, 1024, 4095}) striped[index].key = 111;
    std::vector<row> skewed_right(4096, {300, true});
    for (uint32_t index : {1, 32, 127, 128, 129, 255, 256, 4094}) skewed_right[index].key = 111;
    run(striped, skewed_right, false);
    for (uint32_t flags : {0u, include_missing}) {
        run_full({}, {}, flags);
        run_full(std::vector<row>(4096, {UINT32_MAX, false}), {}, flags);
        run_full({}, std::vector<row>(4096, {UINT32_MAX, false}), flags);
        run_full(std::vector<row>(4096, {1, true}), std::vector<row>(4096, {2, true}), flags);
        run_full(striped, skewed_right, flags);
        run_full(std::vector<row>(128, {UINT32_MAX, true}), std::vector<row>(128, {UINT32_MAX, true}), flags);
        run_full(std::vector<row>(129, {UINT32_MAX, true}), std::vector<row>(128, {UINT32_MAX, true}), flags);
        run_full({{0, true}, {1, true}}, {{0, true}, {2, true}}, flags, true);
        run_full({{0, true}, {1, true}}, {{0, true}, {2, true}}, flags, false, true);
        run_full({{UINT32_MAX, true}, {77, false}, {3, true}, {UINT32_MAX, true}},
                 {{99, false}, {4, true}, {UINT32_MAX, true}, {UINT32_MAX, true}, {5, true}}, flags);
    }
    for (uint32_t flags : {outer, outer | include_missing, outer | mirror, outer | mirror | include_missing}) {
        run({}, {{0, true}}, flags);
        run({{UINT32_MAX, true}, {67, false}, {0, true}}, {}, flags);
        run({{0, true}, {UINT32_MAX, false}, {UINT32_MAX, true}, {0, false}},
            {{UINT32_MAX, true}, {83, false}, {UINT32_MAX, true}, {0, false}}, flags);
        run(striped, skewed_right, flags);
        run(std::vector<row>(4096, {UINT32_MAX, false}), {}, flags);
        run(std::vector<row>(128, {UINT32_MAX, true}), std::vector<row>(128, {UINT32_MAX, true}), flags);
        run(std::vector<row>(129, {UINT32_MAX, true}), std::vector<row>(128, {UINT32_MAX, true}), flags);
        run({{0, true}, {1, true}}, {{0, true}, {2, true}}, flags, true);
    }
    for (uint32_t phase : {semi_phase, anti_phase}) {
        for (uint32_t flags : {0u, include_missing}) {
            run({}, {{4, true}}, flags, false, phase);
            run(std::vector<row>(4096, {UINT32_MAX, false}), {}, flags, false, phase);
            run(std::vector<row>(4096, {UINT32_MAX, true}), std::vector<row>(4096, {UINT32_MAX, true}),
                flags, false, phase);
            run(std::vector<row>(4096, {1, true}), std::vector<row>(4096, {9, true}), flags, false, phase);
            run(striped, skewed_right, flags, false, phase);
            run({{UINT32_MAX, true}, {9, false}, {23, true}},
                {{1, false}, {UINT32_MAX, true}, {UINT32_MAX, true}}, flags, false, phase);
            run({{0, true}, {1, true}}, {{0, true}, {2, true}}, flags, true, phase);
        }
    }

    std::mt19937 random(81173);
    for (uint32_t count : {1u, 31u, 32u, 33u, 127u, 128u, 129u, 256u, 257u, 513u}) {
        std::vector<row> left, right;
        for (uint32_t i = 0; i < count; ++i) {
            left.push_back({static_cast<uint32_t>(random() % 37), random() % 19 != 0});
            right.push_back({static_cast<uint32_t>(random() % 37), random() % 23 != 0});
        }
        for (uint32_t flags : {0u, include_missing, outer, outer | include_missing,
                               outer | mirror, outer | mirror | include_missing}) {
            run(left, right, flags);
        }
        for (uint32_t flags : {0u, include_missing}) {
            run(left, right, flags, false, semi_phase);
            run(left, right, flags, false, anti_phase);
            run_full(left, right, flags);
        }
    }
    std::puts("PASS CUDA optional-U32 counted, existence and Full join search and scatter against stable pair oracle");
}
