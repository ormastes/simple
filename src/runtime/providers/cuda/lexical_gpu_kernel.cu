/* CUDA warp-per-32-byte-block lexical candidate classifier (Wave 8).
 *
 * Each 32-thread warp scans one 32-byte block inside a single file from a
 * concatenated multi-file source buffer `[total_bytes]` with file range table
 * `[file_starts, file_lengths]` and prefix block table `[file_block_prefix]`.
 *
 * File boundaries never leak lexical state, and unused tail lanes in a file's
 * final partial block (`lane >= valid_bytes`) are strictly masked to 0.
 *
 * Produces all 9 exact `LexicalCandidateMasksV1` 32-bit bitmasks matching
 * `src/lib/nogc_async_mut/structural/parse/lexical_candidate_resolution_v1.spl`
 * plus `byte_count`, `structural_count` (`__popc`), and `file_idx`.
 */

#include <stdint.h>

extern "C" __global__ void lexical_scan_blocks_v1(
    const uint8_t* __restrict__ source_bytes,
    const uint32_t* __restrict__ file_starts,
    const uint32_t* __restrict__ file_lengths,
    const uint32_t* __restrict__ file_block_prefix,
    uint32_t file_count,
    uint32_t total_blocks,
    uint32_t* __restrict__ out_blocks
) {
    uint32_t tid = threadIdx.x;
    uint32_t lane = tid & 31u;
    uint32_t warp_in_cta = tid >> 5u;
    uint32_t warps_per_cta = blockDim.x >> 5u;
    uint32_t warp_id = blockIdx.x * warps_per_cta + warp_in_cta;

    if (warp_id >= total_blocks || file_count == 0u) {
        return;
    }

    uint32_t file_idx = 0u;
    uint32_t global_byte_base = 0u;
    uint32_t valid_bytes = 0u;

    if (lane == 0u) {
        uint32_t lo = 0u;
        uint32_t hi = file_count;
        while (lo + 1u < hi) {
            uint32_t mid = lo + ((hi - lo) >> 1u);
            if (file_block_prefix[mid] <= warp_id) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        file_idx = lo;
        uint32_t local_block = warp_id - file_block_prefix[file_idx];
        uint32_t rel_offset = local_block << 5u;
        uint32_t flen = file_lengths[file_idx];
        global_byte_base = file_starts[file_idx] + rel_offset;
        uint32_t rem = (rel_offset < flen) ? (flen - rel_offset) : 0u;
        valid_bytes = (rem >= 32u) ? 32u : rem;
    }

    file_idx = __shfl_sync(0xFFFFFFFFu, file_idx, 0);
    global_byte_base = __shfl_sync(0xFFFFFFFFu, global_byte_base, 0);
    valid_bytes = __shfl_sync(0xFFFFFFFFu, valid_bytes, 0);

    bool active = (lane < valid_bytes);
    uint8_t b = active ? source_bytes[global_byte_base + lane] : 0u;

    uint32_t m_single_quote = __ballot_sync(0xFFFFFFFFu, active && b == 0x27u);
    uint32_t m_double_quote = __ballot_sync(0xFFFFFFFFu, active && b == 0x22u);
    uint32_t m_backslash    = __ballot_sync(0xFFFFFFFFu, active && b == 0x5Cu);
    uint32_t m_hash         = __ballot_sync(0xFFFFFFFFu, active && b == 0x23u);
    uint32_t m_newline      = __ballot_sync(0xFFFFFFFFu, active && b == 0x0Au);
    uint32_t m_slash        = __ballot_sync(0xFFFFFFFFu, active && b == 0x2Fu);
    uint32_t m_star         = __ballot_sync(0xFFFFFFFFu, active && b == 0x2Au);
    uint32_t m_braces       = __ballot_sync(0xFFFFFFFFu, active && (b == 0x7Bu || b == 0x7Du));
    uint32_t m_structural   = __ballot_sync(
        0xFFFFFFFFu,
        active && (b == 40u || b == 41u || b == 91u || b == 93u ||
                   b == 123u || b == 125u || b == 44u || b == 58u));

    if (lane == 0u) {
        uint4* dst4 = reinterpret_cast<uint4*>(out_blocks + ((size_t)warp_id * 12u));
        dst4[0] = make_uint4(valid_bytes, m_single_quote, m_double_quote, m_backslash);
        dst4[1] = make_uint4(m_hash, m_newline, m_slash, m_star);
        dst4[2] = make_uint4(m_braces, m_structural, (uint32_t)__popc(m_structural), file_idx);
    }
}
