/* Full-avalanche pointer hash for linearly probed address-keyed runtime tables.
 *
 * Commit 242744184ce tried grouping objects of the same 1 KiB block together via
 * ((p >> 10) * mul ^ >> 33) + ((p >> 4) & 63). That kept 64 consecutive 16-byte
 * allocations (e.g. compiler MIR/opt LocalId/MirOperand structs) in 64 adjacent
 * slots, causing primary-clustering avalanches at 60-70% load with tombstones:
 *   A16_2M  (2M malloc(16), erase half, reinsert, erase all):
 *     current: 384.6 ms, avg_probe=62.24, max_probe=6128
 *     murmur3: 176.8 ms, avg_probe= 1.95, max_probe= 134
 *   B16_50k (50k malloc(16), insert, lookup, erase):
 *     current:   8.8 ms, avg_probe=58.17, max_probe=1345
 *     murmur3:   1.9 ms, avg_probe= 1.57, max_probe=  89
 * Full Murmur3 avalanche keeps linear probing O(1) across 16B, 48B, and mixed
 * allocation sizes and avoids multi-thousand-slot tombstone runs. */
#ifndef SIMPLE_RT_POINTER_HASH_PRIVATE_H
#define SIMPLE_RT_POINTER_HASH_PRIVATE_H

#include <stdint.h>

static inline uint64_t rt_pointer_hash(uintptr_t p) {
    uint64_t x = (uint64_t)p;
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    return x;
}

#endif
