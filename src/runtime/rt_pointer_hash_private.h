/* The hash of the linearly probed tables that are keyed by an object's address.
 *
 * It depends on how close malloc hands out small blocks, because dense blocks
 * kept side by side in the table pile up into long runs:
 *
 * 64-bit glibc, at least 32 bytes apart: neighbours in memory are used
 * together, so the 16 slots of a 256-byte window stay together and share cache
 * lines. Scattering each object made a scope end four times as slow. The
 * product spaces the windows of one heap evenly, so they do not pile up as at
 * random places; its next bits (XOR) keep blocks 256 bytes apart off one slot.
 * The multiplier was searched for that, at 68 % load of 2^10 to 2^20 slots
 * (the golden ratio is far worse). Each 64 MiB (a thread's heap) gets an offset
 * of its own: with the product alone two heaps can fall on the same windows.
 *
 * Elsewhere blocks can be 16 bytes apart (macOS): several such heaps make any
 * window cost 14 probes and more, so each object is scattered.
 *
 * rt_pointer_hash_clustering_selfcheck.c holds these properties. Only for
 * tables whose lookups go on to an empty slot: a run can pass 100. */
#ifndef SIMPLE_RT_POINTER_HASH_PRIVATE_H
#define SIMPLE_RT_POINTER_HASH_PRIVATE_H

#include <stdint.h>
#include <stdlib.h> /* __GLIBC__ */

#if defined(__GLIBC__) && UINTPTR_MAX > 0xffffffffu
#define RT_POINTER_HASH_KEEPS_WINDOWS 1
#else
#define RT_POINTER_HASH_KEEPS_WINDOWS 0
#endif

static inline uint64_t rt_pointer_hash(uintptr_t p) {
    uint64_t x = (uint64_t)p;
#if RT_POINTER_HASH_KEEPS_WINDOWS
    const uint64_t heap = ((x >> 26) * 0xff51afd7ed558ccdULL) >> 40;
    const uint64_t window = (x >> 8) * 0x967385eb77e3e4b5ULL;
    return (((window >> 32) + heap) << 4) + (((x >> 4) ^ (window >> 28)) & 15);
#else
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    return x;
#endif
}

#endif
