/* The hash of the tables that are keyed by the address of an object.
 *
 * Objects made one after the other are neighbours in memory and are used
 * together. The kilobyte an object lies in is scattered, its place in there is
 * kept, so neighbours share cache lines here too. A hash that scatters every
 * object costs a cache miss per object and table: 44 % of a rendered web page.
 *
 * The price is longer runs in the tables, all of them linearly probed. Measured
 * up to 70 % load with blocks of 24 B, of 48 B and of mixed size, inserts and
 * hits are 10 to 60 % faster and misses take 0.5 to 1.15 times as long. Keeping
 * a whole page together clusters too much: a miss takes three times as long.
 * Only for tables whose lookups go on to an empty slot: a run can pass 1000. */
#ifndef SIMPLE_RT_POINTER_HASH_PRIVATE_H
#define SIMPLE_RT_POINTER_HASH_PRIVATE_H

#include <stdint.h>

static inline uint64_t rt_pointer_hash(uintptr_t p) {
    uint64_t x = (uint64_t)p >> 10;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    return x + (((uint64_t)p >> 4) & 63);
}

#endif
