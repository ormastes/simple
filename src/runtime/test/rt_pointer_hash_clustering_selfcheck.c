/* The properties of rt_pointer_hash, for tables of 2^10 to 2^20 slots at 68 %
 * load: short probe runs at every distance between blocks and with several
 * heaps, and, where windows are kept (64-bit glibc), neighbours that share
 * cache lines. There a hash that scatters every object fails the last one;
 * one that places dense windows at random fails the first two. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "../rt_pointer_hash_private.h"

#define TOMB ((uintptr_t)1)

static int failures = 0;

static size_t heaps = 1;

static uintptr_t block(size_t i, size_t stride) {
    if (stride != 0) {
        /* heaps start at multiples of 64 MiB, like the ones of glibc's threads */
        const uintptr_t base = sizeof(uintptr_t) >= 8
            ? (uintptr_t)0xaaaad1230000ULL : (uintptr_t)0x10000000u;
        const uintptr_t h = (uintptr_t)(i % heaps);
        return base + ((h * h * 5 + h) << 26) + i / heaps * stride;
    }
    /* no distance: scattered addresses, distinct because the step is odd */
    return (uintptr_t)(((uint64_t)(i + 1) * 0xd1342543de82ef95ULL) >> 20 << 4);
}

static uint64_t find(const uintptr_t* slots, size_t mask, uintptr_t p, size_t* at) {
    size_t i = (size_t)rt_pointer_hash(p) & mask;
    uint64_t probes = 1;
    while (slots[i] != 0 && slots[i] != p) {
        i = (i + 1) & mask;
        probes++;
    }
    *at = i;
    return probes;
}

static void check_probes(unsigned bits, size_t stride) {
    const size_t cap = (size_t)1 << bits;
    const size_t mask = cap - 1;
    const size_t n = cap / 100 * 68;
    const uint64_t max_run = heaps == 1 && RT_POINTER_HASH_KEEPS_WINDOWS && stride != 0 ? 128 : 512;
    const double max_avg = !RT_POINTER_HASH_KEEPS_WINDOWS ? 8.0 : heaps == 1 ? 3.0 : 20.0;
    uintptr_t* slots = (uintptr_t*)calloc(cap, sizeof(uintptr_t));
    if (!slots) { failures++; return; }

    uint64_t ins = 0, lkp = 0, longest = 0;
    size_t at = 0, live = 0;
    for (size_t i = 0; i < n; i++) {
        const uint64_t probes = find(slots, mask, block(i, stride), &at);
        slots[at] = block(i, stride);
        ins += probes;
        if (probes > longest) longest = probes;
    }
    /* Erase half to leave tombstones, then look up the live half. */
    for (size_t i = 0; i < n; i += 2) {
        find(slots, mask, block(i, stride), &at);
        slots[at] = TOMB;
    }
    for (size_t i = 1; i < n; i += 2, live++) {
        const uint64_t probes = find(slots, mask, block(i, stride), &at);
        if (slots[at] != block(i, stride)) failures++;
        lkp += probes;
        if (probes > longest) longest = probes;
    }
    free(slots);

    const double avg_ins = (double)ins / (double)n;
    const double avg_lkp = (double)lkp / (double)live;
    if (avg_ins > max_avg || avg_lkp > max_avg || longest > max_run) {
        printf("FAIL probes: 2^%u slots, distance %zu, %zu heap(s): insert %.2f, lookup %.2f, longest %llu\n",
            bits, stride, heaps, avg_ins, avg_lkp, (unsigned long long)longest);
        failures++;
    }
}

#if RT_POINTER_HASH_KEEPS_WINDOWS
/* Of blocks 32 bytes apart, two fit a line of four 16-byte entries. */
static void check_neighbours_share_lines(void) {
    const size_t mask = ((size_t)1 << 18) - 1;
    const size_t n = 100000;
    size_t shared = 0;
    for (size_t i = 1; i < n; i++) {
        const size_t a = (size_t)rt_pointer_hash(block(i - 1, 32)) & mask;
        const size_t b = (size_t)rt_pointer_hash(block(i, 32)) & mask;
        if (a / 4 == b / 4) shared++;
    }
    if (shared * 10 < n * 4) {
        printf("FAIL order: %zu of %zu neighbours 32 bytes apart share a cache line\n", shared, n);
        failures++;
    }
}
#endif

int main(void) {
    static const size_t strides[] = {16, 32, 48, 64, 80, 96, 128, 192, 256, 4096, 0};
    for (unsigned bits = 10; bits <= 20; bits++) {
        for (size_t s = 0; s < sizeof strides / sizeof strides[0]; s++) {
            /* 32-bit: stay inside the address space */
            if (sizeof(uintptr_t) < 8 && strides[s] == 4096 && bits > 18) continue;
            check_probes(bits, strides[s]);
        }
    }
#if UINTPTR_MAX > 0xffffffffu
    for (heaps = 2; heaps <= 32; heaps *= 4) {
        for (unsigned bits = 12; bits <= 20; bits++) check_probes(bits, 32);
    }
    heaps = 1;
#endif
#if RT_POINTER_HASH_KEEPS_WINDOWS
    check_neighbours_share_lines();
#endif
    printf("rt_pointer_hash_clustering_selfcheck: %s\n", failures ? "FAIL" : "PASS");
    return failures ? 1 : 0;
}
