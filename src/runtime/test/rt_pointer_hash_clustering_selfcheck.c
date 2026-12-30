#ifdef NDEBUG
#undef NDEBUG
#endif
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "../rt_pointer_hash_private.h"

typedef struct {
    uintptr_t ptr;
    size_t bytes;
} Slot;

static const uintptr_t TOMB = 1;

static void check_contiguous_16b_no_clustering(void) {
    /* 178,257 contiguous 16-byte addresses at 68.0% load of 262,144 slots + tombstones. */
    const size_t SMALL_CAP = 1u << 18;
    const size_t M = 178257;

    Slot *slots = (Slot *)calloc(SMALL_CAP, sizeof(Slot));
    assert(slots != NULL);
    const size_t mask = SMALL_CAP - 1;
    const uintptr_t base = sizeof(uintptr_t) >= 8
        ? (uintptr_t)0x100000000ULL
        : (uintptr_t)0x10000000u;

    uint64_t total_probes = 0;
    uint64_t max_probe = 0;
    for (size_t i = 0; i < M; i++) {
        uintptr_t p = base + i * 16u;
        size_t idx = (size_t)rt_pointer_hash(p) & mask;
        uint64_t pr = 1;
        while (slots[idx].ptr != 0) {
            idx = (idx + 1) & mask;
            pr++;
        }
        slots[idx] = (Slot){p, 16};
        total_probes += pr;
        if (pr > max_probe) max_probe = pr;
    }

    /* Erase half to leave tombstones, then look up the live half. */
    for (size_t i = 0; i < M; i += 2) {
        uintptr_t p = base + i * 16u;
        size_t idx = (size_t)rt_pointer_hash(p) & mask;
        while (slots[idx].ptr != 0 && slots[idx].ptr != p) {
            idx = (idx + 1) & mask;
        }
        assert(slots[idx].ptr == p);
        slots[idx].ptr = TOMB;
    }

    uint64_t lookup_probes = 0;
    uint64_t lookup_max = 0;
    size_t live = 0;
    for (size_t i = 1; i < M; i += 2) {
        uintptr_t p = base + i * 16u;
        size_t idx = (size_t)rt_pointer_hash(p) & mask;
        uint64_t pr = 1;
        while (slots[idx].ptr != 0 && slots[idx].ptr != p) {
            idx = (idx + 1) & mask;
            pr++;
        }
        assert(slots[idx].ptr == p);
        lookup_probes += pr;
        if (pr > lookup_max) lookup_max = pr;
        live++;
    }

    double avg_ins = (double)total_probes / (double)M;
    double avg_lkp = (double)lookup_probes / (double)live;
    printf("rt_pointer_hash_clustering_selfcheck: avg_ins=%.2f max_ins=%llu avg_lkp=%.2f max_lkp=%llu\n",
           avg_ins, (unsigned long long)max_probe, avg_lkp, (unsigned long long)lookup_max);
    assert(avg_ins < 4.0);
    assert(avg_lkp < 4.0);
    assert(max_probe < 128);
    assert(lookup_max < 128);
    free(slots);
}

int main(void) {
    check_contiguous_16b_no_clustering();
    return 0;
}
