/* rt_ptrmap.h -- per-block pointer maps for the transient promote/adopt walk.
 *
 * Problem (doc/08_tracking/bug/mir_unit_per_module_cost_scales_with_closure_2026-11-28.md,
 * round 4): the walk treats every tag-0/1 word of a raw block as a possible
 * block pointer.  An integer field whose bits equal a live block start is
 * followed, which over-retains scope-owned blocks and costs a graph walk.
 *
 * A code generator that knows a struct's declared field types allocates it
 * with rt_alloc_ptrmap(size, ptrmap).  Bit i of `ptrmap` set = word i may hold
 * a reference and is walked as before; bit i clear = word i is a declared
 * scalar and is never followed.  A block without a map ("unmapped") is walked
 * conservatively, word by word, exactly as before this header existed.
 *
 * The map lives in the registry entry of the block, in spare bits of the size
 * word, so it has the lifetime of the entry: it is created with the entry,
 * moves with it from the transient table to the persistent raw registry on
 * promotion, and dies with it on rt_free.  rt_realloc registers the new block
 * with a plain size, so a resized block is unmapped again.
 *
 *   bit 63      transient tables only: RT_*_TRANSIENT_RAW_OWNED_BIT
 *   bit 62      RT_PTRMAP_MAPPED_BIT
 *   bits 32-61  the map, one bit per 8-byte word (mapped entries only)
 *   bits 0-31   size in bytes (mapped entries); bits 0-61 when unmapped
 *
 * Only blocks of 1..RT_PTRMAP_MAX_WORDS whole words on a 64-bit size_t can be
 * mapped; anything else is registered unmapped.
 *
 * Honouring the map is switched by SIMPLE_TRANSIENT_PTRMAP (read once):
 *   unset / other  maps are recorded but the walk stays conservative
 *   "enforce"/"1"  scalar words of a mapped block are not followed
 *   "census"       conservative walk; every scalar word of a mapped block
 *                  that resolves to a live raw block is reported on stderr
 * The census exists because an i64 field may legitimately carry an rt_alloc
 * result or an extern handle; such a field must be found before enforcement
 * becomes the default.
 */
#ifndef SIMPLE_RT_PTRMAP_H
#define SIMPLE_RT_PTRMAP_H

#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define RT_PTRMAP_MAX_WORDS 30
#define RT_PTRMAP_ALL UINT64_MAX /* unmapped: every word is walked */

#define RT_PTRMAP_MODE_OFF 0
#define RT_PTRMAP_MODE_ENFORCE 1
#define RT_PTRMAP_MODE_CENSUS 2

#if SIZE_MAX > 0xFFFFFFFFu
#define RT_PTRMAP_SUPPORTED 1
#define RT_PTRMAP_OWNED_BIT ((uint64_t)1 << 63)
#define RT_PTRMAP_MAPPED_BIT ((uint64_t)1 << 62)
#define RT_PTRMAP_SHIFT 32
#define RT_PTRMAP_BITS_MASK (((uint64_t)1 << RT_PTRMAP_MAX_WORDS) - 1)
#define RT_PTRMAP_MAPPED_SIZE_MASK ((uint64_t)0xFFFFFFFFu)
#else
#define RT_PTRMAP_SUPPORTED 0
#endif

/* Size word for a new registry entry.  Returns plain `size` (unmapped) when
 * the block cannot carry a map or the map marks every word as a reference. */
static inline size_t rt_ptrmap_pack(size_t size, uint64_t ptrmap) {
#if RT_PTRMAP_SUPPORTED
    if (size == 0 || (size % 8) != 0) return size;
    size_t words = size / 8;
    if (words > RT_PTRMAP_MAX_WORDS) return size;
    uint64_t all = words == 64 ? UINT64_MAX : (((uint64_t)1 << words) - 1);
    uint64_t bits = ptrmap & all;
    if (bits == all) return size;
    return (size_t)((uint64_t)size | RT_PTRMAP_MAPPED_BIT | (bits << RT_PTRMAP_SHIFT));
#else
    (void)ptrmap;
    return size;
#endif
}

/* Byte size of the block; the owned bit and any map are stripped. */
static inline size_t rt_ptrmap_size(size_t stored) {
#if RT_PTRMAP_SUPPORTED
    uint64_t value = (uint64_t)stored & ~RT_PTRMAP_OWNED_BIT;
    if (value & RT_PTRMAP_MAPPED_BIT) return (size_t)(value & RT_PTRMAP_MAPPED_SIZE_MASK);
    return (size_t)value;
#else
    return stored & ~((size_t)1 << (sizeof(size_t) * CHAR_BIT - 1));
#endif
}

static inline int rt_ptrmap_is_mapped(size_t stored) {
#if RT_PTRMAP_SUPPORTED
    return ((uint64_t)stored & RT_PTRMAP_MAPPED_BIT) != 0;
#else
    (void)stored;
    return 0;
#endif
}

/* Recorded map: RT_PTRMAP_ALL for an unmapped entry. */
static inline uint64_t rt_ptrmap_bits(size_t stored) {
#if RT_PTRMAP_SUPPORTED
    if (!((uint64_t)stored & RT_PTRMAP_MAPPED_BIT)) return RT_PTRMAP_ALL;
    return ((uint64_t)stored >> RT_PTRMAP_SHIFT) & RT_PTRMAP_BITS_MASK;
#else
    (void)stored;
    return RT_PTRMAP_ALL;
#endif
}

/* 1 when word `index` of a block with map `bits` must be walked.  Words past
 * the map (never produced for a mapped block) are walked. */
static inline int rt_ptrmap_word_walked(uint64_t bits, size_t index) {
    if (bits == RT_PTRMAP_ALL || index >= RT_PTRMAP_MAX_WORDS) return 1;
    return (int)((bits >> index) & 1u);
}

/* -1 = not read yet.  One copy per translation unit; each reads the same
 * environment variable.  A plain lazily written int, the idiom of
 * rt_mem_harden_enabled (runtime_memory.c): concurrent first reads store the
 * same value.  spl_transient_ptrmap_mode_v1 (test hook) sets the copy of the
 * unit that defines it. */
static int rt_ptrmap_mode_cache = -1;

static inline int rt_ptrmap_mode(void) {
    int mode = rt_ptrmap_mode_cache;
    if (mode >= 0) return mode;
    const char* text = getenv("SIMPLE_TRANSIENT_PTRMAP");
    mode = RT_PTRMAP_MODE_OFF;
    if (text) {
        if (strcmp(text, "enforce") == 0 || strcmp(text, "1") == 0) {
            mode = RT_PTRMAP_MODE_ENFORCE;
        } else if (strcmp(text, "census") == 0) {
            mode = RT_PTRMAP_MODE_CENSUS;
        }
    }
    rt_ptrmap_mode_cache = mode;
    return mode;
}

/* Size word the walk may use: keeps the map only when maps are enforced. */
static inline size_t rt_ptrmap_walk_stored(size_t stored) {
    size_t size = rt_ptrmap_size(stored);
    if (rt_ptrmap_mode() != RT_PTRMAP_MODE_ENFORCE) return size;
    return rt_ptrmap_pack(size, rt_ptrmap_bits(stored));
}

#endif /* SIMPLE_RT_PTRMAP_H */
