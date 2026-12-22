#ifndef SIMPLEOS_HEAP_COLLECT_H
#define SIMPLEOS_HEAP_COLLECT_H

/* Frees heap blocks that nothing refers to any more. STOPGAP: compiled Simple
 * code on this kernel releases neither texts nor structs. The repair is the
 * compiler releasing them by ownership; this does not replace the
 * reference-counted memory model that was decided for that.
 *
 * Conservative and non-moving. Eight bytes are taken for a reference if they can
 * be one, so a wrong guess keeps memory and never frees it. Roots are read at
 * every byte, because the compiler packs module variables without regard to
 * alignment; reached blocks at every aligned 8-byte word. Recognised forms, for an address
 * anywhere in a block or one past its end:
 *   raw address                       (rt_alloc structs, C pointers)
 *   address with a tag in bits 0..2   (heap values: tag 1)
 *   either of those, times 8          (ENCODE_INT of an address)
 * NOT recognised: an address split over two words, stored in 32 bits, XORed, at
 * an unaligned place inside a block, or known only to a device. Pin such blocks.
 *
 * Use of the header of a LIVE block: free_next holds the owner for the heap
 * report and is left alone; free_previous, NULL after every allocation, holds
 * the state below. Nothing here allocates. The caller serializes access and
 * masks interrupts. */
#include "simpleos_reclaim_heap.h"

#define SIMPLEOS_COLLECT_PIN  ((SimpleosHeapBlock *)(uintptr_t)1) /* never freed, always scanned */
#define SIMPLEOS_COLLECT_END  ((SimpleosHeapBlock *)(uintptr_t)2) /* reached, last in the work list */
#define SIMPLEOS_COLLECT_HELD ((SimpleosHeapBlock *)(uintptr_t)3) /* pattern mode: judged dead, filled */
#define SIMPLEOS_COLLECT_PATTERN 0xDBu

/* Side tables for a heap of `bytes`: one bit per 16 bytes for block starts,
 * and per 4 KiB page the start (in 16-byte units, plus one) of the last block
 * that begins before the page. */
#define SIMPLEOS_COLLECT_BITS_WORDS(bytes) ((bytes) / 1024 + 1)
#define SIMPLEOS_COLLECT_PAGES(bytes) ((bytes) / 4096 + 1)

typedef struct { const void *from, *to; } SimpleosCollectSpan;

typedef enum {
    SIMPLEOS_COLLECT_OK = 0,
    SIMPLEOS_COLLECT_UNARMED,
    SIMPLEOS_COLLECT_DAMAGED,  /* a header does not add up: nothing was freed */
    SIMPLEOS_COLLECT_NO_ROOTS, /* a root range is empty or reversed: nothing was freed */
} SimpleosCollectStatus;

/* Pattern mode: a word that names a block it should not name. */
#define SIMPLEOS_COLLECT_FINDS 64
typedef struct {
    const unsigned char *word;
    uint64_t value; /* now: the sweep changes the allocator's own words */
    const SimpleosHeapBlock *target;
    int unaligned;
} SimpleosCollectFind;

typedef struct {
    SimpleosReclaimHeap *heap;
    uint64_t *starts;       /* SIMPLEOS_COLLECT_BITS_WORDS(capacity) */
    uint32_t *pages;        /* SIMPLEOS_COLLECT_PAGES(capacity) */
    int armed, pattern;
    SimpleosHeapBlock *work;
    const void *page_bitmap; /* pages of the page allocator to read as roots, or NULL */
    uint64_t page_first, page_end, pages_read;
    /* results of the last run */
    uint64_t freed_bytes, freed_blocks, kept_bytes, kept_blocks;
    uint64_t held_written;  /* dead blocks somebody wrote to: a missed reference */
    uint64_t held_reached;  /* dead blocks a word now points to: suspicious */
    /* Pattern mode: unaligned words in blocks that look like a reference to a
     * block judged dead, and those of them that name the start of one. Chance
     * makes some of both in text and number tables. */
    uint64_t unaligned, unaligned_start;
    uint64_t held_from_stack; /* those of held_reached named by `stack`: left-over slots */
    const void *held_word;    /* a place outside `stack` that names one */
    void *held_example_owner;
    SimpleosCollectSpan stack; /* set by the caller, for held_from_stack */
    const unsigned char *reading;
    SimpleosCollectFind finds[SIMPLEOS_COLLECT_FINDS]; /* the first ones of a run */
    uint32_t find_count;
    int audit;
} SimpleosCollector;

static inline size_t simpleos_collect_at(const SimpleosReclaimHeap *h, const SimpleosHeapBlock *b)
{
    return (size_t)((const unsigned char *)b - h->storage);
}

static inline int simpleos_collect_is_live(const SimpleosHeapBlock *b)
{
    return (b->span_flags & SIMPLEOS_HEAP_LIVE) != 0;
}

/* Checks every header and builds the side tables. 0: the heap is damaged. */
static inline int simpleos_collect_index(SimpleosCollector *c)
{
    SimpleosReclaimHeap *h = c->heap;
    if (h->used > h->capacity || (h->used & 15)) return 0;
    for (size_t i = 0; i < SIMPLEOS_COLLECT_BITS_WORDS(h->used); i++) c->starts[i] = 0;
    SimpleosHeapBlock *before = NULL;
    size_t at = 0, page = 0;
    while (at < h->used) {
        SimpleosHeapBlock *b = (SimpleosHeapBlock *)(h->storage + at);
        size_t span = simpleos_reclaim_span(b);
        if (span < sizeof(*b) + 16 || span > h->used - at || (b->span_flags & 14) ||
            b->previous != before) return 0;
        for (; page * 4096 <= at; page++)
            c->pages[page] = before ? (uint32_t)(simpleos_collect_at(h, before) / 16) + 1 : 0;
        c->starts[at / 1024] |= (uint64_t)1 << (at / 16 % 64);
        before = b;
        at += span;
    }
    for (; page <= h->used / 4096; page++)
        c->pages[page] = before ? (uint32_t)(simpleos_collect_at(h, before) / 16) + 1 : 0;
    return h->last == before;
}

/* The block that holds heap offset `at` (at < used). Needs the index. */
static inline SimpleosHeapBlock *simpleos_collect_find(const SimpleosCollector *c, size_t at)
{
    size_t unit = at / 16, word = unit / 64, first = at / 4096 * 4;
    uint64_t bits = c->starts[word] & (~(uint64_t)0 >> (63 - unit % 64));
    for (;;) {
        if (bits) {
            size_t start = word * 64 + 63 - (size_t)__builtin_clzll(bits);
            return (SimpleosHeapBlock *)(c->heap->storage + start * 16);
        }
        if (word == first) break;
        bits = c->starts[--word];
    }
    uint32_t start = c->pages[at / 4096];
    return start ? (SimpleosHeapBlock *)(c->heap->storage + (size_t)(start - 1) * 16) : NULL;
}

static inline void simpleos_collect_note(SimpleosCollector *c, const SimpleosHeapBlock *b, int unaligned)
{
    if (c->find_count == SIMPLEOS_COLLECT_FINDS) return;
    SimpleosCollectFind *f = &c->finds[c->find_count++];
    f->word = c->reading;
    __builtin_memcpy(&f->value, c->reading, 8);
    f->target = b;
    f->unaligned = unaligned;
}

static inline void simpleos_collect_reach(SimpleosCollector *c, SimpleosHeapBlock *b)
{
    if (!b || !simpleos_collect_is_live(b)) return;
    if (c->audit) {
        if (b->free_previous) return;
        uint64_t w, start = (uint64_t)(uintptr_t)(b + 1);
        __builtin_memcpy(&w, c->reading, 8);
        c->unaligned++;
        if ((w & ~(uint64_t)7) != start && w != start << 3) return;
        c->unaligned_start++;
        simpleos_collect_note(c, b, 1);
        return; /* not kept: pattern mode must judge as the plain mode does */
    }
    if (b->free_previous == SIMPLEOS_COLLECT_HELD) {
        c->held_reached++;
        simpleos_collect_note(c, b, 0);
        c->held_example_owner = b->free_next;
        if (c->reading >= (const unsigned char *)c->stack.from &&
            c->reading < (const unsigned char *)c->stack.to) c->held_from_stack++;
        else c->held_word = c->reading;
        return;
    }
    if (b->free_previous) return; /* pinned or reached already */
    b->free_previous = c->work;
    c->work = b;
}

static inline void simpleos_collect_address(SimpleosCollector *c, size_t at)
{
    SimpleosHeapBlock *b = simpleos_collect_find(c, at);
    if (!b) return;
    simpleos_collect_reach(c, b);
    /* Inside a header can only be one past the end of the block before. */
    if (at - simpleos_collect_at(c->heap, b) < sizeof(*b)) simpleos_collect_reach(c, b->previous);
}

static inline void simpleos_collect_word(SimpleosCollector *c, uint64_t w)
{
    uint64_t base = (uint64_t)(uintptr_t)c->heap->storage, used = c->heap->used;
    if (w - base < used) simpleos_collect_address(c, (size_t)(w - base));
    else if (w - base < used + 8 && c->heap->last) simpleos_collect_reach(c, c->heap->last);
    else if ((w & 7) == 0) {
        w >>= 3;
        if (w - base < used) simpleos_collect_address(c, (size_t)(w - base));
        else if (w - base < used + 8 && c->heap->last) simpleos_collect_reach(c, c->heap->last);
    }
}

/* Whole 8-byte words from `p`, which need not be aligned. */
static inline void simpleos_collect_words(SimpleosCollector *c, const unsigned char *p,
                                          size_t words)
{
    const unsigned char *end = p + words * 8;
    while (p < end) {
#if defined(__x86_64__)
        /* Boot files are compiled without optimisation, and most words are
         * pixels and text: pass over them here. Rotating right by 3 divides a
         * multiple of 8 and turns every other word into a huge number. */
        uint64_t base = (uint64_t)(uintptr_t)c->heap->storage, limit = c->heap->used + 8, w, t;
        __asm__("1: movq (%[p]), %[w]\n\t"
                "movq %[w], %[t]\n\t"
                "subq %[base], %[t]\n\t"
                "cmpq %[limit], %[t]\n\t"
                "jb 2f\n\t"
                "rorq $3, %[w]\n\t"
                "subq %[base], %[w]\n\t"
                "cmpq %[limit], %[w]\n\t"
                "jb 2f\n\t"
                "addq $8, %[p]\n\t"
                "cmpq %[end], %[p]\n\t"
                "jb 1b\n\t"
                "2:"
                : [p] "+r"(p), [w] "=&r"(w), [t] "=&r"(t)
                : [base] "r"(base), [limit] "r"(limit), [end] "r"(end)
                : "cc", "memory");
        if (p >= end) break;
#endif
        uint64_t word;
        __builtin_memcpy(&word, p, 8);
        c->reading = p;
        simpleos_collect_word(c, word);
        p += 8;
    }
}

static inline void simpleos_collect_block(SimpleosCollector *c, const SimpleosHeapBlock *b)
{
    simpleos_collect_words(c, (const unsigned char *)(b + 1),
                           (simpleos_reclaim_span(b) - sizeof(*b)) / 8);
}

static inline void simpleos_collect_mark(SimpleosCollector *c)
{
    while (c->work != SIMPLEOS_COLLECT_END) {
        SimpleosHeapBlock *b = c->work;
        c->work = b->free_previous;
        b->free_previous = SIMPLEOS_COLLECT_END; /* reached and scanned */
        simpleos_collect_block(c, b);
    }
}

/* Is it true that blocks hold references at aligned places only? Reads every
 * kept block at the seven other offsets as well and counts what it finds. */
static inline void simpleos_collect_audit(SimpleosCollector *c, SimpleosHeapBlock *first)
{
    c->audit = 1;
    for (SimpleosHeapBlock *b = first; b; b = simpleos_reclaim_next(c->heap, b)) {
        if (!simpleos_collect_is_live(b) || !b->free_previous ||
            b->free_previous == SIMPLEOS_COLLECT_HELD) continue;
        size_t bytes = simpleos_reclaim_span(b) - sizeof(*b);
        for (size_t shift = 1; shift < 8; shift++)
            simpleos_collect_words(c, (const unsigned char *)(b + 1) + shift, (bytes - shift) / 8);
    }
    c->audit = 0;
}

static inline void simpleos_collect_root(SimpleosCollector *c, SimpleosCollectSpan span)
{
    const unsigned char *from = span.from;
    size_t bytes = (size_t)((const unsigned char *)span.to - from);
    for (size_t shift = 0; shift < 8 && shift + 8 <= bytes; shift++)
        simpleos_collect_words(c, from + shift, (bytes - shift) / 8);
}

/* The page allocator hands out identity-mapped pages: page tables, device rings,
 * memory of processes. Every page marked in its bitmap is a root, so nothing has
 * to be assumed about what they hold. */
static inline void simpleos_collect_pages(SimpleosCollector *c)
{
    const unsigned char *bitmap = c->page_bitmap;
    for (uint64_t page = c->page_first; page < c->page_end; page++) {
        if (bitmap[page / 8] == 0) { page |= 7; continue; }
        if (!(bitmap[page / 8] >> (page % 8) & 1)) continue;
        const unsigned char *at = (const unsigned char *)(uintptr_t)(page * 4096);
        simpleos_collect_root(c, (SimpleosCollectSpan){at, at + 4096});
        c->pages_read++;
    }
}

/* Never free this block. `payload` must be the address the allocator returned,
 * not the aligned start of a device buffer inside it. */
static inline void simpleos_collect_pin(SimpleosReclaimHeap *h, void *payload)
{
    if (payload && (unsigned char *)payload >= h->storage &&
        (unsigned char *)payload < h->storage + h->used)
        ((SimpleosHeapBlock *)payload - 1)->free_previous = SIMPLEOS_COLLECT_PIN;
}

/* From here on newly made blocks may be freed; everything live now is pinned. */
static inline SimpleosCollectStatus simpleos_collect_arm(SimpleosCollector *c)
{
    if (!simpleos_collect_index(c)) return SIMPLEOS_COLLECT_DAMAGED;
    for (SimpleosHeapBlock *b = c->heap->used ? (SimpleosHeapBlock *)c->heap->storage : NULL; b;
         b = simpleos_reclaim_next(c->heap, b))
        if (simpleos_collect_is_live(b)) b->free_previous = SIMPLEOS_COLLECT_PIN;
    c->armed = 1;
    return SIMPLEOS_COLLECT_OK;
}

static inline int simpleos_collect_pattern_whole(const SimpleosHeapBlock *b)
{
    const uint64_t *p = (const uint64_t *)(b + 1);
    const uint64_t *end = (const uint64_t *)((const unsigned char *)b + simpleos_reclaim_span(b));
    for (; p < end; p++) if (*p != 0x0101010101010101ULL * SIMPLEOS_COLLECT_PATTERN) return 0;
    return 1;
}

/* One full collection. `release` frees a payload (the kernel's free keeps its
 * own counters). In pattern mode a dead block is filled and stays allocated
 * until the next collection, which checks that nobody wrote to it. */
static inline SimpleosCollectStatus simpleos_collect_run(SimpleosCollector *c,
    const SimpleosCollectSpan *roots, unsigned count, void (*release)(void *))
{
    c->freed_bytes = c->freed_blocks = c->kept_bytes = c->kept_blocks = 0;
    c->held_written = c->held_reached = c->unaligned = c->unaligned_start = c->pages_read = 0;
    c->held_from_stack = 0;
    c->held_word = NULL;
    c->find_count = 0;
    c->held_example_owner = NULL;
    if (!c->armed) return SIMPLEOS_COLLECT_UNARMED;
    if (!count) return SIMPLEOS_COLLECT_NO_ROOTS;
    for (unsigned i = 0; i < count; i++)
        if (!roots[i].from || (uintptr_t)roots[i].from >= (uintptr_t)roots[i].to)
            return SIMPLEOS_COLLECT_NO_ROOTS;
    if (!simpleos_collect_index(c)) return SIMPLEOS_COLLECT_DAMAGED;
    SimpleosReclaimHeap *h = c->heap;
    if (!h->used) return SIMPLEOS_COLLECT_OK;
    SimpleosHeapBlock *first = (SimpleosHeapBlock *)h->storage;

    c->work = SIMPLEOS_COLLECT_END;
    for (unsigned i = 0; i < count; i++) simpleos_collect_root(c, roots[i]);
    for (SimpleosHeapBlock *b = first; b; b = simpleos_reclaim_next(h, b))
        if (simpleos_collect_is_live(b) && b->free_previous == SIMPLEOS_COLLECT_PIN)
            simpleos_collect_block(c, b);
    if (c->page_bitmap) simpleos_collect_pages(c);
    simpleos_collect_mark(c);
    if (c->pattern) simpleos_collect_audit(c, first);

    for (SimpleosHeapBlock *b = first; b;) {
        size_t span = simpleos_reclaim_span(b);
        if (!simpleos_collect_is_live(b)) { b = simpleos_reclaim_next(h, b); continue; }
        if (b->free_previous && b->free_previous != SIMPLEOS_COLLECT_HELD) {
            if (b->free_previous != SIMPLEOS_COLLECT_PIN) b->free_previous = NULL;
            c->kept_bytes += span;
            c->kept_blocks++;
            b = simpleos_reclaim_next(h, b);
            continue;
        }
        if (c->pattern && !b->free_previous) {
            __builtin_memset(b + 1, SIMPLEOS_COLLECT_PATTERN, span - sizeof(*b));
            b->free_previous = SIMPLEOS_COLLECT_HELD;
            b = simpleos_reclaim_next(h, b);
            continue;
        }
        if (b->free_previous == SIMPLEOS_COLLECT_HELD && !simpleos_collect_pattern_whole(b)) {
            c->held_written++;
            c->held_example_owner = b->free_next;
        }
        c->freed_bytes += span;
        c->freed_blocks++;
        b->free_previous = NULL;
        /* Freeing merges with free neighbours and may trim the end. */
        SimpleosHeapBlock *merged =
            b->previous && !simpleos_collect_is_live(b->previous) ? b->previous : b;
        release(b + 1);
        b = simpleos_collect_at(h, merged) < h->used ? simpleos_reclaim_next(h, merged) : NULL;
    }
    return SIMPLEOS_COLLECT_OK;
}

#endif
