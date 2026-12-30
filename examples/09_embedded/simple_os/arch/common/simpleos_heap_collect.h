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
 * masks interrupts.
 *
 * Two phases. simpleos_collect_begin marks in one piece, with nothing running in
 * between. simpleos_collect_sweep then frees in portions while the program goes
 * on; `cursor` is the next live block to judge, NULL when the sweep is over.
 * From arming on every allocation calls simpleos_collect_allocated afterwards,
 * every free and realloc simpleos_collect_leaving before: that keeps the bits.
 *
 * No length is believed unchecked. The mark compares each block it reaches with
 * the header behind it, the sweep each block it frees with both neighbours. The
 * first one that does not fit turns the collector off for good (`damaged`).
 * A bad header that nothing refers to is found by the sweep, when blocks before
 * it are already free. */
#include "simpleos_reclaim_heap.h"

#define SIMPLEOS_COLLECT_PIN  ((SimpleosHeapBlock *)(uintptr_t)1) /* never freed, always scanned */
#define SIMPLEOS_COLLECT_END  ((SimpleosHeapBlock *)(uintptr_t)2) /* reached, last in the work list */
#define SIMPLEOS_COLLECT_HELD ((SimpleosHeapBlock *)(uintptr_t)3) /* pattern mode: judged dead, filled */
#define SIMPLEOS_COLLECT_EXPIRED ((SimpleosHeapBlock *)(uintptr_t)4) /* held since the last mark: the sweep frees it */
#define SIMPLEOS_COLLECT_PATTERN 0xDBu

/* Side tables for a heap of `bytes`: one bit per 16 bytes, set where a live block
 * starts, and per 4 KiB page the start (in 16-byte units, plus one) of the last
 * live block that begins before the page. */
#define SIMPLEOS_COLLECT_BITS_WORDS(bytes) ((bytes) / 1024 + 1)
#define SIMPLEOS_COLLECT_PAGES(bytes) ((bytes) / 4096 + 1)

typedef struct { const void *from, *to; } SimpleosCollectSpan;

typedef enum {
    SIMPLEOS_COLLECT_OK = 0,
    SIMPLEOS_COLLECT_UNARMED,
    SIMPLEOS_COLLECT_DAMAGED,  /* a header does not add up: nothing is freed any more */
    SIMPLEOS_COLLECT_NO_ROOTS, /* a root range is empty or reversed: nothing was freed */
    SIMPLEOS_COLLECT_SWEEPING, /* the last sweep is not over: nothing was marked */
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
    uint64_t *starts;       /* SIMPLEOS_COLLECT_BITS_WORDS(capacity), kept by the hooks */
    uint32_t *pages;        /* SIMPLEOS_COLLECT_PAGES(capacity) */
    int armed, pattern;
    const SimpleosHeapBlock *damaged; /* the first header that did not add up: off for good */
    size_t pin_end;         /* no pinned block begins at this heap offset or behind it */
    uint64_t portion_ticks; /* of `clock`: a portion ends after this time; 0: no limit */
    SimpleosHeapBlock *work;
    SimpleosHeapBlock *cursor;
    const void *page_bitmap; /* pages of the page allocator to read as roots, or NULL */
    uint64_t page_first, page_end, pages_read;
    uint64_t (*clock)(void); /* or NULL: no times */
    uint64_t took[4];        /* of the last mark: headers, roots, blocks, pattern */
    /* results of the last mark */
    uint64_t pin_visits;               /* blocks looked at to find the pinned ones */
    uint64_t marked_bytes, held_bytes; /* reached or pinned; filled and still allocated */
    uint64_t stale_marks; /* marks an earlier sweep left behind: must stay 0 */
    /* results of its sweep so far */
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

/* The bits: one for the start of every live block. */
static inline int simpleos_collect_bit(const SimpleosCollector *c, size_t at)
{
    return (int)(c->starts[at / 1024] >> (at / 16 % 64) & 1);
}
static inline void simpleos_collect_set_bit(SimpleosCollector *c, const SimpleosHeapBlock *b, int live)
{
    size_t at = simpleos_collect_at(c->heap, b);
    uint64_t bit = (uint64_t)1 << (at / 16 % 64);
    if (live) c->starts[at / 1024] |= bit;
    else c->starts[at / 1024] &= ~bit;
}
/* The first live block at heap offset `at` or behind it. Reads no header, so a
 * damaged one cannot lead it astray. */
static inline SimpleosHeapBlock *simpleos_collect_next_live(const SimpleosCollector *c, size_t at)
{
    size_t word = at / 1024, end = (c->heap->used + 1023) / 1024;
    if (word >= end) return NULL;
    uint64_t bits = c->starts[word] & (~(uint64_t)0 << (at / 16 % 64));
    while (!bits) {
        if (++word >= end) return NULL;
        bits = c->starts[word];
    }
    return (SimpleosHeapBlock *)(c->heap->storage + word * 1024 + (size_t)__builtin_ctzll(bits) * 16);
}
static inline SimpleosHeapBlock *simpleos_collect_after(const SimpleosCollector *c, const SimpleosHeapBlock *b)
{
    return simpleos_collect_next_live(c, simpleos_collect_at(c->heap, b) + 16);
}
/* Live blocks may also carry SIMPLEOS_HEAP_OBJECT; free blocks carry no flags. */
static inline int simpleos_collect_agrees(const SimpleosCollector *c, const SimpleosHeapBlock *b)
{
    size_t flags = b->span_flags & SIMPLEOS_HEAP_FLAGS;
    if (simpleos_collect_bit(c, simpleos_collect_at(c->heap, b)))
        return (flags & ~SIMPLEOS_HEAP_OBJECT) == SIMPLEOS_HEAP_LIVE;
    return flags == 0;
}
/* Do the length of `b` and the header behind it fit together? Every length is
 * asked this before it is believed. */
static inline int simpleos_collect_sound(const SimpleosCollector *c, const SimpleosHeapBlock *b)
{
    const SimpleosReclaimHeap *h = c->heap;
    size_t at = simpleos_collect_at(h, b), span = simpleos_reclaim_span(b);
    if (!simpleos_collect_agrees(c, b) || span < sizeof(*b) + 16 || span > h->used - at) return 0;
    if (at + span == h->used) return h->last == b;
    const SimpleosHeapBlock *next = (const SimpleosHeapBlock *)(h->storage + at + span);
    return next->previous == b && simpleos_collect_agrees(c, next);
}
/* The same for all that a free of `b` reads: it may merge with both neighbours. */
static inline int simpleos_collect_may_free(const SimpleosCollector *c, const SimpleosHeapBlock *b)
{
    const SimpleosReclaimHeap *h = c->heap;
    size_t at = simpleos_collect_at(h, b), span = simpleos_reclaim_span(b);
    if (!simpleos_collect_sound(c, b)) return 0;
    if (at + span < h->used) {
        const SimpleosHeapBlock *next = (const SimpleosHeapBlock *)(h->storage + at + span);
        if (!simpleos_collect_is_live(next) && !simpleos_collect_sound(c, next)) return 0;
    }
    if (at == 0) return b->previous == NULL;
    uint64_t before = (uint64_t)(uintptr_t)b->previous - (uint64_t)(uintptr_t)h->storage;
    if (before >= at || at - before < sizeof(*b) + 16 || (before & 15)) return 0;
    return simpleos_reclaim_span(b->previous) == at - before && simpleos_collect_agrees(c, b->previous);
}
/* A header does not add up. Nothing is freed from here on, for good: the mark
 * may have missed a reference, and a free could merge with anything. */
static inline void simpleos_collect_damage(SimpleosCollector *c, const SimpleosHeapBlock *b)
{
    if (!c->damaged) c->damaged = b;
    c->armed = 0;
    c->cursor = NULL;
    c->work = SIMPLEOS_COLLECT_END;
}
/* Walks all headers: is the heap whole, and do the bits name exactly its live
 * blocks? For arming, pattern mode and tests; a plain mark does not do this. */
static inline int simpleos_collect_walk(SimpleosCollector *c, int build)
{
    SimpleosReclaimHeap *h = c->heap;
    if (h->used > h->capacity || (h->used & 15)) return 0;
    SimpleosHeapBlock *before = NULL;
    size_t live = 0;
    for (size_t at = 0; at < h->used;) {
        SimpleosHeapBlock *b = (SimpleosHeapBlock *)(h->storage + at);
        size_t span = simpleos_reclaim_span(b);
        size_t allowed = simpleos_collect_is_live(b) ? (SIMPLEOS_HEAP_LIVE | SIMPLEOS_HEAP_OBJECT) : 0;
        if (span < sizeof(*b) + 16 || span > h->used - at || ((b->span_flags & SIMPLEOS_HEAP_FLAGS) & ~allowed) ||
            b->previous != before) return 0;
        if (build && simpleos_collect_is_live(b)) c->starts[at / 1024] |= (uint64_t)1 << (at / 16 % 64);
        if (!simpleos_collect_agrees(c, b)) return 0;
        live += simpleos_collect_is_live(b);
        before = b;
        at += span;
    }
    for (size_t i = 0; i < SIMPLEOS_COLLECT_BITS_WORDS(h->capacity); i++)
        for (uint64_t bits = c->starts[i]; bits; bits &= bits - 1) live--;
    return h->last == before && live == 0;
}
static inline int simpleos_collect_verify(SimpleosCollector *c) { return simpleos_collect_walk(c, 0); }
/* The page table for one mark, from the bits alone. */
static inline void simpleos_collect_index_pages(SimpleosCollector *c)
{
    uint32_t last = 0;
    for (size_t page = 0; page <= c->heap->used / 4096; page++) {
        c->pages[page] = last;
        for (size_t i = page * 4 + 4; i-- > page * 4;)
            if (i < SIMPLEOS_COLLECT_BITS_WORDS(c->heap->capacity) && c->starts[i]) {
                last = (uint32_t)(i * 64 + 64 - (size_t)__builtin_clzll(c->starts[i]));
                break;
            }
    }
}
/* The last live block that begins at heap offset `at` (< used) or before it. It
 * may end before `at`. Needs the page table. */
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
    if (c->damaged) return;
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
    if (!simpleos_collect_sound(c, b)) { simpleos_collect_damage(c, b); return; }
    b->free_previous = c->work;
    c->work = b;
}

/* `at` lies behind the start of `b`: inside, or one past the end, which may be
 * the header of the next block. Anything further is free space. */
static inline void simpleos_collect_reach_from(SimpleosCollector *c, SimpleosHeapBlock *b, size_t at)
{
    if (!b) return;
    if (at - simpleos_collect_at(c->heap, b) < simpleos_reclaim_span(b) + sizeof(*b))
        simpleos_collect_reach(c, b);
    else if (!c->damaged && !simpleos_collect_sound(c, b))
        simpleos_collect_damage(c, b); /* too short, perhaps: it may hold `at` after all */
}
static inline void simpleos_collect_address(SimpleosCollector *c, size_t at)
{
    SimpleosHeapBlock *b = simpleos_collect_find(c, at < c->heap->used ? at : c->heap->used - 1);
    simpleos_collect_reach_from(c, b, at);
    /* Inside a header can only be one past the end of the block before. */
    if (b && b != (SimpleosHeapBlock *)c->heap->storage && at - simpleos_collect_at(c->heap, b) < sizeof(*b))
        simpleos_collect_reach_from(c, simpleos_collect_find(c, simpleos_collect_at(c->heap, b) - 1), at);
}
static inline void simpleos_collect_word(SimpleosCollector *c, uint64_t w)
{
    uint64_t base = (uint64_t)(uintptr_t)c->heap->storage, limit = c->heap->used + 8;
    if (c->heap->used == 0) return;
    if (w - base < limit) simpleos_collect_address(c, (size_t)(w - base));
    else if ((w & 7) == 0 && (w >> 3) - base < limit) simpleos_collect_address(c, (size_t)((w >> 3) - base));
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
        c->marked_bytes += simpleos_reclaim_span(b);
        simpleos_collect_block(c, b);
    }
}

/* Is it true that blocks hold references at aligned places only? Reads every
 * kept block at the seven other offsets as well and counts what it finds. */
static inline void simpleos_collect_audit(SimpleosCollector *c, SimpleosHeapBlock *first)
{
    c->audit = 1;
    for (SimpleosHeapBlock *b = first; b; b = simpleos_collect_after(c, b)) {
        if (!b->free_previous || b->free_previous == SIMPLEOS_COLLECT_HELD) continue;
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
static inline void simpleos_collect_pin(SimpleosCollector *c, void *payload)
{
    SimpleosReclaimHeap *h = c->heap;
    if (!payload || (unsigned char *)payload < h->storage ||
        (unsigned char *)payload >= h->storage + h->used) return;
    SimpleosHeapBlock *b = (SimpleosHeapBlock *)payload - 1;
    b->free_previous = SIMPLEOS_COLLECT_PIN;
    if (simpleos_collect_at(h, b) >= c->pin_end) c->pin_end = simpleos_collect_at(h, b) + 1;
}
/* From here on newly made blocks may be freed; everything live now is pinned. */
static inline SimpleosCollectStatus simpleos_collect_arm(SimpleosCollector *c)
{
    for (size_t i = 0; i < SIMPLEOS_COLLECT_BITS_WORDS(c->heap->capacity); i++) c->starts[i] = 0;
    if (!simpleos_collect_walk(c, 1)) return SIMPLEOS_COLLECT_DAMAGED;
    for (SimpleosHeapBlock *b = simpleos_collect_next_live(c, 0); b; b = simpleos_collect_after(c, b))
        b->free_previous = SIMPLEOS_COLLECT_PIN;
    c->pin_end = c->heap->used;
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

static inline uint64_t simpleos_collect_time(SimpleosCollector *c, unsigned phase, uint64_t since)
{
    uint64_t now = c->clock ? c->clock() : 0;
    if (phase < 4) c->took[phase] = now - since;
    return now;
}

/* Judges everything that is live now and frees nothing. In pattern mode a dead
 * block is filled here, so that a use of it shows even before the sweep gets
 * there, and stays allocated until the sweep after the next mark. */
static inline SimpleosCollectStatus simpleos_collect_begin(SimpleosCollector *c,
    const SimpleosCollectSpan *roots, unsigned count)
{
    if (c->damaged) return SIMPLEOS_COLLECT_DAMAGED;
    if (!c->armed) return SIMPLEOS_COLLECT_UNARMED;
    if (c->cursor) return SIMPLEOS_COLLECT_SWEEPING;
    c->freed_bytes = c->freed_blocks = c->kept_bytes = c->kept_blocks = 0;
    c->marked_bytes = c->held_bytes = c->stale_marks = 0;
    c->held_written = c->held_reached = c->unaligned = c->unaligned_start = c->pages_read = 0;
    c->held_from_stack = 0;
    c->held_word = NULL;
    c->find_count = 0;
    c->held_example_owner = NULL;
    if (!count) return SIMPLEOS_COLLECT_NO_ROOTS;
    for (unsigned i = 0; i < count; i++)
        if (!roots[i].from || (uintptr_t)roots[i].from >= (uintptr_t)roots[i].to)
            return SIMPLEOS_COLLECT_NO_ROOTS;
    uint64_t since = simpleos_collect_time(c, 4, 0);
    SimpleosReclaimHeap *h = c->heap;
    if (c->pattern && !simpleos_collect_verify(c)) {
        simpleos_collect_damage(c, (SimpleosHeapBlock *)h->storage);
        return SIMPLEOS_COLLECT_DAMAGED;
    }
    simpleos_collect_index_pages(c);
    since = simpleos_collect_time(c, 0, since);
    if (!h->used) return SIMPLEOS_COLLECT_OK;
    SimpleosHeapBlock *first = simpleos_collect_next_live(c, 0);

    if (c->pattern)
        for (SimpleosHeapBlock *b = first; b; b = simpleos_collect_after(c, b))
            if (b->free_previous && b->free_previous != SIMPLEOS_COLLECT_PIN &&
                b->free_previous != SIMPLEOS_COLLECT_HELD) {
                c->stale_marks++;
                b->free_previous = NULL; /* or its contents would not be read */
            }
    c->work = SIMPLEOS_COLLECT_END;
    for (unsigned i = 0; i < count; i++) simpleos_collect_root(c, roots[i]);
    if (c->page_bitmap) simpleos_collect_pages(c);
    since = simpleos_collect_time(c, 1, since);
    c->pin_visits = 0;
    for (SimpleosHeapBlock *b = first; b && !c->damaged && simpleos_collect_at(h, b) < c->pin_end;
         b = simpleos_collect_after(c, b)) {
        c->pin_visits++;
        if (b->free_previous != SIMPLEOS_COLLECT_PIN) continue;
        if (!simpleos_collect_sound(c, b)) { simpleos_collect_damage(c, b); break; }
        c->marked_bytes += simpleos_reclaim_span(b);
        simpleos_collect_block(c, b);
    }
    simpleos_collect_mark(c);
    if (c->damaged) return SIMPLEOS_COLLECT_DAMAGED;
    since = simpleos_collect_time(c, 2, since);
    if (c->pattern) {
        simpleos_collect_audit(c, first);
        for (SimpleosHeapBlock *b = first; b; b = simpleos_collect_after(c, b)) {
            if (b->free_previous == SIMPLEOS_COLLECT_HELD) b->free_previous = SIMPLEOS_COLLECT_EXPIRED;
            else if (!b->free_previous) { /* its length: verified above */
                size_t span = simpleos_reclaim_span(b);
                __builtin_memset(b + 1, SIMPLEOS_COLLECT_PATTERN, span - sizeof(*b));
                b->free_previous = SIMPLEOS_COLLECT_HELD;
                c->held_bytes += span;
            }
        }
    }
    simpleos_collect_time(c, 3, since);
    c->cursor = first;
    return SIMPLEOS_COLLECT_OK;
}

/* A block the program keeps: the next mark must find it without a mark. */
static inline void simpleos_collect_keep(SimpleosCollector *c, SimpleosHeapBlock *b)
{
    if (b->free_previous != SIMPLEOS_COLLECT_PIN && b->free_previous != SIMPLEOS_COLLECT_HELD)
        b->free_previous = NULL;
    c->kept_bytes += simpleos_reclaim_span(b);
    c->kept_blocks++;
}

/* Judges up to `blocks` live blocks and stops early when `portion_ticks` have
 * passed. `release` frees a payload (the kernel's free keeps its own counters).
 * 1: the sweep is over. */
static inline int simpleos_collect_sweep(SimpleosCollector *c, size_t blocks, void (*release)(void *))
{
    uint64_t begin = c->clock && c->portion_ticks ? c->clock() : 0;
    for (size_t n = 1; c->cursor && blocks; blocks--, n++) {
        SimpleosHeapBlock *b = c->cursor;
        /* Before the release: that may merge the header of `b` away. */
        SimpleosHeapBlock *next = simpleos_collect_after(c, b);
        if (b->free_previous == SIMPLEOS_COLLECT_HELD) {
            /* stays until the next mark */
        } else if (b->free_previous && b->free_previous != SIMPLEOS_COLLECT_EXPIRED) {
            simpleos_collect_keep(c, b);
        } else {
            /* Nothing refers to `b`, so the mark never looked at its header. */
            if (!simpleos_collect_may_free(c, b)) { simpleos_collect_damage(c, b); return 1; }
            if (b->free_previous && !simpleos_collect_pattern_whole(b)) {
                c->held_written++;
                c->held_example_owner = b->free_next;
            }
            c->freed_bytes += simpleos_reclaim_span(b);
            c->freed_blocks++;
            b->free_previous = NULL;
            simpleos_collect_set_bit(c, b, 0);
            release(b + 1);
        }
        c->cursor = next;
        if (begin && n % 64 == 0 && c->clock() - begin >= c->portion_ticks) break;
    }
    return c->cursor == NULL;
}
/* After every malloc and realloc. A new block behind the cursor would look dead
 * to the sweep. */
static inline void simpleos_collect_allocated(SimpleosCollector *c, void *payload)
{
    SimpleosHeapBlock *b = (SimpleosHeapBlock *)payload - 1;
    if (!c->armed || !payload) return;
    simpleos_collect_set_bit(c, b, 1);
    /* A realloc in place may have been judged already, or not yet. */
    if (b->free_previous != SIMPLEOS_COLLECT_PIN && b->free_previous != SIMPLEOS_COLLECT_HELD)
        b->free_previous = c->cursor && b >= c->cursor ? SIMPLEOS_COLLECT_END : NULL;
}
/* Before every free and realloc: the header may vanish, so the cursor must not
 * stay on it. */
static inline void simpleos_collect_leaving(SimpleosCollector *c, void *payload)
{
    SimpleosHeapBlock *b = (SimpleosHeapBlock *)payload - 1;
    if (!c->armed || !payload) return;
    if (b == c->cursor) {
        c->cursor = simpleos_collect_after(c, b);
        simpleos_collect_keep(c, b);
    }
    simpleos_collect_set_bit(c, b, 0);
}
/* One full collection in one piece. */
static inline SimpleosCollectStatus simpleos_collect_run(SimpleosCollector *c,
    const SimpleosCollectSpan *roots, unsigned count, void (*release)(void *))
{
    SimpleosCollectStatus status = simpleos_collect_begin(c, roots, count);
    if (status != SIMPLEOS_COLLECT_OK) return status;
    simpleos_collect_sweep(c, SIZE_MAX, release);
    return c->damaged ? SIMPLEOS_COLLECT_DAMAGED : SIMPLEOS_COLLECT_OK;
}

#endif
