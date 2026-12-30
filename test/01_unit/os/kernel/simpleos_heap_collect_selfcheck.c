/* Self-check of simpleos_heap_collect.h, run by
 * scripts/check/check-simpleos-reclaim-heap.shs. */
#include <stdio.h>
#include <string.h>
#include "../../../../examples/09_embedded/simple_os/arch/common/simpleos_heap_collect.h"

#define CAPACITY (4u << 20)
static _Alignas(4096) unsigned char storage[CAPACITY];
static uint64_t starts[SIMPLEOS_COLLECT_BITS_WORDS(CAPACITY)];
static uint32_t pages[SIMPLEOS_COLLECT_PAGES(CAPACITY)];
static SimpleosReclaimHeap heap;
static SimpleosCollector col;
static uint64_t root[8];
static unsigned checks, failures;

#define CHECK(c) do { ++checks; if (!(c)) { ++failures; \
    fprintf(stderr, "FAIL line %d: %s\n", __LINE__, #c); } } while (0)

static void release(void *p) { simpleos_reclaim_free(&heap, p); }
static void *take(size_t n)
{
    /* The whole block, not n bytes: its padding can hold references left by an
     * earlier owner. They keep memory too long, which is safe, but would blur
     * the exact counts below. stale_padding_only_keeps covers that case. */
    void *p = simpleos_reclaim_alloc(&heap, n);
    memset(p, 0, simpleos_reclaim_span((SimpleosHeapBlock *)p - 1) - sizeof(SimpleosHeapBlock));
    simpleos_collect_allocated(&col, p);
    return p;
}
/* free and realloc with the hooks, as the kernel calls them. */
static void drop(void *p)
{
    simpleos_collect_leaving(&col, p);
    simpleos_reclaim_free(&heap, p);
}
static void *resize(void *p, size_t n)
{
    simpleos_collect_leaving(&col, p);
    void *q = simpleos_reclaim_realloc(&heap, p, n);
    simpleos_collect_allocated(&col, q);
    /* As the kernel does: old headers in the padding would read as references. */
    size_t room = simpleos_reclaim_span((SimpleosHeapBlock *)q - 1) - sizeof(SimpleosHeapBlock);
    memset((unsigned char *)q + n, 0, room - n);
    return q;
}
static void reset(int pattern)
{
    memset(root, 0, sizeof(root));
    heap = (SimpleosReclaimHeap){.storage = storage, .capacity = CAPACITY};
    col = (SimpleosCollector){.heap = &heap, .starts = starts, .pages = pages, .pattern = pattern};
}
static SimpleosCollectStatus collect(void)
{
    SimpleosCollectSpan span = {root, root + 8};
    return simpleos_collect_run(&col, &span, 1, release);
}
static SimpleosCollectStatus mark(void)
{
    SimpleosCollectSpan span = {root, root + 8};
    return simpleos_collect_begin(&col, &span, 1);
}
static uint64_t raw(const void *p) { return (uint64_t)(uintptr_t)p; }

static void every_reference_form(void)
{
    /* form 0..5: raw, tag 1, times 8, tagged times 8, inside, one past the end */
    for (int form = 0; form < 6; form++) {
        reset(0);
        CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
        unsigned char *kept = take(48), *lost = take(48);
        unsigned char *big = take(100000); /* crosses pages: the page table is used */
        memset(kept, 0x11, 48);
        uint64_t forms[6] = {raw(kept), raw(kept) | 1, raw(kept) << 3, (raw(kept) | 1) << 3,
                             raw(kept) + 24, raw(kept) + 48};
        root[3] = forms[form];
        root[4] = raw(big) + 70001;
        (void)lost;
        CHECK(collect() == SIMPLEOS_COLLECT_OK);
        CHECK(col.freed_blocks == (form == 5 ? 0u : 1u)); /* one past also names the next block */
        CHECK(col.kept_blocks >= 2 && kept[0] == 0x11 && kept[47] == 0x11);
        root[3] = root[4] = 0;
        CHECK(collect() == SIMPLEOS_COLLECT_OK);
        CHECK(heap.used == 0 && heap.last == NULL);
    }
}

/* The compiler packs module variables: many lie at 4 past a multiple of 8. */
static void variables_at_every_byte(void)
{
    for (int at = 0; at < 8; at++) {
        reset(0);
        CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
        unsigned char *kept = take(48), *last = take(48);
        uint64_t value = raw(kept) | 1, end = raw(last) << 3;
        memcpy((unsigned char *)root + 8 + at, &value, 8);
        memcpy((unsigned char *)root + 56 - at, &end, 8); /* up to the last byte */
        CHECK(collect() == SIMPLEOS_COLLECT_OK);
        CHECK(col.kept_blocks == 2 && col.freed_blocks == 0);
        memset(root, 0, sizeof(root));
        CHECK(collect() == SIMPLEOS_COLLECT_OK);
        CHECK(col.freed_blocks == 2 && heap.used == 0);
    }
}

/* A block that keeps its only reference at an odd place: pattern mode must count
 * it, or nobody would learn that blocks have to be read at every byte. */
static void unaligned_place_in_a_block_is_reported(void)
{
    reset(1);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    unsigned char *holder = take(64), *kept = take(48), *below = take(32);
    uint64_t value = raw(kept), deeper = raw(below) | 1;
    root[0] = raw(holder);
    memcpy(holder + 12, &value, 8);
    memcpy(kept + 16, &deeper, 8);
    CHECK(collect() == SIMPLEOS_COLLECT_OK);
    /* Judged dead all the same, as without the pattern. */
    CHECK(col.unaligned == 1 && col.unaligned_start == 1 && col.kept_blocks == 1);
    CHECK(kept[0] == SIMPLEOS_COLLECT_PATTERN);
}

/* References held only in pages of the page allocator. */
static void pages_are_roots(void)
{
    static _Alignas(4096) unsigned char memory[3][4096];
    reset(0);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    void *a = take(48), *b = take(48);
    uint64_t va = raw(a), vb = raw(b);
    memcpy(memory[1] + 4, &va, 8);
    memcpy(memory[2] + 4088, &vb, 8);
    uint64_t first = raw(memory) / 4096;
    unsigned char bits[2] = {0, 0};
    for (uint64_t p = first + 1; p < first + 3; p++) bits[p / 8 - first / 8] |= (unsigned char)(1 << (p % 8));
    col.page_bitmap = (const void *)(uintptr_t)(raw(bits) - first / 8);
    col.page_first = first;
    col.page_end = first + 3;
    CHECK(collect() == SIMPLEOS_COLLECT_OK);
    CHECK(col.pages_read == 2 && col.kept_blocks == 2);
    bits[(first + 1) / 8 - first / 8] &= (unsigned char)~(1 << ((first + 1) % 8));
    CHECK(collect() == SIMPLEOS_COLLECT_OK);
    CHECK(col.pages_read == 1 && col.kept_blocks == 1 && col.freed_blocks == 1);
}

static void survivors_through_older_blocks(void)
{
    reset(0);
    uint64_t *older = take(64), *device = take(8192);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    uint64_t *a = take(64), *b = take(64), *c = take(64), *cycle1 = take(32), *cycle2 = take(32);
    older[2] = raw(a) | 1;
    a[5] = raw(b);
    b[0] = raw(c) | 1;
    c[7] = 0x77;
    cycle1[0] = raw(cycle2);
    cycle2[0] = raw(cycle1);
    CHECK(collect() == SIMPLEOS_COLLECT_OK);
    CHECK(col.freed_blocks == 2 && c[7] == 0x77 && device[0] == 0);
    /* A young device buffer is known only to the device: pinned, it stays. */
    void *young = take(4096);
    simpleos_collect_pin(&col, young);
    CHECK(collect() == SIMPLEOS_COLLECT_OK && col.freed_blocks == 0);
    /* Grown storage: the new block lives, the old one was released by realloc. */
    uint64_t *grown = resize(c, 4000);
    b[0] = raw(grown) | 1;
    CHECK(collect() == SIMPLEOS_COLLECT_OK && col.freed_blocks == 0 && grown[7] == 0x77);
    older[2] = 0;
    CHECK(collect() == SIMPLEOS_COLLECT_OK && col.freed_blocks == 3);
}

/* The proof that the pattern mode finds a fault: a reference the collector
 * cannot recognise must show as pattern bytes, and a write through it must be
 * counted. If this check fails, the byte comparison of frames proves nothing. */
static void hidden_pointer_is_found(void)
{
    reset(1);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    unsigned char *p = take(256);
    memset(p, 0x42, 256);
    root[0] = raw(p) ^ 0x5555555555555555ULL;
    CHECK(collect() == SIMPLEOS_COLLECT_OK);
    CHECK(col.freed_blocks == 0);
    unsigned char *hidden = (unsigned char *)(uintptr_t)(root[0] ^ 0x5555555555555555ULL);
    CHECK(hidden[0] == SIMPLEOS_COLLECT_PATTERN && hidden[255] == SIMPLEOS_COLLECT_PATTERN);
    hidden[100] = 7;
    root[1] = raw(hidden); /* and now it is in plain sight again */
    CHECK(collect() == SIMPLEOS_COLLECT_OK);
    CHECK(col.held_written == 1 && col.held_reached == 1 && col.freed_blocks == 1);
    CHECK(col.held_from_stack == 0 && col.held_word == (const void *)&root[1]);
}

/* Shared one-character texts: a static table filled on first use, which may
 * happen in the middle of a repaint. The table is a root, so they stay. */
static void shared_table_filled_late(void)
{
    static uint64_t table[256];
    reset(1);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    unsigned char *text = take(40), *lost = take(40);
    memset(text, 'x', 40);
    table['x'] = raw(text) | 1;
    memset(lost, 'y', 40);
    SimpleosCollectSpan spans[2] = {{root, root + 8}, {table, table + 256}};
    for (int i = 0; i < 3; i++)
        CHECK(simpleos_collect_run(&col, spans, 2, release) == SIMPLEOS_COLLECT_OK);
    CHECK(((unsigned char *)(uintptr_t)(table['x'] & ~7ULL))[39] == 'x');
    CHECK(col.kept_blocks == 1 && heap.used < 40 * 3);
    /* The same without the table as a root must be noticed. */
    CHECK(collect() == SIMPLEOS_COLLECT_OK && text[39] == SIMPLEOS_COLLECT_PATTERN);
}

static void stale_padding_only_keeps(void)
{
    reset(0);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    uint64_t *owner = take(40), *target = take(64);
    owner[5] = raw(target); /* bytes 40 to 47: behind what the owner asked for */
    root[0] = raw(owner);
    CHECK(collect() == SIMPLEOS_COLLECT_OK && col.kept_blocks == 2 && col.freed_blocks == 0);
    owner[5] = 0;
    CHECK(collect() == SIMPLEOS_COLLECT_OK && col.kept_blocks == 1 && col.freed_blocks == 1);
}

static void refuses_what_it_cannot_judge(void)
{
    reset(0);
    take(64);
    CHECK(collect() == SIMPLEOS_COLLECT_UNARMED);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    take(64);
    SimpleosCollectSpan bad = {root + 8, root};
    CHECK(simpleos_collect_run(&col, &bad, 1, release) == SIMPLEOS_COLLECT_NO_ROOTS);
    CHECK(simpleos_collect_run(&col, NULL, 0, release) == SIMPLEOS_COLLECT_NO_ROOTS);
}

/* ---- Damaged headers ---- */

static SimpleosHeapBlock *head(void *p) { return (SimpleosHeapBlock *)p - 1; }

/* After a bad header the collector stays off, and malloc and free go on. */
static void stays_off(SimpleosHeapBlock *bad)
{
    CHECK(col.damaged == bad && !col.armed && col.cursor == NULL);
    uint64_t freed = col.freed_blocks;
    size_t used = heap.used;
    CHECK(simpleos_collect_sweep(&col, SIZE_MAX, release) == 1);
    CHECK(collect() == SIMPLEOS_COLLECT_DAMAGED && col.freed_blocks == freed && heap.used == used);
    drop(take(CAPACITY / 2));
}

/* Live blocks tagged SIMPLEOS_HEAP_OBJECT (rt_object_alloc) are healthy and
 * reclaimed when unreachable; a free block with SIMPLEOS_HEAP_OBJECT is damaged. */
static void object_flag_is_accepted_on_live_blocks_only(void)
{
    reset(1);
    void *old_obj = take(64);
    simpleos_reclaim_mark_object(&heap, old_obj);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    void *kept_obj = take(64), *lost_obj = take(64);
    simpleos_reclaim_mark_object(&heap, kept_obj);
    simpleos_reclaim_mark_object(&heap, lost_obj);
    root[0] = raw(kept_obj) | 1;
    CHECK(heap.objects == 3 && simpleos_collect_verify(&col));
    CHECK(collect() == SIMPLEOS_COLLECT_OK && col.kept_blocks == 2 && col.freed_blocks == 0);
    CHECK(collect() == SIMPLEOS_COLLECT_OK && col.kept_blocks == 2 && col.freed_blocks == 1);
    CHECK(heap.objects == 2 && simpleos_collect_verify(&col));
    /* Stray SIMPLEOS_HEAP_OBJECT on a free block is still caught as damage. */
    void *hole = take(64), *tail = take(64);
    root[1] = raw(tail);
    drop(hole);
    head(hole)->span_flags |= SIMPLEOS_HEAP_OBJECT;
    CHECK(!simpleos_collect_verify(&col));
    CHECK(collect() == SIMPLEOS_COLLECT_DAMAGED);
    head(hole)->span_flags &= ~SIMPLEOS_HEAP_OBJECT;
    stays_off((SimpleosHeapBlock *)heap.storage);
}

/* Block `who` of five gets the length `length`. Block 1 names 3 from its last
 * word: believed, a length that is too short would hide that reference. */
static void wrong_length(int who, size_t length, int reached)
{
    reset(0);
    take(64);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    uint64_t *b[5];
    for (int i = 0; i < 5; i++) { b[i] = take(256); b[i][0] = 0x10u + (unsigned)i; }
    root[0] = raw(b[1]);
    b[1][31] = raw(b[3]);
    if (reached) root[1] = raw(b[who]) + 200; /* a place a short length does not cover */
    size_t right = head(b[who])->span_flags;
    head(b[who])->span_flags = length | SIMPLEOS_HEAP_LIVE;
    int seen_by_mark = reached || who == 1 || who == 3;
    CHECK(collect() == SIMPLEOS_COLLECT_DAMAGED);
    if (seen_by_mark) CHECK(col.freed_blocks == 0);
    CHECK(col.freed_blocks <= (uint64_t)who);
    /* Never one that is still named, and nothing from the bad header on. */
    for (int i = 0; i < 5; i++)
        if (i == 1 || i == 3 || i >= who || seen_by_mark)
            CHECK(b[i][0] == 0x10u + (unsigned)i && (head(b[i])->span_flags & SIMPLEOS_HEAP_LIVE));
    head(b[who])->span_flags = right; /* or the allocator itself would trip over it */
    stays_off(head(b[who]));
}
static void wrong_lengths(void)
{
    static const size_t lengths[] = {0, 16, 48, 96, 272, 304, 576, 592, 4096, CAPACITY * (size_t)2};
    for (int who = 0; who < 5; who++)
        for (int reached = 0; reached < 2; reached++)
            for (unsigned i = 0; i < sizeof(lengths) / sizeof(lengths[0]); i++)
                wrong_length(who, lengths[i], reached);
}

/* Bad headers between dead blocks: only the sweep gets there. */
static void bad_header_of_a_dead_block(void)
{
    for (int kind = 0; kind < 4; kind++) {
        reset(0);
        CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
        unsigned char *b[6];
        for (int i = 0; i < 6; i++) { b[i] = take(64); memset(b[i], 0x20 + i, 64); }
        root[0] = raw(b[1]);
        root[1] = raw(b[5]);
        SimpleosHeapBlock saved = *head(b[3]);
        if (kind == 0) head(b[3])->previous = NULL;
        if (kind == 1) head(b[3])->previous = head(b[0]);
        if (kind == 2) head(b[3])->span_flags |= 4;
        if (kind == 3) head(b[3])->span_flags &= ~SIMPLEOS_HEAP_LIVE;
        CHECK(mark() == SIMPLEOS_COLLECT_OK);
        while (!simpleos_collect_sweep(&col, 1, release)) {}
        CHECK(col.freed_blocks == 1 && col.kept_blocks == 1); /* 0 and 1; 2 stands beside the bad one */
        CHECK(b[1][0] == 0x21 && b[1][63] == 0x21 && b[5][0] == 0x25 && b[5][63] == 0x25);
        CHECK(b[2][40] == 0x22 && b[3][40] == 0x23 && b[4][40] == 0x24);
        *head(b[3]) = saved;
        stays_off(head(b[2]));
    }
}

/* A free merges with free neighbours and believes their lengths. */
static void bad_length_of_a_free_neighbour(void)
{
    static const size_t lengths[] = {0, 48, 256, 4096, CAPACITY * (size_t)2};
    for (int before = 0; before < 2; before++)
        for (unsigned i = 0; i < sizeof(lengths) / sizeof(lengths[0]); i++) {
            reset(0);
            CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
            void *first = take(64), *hole_before = take(256), *dead = take(256), *hole_after = take(256), *end = take(64);
            root[0] = raw(first);
            root[1] = raw(end);
            drop(hole_before);
            drop(hole_after);
            CHECK(mark() == SIMPLEOS_COLLECT_OK);
            SimpleosHeapBlock *bad = head(before ? hole_before : hole_after);
            size_t right = bad->span_flags;
            bad->span_flags = lengths[i];
            CHECK(simpleos_collect_sweep(&col, SIZE_MAX, release) == 1 && col.freed_blocks == 0);
            bad->span_flags = right;
            stays_off(head(dead));
        }
}

/* A pinned block is searched from end to end, so its length matters too. */
static void bad_length_of_a_pinned_block(void)
{
    reset(0);
    uint64_t *old = take(256);
    take(64);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    uint64_t *young = take(64);
    young[0] = 0x55;
    old[31] = raw(young);
    size_t right = head(old)->span_flags;
    head(old)->span_flags = 96 | SIMPLEOS_HEAP_LIVE;
    CHECK(collect() == SIMPLEOS_COLLECT_DAMAGED && col.freed_blocks == 0 && young[0] == 0x55);
    head(old)->span_flags = right;
    stays_off(head(old));
}

/* One bit per live block, whatever malloc, free and realloc do to the others. */
static void bits_follow_the_blocks(void)
{
    reset(0);
    void *old = take(100);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK && simpleos_collect_verify(&col));
    void *a = take(1000), *b = take(1000), *c = take(1000), *d = take(1000);
    CHECK(simpleos_collect_verify(&col));
    drop(b); CHECK(simpleos_collect_verify(&col)); /* a hole */
    void *part = take(100); CHECK(part == b && simpleos_collect_verify(&col)); /* split */
    drop(part); CHECK(simpleos_collect_verify(&col)); /* merged with the rest behind it */
    drop(c); CHECK(simpleos_collect_verify(&col)); /* and with the hole before it */
    void *both = take(2000); CHECK(both == b && simpleos_collect_verify(&col));
    a = resize(a, 200); CHECK(simpleos_collect_verify(&col)); /* smaller in place */
    a = resize(a, 5000); CHECK(simpleos_collect_verify(&col)); /* moved */
    a = resize(a, 9000); CHECK(simpleos_collect_verify(&col)); /* longer at the end */
    drop(old); drop(d); drop(a); drop(both);
    CHECK(heap.used == 0 && simpleos_collect_verify(&col));
    /* The check must be able to fail, or it proves nothing. */
    take(64); take(64);
    starts[0] ^= 1;
    CHECK(!simpleos_collect_verify(&col)); /* one missing */
    starts[0] ^= 1 | 2;
    CHECK(!simpleos_collect_verify(&col)); /* one too many */
}

/* An address in free space belongs to no block; one past the end still does. */
static void address_in_free_space(void)
{
    reset(0);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    unsigned char *a = take(64), *hole = take(20000);
    take(64);
    drop(hole);
    root[0] = raw(a) + 64;
    root[1] = raw(hole) + 15000;
    CHECK(collect() == SIMPLEOS_COLLECT_OK && col.kept_blocks == 1 && col.freed_blocks == 1);
    take(20000); take(64);
    root[0] = 0;
    root[1] = raw(a) + 64 + 32 + 8;
    drop(hole);
    CHECK(collect() == SIMPLEOS_COLLECT_OK && col.kept_blocks == 0 && heap.used == 0);
}

/* Blocks pinned when the collector was armed lie at the start of the heap: the
 * search for pinned blocks must not visit everything made since. */
static void pinned_blocks_are_found_without_a_full_walk(void)
{
    reset(0);
    uint64_t *old = take(64);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    for (int i = 0; i < 2000; i++) take(32);
    old[1] = raw(take(64));
    CHECK(mark() == SIMPLEOS_COLLECT_OK && col.pin_visits == 1);
    simpleos_collect_sweep(&col, SIZE_MAX, release);
    CHECK(col.kept_blocks == 2 && col.freed_blocks == 2000);
    uint64_t *young = take(64);
    simpleos_collect_pin(&col, young);
    young[1] = raw(take(64));
    CHECK(collect() == SIMPLEOS_COLLECT_OK && col.kept_blocks == 4 && col.freed_blocks == 0);
}

static uint64_t ticks;
static uint64_t slow_clock(void) { return ticks += 10; }
static void a_portion_ends_in_time(void)
{
    reset(0);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    for (int i = 0; i < 1000; i++) take(32);
    CHECK(mark() == SIMPLEOS_COLLECT_OK);
    col.clock = slow_clock;
    col.portion_ticks = 20; /* reached at the second look */
    CHECK(simpleos_collect_sweep(&col, SIZE_MAX, release) == 0 && col.freed_blocks == 128);
    CHECK(simpleos_collect_sweep(&col, 5, release) == 0 && col.freed_blocks == 133);
    col.portion_ticks = 0;
    CHECK(simpleos_collect_sweep(&col, SIZE_MAX, release) == 1 && col.freed_blocks == 1000);
}

/* Random graph against a plain model: exactly the unreachable blocks go. The
 * filler words are small, so no accidental reference blurs the count. */
static void random_graph(void)
{
    enum { N = 400 };
    static uint64_t *node[N];
    static int edge[N][3], live[N];
    uint32_t seed = 12345;
#define NEXT() (seed = seed * 1664525u + 1013904223u, seed >> 8)
    reset(0);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    memset(node, 0, sizeof(node));
    for (int round = 0; round < 60; round++) {
        for (int i = 0; i < N; i++) {
            if (!node[i]) {
                node[i] = take(32 + NEXT() % 3000);
                node[i][3] = (uint64_t)i;
            }
            for (int e = 0; e < 3; e++) {
                edge[i][e] = -1;
                node[i][e] = 0;
            }
        }
        for (int i = 0; i < N; i++)
            for (int e = 0; e < 3; e++)
                if (NEXT() % 3 == 0) {
                    edge[i][e] = (int)(NEXT() % N);
                    node[i][e] = raw(node[edge[i][e]]) | (NEXT() & 1);
                }
        memset(live, 0, sizeof(live));
        int stack[N], depth = 0, expected = 0;
        for (int r = 0; r < 8; r++) {
            int i = (int)(NEXT() % N);
            root[r] = raw(node[i]);
            if (!live[i]) { live[i] = 1; stack[depth++] = i; }
        }
        while (depth) {
            int i = stack[--depth];
            expected++;
            for (int e = 0; e < 3; e++)
                if (edge[i][e] >= 0 && !live[edge[i][e]]) {
                    live[edge[i][e]] = 1;
                    stack[depth++] = edge[i][e];
                }
        }
        CHECK(collect() == SIMPLEOS_COLLECT_OK);
        CHECK(col.kept_blocks == (uint64_t)expected && col.freed_blocks == (uint64_t)(N - expected));
        for (int i = 0; i < N; i++) {
            if (!live[i]) node[i] = NULL;
            else CHECK(node[i][3] == (uint64_t)i);
        }
        CHECK(simpleos_collect_verify(&col));
    }
}

/* ---- Between the mark and the end of the sweep ---- */

static void sweep_all(void) { while (!simpleos_collect_sweep(&col, 1, release)) {} }
static int marks_left(void)
{
    int n = 0;
    for (SimpleosHeapBlock *b = heap.used ? (SimpleosHeapBlock *)heap.storage : NULL; b;
         b = simpleos_reclaim_next(&heap, b))
        n += simpleos_collect_is_live(b) && b->free_previous &&
             b->free_previous != SIMPLEOS_COLLECT_PIN && b->free_previous != SIMPLEOS_COLLECT_HELD;
    return n;
}

/* Six blocks, 0, 2 and 5 reached. `steps` blocks are judged, then `what` happens to
 * block `who`; nothing reached may go and nothing dead may stay. */
static void one_step_during_the_sweep(void)
{
    for (int steps = 0; steps < 7; steps++)
        for (int who = 0; who < 6; who++)
            for (int what = 0; what < 5; what++) {
                reset(0);
                CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
                unsigned char *b[6];
                for (int i = 0; i < 6; i++) { b[i] = take(64); memset(b[i], 0x10 + i, 64); }
                int reached = who == 0 || who == 2 || who == 5;
                if (!reached) continue; /* the program cannot reach a dead block */
                root[0] = raw(b[0]); root[2] = raw(b[2]); root[5] = raw(b[5]);
                CHECK(mark() == SIMPLEOS_COLLECT_OK && col.cursor);
                CHECK(col.marked_bytes == 3 * 96);
                for (int i = 0; i < steps; i++) simpleos_collect_sweep(&col, 1, release);
                if (what == 0) { drop(b[who]); root[who] = 0; b[who] = NULL; }
                if (what == 1) { b[who] = resize(b[who], 30); root[who] = raw(b[who]); }
                if (what == 2) { b[who] = resize(b[who], 900); root[who] = raw(b[who]); }
                unsigned char *fresh = NULL;
                if (what >= 3) { fresh = take(what == 3 ? 16 : 3000); memset(fresh, 0x77, 16); root[7] = raw(fresh); }
                CHECK(!col.cursor || simpleos_collect_is_live(col.cursor));
                sweep_all();
                CHECK(col.cursor == NULL && marks_left() == 0);
                CHECK(simpleos_collect_verify(&col));
                int live = 0;
                for (SimpleosHeapBlock *x = (SimpleosHeapBlock *)heap.storage; x && heap.used;
                     x = simpleos_reclaim_next(&heap, x)) live += simpleos_collect_is_live(x);
                CHECK(live == (what == 0 ? 2 : what >= 3 ? 4 : 3));
                for (int i = 0; i < 6; i += i == 2 ? 3 : 2)
                    if (b[i] && i != 4) CHECK(b[i][0] == 0x10 + i && b[i][29] == 0x10 + i);
                if (fresh) CHECK(fresh[0] == 0x77 && fresh[15] == 0x77);
                /* The next one still follows what the survivors name. */
                uint64_t *child = take(64);
                child[0] = 5;
                if (b[2]) {
                    memset(b[2], 0, 24);
                    ((uint64_t *)b[2])[1] = raw(child);
                    CHECK(mark() == SIMPLEOS_COLLECT_OK);
                    sweep_all();
                    CHECK(child[0] == 5 && simpleos_collect_is_live((SimpleosHeapBlock *)child - 1));
                }
            }
}

static void a_second_request_waits(void)
{
    reset(0);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    for (int i = 0; i < 9; i++) take(64);
    root[0] = raw(take(64));
    CHECK(mark() == SIMPLEOS_COLLECT_OK);
    simpleos_collect_sweep(&col, 2, release);
    CHECK(mark() == SIMPLEOS_COLLECT_SWEEPING && col.cursor);
    sweep_all();
    CHECK(col.freed_blocks == 9 && col.kept_blocks == 1);
    CHECK(mark() == SIMPLEOS_COLLECT_OK);
}

/* A request that only fits once the dead blocks are free. */
static void memory_comes_back_at_once_when_needed(void)
{
    reset(0);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    for (int i = 0; i < 3; i++) take(CAPACITY / 4);
    CHECK(mark() == SIMPLEOS_COLLECT_OK);
    CHECK(simpleos_reclaim_alloc(&heap, CAPACITY / 2) == NULL);
    simpleos_collect_sweep(&col, SIZE_MAX, release);
    CHECK(col.cursor == NULL && simpleos_reclaim_alloc(&heap, CAPACITY / 2) != NULL);
}

/* Realloc OOM during an active sweep: leaving() cleared p's bit before the
 * failed realloc, so p's bit must be restored before finishing the sweep so
 * adjacent dead blocks do not trip simpleos_collect_damage(). */
static void realloc_oom_finishes_sweep_without_damage(void)
{
    for (int steps = 0; steps < 3; steps++) {
        reset(0);
        CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
        unsigned char *dead_before = take(CAPACITY / 4);
        unsigned char *kept = take(64);
        unsigned char *dead_after = take(CAPACITY / 4);
        unsigned char *dead_tail = take(CAPACITY / 4);
        (void)dead_before; (void)dead_after; (void)dead_tail;
        memset(kept, 0x5A, 64);
        root[0] = raw(kept);
        CHECK(mark() == SIMPLEOS_COLLECT_OK && col.cursor != NULL);
        for (int i = 0; i < steps; i++) simpleos_collect_sweep(&col, 1, release);
        CHECK(col.cursor != NULL);
        size_t target_sz = CAPACITY / 2;
        simpleos_collect_leaving(&col, kept);
        void *n = simpleos_reclaim_realloc(&heap, kept, target_sz);
        CHECK(n == NULL);
        /* Restore kept's bit before finishing the sweep, then retry. */
        simpleos_collect_allocated(&col, kept);
        CHECK(simpleos_collect_sweep(&col, SIZE_MAX, release) == 1);
        CHECK(col.damaged == NULL && col.armed == 1 && col.cursor == NULL);
        simpleos_collect_leaving(&col, kept);
        n = simpleos_reclaim_realloc(&heap, kept, target_sz);
        CHECK(n != NULL);
        simpleos_collect_allocated(&col, n);
        unsigned char *grown = (unsigned char *)n;
        CHECK(grown[0] == 0x5A && grown[63] == 0x5A);
        root[0] = raw(grown);
        CHECK(simpleos_collect_verify(&col));
        CHECK(collect() == SIMPLEOS_COLLECT_OK && col.kept_blocks == 1 && col.freed_blocks == 0);
    }
}

/* Pattern mode: a hidden reference used while the sweep is under way. */
static void hidden_pointer_during_the_sweep(void)
{
    reset(1);
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    for (int i = 0; i < 5; i++) take(64);
    unsigned char *hidden = take(64);
    memset(hidden, 0x42, 64);
    CHECK(mark() == SIMPLEOS_COLLECT_OK);
    simpleos_collect_sweep(&col, 1, release);
    CHECK(hidden[0] == SIMPLEOS_COLLECT_PATTERN); /* filled before the sweep gets there */
    hidden[9] = 1;
    sweep_all();
    CHECK(col.freed_blocks == 0);
    CHECK(mark() == SIMPLEOS_COLLECT_OK);
    sweep_all();
    CHECK(col.held_written == 1 && col.freed_blocks == 6);
}

/* Random work with one block judged between any two steps. After each sweep exactly
 * the blocks are gone that were dead at its mark. */
static void random_work_during_the_sweep(int pattern)
{
    enum { N = 300 };
    static unsigned char *p[N];
    static size_t size[N];
    uint32_t seed = 777;
    reset(pattern);
    static uint64_t table[N];
    SimpleosCollectSpan span = {table, table + N};
    CHECK(simpleos_collect_arm(&col) == SIMPLEOS_COLLECT_OK);
    memset(p, 0, sizeof(p)); memset(table, 0, sizeof(table));
    uint64_t lost_since = 0, lost_at_mark = 0, held = 0;
    for (int step = 0; step < 60000; step++) {
        int i = (int)(NEXT() % N);
        unsigned what = NEXT() % 8;
        if (!p[i]) {
            size[i] = 24 + NEXT() % 2000;
            p[i] = take(size[i]);
            memset(p[i], i & 0x3f, size[i]);
        } else if (what < 3) { p[i] = NULL; lost_since++; /* forgotten */
        } else if (what < 5) { drop(p[i]); p[i] = NULL;
        } else {
            size_t n = 24 + NEXT() % 2000;
            p[i] = resize(p[i], n);
            memset(p[i], i & 0x3f, size[i] = n);
        }
        table[i] = raw(p[i]);
        int k = (int)(NEXT() % N);
        if (p[k]) CHECK(p[k][0] == (k & 0x3f) && p[k][size[k] - 1] == (k & 0x3f));
        CHECK(!col.cursor || simpleos_collect_is_live(col.cursor));
        if (simpleos_collect_sweep(&col, 1, release) && step % 5 == 0) {
            if (lost_at_mark || col.freed_blocks)
                CHECK(col.freed_blocks == (pattern ? held : lost_at_mark));
            CHECK(marks_left() == 0 && col.held_written == 0 && col.held_reached == 0);
            held = lost_at_mark;
            CHECK(simpleos_collect_begin(&col, &span, 1) == SIMPLEOS_COLLECT_OK);
            if (pattern) CHECK(col.stale_marks == 0);
            lost_at_mark = lost_since;
            lost_since = 0;
        }
    }
    sweep_all();
    CHECK(simpleos_collect_verify(&col));
}

int main(void)
{
    every_reference_form();
    variables_at_every_byte();
    unaligned_place_in_a_block_is_reported();
    pages_are_roots();
    survivors_through_older_blocks();
    hidden_pointer_is_found();
    shared_table_filled_late();
    stale_padding_only_keeps();
    refuses_what_it_cannot_judge();
    object_flag_is_accepted_on_live_blocks_only();
    wrong_lengths();
    bad_header_of_a_dead_block();
    bad_length_of_a_free_neighbour();
    bad_length_of_a_pinned_block();
    bits_follow_the_blocks();
    address_in_free_space();
    pinned_blocks_are_found_without_a_full_walk();
    a_portion_ends_in_time();
    random_graph();
    one_step_during_the_sweep();
    a_second_request_waits();
    memory_comes_back_at_once_when_needed();
    realloc_oom_finishes_sweep_without_damage();
    hidden_pointer_during_the_sweep();
    random_work_during_the_sweep(0);
    random_work_during_the_sweep(1);
    printf("%s simpleos heap collector: %u checks, %u failures\n",
           failures ? "FAIL" : "PASS", checks, failures);
    return failures != 0;
}
