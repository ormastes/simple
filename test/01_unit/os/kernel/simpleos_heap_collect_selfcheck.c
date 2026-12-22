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
    return p;
}
static void reset(int pattern)
{
    memset(root, 0, sizeof(root));
    heap = (SimpleosReclaimHeap){storage, CAPACITY, 0, NULL, {NULL}};
    col = (SimpleosCollector){.heap = &heap, .starts = starts, .pages = pages, .pattern = pattern};
}
static SimpleosCollectStatus collect(void)
{
    SimpleosCollectSpan span = {root, root + 8};
    return simpleos_collect_run(&col, &span, 1, release);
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
    simpleos_collect_pin(&heap, young);
    CHECK(collect() == SIMPLEOS_COLLECT_OK && col.freed_blocks == 0);
    /* Grown storage: the new block lives, the old one was released by realloc. */
    uint64_t *grown = simpleos_reclaim_realloc(&heap, c, 4000);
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
    uint64_t *last = take(64);
    size_t used = heap.used;
    SimpleosCollectSpan bad = {root + 8, root};
    CHECK(simpleos_collect_run(&col, &bad, 1, release) == SIMPLEOS_COLLECT_NO_ROOTS);
    CHECK(simpleos_collect_run(&col, NULL, 0, release) == SIMPLEOS_COLLECT_NO_ROOTS);
    ((SimpleosHeapBlock *)last - 1)->previous = NULL;
    CHECK(collect() == SIMPLEOS_COLLECT_DAMAGED);
    CHECK(heap.used == used && col.freed_blocks == 0);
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
        CHECK(simpleos_collect_index(&col));
    }
}

/* ---- Between the mark and the end of the sweep ---- */

/* The kernel's malloc, free and realloc, with the hooks. */
static void *grab(size_t n)
{
    void *p = take(n);
    simpleos_collect_allocated(&col, p);
    return p;
}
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
static SimpleosCollectStatus mark(void)
{
    SimpleosCollectSpan span = {root, root + 8};
    return simpleos_collect_begin(&col, &span, 1);
}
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
                if (what >= 3) { fresh = grab(what == 3 ? 16 : 3000); memset(fresh, 0x77, 16); root[7] = raw(fresh); }
                CHECK(!col.cursor || simpleos_collect_is_live(col.cursor));
                sweep_all();
                CHECK(col.cursor == NULL && marks_left() == 0);
                CHECK(simpleos_collect_index(&col));
                int live = 0;
                for (SimpleosHeapBlock *x = (SimpleosHeapBlock *)heap.storage; x && heap.used;
                     x = simpleos_reclaim_next(&heap, x)) live += simpleos_collect_is_live(x);
                CHECK(live == (what == 0 ? 2 : what >= 3 ? 4 : 3));
                for (int i = 0; i < 6; i += i == 2 ? 3 : 2)
                    if (b[i] && i != 4) CHECK(b[i][0] == 0x10 + i && b[i][29] == 0x10 + i);
                if (fresh) CHECK(fresh[0] == 0x77 && fresh[15] == 0x77);
                /* The next one still follows what the survivors name. */
                uint64_t *child = grab(64);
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
            p[i] = grab(size[i]);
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
    CHECK(simpleos_collect_index(&col));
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
    random_graph();
    one_step_during_the_sweep();
    a_second_request_waits();
    memory_comes_back_at_once_when_needed();
    hidden_pointer_during_the_sweep();
    random_work_during_the_sweep(0);
    random_work_during_the_sweep(1);
    printf("%s simpleos heap collector: %u checks, %u failures\n",
           failures ? "FAIL" : "PASS", checks, failures);
    return failures != 0;
}
