#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: rt_float_slab_selfcheck is POSIX-only; no Windows build"); return 77; }
#else
/* Boxed floats that are not owned by a transient scope must not cost one
 * malloc plus one immortal-registry insert each, and unboxing them must not
 * probe a hash table of millions of pointers.
 *
 * Before the float slab, nbody (every box stays live) spent 3.5 s and 715 MB where
 * C needs 20 ms: every rt_value_float took a shard spinlock and grew the
 * registry, and every rt_value_as_float hashed into it. The slab hands out
 * 16-byte slots from chunk-aligned zero-filled regions; membership is "the
 * chunk is in the directory, the slot is aligned, and its kind word is FLT1".
 *
 * Checks (the first one is the red case on a runtime without the slab):
 *   1. boxing N floats keeps the registry tables bounded, and the public
 *      counters still move by exactly N;
 *   2. every box reads back bit-exactly, including -0.0, NaN payloads, inf;
 *   3. tag-collision guard: misaligned words inside a chunk, the chunk header,
 *      a never-allocated slot, an unmapped chunk-aligned address and an
 *      unregistered malloc block that carries the FLT1 magic are all rejected;
 *   4. a float boxed inside a transient scope is still reclaimed at scope end;
 *   5. rt_rc_share + rt_rc_release frees a slab float and its slot is reused
 *      (a box/release loop does not grow the slab);
 *   6. threads box concurrently without sharing a slot or losing a count;
 *   7. a fork child sees inherited boxes, can box and release, and the
 *      registry freeze leaves slab membership intact; the parent is unchanged.
 *   8. producer/consumer: one thread boxes 8M floats, another releases them.
 *      Released slots must come back to the boxing thread (the slab stays
 *      within 2 extra chunks; without a shared return path it grew 30);
 *   9. thread exit: 20000 short-lived threads each release 1000 boxes made by
 *      the main thread, then 30000 threads each box and release one float.
 *      An exiting thread hands back its free list and the rest of its block.
 *  10. shared-stack stress: 8 threads (2 under a sanitizer) each box 300 floats, verify them and
 *      release them, 3000 times, so batches cross threads constantly. A slot
 *      handed to two threads at once would show as a misread value.
 *
 * Build + run (from the repo root; `small` re-runs 1, 2 and 6 with a 2-chunk
 * directory so the malloc+registry fallback is exercised):
 *   clang -std=gnu11 -O1 -o /tmp/rtfslab src/runtime/test/rt_float_slab_selfcheck.c \
 *       -lm -lpthread -Wl,--unresolved-symbols=ignore-all && /tmp/rtfslab
 *   clang -std=gnu11 -O1 -DRT_CORE_FLOAT_SLAB_MAX_CHUNKS=2 -o /tmp/rtfslab2 \
 *       src/runtime/test/rt_float_slab_selfcheck.c -lm -lpthread \
 *       -Wl,--unresolved-symbols=ignore-all && /tmp/rtfslab2 small
 */
#include "../runtime_native.c"
#include <assert.h>
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <sys/wait.h>

static int failures = 0;

static void check(int ok, const char* what) {
    if (!ok) {
        failures++;
        printf("FAIL: %s\n", what);
    }
}

static size_t registry_slots(void) {
    size_t total = 0;
    for (size_t k = 0; k < RT_CORE_IMMORTAL_SHARDS; k++) total += rt_core_immortal_shards[k].cap;
    return total;
}

static double value_for(uint64_t salt, uint64_t i) {
    return (double)(int64_t)(salt * 1000003u + i) * 0.5 + 0.1;
}

static uint64_t bits_of(double d) {
    uint64_t b;
    memcpy(&b, &d, sizeof(b));
    return b;
}

static void* ptr_of(int64_t v) {
    return (void*)(uintptr_t)(((uint64_t)v) & ~RT_VALUE_TAG_MASK);
}

#define BOX_COUNT 1000000

static int64_t* boxes;

static void check_bounded_and_counted(void) {
    size_t slots_before = registry_slots();
    int64_t count_before = rt_heap_registry_count();
    int64_t allocs_before = rt_heap_alloc_count();
    boxes = (int64_t*)malloc(sizeof(int64_t) * BOX_COUNT);
    assert(boxes);
    for (uint64_t i = 0; i < BOX_COUNT; i++) boxes[i] = rt_value_float(value_for(1, i));
    size_t grown = registry_slots() - slots_before;
#if defined(RT_CORE_FLOAT_SLAB_MAX_CHUNKS) && RT_CORE_FLOAT_SLAB_MAX_CHUNKS < 4
    /* Fallback lane: the slab is full after two chunks, the rest register. */
    check(grown > 0, "full slab directory falls back to the registry");
#else
    printf("registry slots grown by %zu for %d boxed floats\n", grown, BOX_COUNT);
    check(grown < BOX_COUNT / 16, "boxing 1M permanent floats keeps the registry bounded");
#endif
    check(rt_heap_registry_count() - count_before == BOX_COUNT, "registry count moves by N");
    check(rt_heap_alloc_count() - allocs_before == BOX_COUNT, "total allocs moves by N");
    int bad = 0;
    for (uint64_t i = 0; i < BOX_COUNT; i++) {
        if (!rt_value_is_float(boxes[i]) ||
                bits_of(rt_value_as_float(boxes[i])) != bits_of(value_for(1, i)) ||
                !rt_core_is_registered_immortal_ptr(ptr_of(boxes[i]))) {
            bad++;
        }
    }
    check(bad == 0, "every box reads back and is a registered heap object");
}

static void check_exact_bits(void) {
    const uint64_t patterns[] = {
        0x0000000000000000ULL, 0x8000000000000000ULL, 0x7ff0000000000000ULL,
        0xfff0000000000000ULL, 0x7ff8000000000001ULL, 0x7ff4000000000007ULL,
        0x0000000000000001ULL, 0x3ff0000000000007ULL, 0x464C5431464C5431ULL,
    };
    for (size_t i = 0; i < sizeof(patterns) / sizeof(patterns[0]); i++) {
        double d;
        memcpy(&d, &patterns[i], sizeof(d));
        int64_t v = rt_value_float(d);
        check(rt_value_is_float(v) && bits_of(rt_value_as_float(v)) == patterns[i],
            "bit-exact round trip");
    }
}

static void check_tag_collisions(void) {
    int64_t v = rt_value_float(42.25);
    uintptr_t p = (uintptr_t)ptr_of(v);
    check(rt_value_is_float(v), "a real box is a float");
    /* An unregistered malloc block that looks exactly like a float box. */
    RtCoreFloat* fake = (RtCoreFloat*)malloc(sizeof(RtCoreFloat));
    fake->kind = RT_VALUE_HEAP_FLOAT;
    fake->transient_scope_id = 0;
    fake->value = 1.0;
    check(!rt_value_is_float((int64_t)((uintptr_t)fake | RT_VALUE_TAG_HEAP)),
        "unregistered block with the FLT1 magic is rejected");
    check(!rt_core_is_registered_immortal_ptr(fake), "and is not a registered object");
    free(fake);
#if defined(RT_CORE_FLOAT_SLAB_CHUNK_BYTES)
    if (core_float_slab_owns((void*)p)) {
        uintptr_t base = p & ~((uintptr_t)RT_CORE_FLOAT_SLAB_CHUNK_BYTES - 1);
        /* +8 lands on the value word of the same slot: store the magic there
         * so only the alignment check stands between it and acceptance. */
        int64_t magic = rt_value_float(0.0);
        uint64_t magic_bits = ((uint64_t)RT_VALUE_HEAP_FLOAT << 32) | RT_VALUE_HEAP_FLOAT;
        memcpy(&((RtCoreFloat*)ptr_of(magic))->value, &magic_bits, sizeof(magic_bits));
        uintptr_t mid = (uintptr_t)ptr_of(magic) + 8;
        check(*(uint32_t*)mid == RT_VALUE_HEAP_FLOAT, "fixture: value word carries the magic");
        check(!rt_value_is_float((int64_t)(mid | RT_VALUE_TAG_HEAP)),
            "misaligned word inside a chunk is rejected");
        check(!rt_core_is_registered_immortal_ptr((void*)mid),
            "misaligned word is not a registered object");
        check(!rt_value_is_float((int64_t)(base | RT_VALUE_TAG_HEAP)) &&
                !rt_core_is_registered_immortal_ptr((void*)base),
            "chunk header is rejected");
        uintptr_t last = base + RT_CORE_FLOAT_SLAB_CHUNK_BYTES - sizeof(RtCoreFloat);
        if (*(uint32_t*)last == 0) {
            check(!rt_value_is_float((int64_t)(last | RT_VALUE_TAG_HEAP)) &&
                    !rt_core_is_registered_immortal_ptr((void*)last),
                "never-allocated slot is rejected");
        }
        /* Chunk-aligned address that is not mapped: must be rejected by the
         * directory without being read. */
        void* hole = mmap(NULL, RT_CORE_FLOAT_SLAB_CHUNK_BYTES * 2, PROT_NONE,
            MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        assert(hole != MAP_FAILED);
        uintptr_t hole_base = ((uintptr_t)hole + RT_CORE_FLOAT_SLAB_CHUNK_BYTES - 1) &
            ~((uintptr_t)RT_CORE_FLOAT_SLAB_CHUNK_BYTES - 1);
        check(!rt_value_is_float((int64_t)((hole_base + 64) | RT_VALUE_TAG_HEAP)) &&
                !rt_core_is_registered_immortal_ptr((void*)(hole_base + 64)),
            "foreign chunk-aligned address is rejected without a read");
        munmap(hole, RT_CORE_FLOAT_SLAB_CHUNK_BYTES * 2);
    } else {
        check(0, "a permanent float box should live in the slab");
    }
#endif
}

static void check_transient_scope_reclaim(void) {
    int64_t count_before = rt_heap_registry_count();
    check(rt_transient_array_scope_begin() == 1, "transient scope begins");
    int64_t inside = rt_value_float(7.5);
    check(rt_value_is_float(inside) && rt_value_as_float(inside) == 7.5, "scoped float reads");
    check(rt_heap_registry_count() == count_before + 1, "scoped float is counted");
#if defined(RT_CORE_FLOAT_SLAB_CHUNK_BYTES)
    check(!core_float_slab_owns(ptr_of(inside)), "scoped float stays out of the slab");
#endif
    check(rt_transient_array_scope_end() == 1, "transient scope ends");
    check(rt_heap_registry_count() == count_before, "scoped float is reclaimed at scope end");
    check(!rt_value_is_float(inside), "reclaimed scoped float is no longer a float");
}

static void check_rc_release_reuses_slots(void) {
    int64_t count_before = rt_heap_registry_count();
    int64_t first = rt_value_float(3.5);
    check(rt_rc_share(first) == 1 && rt_rc_count(first) == 1, "permanent float becomes an rc root");
    check(rt_rc_release(first) == 1, "rc release frees it");
    check(!rt_value_is_float(first), "released float is no longer a float");
    check(!rt_core_is_registered_immortal_ptr(ptr_of(first)), "released float is unregistered");
    check(rt_heap_registry_count() == count_before, "release restores the registry count");
    size_t slots_before = registry_slots();
#if defined(RT_CORE_FLOAT_SLAB_CHUNK_BYTES)
    size_t chunks_before = atomic_load(&core_float_slab_chunk_count);
#endif
    int bad = 0;
    for (uint64_t i = 0; i < 2000000; i++) {
        int64_t v = rt_value_float((double)i);
        if (!rt_rc_share(v) || rt_value_as_float(v) != (double)i || !rt_rc_release(v)) bad++;
    }
    check(bad == 0, "2M box/share/release rounds");
    check(rt_heap_registry_count() == count_before, "box/release loop leaves no live object");
    check(registry_slots() == slots_before, "box/release loop does not grow the registry");
#if defined(RT_CORE_FLOAT_SLAB_CHUNK_BYTES)
    check(atomic_load(&core_float_slab_chunk_count) == chunks_before,
        "box/release loop reuses slots instead of growing the slab");
#endif
}

#define THREADS 8
#define PER_THREAD 200000

static atomic_int thread_bad;

static void* boxer_main(void* arg) {
    uint64_t salt = (uint64_t)(uintptr_t)arg;
    int64_t* mine = (int64_t*)malloc(sizeof(int64_t) * PER_THREAD);
    assert(mine);
    int bad = 0;
    for (uint64_t i = 0; i < PER_THREAD; i++) {
        mine[i] = rt_value_float(value_for(salt, i));
        /* read a box made by the main thread while others allocate */
        uint64_t j = (i * 2654435761u + salt) % BOX_COUNT;
        if (bits_of(rt_value_as_float(boxes[j])) != bits_of(value_for(1, j))) bad++;
    }
    for (uint64_t i = 0; i < PER_THREAD; i++) {
        if (!rt_value_is_float(mine[i]) ||
                bits_of(rt_value_as_float(mine[i])) != bits_of(value_for(salt, i))) {
            bad++;
        }
    }
    free(mine);
    atomic_fetch_add(&thread_bad, bad);
    return NULL;
}

static void check_threads(void) {
    int64_t count_before = rt_heap_registry_count();
    int64_t allocs_before = rt_heap_alloc_count();
    pthread_t threads[THREADS];
    for (int t = 0; t < THREADS; t++) {
        assert(pthread_create(&threads[t], NULL, boxer_main, (void*)(uintptr_t)(t + 2)) == 0);
    }
    for (int t = 0; t < THREADS; t++) pthread_join(threads[t], NULL);
    check(atomic_load(&thread_bad) == 0, "threads never share a slot or misread a box");
    check(rt_heap_registry_count() - count_before == THREADS * PER_THREAD,
        "threaded boxing counts every object");
    check(rt_heap_alloc_count() - allocs_before == THREADS * PER_THREAD,
        "threaded boxing counts every allocation");
}

extern void spl_immortal_registry_freeze_for_fork_child_v1(void);

static void check_fork(void) {
    int64_t keep = rt_value_float(11.5);
    int64_t drop = rt_value_float(12.5);
    fflush(stdout);
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        spl_immortal_registry_freeze_for_fork_child_v1();
        int ok = rt_value_is_float(keep) && rt_value_as_float(keep) == 11.5;
        ok = ok && rt_value_is_float(boxes[BOX_COUNT - 1]);
        int64_t count_before = rt_heap_registry_count();
        int64_t fresh = rt_value_float(13.5);
        ok = ok && rt_value_is_float(fresh) && rt_value_as_float(fresh) == 13.5;
        ok = ok && rt_heap_registry_count() == count_before + 1;
        ok = ok && rt_rc_share(drop) == 1 && rt_rc_release(drop) == 1;
        ok = ok && !rt_value_is_float(drop) && rt_heap_registry_count() == count_before;
        ok = ok && rt_value_as_float(keep) == 11.5;
        _exit(ok ? 0 : 1);
    }
    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    check(WIFEXITED(status) && WEXITSTATUS(status) == 0, "fork child: inherit, box, release");
    check(rt_value_is_float(drop) && rt_value_as_float(drop) == 12.5,
        "parent box is untouched by the child's release");
    check(rt_value_is_float(keep) && rt_value_as_float(keep) == 11.5, "parent box survives fork");
}

#if defined(RT_CORE_FLOAT_SLAB_CHUNK_BYTES)
#if defined(__has_feature)
#if __has_feature(thread_sanitizer) || __has_feature(address_sanitizer)
#define SLAB_SELFCHECK_SCALE 20 /* sanitizer builds run the same paths on fewer objects */
#endif
#endif
#ifndef SLAB_SELFCHECK_SCALE
#define SLAB_SELFCHECK_SCALE 1
#endif
#define HANDOFF_COUNT (8000000 / SLAB_SELFCHECK_SCALE)
#define HANDOFF_RING 4096
#define EXIT_ROUNDS (20000 / SLAB_SELFCHECK_SCALE)
#define EXIT_BATCH 1000
#define EXIT_SOLO_THREADS (30000 / SLAB_SELFCHECK_SCALE)

static _Atomic int64_t handoff_ring[HANDOFF_RING];
static atomic_size_t handoff_head;
static atomic_size_t handoff_tail;
static atomic_int handoff_bad;

static void* handoff_consumer(void* arg) {
    (void)arg;
    int bad = 0;
    for (size_t n = 0; n < HANDOFF_COUNT; n++) {
        while (atomic_load_explicit(&handoff_head, memory_order_acquire) == n) sched_yield();
        int64_t v = atomic_load_explicit(&handoff_ring[n % HANDOFF_RING], memory_order_relaxed);
        if (rt_value_as_float(v) != (double)n || !rt_rc_share(v) || !rt_rc_release(v)) bad++;
        atomic_store_explicit(&handoff_tail, n + 1, memory_order_release);
    }
    atomic_fetch_add(&handoff_bad, bad);
    return NULL;
}

static void check_producer_consumer(void) {
    int64_t count_before = rt_heap_registry_count();
    size_t chunks_before = atomic_load(&core_float_slab_chunk_count);
    pthread_t consumer;
    assert(pthread_create(&consumer, NULL, handoff_consumer, NULL) == 0);
    for (size_t n = 0; n < HANDOFF_COUNT; n++) {
        while (n - atomic_load_explicit(&handoff_tail, memory_order_acquire) >= HANDOFF_RING) sched_yield();
        atomic_store_explicit(&handoff_ring[n % HANDOFF_RING], rt_value_float((double)n), memory_order_relaxed);
        atomic_store_explicit(&handoff_head, n + 1, memory_order_release);
    }
    pthread_join(consumer, NULL);
    size_t grown = atomic_load(&core_float_slab_chunk_count) - chunks_before;
    printf("producer/consumer: %d boxes released on another thread, slab grew %zu chunk(s)\n",
        HANDOFF_COUNT, grown);
    check(atomic_load(&handoff_bad) == 0, "consumer reads and releases every box");
    check(rt_heap_registry_count() == count_before, "producer/consumer leaves no live object");
    check(grown <= 2, "slots released on another thread return to the boxing thread");
}

static int64_t exit_batch[EXIT_BATCH];

static void* exit_release_main(void* arg) {
    (void)arg;
    intptr_t bad = 0;
    for (int i = 0; i < EXIT_BATCH; i++) {
        if (!rt_rc_share(exit_batch[i]) || !rt_rc_release(exit_batch[i])) bad++;
    }
    return (void*)bad;
}

static void* exit_solo_main(void* arg) {
    int64_t v = rt_value_float((double)(uintptr_t)arg);
    intptr_t bad = rt_value_as_float(v) != (double)(uintptr_t)arg || !rt_rc_share(v) || !rt_rc_release(v);
    return (void*)bad;
}

static void check_thread_exit(void) {
    int64_t count_before = rt_heap_registry_count();
    size_t chunks_before = atomic_load(&core_float_slab_chunk_count);
    intptr_t bad = 0;
    for (int round = 0; round < EXIT_ROUNDS; round++) {
        for (int i = 0; i < EXIT_BATCH; i++) exit_batch[i] = rt_value_float((double)(round + i));
        pthread_t t;
        void* result = NULL;
        assert(pthread_create(&t, NULL, exit_release_main, NULL) == 0);
        pthread_join(t, &result);
        bad += (intptr_t)result;
    }
    size_t grown = atomic_load(&core_float_slab_chunk_count) - chunks_before;
    printf("thread exit: %d threads released %d boxes each, slab grew %zu chunk(s)\n",
        EXIT_ROUNDS, EXIT_BATCH, grown);
    check(grown <= 2, "an exiting thread hands its free list back");
    chunks_before = atomic_load(&core_float_slab_chunk_count);
    for (int i = 0; i < EXIT_SOLO_THREADS; i++) {
        pthread_t t;
        void* result = NULL;
        assert(pthread_create(&t, NULL, exit_solo_main, (void*)(uintptr_t)(i + 1)) == 0);
        pthread_join(t, &result);
        bad += (intptr_t)result;
    }
    grown = atomic_load(&core_float_slab_chunk_count) - chunks_before;
    printf("thread exit: %d threads boxed and released one float each, slab grew %zu chunk(s)\n",
        EXIT_SOLO_THREADS, grown);
    check(grown <= 2, "an exiting thread hands the rest of its block back");
    check(bad == 0, "short-lived threads box and release correctly");
    check(rt_heap_registry_count() == count_before, "thread-exit rounds leave no live object");
}

/* rt_rc_share/release spin on the one heap lifecycle lock; eight threads
 * convoy there for minutes under a sanitizer, so those builds use two. */
#define CHURN_ROUNDS (3000 / SLAB_SELFCHECK_SCALE)
#define CHURN_THREADS (SLAB_SELFCHECK_SCALE == 1 ? THREADS : 2)
#define CHURN_BATCH 300

static void* churn_main(void* arg) {
    uint64_t salt = (uint64_t)(uintptr_t)arg;
    int64_t held[CHURN_BATCH];
    intptr_t bad = 0;
    for (uint64_t round = 0; round < CHURN_ROUNDS; round++) {
        for (uint64_t i = 0; i < CHURN_BATCH; i++) held[i] = rt_value_float(value_for(salt, round * CHURN_BATCH + i));
        for (uint64_t i = 0; i < CHURN_BATCH; i++) {
            if (bits_of(rt_value_as_float(held[i])) != bits_of(value_for(salt, round * CHURN_BATCH + i))) bad++;
        }
        for (uint64_t i = 0; i < CHURN_BATCH; i++) {
            if (!rt_rc_share(held[i]) || !rt_rc_release(held[i])) bad++;
        }
    }
    return (void*)bad;
}

static void check_shared_stack_churn(void) {
    int64_t count_before = rt_heap_registry_count();
    size_t chunks_before = atomic_load(&core_float_slab_chunk_count);
    pthread_t threads[CHURN_THREADS];
    intptr_t bad = 0;
    for (int t = 0; t < CHURN_THREADS; t++) {
        assert(pthread_create(&threads[t], NULL, churn_main, (void*)(uintptr_t)(t + 20)) == 0);
    }
    for (int t = 0; t < CHURN_THREADS; t++) {
        void* result = NULL;
        pthread_join(threads[t], &result);
        bad += (intptr_t)result;
    }
    check(bad == 0, "no slot is handed to two threads while batches cross threads");
    check(rt_heap_registry_count() == count_before, "churn leaves no live object");
    check(atomic_load(&core_float_slab_chunk_count) - chunks_before <= 2, "churn does not grow the slab");
}
#endif

int main(int argc, char** argv) {
    int small = argc > 1 && strcmp(argv[1], "small") == 0;
    check_bounded_and_counted();
    if (failures) {
        /* Red case: report it and stop before the layout-specific checks. */
        printf("rt_float_slab_selfcheck: %d failure(s)\n", failures);
        return 1;
    }
    check_exact_bits();
    if (!small) {
        check_tag_collisions();
        check_transient_scope_reclaim();
        check_rc_release_reuses_slots();
    }
    check_threads();
    if (!small) check_fork();
#if defined(RT_CORE_FLOAT_SLAB_CHUNK_BYTES)
    if (!small) {
        check_producer_consumer();
        check_thread_exit();
        check_shared_stack_churn();
    }
#endif
    if (failures) {
        printf("rt_float_slab_selfcheck: %d failure(s)\n", failures);
        return 1;
    }
    puts(small ? "rt_float_slab_selfcheck small-directory: ok" : "rt_float_slab_selfcheck: ok");
    return 0;
}
#endif
