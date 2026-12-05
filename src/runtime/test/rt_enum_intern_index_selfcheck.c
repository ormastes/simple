#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: rt_enum_intern_index_selfcheck is POSIX-only; no Windows build"); return 77; }
#else
/* rt_enum_new must not scan the whole payload intern table on every call.
 *
 * The intern table (first RT_ENUM_INTERN_MAX permanent (enum_id, discriminant,
 * payload) keys) was searched linearly: once it was full, every `Some(ptr)`
 * with a fresh pointer compared 4096 entries (96 KiB) before allocating.
 * binary_trees (674,478 nodes, about one such box each) spent 79% of its 1.44 s there
 * (gdb samples, leaf rt_enum_new).
 *
 * Checks:
 *   1. cost (the red case): with the table full, a box with a never-seen
 *      payload visits a handful of index slots (counted through the
 *      RT_ENUM_INTERN_PROBE_COUNTER hook: at most 8 on average, at most 256
 *      for any one). The linear scan compared all 4096 entries and took
 *      12-13x the time of the allocations alone;
 *   2. the intern contract is unchanged: an equal scalar payload returns the
 *      same object, different keys (payload, discriminant, enum id) do not;
 *   3. keys first seen after the table is full are not interned, keys seen
 *      before it filled still are;
 *   4. a box built inside a transient scope is neither looked up nor added;
 *   5. threads interning overlapping keys always get a box with the key they
 *      asked for, and every key settles to one object.
 *
 * Build + run (from the repo root):
 *   clang -std=gnu11 -O1 -o /tmp/rteii src/runtime/test/rt_enum_intern_index_selfcheck.c \
 *       -lm -lpthread -Wl,--unresolved-symbols=ignore-all && /tmp/rteii
 */
#define RT_ENUM_INTERN_PROBE_COUNTER 1
#include "../runtime_native.c"
#include <pthread.h>
#include <stdio.h>
#include <time.h>

static int failures = 0;

static void check(int ok, const char* what) {
    if (!ok) {
        failures++;
        printf("FAIL: %s\n", what);
    }
}

static int64_t tagged_int(int64_t v) { return (int64_t)((uint64_t)v << 3); }

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static int key_is(int64_t value, int32_t enum_id, int32_t disc, int64_t payload) {
    return rt_enum_id(value) == enum_id && rt_enum_discriminant(value) == disc &&
        rt_enum_payload(value) == payload;
}

#define EARLY_ENUM_ID 501
#define THREAD_ENUM_ID 502
#define FILL_ENUM_ID 503
#define LATE_ENUM_ID 504
#define COST_ENUM_ID 505
#define THREADS 8
#define THREAD_KEYS 256
#define THREAD_ROUNDS 200
#define COST_COUNT 200000

static void check_contract_before_full(void) {
    int64_t a = rt_enum_new(EARLY_ENUM_ID, 0, tagged_int(3));
    int64_t b = rt_enum_new(EARLY_ENUM_ID, 0, tagged_int(3));
    check(a == b && key_is(a, EARLY_ENUM_ID, 0, tagged_int(3)), "equal scalar payload interns to one object");
    check(rt_enum_new(EARLY_ENUM_ID, 0, tagged_int(4)) != a, "different payload is a different object");
    check(rt_enum_new(EARLY_ENUM_ID, 1, tagged_int(3)) != a, "different discriminant is a different object");
    check(rt_enum_new(EARLY_ENUM_ID + 1000, 0, tagged_int(3)) != a, "different enum id is a different object");
    check(rt_enum_new(EARLY_ENUM_ID, 0, tagged_int(3)) == a, "the first object keeps winning");

    check(rt_transient_array_scope_begin() == 1, "transient scope begins");
    int64_t scoped = rt_enum_new(EARLY_ENUM_ID, 0, tagged_int(3));
    int64_t scoped_new = rt_enum_new(EARLY_ENUM_ID, 0, tagged_int(77));
    check(scoped != a && key_is(scoped, EARLY_ENUM_ID, 0, tagged_int(3)),
        "a scoped box does not reuse the interned object");
    check(key_is(scoped_new, EARLY_ENUM_ID, 0, tagged_int(77)), "scoped box carries its key");
    check(rt_transient_array_scope_end() == 1, "transient scope ends");
    /* Allocation counts, not addresses: the freed scoped box may be reused. */
    int64_t allocs = rt_heap_alloc_count();
    int64_t after = rt_enum_new(EARLY_ENUM_ID, 0, tagged_int(77));
    check(rt_heap_alloc_count() == allocs + 1, "a scoped box was not added to the intern table");
    check(rt_enum_new(EARLY_ENUM_ID, 0, tagged_int(77)) == after && rt_heap_alloc_count() == allocs + 1,
        "the first permanent box for that key is the interned one");
}

static atomic_int thread_bad;

static void* intern_main(void* arg) {
    uint64_t seed = (uint64_t)(uintptr_t)arg * 0x9e3779b97f4a7c15ULL + 1;
    int bad = 0;
    for (int round = 0; round < THREAD_ROUNDS; round++) {
        for (int k = 0; k < THREAD_KEYS; k++) {
            seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
            int key = (int)((seed >> 33) % THREAD_KEYS);
            int64_t v = rt_enum_new(THREAD_ENUM_ID, key & 3, tagged_int(key + 1));
            if (!key_is(v, THREAD_ENUM_ID, key & 3, tagged_int(key + 1))) bad++;
        }
    }
    atomic_fetch_add(&thread_bad, bad);
    return NULL;
}

static void check_threads(void) {
    pthread_t threads[THREADS];
    for (int t = 0; t < THREADS; t++) {
        if (pthread_create(&threads[t], NULL, intern_main, (void*)(uintptr_t)(t + 1)) != 0) abort();
    }
    for (int t = 0; t < THREADS; t++) pthread_join(threads[t], NULL);
    check(atomic_load(&thread_bad) == 0, "threads always get a box with the key they asked for");
    int unstable = 0;
    for (int key = 0; key < THREAD_KEYS; key++) {
        int64_t v = rt_enum_new(THREAD_ENUM_ID, key & 3, tagged_int(key + 1));
        if (rt_enum_new(THREAD_ENUM_ID, key & 3, tagged_int(key + 1)) != v) unstable++;
    }
    check(unstable == 0, "every key interned under contention settles to one object");
}

static void check_full_table(int64_t early) {
    for (int i = 0; i < RT_ENUM_INTERN_MAX; i++) rt_enum_new(FILL_ENUM_ID, 0, tagged_int(i + 1));
    int64_t late_a = rt_enum_new(LATE_ENUM_ID, 0, tagged_int(9));
    int64_t late_b = rt_enum_new(LATE_ENUM_ID, 0, tagged_int(9));
    check(late_a != late_b && key_is(late_a, LATE_ENUM_ID, 0, tagged_int(9)) &&
            key_is(late_b, LATE_ENUM_ID, 0, tagged_int(9)),
        "a key first seen after the table is full is not interned");
    check(rt_enum_new(EARLY_ENUM_ID, 0, tagged_int(3)) == early,
        "a key interned before the table filled still hits");
}

static void check_cost_when_full(void) {
    /* Deterministic: count index slots visited (RT_ENUM_INTERN_PROBE_COUNTER
     * hook), not time. The table is full here, so a linear scan would compare
     * RT_ENUM_INTERN_MAX entries per fresh payload. */
    uint64_t total = 0, worst = 0;
    double t0 = now_ms();
    for (int i = 0; i < COST_COUNT; i++) {
        int64_t payload = tagged_int((int64_t)i + 1);
        uint64_t before = atomic_load(&enum_intern_probe_count);
        int64_t v = rt_enum_new(COST_ENUM_ID, 0, payload);
        uint64_t probes = atomic_load(&enum_intern_probe_count) - before;
        if (!key_is(v, COST_ENUM_ID, 0, payload)) abort();
        total += probes;
        if (probes > worst) worst = probes;
    }
    double elapsed = now_ms() - t0;
    printf("full table: %d fresh boxes visited %llu index slots (%.2f each, worst %llu) in %.1f ms\n",
        COST_COUNT, (unsigned long long)total, (double)total / COST_COUNT,
        (unsigned long long)worst, elapsed);
    check(total >= COST_COUNT, "the probe counter is wired into the lookup");
    check(total <= (uint64_t)COST_COUNT * 8, "a fresh payload visits a handful of index slots on average");
    check(worst <= RT_ENUM_INTERN_MAX / 16, "no fresh payload walks a long run of the index");
    /* A hit is bounded the same way. */
    uint64_t before = atomic_load(&enum_intern_probe_count);
    for (int i = 0; i < RT_ENUM_INTERN_MAX; i++) rt_enum_new(FILL_ENUM_ID, 0, tagged_int(i + 1));
    uint64_t hit_probes = atomic_load(&enum_intern_probe_count) - before;
    check(hit_probes <= (uint64_t)RT_ENUM_INTERN_MAX * 8, "an interned payload is found in a handful of slots");
}

int main(void) {
    check_contract_before_full();
    int64_t early = rt_enum_new(EARLY_ENUM_ID, 0, tagged_int(3));
    check_threads();
    check_full_table(early);
    check_cost_when_full();
    if (failures) {
        printf("rt_enum_intern_index_selfcheck: %d failure(s)\n", failures);
        return 1;
    }
    puts("rt_enum_intern_index_selfcheck: ok");
    return 0;
}
#endif
