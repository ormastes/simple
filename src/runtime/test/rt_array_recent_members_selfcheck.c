/* Array handles answered from the per-thread recent-member entries: cheap for
 * several arrays, and every refusal stays.
 *
 * Bug: doc/08_tracking/bug/array_check_one_recent_member_per_thread_2026-12-23.md
 * An entry only repeats a positive answer of the registry table. Each removal
 * raises the shard's erase_epoch before the object can be freed and so voids
 * the entry. A second thread stays alive throughout, so hosts with
 * __libc_single_threaded take the shared path as well.
 *
 * Checks:
 *   1. cost (red before the change): rotating over three arrays with entries
 *      of their own runs at most 64 table lookups per 100,000 accesses with a
 *      second thread alive;
 *   2. words that are no objects, other tag bits, the inside of an object;
 *   3. a live object of another kind, a header with len > cap;
 *   4. removed in this or another thread, freed, address used again;
 *   5. a slab float (no table entry, its release raises no epoch) is never
 *      remembered and is refused once released;
 *   6. a forked child removes an array the parent had remembered;
 *   7. removal while eight threads read.
 *
 * Build + run on Linux: scripts/check/check-runtime-hotpath-selfchecks.shs
 * Windows (llvm-mingw): clang -std=gnu11 -O2 -Isrc/runtime -Wl,--gc-sections
 *     -Wl,-Xlink=-force:unresolved <this file> -lpthread
 */
#define RT_IMMORTAL_TABLE_PROBE_COUNTER 1
#include "../runtime_native.c"
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#if !defined(_WIN32)
#include <sys/wait.h>
#include <unistd.h>
#endif
static atomic_int failures;
#define CHECK(c, m) do { if (!(c)) { atomic_fetch_add(&failures, 1); fprintf(stderr, "FAIL line %d: %s\n", __LINE__, m); } } while (0)
#define HOT(v) rt_core_array_ptr_hot((SplArray*)(uintptr_t)(v))
#define N 40 /* more arrays than entries, so entries are shared and replaced */
#define ROUNDS 20000
#define READERS 8
static RtCoreArray* arr[N];
static atomic_int stop_idle, round_no, erased_round, readers_seen, race_misses, race_stale;
static RtCoreArray* victim;
static RtCoreArray* fresh(void) { RtCoreArray* a = rt_core_as_array((int64_t)(uintptr_t)rt_array_new(4)); CHECK(a, "new array"); return a; }
static _Alignas(256) unsigned char no_object[256];
static void* idle(void* x) { while (!atomic_load(&stop_idle)) sched_yield(); return x; }
static void* erase_other(void* p) { CHECK(rt_core_unregister_immortal_ptr(p), "erase in other thread"); return NULL; }
static void* reader(void* x) {
    uint64_t s = (uint64_t)(uintptr_t)x * 7919 + 1;
    for (int r = 1; r <= ROUNDS; r++) {
        while (atomic_load(&round_no) != r) sched_yield();
        int seen = 0;
        for (;;) {
            int gone = atomic_load(&erased_round) == r;   /* read BEFORE the lookup */
            RtCoreArray* v = HOT(victim);
            if (gone) { if (v) atomic_fetch_add(&race_stale, 1); break; }
            if (v && !seen) { seen = 1; atomic_fetch_add(&readers_seen, 1); }
            s = s * 6364136223846793005ULL + 1442695040888963407ULL;
            RtCoreArray* a = arr[(s >> 33) % N];
            if (HOT(a) != a) atomic_fetch_add(&race_misses, 1);
        }
        atomic_fetch_add(&readers_seen, 1);
    }
    return NULL;
}
static void check_cost(void) {
    /* Two arrays that share an entry replace each other; take three that do not. */
    RtCoreArray* a[3]; int n = 0; unsigned used = 0;
    while (n < 3) { RtCoreArray* x = fresh(); unsigned e = 1u << (((uintptr_t)x >> 4) & 15); if (!(used & e)) { used |= e; a[n++] = x; } }
    uint64_t before = atomic_load(&core_immortal_table_probe_count);
    int ok = 1;
    for (int i = 0; i < 100000; i++) ok &= HOT(a[i % 3]) == a[i % 3];
    uint64_t probes = atomic_load(&core_immortal_table_probe_count) - before;
    printf("cost: 100000 accesses to 3 arrays ran %llu table lookups\n", (unsigned long long)probes);
    CHECK(ok, "array lost"); CHECK(probes <= 64, "a table lookup per access");
}
/* Slab floats are found by address range and kind, never through the table. */
static void check_slab_float(void) {
#if defined(RT_CORE_FLOAT_SLAB_CHUNK_BYTES)
    for (int i = 0; i < 64; i++) {
        int64_t v = rt_value_float(1.5 + i);
        void* f = (void*)((uintptr_t)v & ~(uintptr_t)RT_VALUE_TAG_MASK);
        CHECK(core_float_slab_live(f), "not a slab float: this case tests nothing");
        CHECK(rt_core_is_registered_immortal_ptr(f) && rt_core_is_registered_immortal_ptr(f), "live slab float refused");
        CHECK(!HOT(v) && !HOT(f), "slab float accepted as array");
#if defined(RT_CORE_IMMORTAL_RECENT_MEMBERS)
        CHECK(!core_immortal_recent_member_has((uintptr_t)f), "slab float remembered");
#endif
        CHECK(rt_core_unregister_immortal_ptr(f), "release slab float");
        CHECK(!rt_core_is_registered_immortal_ptr(f) && !HOT(v), "released slab float accepted");
    }
    puts("slab float: checked");
#else
    puts("slab float: this platform has no float slab");
#endif
}
/* A forked child erases what the parent's thread had remembered. */
static void check_fork_child(void) {
#if !defined(_WIN32)
    RtCoreArray* a = fresh(); RtCoreArray* b = fresh();
    CHECK(HOT(a) == a && HOT(b) == b, "warm");
    fflush(stdout); fflush(stderr);
    pid_t pid = fork();
    if (pid == 0) {
        spl_immortal_registry_freeze_for_fork_child_v1();
        int bad = HOT(a) != a || HOT(b) != b;
        bad |= !rt_core_unregister_immortal_ptr(a);
        bad |= HOT(a) != NULL || HOT(b) != b;
        _exit(bad);
    }
    int st = -1;
    CHECK(pid > 0 && waitpid(pid, &st, 0) == pid && WIFEXITED(st) && WEXITSTATUS(st) == 0, "forked child");
    CHECK(HOT(a) == a, "the child's removal reached the parent");
    puts("forked child: checked");
#else
    puts("forked child: no fork on this platform");
#endif
}
int main(void) {
    pthread_t t, rd[READERS];
    pthread_create(&t, NULL, idle, NULL);
    check_cost();
    check_slab_float();
    check_fork_child();
    /* words that are no objects, before and after real arrays filled the entries */
    for (int i = 0; i < N; i++) arr[i] = fresh();
    for (int pass = 0; pass < 2; pass++) {
        int64_t bad[] = { 0, 1, 8, 9, 17, 4095, -7, -1, 0x500000000001LL, 0x500000000010LL, INT64_MIN + 1 };
        for (size_t i = 0; i < sizeof bad / sizeof *bad; i++) CHECK(!HOT(bad[i]), "word that is no object");
        for (int i = 0; i < N; i++) {
            CHECK(HOT(arr[i]) == arr[i] && HOT(arr[i]) == arr[i], "array lost");
            CHECK(HOT((uintptr_t)arr[i] | RT_VALUE_TAG_HEAP) == arr[i], "tagged alias lost");
            for (int k = 2; k < 8; k++) CHECK(!HOT((uintptr_t)arr[i] | k), "other tag accepted");
            CHECK(!HOT((uintptr_t)arr[i] + 8), "inside of an object accepted");
            CHECK(!HOT((uintptr_t)no_object + ((uintptr_t)arr[i] & 0xf0)), "address with the same entry accepted");
        }
    }
    /* a live object of another kind, and a broken header, although remembered */
    RtCoreArray* a = fresh(); CHECK(HOT(a) == a, "warm");
    a->kind = RT_VALUE_HEAP_STRING; CHECK(!HOT(a), "other kind accepted"); a->kind = RT_VALUE_HEAP_ARRAY;
    int64_t len = a->len; a->len = a->cap + 1; CHECK(!HOT(a), "len > cap accepted"); a->len = len; CHECK(HOT(a) == a, "restored");
    /* removed here; same address used again for another kind; then for an array */
    CHECK(rt_core_unregister_immortal_ptr(a), "erase"); CHECK(!HOT(a), "removed array accepted (same thread)");
    a->kind = RT_VALUE_HEAP_STRING; rt_core_register_immortal_ptr(a); CHECK(!HOT(a), "reused address accepted");
    a->kind = RT_VALUE_HEAP_ARRAY; CHECK(HOT(a) == a, "new array refused");
    /* removed by another thread */
    pthread_t e; pthread_create(&e, NULL, erase_other, a); pthread_join(e, NULL);
    CHECK(!HOT(a), "removed array accepted (other thread)");
    /* a really freed array */
    RtCoreArray* f = fresh(); CHECK(HOT(f) == f, "warm"); rt_array_free((SplArray*)f); CHECK(!HOT(f), "freed array accepted");
    /* removal while eight threads read: no reader that knows of it may still accept; the others stay valid */
    victim = fresh();
    for (int i = 0; i < READERS; i++) pthread_create(&rd[i], NULL, reader, (void*)(uintptr_t)i);
    for (int r = 1; r <= ROUNDS; r++) {
        atomic_store(&readers_seen, 0); atomic_store(&round_no, r);
        while (atomic_load(&readers_seen) < READERS) sched_yield();          /* every reader has it remembered */
        rt_core_unregister_immortal_ptr(victim); atomic_store(&erased_round, r);
        while (atomic_load(&readers_seen) < 2 * READERS) sched_yield();
        rt_core_register_immortal_ptr(victim);
    }
    for (int i = 0; i < READERS; i++) pthread_join(rd[i], NULL);
    CHECK(!atomic_load(&race_stale), "removed array accepted during the race");
    CHECK(!atomic_load(&race_misses), "live array refused during the race");
    atomic_store(&stop_idle, 1); pthread_join(t, NULL);
    printf("%s: recent array members, stale=%d missed=%d failures=%d\n", failures ? "FAILED" : "PASS", race_stale, race_misses, failures);
    return failures != 0;
}
