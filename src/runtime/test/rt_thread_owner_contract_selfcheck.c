/* The C rt_thread_* handle family must be a twin of the Rust owner
 * (src/compiler_rust/runtime/src/executor.rs), because --runtime-owner picks
 * one of them per link: spawn(closure, data) runs closure(data), join waits
 * once and keeps the handle until free, a repeat join returns nil.
 * Link against runtime_thread.c's object plus its runtime dependencies
 * (the core-C composition objects). */
#ifdef NDEBUG
#error "This contract requires enabled assertions"
#endif
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include "../runtime_value.h"
#ifdef _WIN32
#include <windows.h>
#define SLEEP_MS(ms) Sleep(ms)
#else
#include <pthread.h>
#include <unistd.h>
#define SLEEP_MS(ms) usleep((ms) * 1000)
#endif

extern int64_t rt_thread_spawn_isolated(int64_t closure, int64_t data);
extern int64_t rt_thread_spawn_isolated_kind(int64_t kind, int64_t closure, int64_t data);
extern int64_t rt_thread_spawn_isolated_with_args_kind(int64_t kind, int64_t closure, int64_t data1, int64_t data2);

/* runtime_thread.c RT_WORKER_CLOSURE_*: the spawner states the word kind. */
#define KIND_ADDRESS 1
#define KIND_VALUE 2
extern int64_t rt_thread_join(int64_t handle);
extern int64_t rt_thread_is_done(int64_t handle);
extern int64_t rt_thread_id(int64_t handle);
extern void rt_thread_free(int64_t handle);

#define NIL ((int64_t)3)
#define DIRECT_MARKER 0x5344495245435446LL

static int64_t g_seen_env = 0;
static int64_t g_seen_data = 0;

/* Closure record: [0] = entry(env, data), [1] = any non-direct word. */
static int64_t record_entry(int64_t env, int64_t data) {
    g_seen_env = env;
    g_seen_data = data;
    return 42;
}

static int64_t g_slow_finished = 0; /* atomic: polled while the worker runs */

/* Direct-function worker that outlives the handle freed before it ends. */
static int64_t slow_entry(int64_t data) {
    SLEEP_MS(50);
    __atomic_store_n(&g_slow_finished, data, __ATOMIC_RELEASE);
    return data;
}

/* Two-argument direct worker (record [0] = entry, [1] = DIRECT_MARKER). */
static int64_t direct2_entry(int64_t a, int64_t b) {
    return a + b;
}

/* Direct-function record: [0] = entry(data), [1] = DIRECT_MARKER. */
static int64_t direct_entry(int64_t data) {
    return data + 8;
}

extern int64_t rt_pool_state_create_v1(int64_t capacity);
extern int64_t rt_pool_state_try_submit_i64_v1(int64_t state, int64_t entry, int64_t input);
extern int64_t rt_pool_state_try_submit_i64_kind_v1(int64_t state, int64_t kind, int64_t entry, int64_t input);
extern int64_t rt_pool_task_join_i64_v1(int64_t task);
extern int64_t rt_pool_task_release_i64_v1(int64_t task);
extern int64_t rt_pool_state_close_v1(int64_t state);
extern int64_t rt_pool_state_destroy_v1(int64_t state);

static int64_t pool_plus_one(int64_t input) { return input + 1; }
static int64_t pool_plus_thousand(int64_t input) { return input + 1000; }

#ifdef _WIN32
static int map_fixed_page(uintptr_t addr) {
    return (uintptr_t)VirtualAlloc((void*)addr, 4096, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE) == addr;
}
static void unmap_page(uintptr_t addr) { VirtualFree((void*)addr, 0, MEM_RELEASE); }
#else
#include <sys/mman.h>
static int map_fixed_page(uintptr_t addr) {
    void* p = mmap((void*)addr, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) return 0;
    if ((uintptr_t)p != addr) { munmap(p, 4096); return 0; }
    return 1;
}
static void unmap_page(uintptr_t addr) { munmap((void*)addr, 4096); }
#endif

/* rt_thread_is_done == 1 must also make the worker's plain writes visible,
 * without a join (isolated_thread_done_flag_data_race_2026-12-22). A lost
 * ordering shows as a stale value on a weak machine and always under TSan. */
static int64_t g_published[8]; /* deliberately not atomic */
static int64_t publish_entry(int64_t data) {
    for (int i = 0; i < 8; i++) g_published[i] = data + i;
    return data;
}
static void done_publishes_worker_writes(void) {
    static int64_t rec[2];
    rec[0] = (int64_t)(intptr_t)&publish_entry;
    rec[1] = DIRECT_MARKER;
    for (int64_t round = 1; round <= 64; round++) {
        int64_t h = rt_thread_spawn_isolated_kind(KIND_ADDRESS, (int64_t)(intptr_t)rec, round * 100);
        assert(h != 0);
        while (rt_thread_is_done(h) == 0) { }
        for (int i = 0; i < 8; i++) assert(g_published[i] == round * 100 + i);
        rt_thread_free(h);
    }
}

/* Concurrent joins of one handle: one waits and gets the result, the others
 * get nil. All joiners are gone before the handle is freed. */
#define JOINERS 4
typedef struct { int64_t handle; int64_t got; } Joiner;
#ifdef _WIN32
static DWORD WINAPI joiner_main(LPVOID raw) { Joiner* j = (Joiner*)raw; j->got = rt_thread_join(j->handle); return 0; }
#else
static void* joiner_main(void* raw) { Joiner* j = (Joiner*)raw; j->got = rt_thread_join(j->handle); return NULL; }
#endif
static int64_t nap_entry(int64_t data) { SLEEP_MS(2); return data; }
static void concurrent_joins_have_one_winner(void) {
    static int64_t rec[2];
    rec[0] = (int64_t)(intptr_t)&nap_entry;
    rec[1] = DIRECT_MARKER;
    for (int round = 0; round < 32; round++) {
        Joiner j[JOINERS];
        int64_t h = rt_thread_spawn_isolated_kind(KIND_ADDRESS, (int64_t)(intptr_t)rec, 4242);
        assert(h != 0);
#ifdef _WIN32
        HANDLE t[JOINERS];
#else
        pthread_t t[JOINERS];
#endif
        for (int i = 0; i < JOINERS; i++) {
            j[i] = (Joiner){ h, -1 };
#ifdef _WIN32
            t[i] = CreateThread(NULL, 0, joiner_main, &j[i], 0, NULL);
            assert(t[i] != NULL);
#else
            const int rc = pthread_create(&t[i], NULL, joiner_main, &j[i]);
            assert(rc == 0);
#endif
        }
        int winners = 0;
        for (int i = 0; i < JOINERS; i++) {
#ifdef _WIN32
            WaitForSingleObject(t[i], INFINITE);
            CloseHandle(t[i]);
#else
            pthread_join(t[i], NULL);
#endif
            assert(j[i].got == 4242 || j[i].got == NIL);
            winners += j[i].got == 4242;
        }
        assert(winners == 1);
        assert(rt_thread_id(h) != 0); /* the id survives the join */
        rt_thread_free(h);
    }
}

/* thread_join_by_id (src/lib/nogc_sync_mut/concurrent/thread.spl) joins and then
 * frees. Two such callers on one handle: the one that loses the join frees while
 * the other still joins, and both free. Meanwhile new threads take the freed
 * slot; the second free must not hit them.
 * bug: isolated_thread_done_flag_data_race_2026-12-22 */
#ifdef _WIN32
static DWORD WINAPI join_free_main(LPVOID raw) {
#else
static void* join_free_main(void* raw) {
#endif
    Joiner* j = (Joiner*)raw;
    j->got = rt_thread_join(j->handle);
    rt_thread_free(j->handle);
    return 0;
}
static void concurrent_join_then_free(void) {
    static int64_t rec[2];
    rec[0] = (int64_t)(intptr_t)&nap_entry;
    rec[1] = DIRECT_MARKER;
    for (int round = 0; round < 200; round++) {
        Joiner j[2];
        int64_t h = rt_thread_spawn_isolated_kind(KIND_ADDRESS, (int64_t)(intptr_t)rec, 4242);
        assert(h != 0);
#ifdef _WIN32
        HANDLE t[2];
#else
        pthread_t t[2];
#endif
        for (int i = 0; i < 2; i++) {
            j[i] = (Joiner){ h, -1 };
#ifdef _WIN32
            t[i] = CreateThread(NULL, 0, join_free_main, &j[i], 0, NULL);
            assert(t[i] != NULL);
#else
            const int rc = pthread_create(&t[i], NULL, join_free_main, &j[i]);
            assert(rc == 0);
#endif
        }
        for (int i = 0; i < 4; i++) {
            const int64_t other = rt_thread_spawn_isolated_kind(KIND_ADDRESS, (int64_t)(intptr_t)rec, 77 + i);
            assert(other != 0 && other != h);
            assert(rt_thread_join(other) == 77 + i);
            rt_thread_free(other);
        }
        for (int i = 0; i < 2; i++) {
#ifdef _WIN32
            WaitForSingleObject(t[i], INFINITE);
            CloseHandle(t[i]);
#else
            pthread_join(t[i], NULL);
#endif
        }
        /* The loser gets nil, or 0 when the winner had already freed h. */
        assert((j[0].got == 4242) + (j[1].got == 4242) == 1);
        assert(rt_thread_join(h) == 0);
    }
}

int main(void) {
    static int64_t record[2];
    static int64_t direct[2];
    record[0] = (int64_t)(intptr_t)&record_entry;
    record[1] = 0;
    direct[0] = (int64_t)(intptr_t)&direct_entry;
    direct[1] = DIRECT_MARKER;
    static int64_t direct2[2];
    direct2[0] = (int64_t)(intptr_t)&direct2_entry;
    direct2[1] = DIRECT_MARKER;

    /* A real address of this process is never the int-tagged (addr << 3)
     * word, including above 2^47 on aarch64 PIE and with a top-byte tag. */
    assert(!rt_native_word_exceeds_user_va((uint64_t)(uintptr_t)record));
#if defined(__aarch64__)
    assert(!rt_native_word_exceeds_user_va((UINT64_C(0x5a) << 56) | (uint64_t)(uintptr_t)record));
    assert(rt_native_word_exceeds_user_va(UINT64_C(0x0000aaaaaaab0000) << 3));
#endif

    /* thread.spl shape: (closure, nil), the closure a heap-tagged value. nil
     * must not be taken as the closure. */
    int64_t h1 = rt_thread_spawn_isolated((int64_t)(intptr_t)record | 1, NIL);
    assert(h1 != 0);
    assert(rt_thread_join(h1) == 42);
    assert(g_seen_env == (int64_t)(intptr_t)record);
    assert(g_seen_data == NIL);
    assert(rt_thread_is_done(h1) == 1);
    /* Join keeps the handle: a repeat join is nil, not a stale slot. */
    assert(rt_thread_join(h1) == NIL);

    /* A second spawn must not reuse h1's slot while h1 is unfreed. */
    int64_t h2 = rt_thread_spawn_isolated_kind(KIND_ADDRESS, (int64_t)(intptr_t)direct, 7 << 3);
    assert(h2 != 0 && h2 != h1);
    rt_thread_free(h1);
    assert(rt_thread_join(h2) == (7 << 3) + 8);
    rt_thread_free(h2);

    /* Legacy (0, closure) argument order is still accepted. */
    int64_t h3 = rt_thread_spawn_isolated(0, (int64_t)(intptr_t)record | 1);
    assert(h3 != 0);
    assert(rt_thread_join(h3) == 42);
    assert(g_seen_data == NIL);
    rt_thread_free(h3);

    /* free without join detaches; let the worker finish first. */
    int64_t h4 = rt_thread_spawn_isolated_kind(KIND_ADDRESS, (int64_t)(intptr_t)direct, 0);
    assert(h4 != 0);
    while (rt_thread_is_done(h4) == 0) SLEEP_MS(1);
    assert(rt_thread_id(h4) != 0);
    rt_thread_free(h4);

    /* free before the worker finishes (thread.spl free(): "thread continues
     * running, result is discarded"): the worker owns the thread data until
     * it exits, so its result/done writes must not hit freed memory. */
    static int64_t slow[2];
    slow[0] = (int64_t)(intptr_t)&slow_entry;
    slow[1] = DIRECT_MARKER;
    int64_t h5 = rt_thread_spawn_isolated_kind(KIND_ADDRESS, (int64_t)(intptr_t)slow, 9 << 3);
    assert(h5 != 0);
    rt_thread_free(h5);
    assert(rt_thread_join(h5) == 0);
    for (int i = 0; i < 2000 && __atomic_load_n(&g_slow_finished, __ATOMIC_ACQUIRE) == 0; i++) SLEEP_MS(1);
    assert(__atomic_load_n(&g_slow_finished, __ATOMIC_ACQUIRE) == (9 << 3));
    SLEEP_MS(20);

    done_publishes_worker_writes();
    concurrent_joins_have_one_winner();
    concurrent_join_then_free();

    /* Explicit worker-closure kind (isolated_thread_raw_worker_argument_
     * heuristic_flake_2026-08-12): the spawner's kind decides, never the
     * word's value. VALUE + TAG_INT (addr << 3) is a raw native record with
     * raw i64 args, at ANY address -- no VA cutoff. */
    int64_t h6 = rt_thread_spawn_isolated_kind(KIND_VALUE, (int64_t)(intptr_t)record << 3, 5 << 3);
    assert(h6 != 0);
    assert(rt_thread_join(h6) == 42);
    assert(g_seen_env == (int64_t)(intptr_t)record);
    assert(g_seen_data == 5);
    rt_thread_free(h6);
    /* The same record under ADDRESS keeps RuntimeValue args. */
    int64_t h7 = rt_thread_spawn_isolated_kind(KIND_ADDRESS, (int64_t)(intptr_t)record, 5 << 3);
    assert(h7 != 0);
    assert(rt_thread_join(h7) == 42);
    assert(g_seen_data == (5 << 3));
    rt_thread_free(h7);
    /* Two-argument workers: raw args decoded under VALUE + TAG_INT. */
    int64_t h8 = rt_thread_spawn_isolated_with_args_kind(KIND_VALUE, (int64_t)(intptr_t)direct2 << 3, 10 << 3, 32 << 3);
    assert(h8 != 0);
    assert(rt_thread_join(h8) == 42);
    rt_thread_free(h8);
    int64_t h9 = rt_thread_spawn_isolated_with_args_kind(KIND_ADDRESS, (int64_t)(intptr_t)direct2, 10, 32);
    assert(h9 != 0);
    assert(rt_thread_join(h9) == 42);
    rt_thread_free(h9);
    /* Rejections: unknown kinds, non-callable value tags, null-page payloads,
     * and "addresses" above the user-VA ceiling. */
    assert(rt_thread_spawn_isolated_kind(0, (int64_t)(intptr_t)record, NIL) == 0);
    assert(rt_thread_spawn_isolated_kind(3, (int64_t)(intptr_t)record, NIL) == 0);
    assert(rt_thread_spawn_isolated_kind(KIND_VALUE, NIL, NIL) == 0);
    assert(rt_thread_spawn_isolated_kind(KIND_VALUE, (int64_t)(intptr_t)record | 2, NIL) == 0);
    assert(rt_thread_spawn_isolated_kind(KIND_VALUE, 4095 << 3, NIL) == 0);
    assert(rt_thread_spawn_isolated_kind(KIND_ADDRESS, (int64_t)(UINT64_C(0x00ff000000000000)), NIL) == 0);
    assert(rt_thread_spawn_isolated_with_args_kind(7, (int64_t)(intptr_t)direct2, 1, 2) == 0);

    /* Pool v1 function values follow the submitter's declared kind
     * (pool_native_function_payload_value_heuristic_2026-11-06). Records at
     * A and A << 3: the word A << 3 is both the int-tagged value of the
     * record at A and the address of the record at A << 3. */
    {
        uintptr_t low = 0, high = 0;
        for (uintptr_t base = 0x10030000u; base < 0x70000000u && !high; base += 0x01000000u) {
            if (!map_fixed_page(base)) continue;
            if (!map_fixed_page(base << 3)) { unmap_page(base); continue; }
            low = base;
            high = base << 3;
        }
        assert(high != 0);
        ((int64_t*)low)[0] = (int64_t)(intptr_t)pool_plus_one;
        ((int64_t*)low)[1] = DIRECT_MARKER;
        ((int64_t*)high)[0] = (int64_t)(intptr_t)pool_plus_thousand;
        ((int64_t*)high)[1] = DIRECT_MARKER;
        static int64_t heap_rec[2];
        heap_rec[0] = (int64_t)(intptr_t)pool_plus_one;
        heap_rec[1] = DIRECT_MARKER;
        int64_t ps = rt_pool_state_create_v1(64);
        assert(ps != 0);
        /* 1024 tasks through the legacy (VALUE) entry and 1024 through the
         * kind entry, mixing the dual-decodable word with ordinary records. */
        for (int64_t i = 0; i < 1024; i++) {
            int64_t word = (i % 2) ? (int64_t)high : ((int64_t)(intptr_t)heap_rec | 1);
            int64_t t = rt_pool_state_try_submit_i64_v1(ps, word, i);
            assert(t > 0);
            assert(rt_pool_task_join_i64_v1(t) == i + 1);
            assert(rt_pool_task_release_i64_v1(t) == 1);
        }
        for (int64_t i = 0; i < 1024; i++) {
            int64_t kind = (i % 3 == 2) ? KIND_ADDRESS : KIND_VALUE;
            int64_t word = (i % 3 == 0) ? ((int64_t)(intptr_t)heap_rec << 3) : (int64_t)high;
            int64_t want = (i % 3 == 2) ? i + 1000 : i + 1;
            int64_t t = rt_pool_state_try_submit_i64_kind_v1(ps, kind, word, i);
            assert(t > 0);
            assert(rt_pool_task_join_i64_v1(t) == want);
            assert(rt_pool_task_release_i64_v1(t) == 1);
        }
        assert(rt_pool_state_try_submit_i64_kind_v1(ps, 0, (int64_t)high, 1) == -3);
        assert(rt_pool_state_try_submit_i64_kind_v1(ps, 3, (int64_t)high, 1) == -3);
        assert(rt_pool_state_try_submit_i64_kind_v1(ps, KIND_VALUE, (int64_t)(intptr_t)heap_rec | 2, 1) == -3);
        assert(rt_pool_state_close_v1(ps) >= 0);
        assert(rt_pool_state_destroy_v1(ps) >= 0);
        unmap_page(low);
        unmap_page(high);
    }

    puts("rt_thread_owner_contract_selfcheck: ok");
    return 0;
}
