/* C runtime provider test for rt_rwlock_* and tagged rt_thread_local_{get,set}.
 * Compiled and linked directly against core-C runtime_native.c + runtime_thread.c. */
#include "runtime_thread.h"
#include "runtime_value.h"

#include <inttypes.h>
#include <limits.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern int64_t rt_string_new(const uint8_t* data, uint64_t len);
extern int64_t rt_heap_registry_count(void);
extern int64_t rt_rwlock_new(int64_t initial);
extern int64_t rt_rwlock_read(int64_t handle);
extern int64_t rt_rwlock_try_read(int64_t handle);
extern int64_t rt_rwlock_write(int64_t handle);
extern int64_t rt_rwlock_try_write(int64_t handle);
extern int64_t rt_rwlock_set(int64_t handle, int64_t new_value);
extern void rt_rwlock_free(int64_t handle);

static _Atomic int g_checks = 0;
static _Atomic int g_failures = 0;

static void expect_i64(const char* name, int64_t actual, int64_t expected) {
    atomic_fetch_add(&g_checks, 1);
    if (actual != expected) {
        fprintf(stderr, "FAIL %s: got %" PRId64 " (0x%" PRIx64 "), expected %" PRId64 " (0x%" PRIx64 ")\n",
                name, actual, (uint64_t)actual, expected, (uint64_t)expected);
        atomic_fetch_add(&g_failures, 1);
    }
}

static void expect_true(const char* name, int cond) {
    expect_i64(name, cond ? 1 : 0, 1);
}

static int64_t make_test_string(const char* s) {
    uint64_t len = 0;
    while (s[len] != '\0') len++;
    return rt_string_new((const uint8_t*)s, len);
}

static void test_rwlock_basic_and_guards(void) {
    int64_t base_count = rt_heap_registry_count();
    int64_t s_init = make_test_string("rw-init");
    int64_t s_next = make_test_string("rw-next");
    expect_true("string init heap", ((uint64_t)s_init & TAG_MASK) == TAG_HEAP);
    expect_true("string next heap", ((uint64_t)s_next & TAG_MASK) == TAG_HEAP);

    int64_t rw0 = rt_rwlock_new(0);
    int64_t rw_nil = rt_rwlock_new((int64_t)RT_NIL);
    int64_t rw_neg = rt_rwlock_new(-42);
    int64_t rw_str = rt_rwlock_new(s_init);
    expect_true("rw0 heap", ((uint64_t)rw0 & TAG_MASK) == TAG_HEAP);
    expect_true("rw_nil heap", ((uint64_t)rw_nil & TAG_MASK) == TAG_HEAP);
    expect_true("rw_neg heap", ((uint64_t)rw_neg & TAG_MASK) == TAG_HEAP);
    expect_true("rw_str heap", ((uint64_t)rw_str & TAG_MASK) == TAG_HEAP);
    expect_i64("heap registry incremented for 4 rwlocks + 2 strings",
               rt_heap_registry_count(), base_count + 6);

    expect_i64("rw0 read", rt_rwlock_read(rw0), 0);
    expect_i64("rw0 try_read", rt_rwlock_try_read(rw0), 0);
    expect_i64("rw_nil read", rt_rwlock_read(rw_nil), (int64_t)RT_NIL);
    expect_i64("rw_neg read", rt_rwlock_read(rw_neg), -42);
    expect_i64("rw_str read", rt_rwlock_read(rw_str), s_init);
    expect_i64("rw_str write", rt_rwlock_write(rw_str), s_init);
    expect_i64("rw_str try_write", rt_rwlock_try_write(rw_str), s_init);

    expect_i64("rw_str set next", rt_rwlock_set(rw_str, s_next), 1);
    expect_i64("rw_str read after set", rt_rwlock_read(rw_str), s_next);
    expect_i64("rw0 set INT64_MIN", rt_rwlock_set(rw0, INT64_MIN), 1);
    expect_i64("rw0 read INT64_MIN", rt_rwlock_try_read(rw0), INT64_MIN);
    expect_i64("rw0 set RT_NIL", rt_rwlock_set(rw0, (int64_t)RT_NIL), 1);
    expect_i64("rw0 read RT_NIL", rt_rwlock_read(rw0), (int64_t)RT_NIL);
    expect_i64("rw0 set back to 0", rt_rwlock_set(rw0, 0), 1);
    expect_i64("rw0 read 0", rt_rwlock_read(rw0), 0);

    /* Invalid, unmapped-integer, and foreign heap handles must not dereference. */
    const int64_t bad_handles[] = {0, (int64_t)RT_NIL, (int64_t)-7, 0x1000001LL, s_init};
    for (size_t i = 0; i < sizeof(bad_handles) / sizeof(bad_handles[0]); i++) {
        int64_t bad = bad_handles[i];
        expect_i64("bad read", rt_rwlock_read(bad), (int64_t)RT_NIL);
        expect_i64("bad try_read", rt_rwlock_try_read(bad), (int64_t)RT_NIL);
        expect_i64("bad write", rt_rwlock_write(bad), (int64_t)RT_NIL);
        expect_i64("bad try_write", rt_rwlock_try_write(bad), (int64_t)RT_NIL);
        expect_i64("bad set", rt_rwlock_set(bad, 123), 0);
        rt_rwlock_free(bad);
    }
    expect_i64("foreign string intact in registry", rt_heap_registry_count(), base_count + 6);

    /* Free and check double-free + post-free safety + count decrement. */
    rt_rwlock_free(rw0);
    rt_rwlock_free(rw0);
    expect_i64("stale read", rt_rwlock_read(rw0), (int64_t)RT_NIL);
    expect_i64("stale try_read", rt_rwlock_try_read(rw0), (int64_t)RT_NIL);
    expect_i64("stale write", rt_rwlock_write(rw0), (int64_t)RT_NIL);
    expect_i64("stale try_write", rt_rwlock_try_write(rw0), (int64_t)RT_NIL);
    expect_i64("stale set", rt_rwlock_set(rw0, 77), 0);

    rt_rwlock_free(rw_nil);
    rt_rwlock_free(rw_neg);
    rt_rwlock_free(rw_str);
    expect_i64("heap registry restored to base + 2 strings", rt_heap_registry_count(), base_count + 2);

    /* Registry growth & shrink across 200 handles. */
    int64_t batch[200];
    for (int i = 0; i < 200; i++) {
        batch[i] = rt_rwlock_new((int64_t)i * 8 + 3);
        expect_true("batch rw heap", ((uint64_t)batch[i] & TAG_MASK) == TAG_HEAP);
    }
    expect_i64("batch count", rt_heap_registry_count(), base_count + 202);
    for (int i = 0; i < 200; i += 2) {
        rt_rwlock_free(batch[i]);
    }
    for (int i = 1; i < 200; i += 2) {
        expect_i64("odd live after even frees", rt_rwlock_read(batch[i]), (int64_t)i * 8 + 3);
        rt_rwlock_free(batch[i]);
    }
    expect_i64("batch count restored", rt_heap_registry_count(), base_count + 2);
}

typedef struct {
    int64_t handle;
    int worker_id;
    int iterations;
    _Atomic int* stop_flag;
} RwContentionArg;

static void* rw_reader_worker(void* opaque) {
    RwContentionArg* arg = (RwContentionArg*)opaque;
    for (int i = 0; i < arg->iterations; i++) {
        int64_t v1 = rt_rwlock_read(arg->handle);
        int64_t v2 = rt_rwlock_try_read(arg->handle);
        expect_true("live read valid", v1 >= 1 && v1 <= 10000);
        if (v2 != (int64_t)RT_NIL) {
            expect_true("live try_read valid", v2 >= 1 && v2 <= 10000);
        }
    }
    return NULL;
}

static void* rw_writer_worker(void* opaque) {
    RwContentionArg* arg = (RwContentionArg*)opaque;
    for (int i = 0; i < arg->iterations; i++) {
        int64_t next = (int64_t)((i + arg->worker_id) % 5000) + 1;
        expect_i64("live writer set", rt_rwlock_set(arg->handle, next), 1);
        int64_t w = rt_rwlock_write(arg->handle);
        expect_true("live writer write valid", w >= 1 && w <= 10000);
        int64_t tw = rt_rwlock_try_write(arg->handle);
        if (tw != (int64_t)RT_NIL) {
            expect_true("live try_write valid", tw >= 1 && tw <= 10000);
        }
    }
    return NULL;
}

static void* rw_race_free_worker(void* opaque) {
    RwContentionArg* arg = (RwContentionArg*)opaque;
    for (int i = 0; i < arg->iterations; i++) {
        int64_t v = (i & 1) ? rt_rwlock_read(arg->handle) : rt_rwlock_try_read(arg->handle);
        expect_true("race read value valid or RT_NIL", v == (int64_t)RT_NIL || v == 42 || v == 99);
        (void)rt_rwlock_set(arg->handle, 99);
        if (i == arg->iterations / 2 && arg->worker_id == 0) {
            rt_rwlock_free(arg->handle);
        }
    }
    return NULL;
}

static void test_rwlock_concurrency_and_free_race(void) {
    int64_t before = rt_heap_registry_count();
    int64_t rw = rt_rwlock_new(1);
    expect_true("contention rw heap", ((uint64_t)rw & TAG_MASK) == TAG_HEAP);

    pthread_t readers[6];
    pthread_t writers[2];
    RwContentionArg r_args[6];
    RwContentionArg w_args[2];

    for (int i = 0; i < 6; i++) {
        r_args[i] = (RwContentionArg){rw, i, 400, NULL};
        expect_i64("create reader", pthread_create(&readers[i], NULL, rw_reader_worker, &r_args[i]), 0);
    }
    for (int i = 0; i < 2; i++) {
        w_args[i] = (RwContentionArg){rw, i, 200, NULL};
        expect_i64("create writer", pthread_create(&writers[i], NULL, rw_writer_worker, &w_args[i]), 0);
    }
    for (int i = 0; i < 6; i++) pthread_join(readers[i], NULL);
    for (int i = 0; i < 2; i++) pthread_join(writers[i], NULL);
    rt_rwlock_free(rw);
    expect_i64("contention count restored", rt_heap_registry_count(), before);

    /* Concurrent free vs read/try_read/set stress. */
    for (int round = 0; round < 64; round++) {
        int64_t h = rt_rwlock_new(42);
        pthread_t threads[4];
        RwContentionArg args[4];
        for (int i = 0; i < 4; i++) {
            args[i] = (RwContentionArg){h, i, 30, NULL};
            expect_i64("create race thread", pthread_create(&threads[i], NULL, rw_race_free_worker, &args[i]), 0);
        }
        rt_rwlock_free(h);
        rt_rwlock_free(h);
        for (int i = 0; i < 4; i++) pthread_join(threads[i], NULL);
    }
    expect_i64("race free count restored", rt_heap_registry_count(), before);
}

typedef struct {
    int64_t h_tag_only;
    int64_t h_i64_first;
    int64_t h_tag_first;
    int id;
} TlsWorkerArg;

static void* tls_worker(void* opaque) {
    TlsWorkerArg* arg = (TlsWorkerArg*)opaque;
    expect_i64("worker tag_only initial RT_NIL", rt_thread_local_get(arg->h_tag_only), (int64_t)RT_NIL);
    expect_i64("worker i64_first tagged initial RT_NIL", rt_thread_local_get(arg->h_i64_first), (int64_t)RT_NIL);
    expect_i64("worker i64_first raw initial 0", rt_thread_local_get_i64(arg->h_i64_first), 0);
    expect_i64("worker tag_first tagged initial RT_NIL", rt_thread_local_get(arg->h_tag_first), (int64_t)RT_NIL);
    expect_i64("worker tag_first raw initial 0", rt_thread_local_get_i64(arg->h_tag_first), 0);

    int64_t tag_v = (arg->id == 0) ? 0 : ((int64_t)arg->id * 100 + 8);
    int64_t i64_v = (int64_t)(0x4000000000000000ULL ^ (uint64_t)(arg->id + 1));
    rt_thread_local_set(arg->h_tag_only, tag_v);
    rt_thread_local_set_i64(arg->h_i64_first, i64_v);
    rt_thread_local_set(arg->h_i64_first, tag_v + 16);
    rt_thread_local_set(arg->h_tag_first, tag_v + 32);
    rt_thread_local_set_i64(arg->h_tag_first, -i64_v);

    expect_i64("worker tag_only read", rt_thread_local_get(arg->h_tag_only), tag_v);
    expect_i64("worker i64_first raw read", rt_thread_local_get_i64(arg->h_i64_first), i64_v);
    expect_i64("worker i64_first tagged read", rt_thread_local_get(arg->h_i64_first), tag_v + 16);
    expect_i64("worker tag_first tagged read", rt_thread_local_get(arg->h_tag_first), tag_v + 32);
    expect_i64("worker tag_first raw read", rt_thread_local_get_i64(arg->h_tag_first), -i64_v);

    rt_thread_local_set(arg->h_tag_only, (int64_t)RT_NIL);
    expect_i64("worker tag_only reset RT_NIL", rt_thread_local_get(arg->h_tag_only), (int64_t)RT_NIL);
    return NULL;
}

static void test_tagged_tls(void) {
    /* Invalid handles never crash and always return RT_NIL / 0. */
    const int64_t bad[] = {0, -1, (int64_t)RT_NIL, 0x7fffffffffffffffLL};
    for (size_t i = 0; i < sizeof(bad) / sizeof(bad[0]); i++) {
        expect_i64("bad tls get", rt_thread_local_get(bad[i]), (int64_t)RT_NIL);
        expect_i64("bad tls get_i64", rt_thread_local_get_i64(bad[i]), 0);
        rt_thread_local_set(bad[i], 123);
        rt_thread_local_set_i64(bad[i], 456);
        rt_thread_local_free(bad[i]);
    }

    int64_t h_tag_only = rt_thread_local_new();
    int64_t h_i64_first = rt_thread_local_new();
    int64_t h_tag_first = rt_thread_local_new();
    expect_true("tls handles > 0", h_tag_only > 0 && h_i64_first > 0 && h_tag_first > 0);

    /* Writing RT_NIL before any non-NIL write stays RT_NIL and leaves i64 isolated. */
    rt_thread_local_set(h_tag_only, (int64_t)RT_NIL);
    expect_i64("untouched tag_only after set RT_NIL", rt_thread_local_get(h_tag_only), (int64_t)RT_NIL);
    expect_i64("tag_only get_i64 still 0", rt_thread_local_get_i64(h_tag_only), 0);

    /* Bit-pattern fidelity including 0 vs RT_NIL (0x3), INT64_MIN, INT64_MAX, and heap string. */
    int64_t str = make_test_string("tls-tagged");
    const int64_t patterns[] = {0, (int64_t)RT_TRUE, (int64_t)RT_FALSE, -7, INT64_MIN, INT64_MAX, str, (int64_t)RT_NIL};
    for (size_t i = 0; i < sizeof(patterns) / sizeof(patterns[0]); i++) {
        rt_thread_local_set(h_tag_only, patterns[i]);
        expect_i64("tag_only pattern roundtrip", rt_thread_local_get(h_tag_only), patterns[i]);
    }

    /* Mixed ABI order A: i64 first, then tagged. */
    rt_thread_local_set_i64(h_i64_first, 0x1111222233334444LL);
    expect_i64("i64_first before tagged still RT_NIL", rt_thread_local_get(h_i64_first), (int64_t)RT_NIL);
    rt_thread_local_set(h_i64_first, str);
    expect_i64("i64_first raw preserved", rt_thread_local_get_i64(h_i64_first), 0x1111222233334444LL);
    expect_i64("i64_first tagged preserved", rt_thread_local_get(h_i64_first), str);

    /* Mixed ABI order B: tagged first, then i64. */
    rt_thread_local_set(h_tag_first, 0);
    expect_i64("tag_first before i64 still 0", rt_thread_local_get_i64(h_tag_first), 0);
    expect_i64("tag_first 0 distinct from RT_NIL", rt_thread_local_get(h_tag_first), 0);
    rt_thread_local_set_i64(h_tag_first, (int64_t)RT_NIL);
    expect_i64("tag_first raw RT_NIL preserved", rt_thread_local_get_i64(h_tag_first), (int64_t)RT_NIL);
    expect_i64("tag_first tagged 0 preserved", rt_thread_local_get(h_tag_first), 0);

    pthread_t workers[6];
    TlsWorkerArg w_args[6];
    for (int i = 0; i < 6; i++) {
        w_args[i] = (TlsWorkerArg){h_tag_only, h_i64_first, h_tag_first, i};
        expect_i64("create tls worker", pthread_create(&workers[i], NULL, tls_worker, &w_args[i]), 0);
    }
    for (int i = 0; i < 6; i++) pthread_join(workers[i], NULL);

    /* Main thread slots must remain isolated after worker mutations. */
    expect_i64("main tag_only isolated", rt_thread_local_get(h_tag_only), (int64_t)RT_NIL);
    expect_i64("main i64_first raw isolated", rt_thread_local_get_i64(h_i64_first), 0x1111222233334444LL);
    expect_i64("main i64_first tag isolated", rt_thread_local_get(h_i64_first), str);
    expect_i64("main tag_first tag isolated", rt_thread_local_get(h_tag_first), 0);
    expect_i64("main tag_first raw isolated", rt_thread_local_get_i64(h_tag_first), (int64_t)RT_NIL);

    /* Stale handle safety after free. */
    rt_thread_local_free(h_tag_only);
    rt_thread_local_free(h_tag_only);
    rt_thread_local_free(h_i64_first);
    rt_thread_local_free(h_tag_first);
    expect_i64("freed tag_only get", rt_thread_local_get(h_tag_only), (int64_t)RT_NIL);
    expect_i64("freed i64_first get_i64", rt_thread_local_get_i64(h_i64_first), 0);
    rt_thread_local_set(h_tag_only, 42);
    expect_i64("freed set ignored", rt_thread_local_get(h_tag_only), (int64_t)RT_NIL);

    /* Churn > PTHREAD_KEYS_MAX handles to prove single-key primary + lazy extra key reclamation. */
    for (int i = 0; i < 1500; i++) {
        int64_t h = rt_thread_local_new();
        expect_true("churn handle > 0", h > 0);
        rt_thread_local_set(h, (int64_t)i * 8);
        if ((i & 3) == 0) {
            rt_thread_local_set_i64(h, (int64_t)i);
        }
        rt_thread_local_free(h);
    }
}

int main(void) {
    test_rwlock_basic_and_guards();
    test_rwlock_concurrency_and_free_race();
    test_tagged_tls();

    int total_checks = atomic_load(&g_checks);
    int total_failures = atomic_load(&g_failures);
    if (total_failures != 0) {
        fprintf(stderr, "FAIL: %d failure(s) out of %d checks\n", total_failures, total_checks);
        return 1;
    }
    printf("PASS: rwlock and tagged TLS C provider (%d checks)\n", total_checks);
    return 0;
}
