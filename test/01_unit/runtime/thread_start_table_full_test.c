#ifdef NDEBUG
#error Assertions must remain enabled
#endif

#include <assert.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>

#include "runtime_thread.h"

/* Minimal closure/value stubs for standalone runtime_thread.c link. */
int64_t rt_closure_func_ptr(int64_t closure) { (void)closure; return 0; }
int64_t rt_closure_retain(int64_t closure) { (void)closure; return 0; }
int64_t rt_closure_release(int64_t closure) { (void)closure; return 0; }
int64_t rt_value_int(int64_t v) { return v << 3; }
int64_t rt_value_unbox_int(int64_t v) { return ((uint64_t)v & 7u) == 0 ? v >> 3 : v; } /* no wide boxes here */

static atomic_int g_invocations = 0;

static int64_t worker_isolated(int64_t arg) {
    atomic_fetch_add_explicit(&g_invocations, 1, memory_order_seq_cst);
    return arg + 100;
}

static int64_t worker_with_args(int64_t a, int64_t b) {
    atomic_fetch_add_explicit(&g_invocations, 1, memory_order_seq_cst);
    return a + b;
}

int main(void) {
    enum { MAX_CAP_PROBE = 8192 };
    int64_t mutexes[MAX_CAP_PROBE];
    int initial_count = 0;

    spl_thread_init();

    /* Fill runtime_thread.c handle table via spl_mutex_create() until it returns 0. */
    while (initial_count < MAX_CAP_PROBE) {
        int64_t m = spl_mutex_create();
        if (m == 0) {
            break;
        }
        mutexes[initial_count++] = m;
    }
    assert(initial_count > 0 && initial_count < MAX_CAP_PROBE);

    /* Attempt both spawn entrypoints while the handle table is full. */
    int64_t fail_h1 = rt_thread_spawn_isolated((int64_t)(intptr_t)&worker_isolated, 7);
    int64_t fail_h2 = rt_thread_spawn_isolated_with_args(
        (int64_t)(intptr_t)&worker_with_args, 10LL << 3, 20LL << 3);
    assert(fail_h1 == 0);
    assert(fail_h2 == 0);

    /* Give any erroneously started OS threads time to execute; none may run. */
    rt_thread_sleep(50);
    assert(atomic_load_explicit(&g_invocations, memory_order_seq_cst) == 0);

    /* Free one mutex slot and verify spawning succeeds and joins cleanly. */
    int live_count = initial_count - 1;
    spl_mutex_destroy(mutexes[live_count]);

    int64_t h1 = rt_thread_spawn_isolated((int64_t)(intptr_t)&worker_isolated, 7);
    assert(h1 > 0);
    assert(rt_thread_join(h1) == 107);
    assert(atomic_load_explicit(&g_invocations, memory_order_seq_cst) == 1);
    rt_thread_free(h1);
    rt_thread_free(h1); /* idempotent double-free guard */

    int64_t h2 = rt_thread_spawn_isolated_with_args(
        (int64_t)(intptr_t)&worker_with_args, 10LL << 3, 20LL << 3);
    assert(h2 > 0);
    assert(rt_thread_join(h2) == 30);
    assert(atomic_load_explicit(&g_invocations, memory_order_seq_cst) == 2);
    rt_thread_free(h2);

    /* Free remaining mutex handles. */
    for (int i = 0; i < live_count; i++) {
        spl_mutex_destroy(mutexes[i]);
    }

    /* Verify full handle table capacity is restored (zero leaks). */
    int restored_count = 0;
    while (restored_count < MAX_CAP_PROBE) {
        int64_t m = spl_mutex_create();
        if (m == 0) {
            break;
        }
        mutexes[restored_count++] = m;
    }
    assert(restored_count == initial_count);
    for (int i = 0; i < restored_count; i++) {
        spl_mutex_destroy(mutexes[i]);
    }

    /* Invalid handle boundaries must fail closed without touching g_freelist. */
    assert(rt_thread_join(0) == 0);
    assert(rt_thread_join(-1) == 0);
    assert(rt_thread_id(0) == 0);
    assert(rt_thread_is_done(0) == 1);
    rt_thread_free(0);
    rt_thread_free(-1);
    rt_thread_free(99999);

    printf("PASS: thread_start_table_full capacity=%d\n", initial_count);
    return 0;
}
