/* Concurrency & contract selfcheck for rt_phase_cell_wait_u32_v1 / rt_phase_cell_wake_v1.
 *
 * Build & run:
 *   cc -O2 -pthread -Isrc/runtime \
 *     src/runtime/test/rt_phase_cell_wait_selfcheck.c \
 *     src/runtime/runtime_thread.c \
 *     src/runtime/test/rt_pool_characterization_stubs.c \
 *     -o /tmp/rt_phase_cell_wait_selfcheck && /tmp/rt_phase_cell_wait_selfcheck
 */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include "../runtime_thread.h"

#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>

#define STATE_PENDING   0u
#define STATE_CLAIMED   1u
#define STATE_PUBLISHED 2u
#define STATE_FAILED    3u
#define HAS_WAITERS_BIT 4u
#define ATTEMPT_SHIFT   3u

static int g_checks = 0;
static int g_fails = 0;

#define CHECK(cond, msg) do { \
    g_checks++; \
    if (!(cond)) { \
        fprintf(stderr, "FAIL: %s (line %d)\n", msg, __LINE__); \
        g_fails++; \
    } \
} while (0)

static int64_t ptr_i64(const volatile uint32_t* p) {
    return (int64_t)(uintptr_t)p;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void test_alignment_and_mismatch_and_timeout(void) {
    uint8_t buf[16];
    uintptr_t base = (uintptr_t)buf;
    uintptr_t aligned = (base + 3u) & ~(uintptr_t)3u;
    uint32_t* word = (uint32_t*)aligned;
    *word = STATE_CLAIMED | (1u << ATTEMPT_SHIFT);

    CHECK(rt_phase_cell_wait_u32_v1(0, 0, -1) == -1, "null ptr wait returns -1");
    CHECK(rt_phase_cell_wake_v1(0, 1) == -1, "null ptr wake returns -1");
    CHECK(rt_phase_cell_wait_u32_v1((int64_t)(aligned + 1u), 0, -1) == -1, "unaligned+1 wait returns -1");
    CHECK(rt_phase_cell_wait_u32_v1((int64_t)(aligned + 2u), 0, -1) == -1, "unaligned+2 wait returns -1");
    CHECK(rt_phase_cell_wait_u32_v1((int64_t)(aligned + 3u), 0, -1) == -1, "unaligned+3 wait returns -1");
    CHECK(rt_phase_cell_wake_v1((int64_t)(aligned + 1u), 1) == -1, "unaligned+1 wake returns -1");

    CHECK(rt_phase_cell_wake_v1(ptr_i64(word), 0) == 0, "wake count=0 returns 0");
    CHECK(rt_phase_cell_wait_u32_v1(ptr_i64(word), 99, -1) == 1, "value mismatch returns 1");
    CHECK(rt_phase_cell_wait_u32_v1(ptr_i64(word), 99, INT64_MAX) == 1, "max timeout mismatch returns 1");
    CHECK(rt_phase_cell_wait_u32_v1(ptr_i64(word), (int64_t)*word, 0) == 2, "timeout=0 returns 2");

    uint64_t t0 = now_ns();
    int64_t rc = rt_phase_cell_wait_u32_v1(ptr_i64(word), (int64_t)*word, 5000000LL);
    uint64_t elapsed = now_ns() - t0;
    CHECK(rc == 2, "5ms timeout returns 2");
    CHECK(elapsed >= 1000000ULL, "5ms timeout waited at least 1ms");
}

typedef struct {
    volatile uint32_t* word;
    uint32_t initial_expected;
    int wake_observations;
    uint32_t final_word;
} SpuriousCtx;

static void* spurious_waiter_fn(void* raw) {
    SpuriousCtx* ctx = (SpuriousCtx*)raw;
    for (;;) {
        uint32_t cur = __atomic_load_n(ctx->word, __ATOMIC_ACQUIRE);
        if ((cur & 3u) >= STATE_PUBLISHED) {
            ctx->final_word = cur;
            return NULL;
        }
        int64_t rc = rt_phase_cell_wait_u32_v1(ptr_i64(ctx->word), (int64_t)cur, -1);
        if (rc == 0) {
            ctx->wake_observations++;
        }
    }
}

static void test_spurious_wakeup_recheck(void) {
    volatile uint32_t word = STATE_CLAIMED | HAS_WAITERS_BIT | (3u << ATTEMPT_SHIFT);
    SpuriousCtx ctx = { &word, word, 0, 0 };
    pthread_t th;
    CHECK(pthread_create(&th, NULL, spurious_waiter_fn, &ctx) == 0, "spawn spurious waiter");

    usleep(5000);
    /* Spurious wake without changing the word: waiter must re-check and stay parked. */
    int64_t w1 = rt_phase_cell_wake_v1(ptr_i64(&word), 1);
    CHECK(w1 >= 0, "spurious wake succeeds");
    usleep(5000);

    /* Now publish the cell and wake all. */
    __atomic_store_n(&word, STATE_PUBLISHED | (3u << ATTEMPT_SHIFT), __ATOMIC_RELEASE);
    int64_t w2 = rt_phase_cell_wake_v1(ptr_i64(&word), -1);
    CHECK(w2 >= 0, "publish wake succeeds");
    pthread_join(th, NULL);

    CHECK(ctx.final_word == (STATE_PUBLISHED | (3u << ATTEMPT_SHIFT)), "waiter observed Published");
    CHECK(ctx.wake_observations >= 1, "waiter rechecked after wakeup");
}

typedef struct {
    volatile uint32_t* word;
    volatile int64_t* failure_code;
    int64_t observed_failure;
    uint32_t observed_state;
} FailWaiterCtx;

static void* fail_waiter_fn(void* raw) {
    FailWaiterCtx* ctx = (FailWaiterCtx*)raw;
    for (;;) {
        uint32_t cur = __atomic_load_n(ctx->word, __ATOMIC_ACQUIRE);
        if ((cur & 3u) == STATE_FAILED) {
            ctx->observed_state = cur & 3u;
            ctx->observed_failure = __atomic_load_n(ctx->failure_code, __ATOMIC_ACQUIRE);
            return NULL;
        }
        (void)rt_phase_cell_wait_u32_v1(ptr_i64(ctx->word), (int64_t)cur, -1);
    }
}

static void test_failure_propagation(void) {
    volatile uint32_t word = STATE_CLAIMED | HAS_WAITERS_BIT | (7u << ATTEMPT_SHIFT);
    volatile int64_t failure_code = 0;
    FailWaiterCtx ctxs[4];
    pthread_t th[4];
    for (int i = 0; i < 4; i++) {
        ctxs[i].word = &word;
        ctxs[i].failure_code = &failure_code;
        ctxs[i].observed_failure = 0;
        ctxs[i].observed_state = 0;
        CHECK(pthread_create(&th[i], NULL, fail_waiter_fn, &ctxs[i]) == 0, "spawn fail waiter");
    }

    usleep(5000);
    __atomic_store_n(&failure_code, 4242, __ATOMIC_RELEASE);
    __atomic_store_n(&word, STATE_FAILED | (7u << ATTEMPT_SHIFT), __ATOMIC_RELEASE);
    int64_t woken = rt_phase_cell_wake_v1(ptr_i64(&word), -1);
    CHECK(woken >= 0, "fail broadcast succeeds");

    for (int i = 0; i < 4; i++) {
        pthread_join(th[i], NULL);
        CHECK(ctxs[i].observed_state == STATE_FAILED, "waiter observed Failed state");
        CHECK(ctxs[i].observed_failure == 4242, "waiter observed failure payload");
    }
}

#define RACE_ROUNDS 2000
#define RACE_WAITERS 4

typedef struct {
    volatile uint32_t word;
    volatile int64_t payload;
    volatile uint32_t start_barrier;
    volatile uint32_t done_waiters;
} RaceSlot;

static RaceSlot g_race;

static void* race_waiter_fn(void* raw) {
    int tid = (int)(intptr_t)raw;
    (void)tid;
    for (uint32_t r = 1; r <= RACE_ROUNDS; r++) {
        while (__atomic_load_n(&g_race.start_barrier, __ATOMIC_ACQUIRE) < r) {
            (void)rt_phase_cell_wait_u32_v1(ptr_i64(&g_race.start_barrier), (int64_t)(r - 1u), -1);
        }
        for (;;) {
            uint32_t cur = __atomic_load_n(&g_race.word, __ATOMIC_ACQUIRE);
            if ((cur & 3u) == STATE_PUBLISHED) {
                int64_t p = __atomic_load_n(&g_race.payload, __ATOMIC_ACQUIRE);
                if (p != (int64_t)r) {
                    fprintf(stderr, "FAIL: payload mismatch round %u got %lld\n", r, (long long)p);
                    abort();
                }
                break;
            }
            if ((cur & HAS_WAITERS_BIT) == 0) {
                uint32_t desired = cur | HAS_WAITERS_BIT;
                if (!__atomic_compare_exchange_n(&g_race.word, &cur, desired, 0,
                                                 __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
                    continue;
                }
                cur = desired;
            }
            int64_t rc = rt_phase_cell_wait_u32_v1(ptr_i64(&g_race.word), (int64_t)cur, 5000000000LL);
            if (rc == 2) {
                fprintf(stderr, "FAIL: lost wakeup detected at round %u (word=0x%x)\n",
                        r, __atomic_load_n(&g_race.word, __ATOMIC_SEQ_CST));
                abort();
            }
        }
        __atomic_add_fetch(&g_race.done_waiters, 1, __ATOMIC_RELEASE);
    }
    return NULL;
}

static void test_concurrent_lost_wakeup_race(void) {
    pthread_t th[RACE_WAITERS];
    __atomic_store_n(&g_race.start_barrier, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&g_race.done_waiters, 0, __ATOMIC_RELEASE);
    for (int i = 0; i < RACE_WAITERS; i++) {
        CHECK(pthread_create(&th[i], NULL, race_waiter_fn, (void*)(intptr_t)i) == 0, "spawn race waiter");
    }

    for (uint32_t r = 1; r <= RACE_ROUNDS; r++) {
        uint32_t gen = r & 0x1FFFFFFFu;
        __atomic_store_n(&g_race.done_waiters, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&g_race.payload, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&g_race.word, STATE_CLAIMED | (gen << ATTEMPT_SHIFT), __ATOMIC_RELEASE);
        __atomic_store_n(&g_race.start_barrier, r, __ATOMIC_RELEASE);
        (void)rt_phase_cell_wake_v1(ptr_i64(&g_race.start_barrier), -1);

        if ((r & 1u) == 0) {
            sched_yield();
        }
        __atomic_store_n(&g_race.payload, (int64_t)r, __ATOMIC_RELEASE);
        uint32_t prev = __atomic_exchange_n(
            &g_race.word, STATE_PUBLISHED | (gen << ATTEMPT_SHIFT), __ATOMIC_ACQ_REL);
        if ((prev & HAS_WAITERS_BIT) != 0) {
            (void)rt_phase_cell_wake_v1(ptr_i64(&g_race.word), -1);
        }

        while (__atomic_load_n(&g_race.done_waiters, __ATOMIC_ACQUIRE) < RACE_WAITERS) {
            sched_yield();
        }
    }

    for (int i = 0; i < RACE_WAITERS; i++) {
        pthread_join(th[i], NULL);
    }
    CHECK(1, "2000 concurrent producer/4-waiter rounds completed with zero lost wakeups");
}

typedef struct {
    volatile uint32_t word;
    volatile uint32_t round;
    volatile uint64_t wake_ts_ns;
    volatile uint32_t parked;
} BenchCtx;

static BenchCtx g_bench;

#define BENCH_FAST_ITERS 100000
#define BENCH_WAKE_ROUNDS 200

static int cmp_u64(const void* a, const void* b) {
    uint64_t va = *(const uint64_t*)a;
    uint64_t vb = *(const uint64_t*)b;
    return (va > vb) - (va < vb);
}

static void* bench_waiter_fn(void* raw) {
    (void)raw;
    for (uint32_t r = 1; r <= BENCH_WAKE_ROUNDS; r++) {
        while (__atomic_load_n(&g_bench.round, __ATOMIC_ACQUIRE) < r) {
            (void)rt_phase_cell_wait_u32_v1(ptr_i64(&g_bench.round), (int64_t)(r - 1u), -1);
        }
        __atomic_store_n(&g_bench.parked, r, __ATOMIC_RELEASE);
        while ((__atomic_load_n(&g_bench.word, __ATOMIC_ACQUIRE) & 3u) != STATE_PUBLISHED) {
            (void)rt_phase_cell_wait_u32_v1(
                ptr_i64(&g_bench.word),
                (int64_t)(STATE_CLAIMED | HAS_WAITERS_BIT | (r << ATTEMPT_SHIFT)),
                5000000000LL);
        }
        __atomic_store_n(&g_bench.wake_ts_ns, now_ns(), __ATOMIC_RELEASE);
    }
    return NULL;
}

static void measure_latencies(void) {
    volatile uint32_t ready_word = STATE_PUBLISHED | (1u << ATTEMPT_SHIFT);
    uint64_t fast_samples[5];
    for (int s = 0; s < 5; s++) {
        uint64_t t0 = now_ns();
        for (int i = 0; i < BENCH_FAST_ITERS; i++) {
            int64_t rc = rt_phase_cell_wait_u32_v1(ptr_i64(&ready_word), (int64_t)STATE_CLAIMED, -1);
            if (rc != 1) {
                abort();
            }
        }
        uint64_t dt = now_ns() - t0;
        fast_samples[s] = dt;
    }
    qsort(fast_samples, 5, sizeof(uint64_t), cmp_u64);
    double fast_p50_ns = (double)fast_samples[2] / (double)BENCH_FAST_ITERS;

    __atomic_store_n(&g_bench.round, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&g_bench.parked, 0, __ATOMIC_RELEASE);
    pthread_t th;
    CHECK(pthread_create(&th, NULL, bench_waiter_fn, NULL) == 0, "spawn bench waiter");

    uint64_t wake_ns[BENCH_WAKE_ROUNDS];
    for (uint32_t r = 1; r <= BENCH_WAKE_ROUNDS; r++) {
        __atomic_store_n(&g_bench.wake_ts_ns, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&g_bench.word, STATE_CLAIMED | HAS_WAITERS_BIT | (r << ATTEMPT_SHIFT), __ATOMIC_RELEASE);
        __atomic_store_n(&g_bench.round, r, __ATOMIC_RELEASE);
        (void)rt_phase_cell_wake_v1(ptr_i64(&g_bench.round), 1);
        while (__atomic_load_n(&g_bench.parked, __ATOMIC_ACQUIRE) < r) {
            sched_yield();
        }
        usleep(50);
        uint64_t t_pub = now_ns();
        __atomic_store_n(&g_bench.word, STATE_PUBLISHED | (r << ATTEMPT_SHIFT), __ATOMIC_RELEASE);
        (void)rt_phase_cell_wake_v1(ptr_i64(&g_bench.word), 1);
        uint64_t t_woken = 0;
        while ((t_woken = __atomic_load_n(&g_bench.wake_ts_ns, __ATOMIC_ACQUIRE)) == 0) {
            sched_yield();
        }
        wake_ns[r - 1] = (t_woken > t_pub) ? (t_woken - t_pub) : 0;
    }
    pthread_join(th, NULL);
    qsort(wake_ns, BENCH_WAKE_ROUNDS, sizeof(uint64_t), cmp_u64);
    double wake_p50_us = (double)wake_ns[BENCH_WAKE_ROUNDS / 2] / 1000.0;
    double wake_p95_us = (double)wake_ns[(BENCH_WAKE_ROUNDS * 95) / 100] / 1000.0;
    printf("METRICS: fast_path_p50=%.2f ns/op, futex_wake_p50=%.2f us, futex_wake_p95=%.2f us, race_rounds=%d\n",
           fast_p50_ns, wake_p50_us, wake_p95_us, RACE_ROUNDS);
}

int main(void) {
    test_alignment_and_mismatch_and_timeout();
    test_spurious_wakeup_recheck();
    test_failure_propagation();
    test_concurrent_lost_wakeup_race();
    measure_latencies();
    if (g_fails == 0) {
        printf("PASS: rt_phase_cell_wait_selfcheck (%d checks)\n", g_checks);
        return 0;
    }
    fprintf(stderr, "FAIL: %d/%d checks failed\n", g_fails, g_checks);
    return 1;
}
