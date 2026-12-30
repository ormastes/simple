/* Selfcheck: hysteresis-bounded shrink and tombstone compaction for rt_struct_types.
 *
 * Exercises both runtime_native.c (default) and runtime_memory.c
 * (-DRT_REGISTRY_MEMORY_PROVIDER) by unity-including the owner TU so the
 * static rt_struct_type_cap / rt_struct_type_len / rt_struct_type_tombs
 * counters can be verified directly without adding a test-only ABI.
 *
 * Scenarios:
 *   S1 High-water shrink via rt_struct_type_unregister_ptr:
 *      register 200,000 transient value structs alongside 100 live sentinels
 *      (grows table to 524,288 slots = 16 MiB), unregister all 200,000 one by
 *      one -> table shrinks to <= 4,096 slots (<= 128 KiB), all 100 live
 *      sentinels keep exact type_id, bytes, and layout.
 *   S2 Steady-state churn (10 rounds x 10,000 register + 10,000 unregister)
 *      with 500 persistent live entries and never-reused addresses -> peak cap
 *      stays bounded (never grows monotonically) and post-round cap returns to
 *      <= 4,096 slots with all 500 live entries intact.
 *   S3 Mid-load tombstone compaction (1,000 live entries in a 4,096-slot table,
 *      above the 12.5% shrink threshold, 10 rounds of 500 distinct churn) -> cap
 *      stays <= 4,096, tombstones stay bounded below cap/2, all 1,000 entries
 *      stay intact.
 *   S4 Batch unregister consistency: 20,000 entries cleared via
 *      rt_struct_type_unregister_batch release the table completely (cap == 0)
 *      and subsequent re-registration re-initializes cleanly.
 *   S5 Concurrent pthread readers during active shrinking (non-Windows).
 *   S6 Public API end-to-end (rt_struct_alloc_typed + rt_struct_type_id +
 *      rt_free) when the included TU owns rt_free.
 */
#if defined(RT_REGISTRY_MEMORY_PROVIDER)
#include "../runtime_memory.c"
#define PROVIDER "memory"
#else
#include "../runtime_native.c"
#define PROVIDER "native"
#endif

#include <stdio.h>
#include <stdlib.h>

enum {
    HIGH_WATER_TRANSIENT = 200000,
    HIGH_WATER_SENTINELS = 100,
    CHURN_LIVE = 500,
    CHURN_BATCH = 10000,
    CHURN_ROUNDS = 10,
    MIDLOAD_LIVE = 1000,
    MIDLOAD_BATCH = 500,
    MIDLOAD_ROUNDS = 10,
    BATCH_COUNT = 20000,
    CONC_LIVE = 64,
    CONC_TRANSIENT = 20000
};

static int failures = 0;

static void require(int ok, const char* msg) {
    if (!ok) {
        fprintf(stderr, "FAIL %s: %s (cap=%zu len=%zu tombs=%zu)\n",
                PROVIDER, msg, rt_struct_type_cap, rt_struct_type_len, rt_struct_type_tombs);
        failures++;
    }
}

static uint64_t make_type_id(size_t i) {
    return RT_BASIC_STRUCT_HEADER | (uint64_t)(0x10000ULL + (uint64_t)i);
}

static size_t make_bytes(size_t i) {
    return 16u + (i % 7u) * 8u;
}

static uint64_t make_layout(size_t i) {
    uint64_t kind = (uint64_t)(1u + (i % 5u));
    return RT_STRUCT_LAYOUT_PRESENT_BIT | (kind << 3) | ((uint64_t)RT_SFIELD_RAW64 << 6);
}

static int verify_entry(void* ptr, uint64_t want_tid, size_t want_bytes, uint64_t want_layout) {
    uint64_t got_tid = 0;
    size_t got_bytes = 0;
    uint64_t got_layout = 0;
    if (!rt_struct_type_lookup_ptr(ptr, &got_tid) || got_tid != want_tid) return 0;
    if (!rt_struct_value_lookup_info(ptr, &got_bytes, &got_layout)) return 0;
    return got_bytes == want_bytes && got_layout == want_layout;
}

#if !defined(_WIN32)
typedef struct ConcurrentReaderCtx {
    uint64_t* live_base;
    size_t live_count;
    int stop;
    int reader_fail;
    size_t checks;
} ConcurrentReaderCtx;

static void* concurrent_reader_fn(void* opaque) {
    ConcurrentReaderCtx* ctx = (ConcurrentReaderCtx*)opaque;
    while (!__atomic_load_n(&ctx->stop, __ATOMIC_ACQUIRE)) {
        for (size_t i = 0; i < ctx->live_count; i++) {
            void* p = (void*)(ctx->live_base + i);
            if (!verify_entry(p, make_type_id(500000u + i), make_bytes(i), make_layout(i))) {
                ctx->reader_fail = 1;
                return NULL;
            }
            ctx->checks++;
        }
    }
    return NULL;
}
#endif

static void test_high_water_shrink(void) {
    size_t total = HIGH_WATER_SENTINELS + HIGH_WATER_TRANSIENT;
    uint64_t* pool = (uint64_t*)calloc(total, sizeof(uint64_t));
    require(pool != NULL, "S1 pool alloc");
    if (!pool) return;

    for (size_t i = 0; i < HIGH_WATER_SENTINELS; i++) {
        require(rt_struct_type_register_ptr_full(
                    pool + i, make_type_id(i), make_bytes(i), make_layout(i)),
                "S1 register sentinel");
    }
    for (size_t i = 0; i < HIGH_WATER_TRANSIENT && !failures; i++) {
        require(rt_struct_type_register_ptr_full(
                    pool + HIGH_WATER_SENTINELS + i,
                    make_type_id(1000u + (i & 255u)),
                    make_bytes(i),
                    make_layout(i)),
                "S1 register transient");
    }

    size_t peak_cap = rt_struct_type_cap;
    size_t peak_bytes = peak_cap * sizeof(RtStructTypeEntry);
    require(rt_struct_type_len == total, "S1 peak len matches 200,100");
    require(peak_cap >= 262144u, "S1 peak cap grew for 200,100 entries");

    for (size_t i = 0; i < HIGH_WATER_TRANSIENT; i++) {
        rt_struct_type_unregister_ptr(pool + HIGH_WATER_SENTINELS + i);
    }

    size_t after_cap = rt_struct_type_cap;
    size_t after_bytes = after_cap * sizeof(RtStructTypeEntry);
    printf("%s S1 high-water: peak_cap=%zu (%zu KiB) -> after_cap=%zu (%zu KiB) len=%zu tombs=%zu\n",
           PROVIDER, peak_cap, peak_bytes / 1024u, after_cap, after_bytes / 1024u,
           rt_struct_type_len, rt_struct_type_tombs);

    require(rt_struct_type_len == HIGH_WATER_SENTINELS, "S1 len returned to 100 sentinels");
    require(after_cap <= RT_STRUCT_TYPE_MIN_SHRINK_CAP,
            "S1 table shrank to <= MIN_SHRINK_CAP (4096)");

    for (size_t i = 0; i < HIGH_WATER_SENTINELS && !failures; i++) {
        require(verify_entry(pool + i, make_type_id(i), make_bytes(i), make_layout(i)),
                "S1 sentinel metadata intact after shrink");
    }
    for (size_t i = 0; i < 64 && !failures; i++) {
        uint64_t tid = 0;
        require(!rt_struct_type_lookup_ptr(pool + HIGH_WATER_SENTINELS + i * 1000u, &tid),
                "S1 unregistered transient absent");
    }

    for (size_t i = 0; i < HIGH_WATER_SENTINELS; i++) {
        rt_struct_type_unregister_ptr(pool + i);
    }
    require(rt_struct_type_len == 0, "S1 all sentinels unregistered");
    require(rt_struct_type_cap <= RT_STRUCT_TYPE_MIN_SHRINK_CAP, "S1 cap remains <= 4096");
    free(pool);
}

static void test_steady_state_churn(void) {
    size_t total = CHURN_LIVE + CHURN_ROUNDS * CHURN_BATCH;
    uint64_t* pool = (uint64_t*)calloc(total, sizeof(uint64_t));
    require(pool != NULL, "S2 pool alloc");
    if (!pool) return;

    for (size_t i = 0; i < CHURN_LIVE; i++) {
        require(rt_struct_type_register_ptr_full(
                    pool + i, make_type_id(200000u + i), make_bytes(i), make_layout(i)),
                "S2 register live");
    }

    size_t max_round_peak_cap = 0;
    size_t first_round_peak_cap = 0;
    for (size_t r = 0; r < CHURN_ROUNDS && !failures; r++) {
        uint64_t* base = pool + CHURN_LIVE + r * CHURN_BATCH;
        for (size_t i = 0; i < CHURN_BATCH && !failures; i++) {
            require(rt_struct_type_register_ptr_full(
                        base + i, make_type_id(300000u + (i & 127u)),
                        make_bytes(i), make_layout(i)),
                    "S2 register churn item");
        }
        if (r == 0) first_round_peak_cap = rt_struct_type_cap;
        if (rt_struct_type_cap > max_round_peak_cap) max_round_peak_cap = rt_struct_type_cap;
        require(rt_struct_type_cap <= 32768u, "S2 peak cap stays bounded during churn");

        for (size_t i = 0; i < CHURN_BATCH; i++) {
            rt_struct_type_unregister_ptr(base + i);
        }
        require(rt_struct_type_len == CHURN_LIVE, "S2 live count returns to 500");
        require(rt_struct_type_cap <= RT_STRUCT_TYPE_MIN_SHRINK_CAP,
                "S2 post-round cap shrinks back to <= 4096");
        require(rt_struct_type_tombs < rt_struct_type_cap / 2,
                "S2 post-round tombstones stay < cap/2");
    }

    printf("%s S2 steady-churn: rounds=%d first_peak=%zu max_peak=%zu final_cap=%zu len=%zu tombs=%zu\n",
           PROVIDER, CHURN_ROUNDS, first_round_peak_cap, max_round_peak_cap,
           rt_struct_type_cap, rt_struct_type_len, rt_struct_type_tombs);
    require(max_round_peak_cap == first_round_peak_cap,
            "S2 peak cap does not drift upward across rounds");

    for (size_t i = 0; i < CHURN_LIVE && !failures; i++) {
        require(verify_entry(pool + i, make_type_id(200000u + i), make_bytes(i), make_layout(i)),
                "S2 all 500 live entries retain exact type_id/bytes/layout");
    }

    for (size_t i = 0; i < CHURN_LIVE; i++) {
        rt_struct_type_unregister_ptr(pool + i);
    }
    require(rt_struct_type_len == 0, "S2 cleanup len == 0");
    free(pool);
}

static void test_midload_tombstone_compaction(void) {
    size_t total = MIDLOAD_LIVE + MIDLOAD_ROUNDS * MIDLOAD_BATCH;
    uint64_t* pool = (uint64_t*)calloc(total, sizeof(uint64_t));
    require(pool != NULL, "S3 pool alloc");
    if (!pool) return;

    for (size_t i = 0; i < MIDLOAD_LIVE; i++) {
        require(rt_struct_type_register_ptr_full(
                    pool + i, make_type_id(400000u + i), make_bytes(i), make_layout(i)),
                "S3 register mid-load live");
    }
    for (size_t r = 0; r < MIDLOAD_ROUNDS && !failures; r++) {
        uint64_t* base = pool + MIDLOAD_LIVE + r * MIDLOAD_BATCH;
        for (size_t i = 0; i < MIDLOAD_BATCH && !failures; i++) {
            require(rt_struct_type_register_ptr_full(
                        base + i, make_type_id(450000u + (i & 63u)),
                        make_bytes(i), make_layout(i)),
                    "S3 register mid-load churn");
        }
        for (size_t i = 0; i < MIDLOAD_BATCH; i++) {
            rt_struct_type_unregister_ptr(base + i);
        }
        require(rt_struct_type_cap <= RT_STRUCT_TYPE_MIN_SHRINK_CAP,
                "S3 mid-load churn never doubles table due to tombstones");
        require(rt_struct_type_tombs < rt_struct_type_cap / 2,
                "S3 mid-load tombstones compacted below cap/2");
    }
    printf("%s S3 mid-load: cap=%zu len=%zu tombs=%zu\n",
           PROVIDER, rt_struct_type_cap, rt_struct_type_len, rt_struct_type_tombs);

    for (size_t i = 0; i < MIDLOAD_LIVE && !failures; i++) {
        require(verify_entry(pool + i, make_type_id(400000u + i), make_bytes(i), make_layout(i)),
                "S3 mid-load live entries intact");
    }
    for (size_t i = 0; i < MIDLOAD_LIVE; i++) {
        rt_struct_type_unregister_ptr(pool + i);
    }
    require(rt_struct_type_len == 0, "S3 cleanup len == 0");
    free(pool);
}

static void test_batch_unregister_and_reinit(void) {
    uint64_t* pool = (uint64_t*)calloc(BATCH_COUNT + 1, sizeof(uint64_t));
    uint8_t** ptrs = (uint8_t**)calloc(BATCH_COUNT, sizeof(uint8_t*));
    require(pool != NULL && ptrs != NULL, "S4 alloc");
    if (!pool || !ptrs) {
        free(pool);
        free(ptrs);
        return;
    }

    for (size_t i = 0; i < BATCH_COUNT && !failures; i++) {
        ptrs[i] = (uint8_t*)(pool + i);
        require(rt_struct_type_register_ptr_full(
                    ptrs[i], make_type_id(600000u + (i & 255u)),
                    make_bytes(i), make_layout(i)),
                "S4 register batch item");
    }
    require(rt_struct_type_cap >= 32768u, "S4 cap grew for 20,000 batch items");

    rt_struct_type_unregister_batch(ptrs, BATCH_COUNT);
    printf("%s S4 batch-clear: cap=%zu len=%zu tombs=%zu table_null=%d\n",
           PROVIDER, rt_struct_type_cap, rt_struct_type_len, rt_struct_type_tombs,
           rt_struct_types == NULL ? 1 : 0);
    require(rt_struct_type_len == 0 && rt_struct_type_cap == 0 &&
            rt_struct_types == NULL && rt_struct_type_tombs == 0,
            "S4 batch unregister frees large empty table completely");

    /* Re-registration after full release must re-initialize cleanly. */
    void* fresh = (void*)(pool + BATCH_COUNT);
    require(rt_struct_type_register_ptr_full(
                fresh, make_type_id(777u), 24u, make_layout(3u)),
            "S4 re-register after release");
    require(rt_struct_type_cap == 256u && rt_struct_type_len == 1u,
            "S4 re-initialized to initial 256-slot table");
    require(verify_entry(fresh, make_type_id(777u), 24u, make_layout(3u)),
            "S4 re-registered entry lookup exact");
    rt_struct_type_unregister_ptr(fresh);
    require(rt_struct_type_len == 0, "S4 final cleanup len == 0");

    free(ptrs);
    free(pool);
}

static void test_concurrent_readers_during_shrink(void) {
#if !defined(_WIN32)
    uint64_t* pool = (uint64_t*)calloc(CONC_LIVE + CONC_TRANSIENT, sizeof(uint64_t));
    require(pool != NULL, "S5 pool alloc");
    if (!pool) return;

    for (size_t i = 0; i < CONC_LIVE; i++) {
        require(rt_struct_type_register_ptr_full(
                    pool + i, make_type_id(500000u + i), make_bytes(i), make_layout(i)),
                "S5 register live");
    }
    for (size_t i = 0; i < CONC_TRANSIENT && !failures; i++) {
        require(rt_struct_type_register_ptr_full(
                    pool + CONC_LIVE + i, make_type_id(550000u + (i & 127u)),
                    make_bytes(i), make_layout(i)),
                "S5 register transient");
    }
    require(rt_struct_type_cap >= 32768u, "S5 cap grew before concurrent shrink");

    ConcurrentReaderCtx ctx = {
        .live_base = pool,
        .live_count = CONC_LIVE,
        .stop = 0,
        .reader_fail = 0,
        .checks = 0,
    };
    pthread_t reader;
    require(pthread_create(&reader, NULL, concurrent_reader_fn, &ctx) == 0,
            "S5 spawn reader thread");

    for (size_t i = 0; i < CONC_TRANSIENT; i++) {
        rt_struct_type_unregister_ptr(pool + CONC_LIVE + i);
    }

    __atomic_store_n(&ctx.stop, 1, __ATOMIC_RELEASE);
    require(pthread_join(reader, NULL) == 0, "S5 join reader thread");
    printf("%s S5 concurrent-shrink: reader_checks=%zu reader_fail=%d after_cap=%zu len=%zu\n",
           PROVIDER, ctx.checks, ctx.reader_fail, rt_struct_type_cap, rt_struct_type_len);
    require(ctx.reader_fail == 0, "S5 concurrent reader saw zero misses or corruption");
    require(rt_struct_type_cap <= RT_STRUCT_TYPE_MIN_SHRINK_CAP,
            "S5 shrank to <= 4096 under concurrent reads");

    for (size_t i = 0; i < CONC_LIVE; i++) {
        rt_struct_type_unregister_ptr(pool + i);
    }
    free(pool);
#endif
}

#if defined(RT_REGISTRY_MEMORY_PROVIDER) || !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
static void test_public_rt_free_end_to_end(void) {
    enum { PUBLIC_COUNT = 200000 };
    uint8_t** ptrs = (uint8_t**)calloc(PUBLIC_COUNT, sizeof(uint8_t*));
    require(ptrs != NULL, "S6 ptr array alloc");
    if (!ptrs) return;

    uint64_t layout = RT_STRUCT_LAYOUT_PRESENT_BIT | ((uint64_t)RT_SFIELD_RAW64 << 3);
    int64_t packed = (int64_t)spl_struct_pack_size_layout(16u, layout);
    int64_t sentinel_tid = (int64_t)(RT_BASIC_STRUCT_HEADER | 0xCAFEULL);
    uint8_t* sentinel = (uint8_t*)rt_struct_alloc_typed(packed, sentinel_tid);
    require(sentinel != NULL, "S6 sentinel alloc");

    for (size_t i = 0; i < PUBLIC_COUNT && !failures; i++) {
        ptrs[i] = (uint8_t*)rt_struct_alloc_typed(packed, (int64_t)(RT_BASIC_STRUCT_HEADER | 0xBEEFULL));
        if (!ptrs[i]) {
            require(0, "S6 transient alloc");
            break;
        }
    }
    size_t peak_cap = rt_struct_type_cap;
    require(peak_cap >= 262144u, "S6 rt_struct_alloc_typed grew registry to >= 262144");

    for (size_t i = 0; i < PUBLIC_COUNT; i++) {
        rt_free(ptrs[i]);
    }
    size_t after_cap = rt_struct_type_cap;
    printf("%s S6 public-rt-free: peak_cap=%zu (%zu KiB) -> after_cap=%zu (%zu KiB) len=%zu\n",
           PROVIDER, peak_cap, (peak_cap * sizeof(RtStructTypeEntry)) / 1024u,
           after_cap, (after_cap * sizeof(RtStructTypeEntry)) / 1024u, rt_struct_type_len);

    require(rt_struct_type_len == 1u, "S6 only sentinel remains");
    require(after_cap <= RT_STRUCT_TYPE_MIN_SHRINK_CAP,
            "S6 rt_free shrank registry back to <= 4096 slots");

    int64_t tagged = (int64_t)((uintptr_t)sentinel | 1u);
    int64_t bytes_q = (int64_t)((uintptr_t)sentinel | (uintptr_t)RT_STRUCT_VALUE_BYTES_QUERY_TAG);
    int64_t layout_q = (int64_t)((uintptr_t)sentinel | (uintptr_t)RT_STRUCT_VALUE_LAYOUT_QUERY_TAG);
    require(rt_struct_type_id(tagged) == 0xCAFE, "S6 sentinel type_id exact");
    require(rt_struct_type_id(bytes_q) == 16, "S6 sentinel bytes exact");
    require((uint64_t)rt_struct_type_id(layout_q) == layout, "S6 sentinel layout exact");

    rt_free(sentinel);
    require(rt_struct_type_len == 0u, "S6 sentinel freed");
    free(ptrs);
}
#endif

int main(void) {
    test_high_water_shrink();
    test_steady_state_churn();
    test_midload_tombstone_compaction();
    test_batch_unregister_and_reinit();
    test_concurrent_readers_during_shrink();
#if defined(RT_REGISTRY_MEMORY_PROVIDER) || !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    test_public_rt_free_end_to_end();
#endif
    /* Release the small nominal-layout table and final registry buffer on exit
     * so AddressSanitizer / LeakSanitizer verifies zero reachable/unreachable
     * leaks from the test run. */
    free(rt_struct_types);
    rt_struct_types = NULL;
    rt_struct_type_cap = 0;
    rt_struct_type_len = 0;
    rt_struct_type_tombs = 0;
    free(rt_struct_nominal_layouts);
    rt_struct_nominal_layouts = NULL;
    rt_struct_nominal_layout_cap = 0;
    rt_struct_nominal_layout_len = 0;

    printf("SELFCHECK %s (%d failures)\n", failures ? "FAILED" : "PASSED", failures);
    return failures ? 1 : 0;
}
