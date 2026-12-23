#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: rt_typed_words_hot_path_selfcheck is POSIX-only; no Windows build"); return 77; }
#else
/* Typed [i64]/[u64]/[u32] element access must not hash-probe the immortal
 * registry once per element, and the shortcut must keep every refusal.
 *
 * rt_typed_words_*_set/_at validate their array handle on every call. That
 * validation was an out-of-line registry call (hash, shard load, table probe)
 * per element: 24-49% of the samples of the native sieve, fannkuch and queens
 * workloads (test/05_perf/cross_language_suite). A handle that a
 * single-threaded probe just found is now answered from a 4-entry
 * recent-member cache (core_immortal_st_recent), cleared on every removal.
 *
 * Checks:
 *   1. cost (red before the change): 100,000 stores rotating over three
 *      arrays run at most 64 registry table probes; reads likewise;
 *   2. the stores and reads are right: negative index from the end, the
 *      last store visible, a HEAP-tagged alias and the untagged handle see
 *      the same element;
 *   3. out-of-bounds (len, -len-1, huge) is refused through the hot path;
 *   4. a cached handle that is not an array (a registered dict-kind header)
 *      is refused, and so is a cached array header with len > cap;
 *   5. a freed array is refused, even though it was in the cache;
 *   6. flat scalars 9, 17, -7 and small pointers are refused without a crash;
 *   7. a word write into a cached [u8] array still traps (fork child);
 *   8. with a second thread alive this cache is not consulted (the epoch-bound
 *      per-thread entries answer instead, rt_array_recent_members_selfcheck),
 *      and an array another thread freed is refused;
 *   9. registry: a removed pointer is never answered from the cache;
 *      re-registration, alternate probing, and the fork-child freeze overlay.
 *
 * Build + run (from the repo root):
 *   clang -std=gnu11 -O1 -o /tmp/rtwhp src/runtime/test/rt_typed_words_hot_path_selfcheck.c \
 *       -lm -lpthread -Wl,--unresolved-symbols=ignore-all && /tmp/rtwhp
 */
#define RT_IMMORTAL_TABLE_PROBE_COUNTER 1
#include "../runtime_native.c"
#include <sys/wait.h>

static int failures = 0;
#define CHECK(cond, ...) do { if (!(cond)) { failures++; \
    fprintf(stderr, "FAIL %s:%d: ", __FILE__, __LINE__); fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); } } while (0)

static uint64_t probes(void) {
    return atomic_load_explicit(&core_immortal_table_probe_count, memory_order_relaxed);
}

static SplArray* i64_array(int n) {
    SplArray* a = rt_array_new(n);
    for (int i = 0; i < n; i++) CHECK(rt_typed_words_i64_push(a, 0), "push %d", i);
    return a;
}

static void check_cost_and_values(void) {
    enum { N = 64, STORES = 100000 };
    SplArray* a[3] = { i64_array(N), i64_array(N), i64_array(N) };
    uint64_t before = probes();
    int ok = 1;
    for (int i = 0; i < STORES; i++) ok &= rt_typed_words_i64_set(a[i % 3], (i / 3) % N, i);
    uint64_t stores = probes() - before;
    before = probes();
    int64_t sum = 0;
    for (int i = 0; i < STORES; i++) sum += rt_typed_words_i64_at(a[i % 3], (i / 3) % N);
    uint64_t reads = probes() - before;
    printf("cost: %d stores ran %llu table probes, %d reads ran %llu\n", STORES,
        (unsigned long long)stores, STORES, (unsigned long long)reads);
    CHECK(ok, "every in-bounds store into a live array must succeed");
    CHECK(stores <= 64, "%llu table probes for %d stores; limit 64", (unsigned long long)stores, STORES);
    CHECK(reads <= 64, "%llu table probes for %d reads; limit 64", (unsigned long long)reads, STORES);
    CHECK(sum != 0, "reads must return the stored values");
    before = probes();
    int64_t lengths = 0;
    for (int i = 0; i < STORES; i++) lengths += rt_array_len(a[i % 3]);
    uint64_t length_probes = probes() - before;
    CHECK(lengths == (int64_t)N * STORES, "length reads return each current length");
    CHECK(length_probes <= 64, "%llu table probes for %d length reads; limit 64",
        (unsigned long long)length_probes, STORES);
    CHECK(rt_typed_words_i64_at(a[(STORES - 1) % 3], ((STORES - 1) / 3) % N) == STORES - 1,
        "the last store must be visible");

    SplArray* x = a[0];
    CHECK(rt_typed_words_i64_set(x, -1, 77), "index -1 stores the last element");
    CHECK(rt_typed_words_i64_at(x, N - 1) == 77, "index -1 wrote element len-1");
    CHECK(rt_typed_words_i64_at(x, -N) == rt_typed_words_i64_at(x, 0), "index -len reads element 0");
    CHECK(rt_typed_words_i64_set(x, 5, INT64_MAX), "a wide value stores");
    CHECK(rt_typed_words_i64_at(x, 5) == INT64_MAX, "a wide value reads back");
    CHECK(rt_typed_words_u64_set(x, 6, 123) && rt_typed_words_u64_at(x, 6) == 123, "u64 lane");
    CHECK(rt_typed_words_u32_set(x, 7, 0x1ffffffffLL) && rt_typed_words_u32_at(x, 7) == 0xffffffffLL,
        "u32 lane masks to 32 bits");

    /* Aliasing: the HEAP-tagged and untagged handles name one array. */
    SplArray* tagged = (SplArray*)((uintptr_t)x | RT_VALUE_TAG_HEAP);
    CHECK(rt_typed_words_i64_set(tagged, 3, 4242), "store through the tagged alias");
    CHECK(rt_typed_words_i64_at(x, 3) == 4242, "the untagged handle sees the alias store");
    CHECK(rt_typed_words_i64_set(x, 3, -9), "store through the untagged handle");
    CHECK(rt_typed_words_i64_at(tagged, 3) == -9, "the tagged alias sees the store");
    CHECK(!rt_typed_words_i64_set((SplArray*)((uintptr_t)x | 2), 3, 1), "a non-HEAP tag is refused");
    CHECK(rt_typed_words_i64_at(x, 3) == -9, "the refused store wrote nothing");

    /* Out of bounds through the hot path (x is in the cache). */
    CHECK(rt_typed_words_i64_at(x, 0) == rt_typed_words_i64_at(x, 0), "warm");
    CHECK(!rt_typed_words_i64_set(x, N, 1), "index len is refused");
    CHECK(!rt_typed_words_i64_set(x, -N - 1, 1), "index -len-1 is refused");
    CHECK(!rt_typed_words_i64_set(x, INT64_MAX, 1), "a huge index is refused");
    CHECK(!rt_typed_words_i64_set(x, INT64_MIN, 1), "INT64_MIN is refused");
    CHECK(rt_typed_words_i64_at(x, N) == 0 && rt_typed_words_i64_at(x, -N - 1) == 0, "OOB reads are 0");
    CHECK(rt_array_len(x) == N, "refused stores do not change the length");
    CHECK(rt_array_len(tagged) == N, "tagged alias sees the live length");
    CHECK(rt_typed_words_i64_push(tagged, 901), "append through the tagged alias");
    CHECK(rt_array_len(x) == N + 1 && rt_array_len(tagged) == N + 1,
        "hot length reads see mutation through either alias");
    CHECK(rt_typed_words_i64_at(x, -1) == 901, "append is visible through hot read");

    /* Freed while cached: refused (prints one "rejected invalid array" line). */
    SplArray* dead = a[1];
    CHECK(rt_typed_words_i64_set(dead, 0, 1), "warm the cache with the array");
    rt_array_free(dead);
    CHECK(!rt_typed_words_i64_set(dead, 0, 1), "a store into a freed array must be refused");
    CHECK(rt_typed_words_i64_at(dead, 0) == 0, "a read of a freed array must be refused");
    CHECK(rt_typed_words_u32_at(dead, 0) == 0 && rt_typed_words_u64_at(dead, 0) == 0,
        "all typed reads refuse the freed cached array");
    CHECK(rt_array_len(dead) == 0, "length refuses the freed cached array");
    rt_array_free(a[0]);
    rt_array_free(a[2]);
}

static void check_generic_hot_access(void) {
    SplArray* a = rt_array_new(2);
    CHECK(a && rt_array_push(a, rt_value_int(11)) && rt_array_push(a, rt_value_int(-9)),
        "create a generic array");
    SplArray* alias = (SplArray*)((uintptr_t)a & ~(uintptr_t)RT_VALUE_TAG_MASK);
    CHECK(rt_value_unbox_int(rt_array_get(alias, 0)) == 11, "generic read through raw alias");
    CHECK(rt_array_set(alias, -1, rt_value_int(7)), "generic set through raw alias");
    CHECK(rt_value_unbox_int(rt_array_get(a, 1)) == 7, "tagged handle sees generic mutation");
    CHECK(rt_array_get(a, INT64_MIN) == rt_core_nil() &&
        rt_array_get(a, INT64_MAX) == rt_core_nil(), "extreme generic reads are refused");
    CHECK(!rt_array_set(a, -3, rt_value_int(1)) &&
        !rt_array_set(a, 2, rt_value_int(1)), "out-of-bounds generic stores are refused");
    RtCoreArray* header = rt_core_array_ptr(a);
    int64_t prior_cap = header->cap;
    for (int64_t i = 2; i <= prior_cap; ++i) {
        CHECK(rt_array_push(a, rt_value_int(19)), "append through capacity");
    }
    CHECK(rt_array_len(alias) == prior_cap + 1 && header->cap > prior_cap,
        "growth remains visible through the cached alias");
    CHECK(rt_value_unbox_int(rt_array_get(alias, -1)) == 19, "read after growth sees the new data");

    SplArray* b = rt_byte_array_new(2);
    CHECK(b && rt_typed_bytes_u8_push(b, 1) && rt_typed_bytes_u8_push(b, 2), "create packed bytes");
    CHECK(rt_array_set(b, -1, rt_value_int(255)), "generic byte store");
    CHECK(rt_array_get(b, 0) == 1 && rt_array_get(b, -1) == 255, "generic byte read is raw");

    SplArray* u = rt_array_new_with_cap_u64(1);
    CHECK(u && rt_typed_words_u64_push(u, 1), "create packed words");
    CHECK(rt_array_set(u, 0, (int64_t)UINT64_MAX), "generic packed word store");
    CHECK((uint64_t)rt_array_get(u, 0) == UINT64_MAX, "generic packed word read is raw");

    SplArray* f = rt_array_new_with_cap_f64(1);
    CHECK(f && rt_typed_f64_push(f, 1.5), "create packed floats");
    CHECK(rt_value_as_float(rt_array_get(f, 0)) == 1.5, "generic packed float reads boxed value");
    CHECK(rt_array_set(f, 0, rt_value_float(-7.5)) && rt_typed_f64_at(f, 0) == -7.5,
        "generic packed float store decodes the boxed value");

    rt_array_free(b);
    rt_array_free(u);
    rt_array_free(f);
    rt_array_free(a);
    CHECK(rt_array_get(alias, 0) == rt_core_nil() && !rt_array_set(alias, 0, rt_value_int(1)),
        "generic access refuses a freed cached alias");
}

static void check_cached_non_array(void) {
    /* A registered header of another kind, and an array header whose len
     * exceeds cap: both are in the cache, both must be refused. */
    static RtCoreArray fake;
    static int64_t storage[4];
    memset(&fake, 0, sizeof fake);
    fake.kind = RT_VALUE_HEAP_DICT;
    fake.len = 2;
    fake.cap = 4;
    fake.data = storage;
    CHECK(rt_core_register_immortal_ptr(&fake), "register the fake header");
    CHECK(rt_core_is_registered_immortal_ptr(&fake), "the fake header is cached");
    CHECK(!rt_typed_words_i64_set((SplArray*)&fake, 0, 5), "a cached non-array handle is refused");
    CHECK(rt_array_len((SplArray*)&fake) == 0, "length refuses a cached non-array");
    CHECK(rt_array_get((SplArray*)&fake, 0) == rt_core_nil() &&
        !rt_array_set((SplArray*)&fake, 0, rt_value_int(1)), "generic access refuses a cached non-array");
    CHECK(rt_typed_words_u32_at((SplArray*)&fake, 0) == 0 &&
        rt_typed_words_u64_at((SplArray*)&fake, 0) == 0, "unsigned reads refuse a cached non-array");
    CHECK(rt_typed_words_i64_at((SplArray*)&fake, 0) == 0, "a cached non-array handle reads 0");
    fake.kind = RT_VALUE_HEAP_ARRAY;
    CHECK(rt_typed_words_i64_set((SplArray*)&fake, 1, 5), "a valid cached header stores");
    fake.len = 5;
    CHECK(!rt_typed_words_i64_set((SplArray*)&fake, 0, 6), "a cached header with len > cap is refused");
    fake.len = -1;
    CHECK(!rt_typed_words_i64_set((SplArray*)&fake, 0, 6), "a cached header with len < 0 is refused");
    CHECK(storage[0] == 0, "no refused store reached the data");
    CHECK(rt_core_immortal_registry_erase((uintptr_t)&fake) == 1, "erase the fake header");
    fake.len = 2;
    CHECK(!rt_typed_words_i64_set((SplArray*)&fake, 0, 6), "an erased header is refused");
}

static void check_flat_scalars(void) {
    int64_t flats[] = { 0, 1, 9, 17, -7, 4095, 4097 };
    for (size_t i = 0; i < sizeof flats / sizeof flats[0]; i++) {
        CHECK(!rt_typed_words_i64_set((SplArray*)(intptr_t)flats[i], 0, 1), "flat %lld refused", (long long)flats[i]);
        CHECK(rt_typed_words_i64_at((SplArray*)(intptr_t)flats[i], 0) == 0, "flat %lld reads 0", (long long)flats[i]);
        CHECK(rt_array_len((SplArray*)(intptr_t)flats[i]) == 0, "flat %lld has no length", (long long)flats[i]);
    }
}

/* The checked leaves preserve the source guard's process failure, while the
 * old getters deliberately retain negative-index/zero-on-OOB behavior. */
static void check_strict_index_panic(SplArray* array, int64_t idx, int64_t len, int bits) {
    int fds[2];
    if (pipe(fds) != 0) { CHECK(0, "strict panic pipe: %s", strerror(errno)); return; }
    fflush(stdout); fflush(stderr);
    pid_t pid = fork();
    if (pid < 0) { close(fds[0]); close(fds[1]); CHECK(0, "strict panic fork"); return; }
    if (pid == 0) {
        close(fds[0]);
        if (dup2(fds[1], STDERR_FILENO) < 0) _exit(98);
        close(fds[1]);
        if (bits == 32) (void)rt_typed_words_u32_checked_at(array, idx);
        else if (bits == 64) (void)rt_typed_words_u64_checked_at(array, idx);
        else (void)__simple_intrinsic_bounds_check(idx, len);
        _exit(99); /* trap must not return */
    }
    close(fds[1]);
    char actual[256], expected[128];
    size_t used = 0;
    int invalid = 0;
    for (;;) {
        char chunk[128];
        ssize_t n = read(fds[0], chunk, sizeof(chunk));
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) { invalid = 1; break; }
        if (n == 0) break;
        if ((size_t)n > sizeof(actual) - used) { invalid = 1; continue; }
        memcpy(actual + used, chunk, (size_t)n);
        used += (size_t)n;
    }
    close(fds[0]);
    int status = 0;
    pid_t waited;
    do { waited = waitpid(pid, &status, 0); } while (waited < 0 && errno == EINTR);
    int n = snprintf(expected, sizeof(expected), "error: semantic: array index out of bounds: index is %lld but length is %lld\n",
                     (long long)idx, (long long)len);
    CHECK(waited == pid && WIFEXITED(status) && WEXITSTATUS(status) == 1,
          "strict u%d failure must exit 1, status=%d", bits, status);
    CHECK(!invalid && n >= 0 && (size_t)n < sizeof(expected) && used == (size_t)n &&
          memcmp(actual, expected, used) == 0, "strict u%d failure must preserve exact stderr", bits);
}

static void check_strict_word_index(void) {
    CHECK(__simple_intrinsic_bounds_check(0, 1) == 0, "canonical successful guard unchanged");
    check_strict_index_panic(NULL, -1, 3, 0);
    check_strict_index_panic(NULL, 3, 3, 0);
    for (int packed = 0; packed <= 1; ++packed) {
        SplArray* a32 = packed ? rt_array_new_with_cap_u64(3) : rt_array_new(3);
        SplArray* a64 = packed ? rt_array_new_with_cap_u64(3) : rt_array_new(3);
        CHECK(a32 != NULL && a64 != NULL, "strict arrays allocated");
        CHECK(rt_typed_words_u32_push(a32, 0) && rt_typed_words_u32_push(a32, UINT32_C(0x80000000)) &&
              rt_typed_words_u32_push(a32, UINT32_MAX), "push typed u32 values");
        CHECK(rt_typed_words_u64_push(a64, 0) && rt_typed_words_u64_push(a64, INT64_MIN) &&
              rt_typed_words_u64_push(a64, -1), "push typed u64 values");
        CHECK(rt_typed_words_u32_checked_at(a32, 0) == 0 && rt_typed_words_u64_checked_at(a64, 0) == 0,
              "valid zero is not failure");
        CHECK(rt_typed_words_u32_checked_at(a32, 1) == UINT32_C(0x80000000) &&
              rt_typed_words_u32_checked_at(a32, 2) == UINT32_MAX, "u32 high bit retained");
        CHECK((uint64_t)rt_typed_words_u64_checked_at(a64, 1) == UINT64_C(0x8000000000000000), "u64 high bit retained");
        CHECK((uint64_t)rt_typed_words_u64_checked_at(a64, 2) == UINT64_MAX, "u64 highest word retained");
        for (int64_t i = 0; i < 3; ++i) {
            CHECK(rt_typed_words_u32_checked_at(a32, i) == rt_typed_words_u32_at(a32, i), "u32 decode parity");
            CHECK(rt_typed_words_u64_checked_at(a64, i) == rt_typed_words_u64_at(a64, i), "u64 decode parity");
        }
        const int64_t indices[] = {-1, 3, INT64_MIN, INT64_MAX};
        for (size_t j = 0; j < sizeof(indices)/sizeof(indices[0]); ++j) {
            check_strict_index_panic(a32, indices[j], 3, 32);
            check_strict_index_panic(a64, indices[j], 3, 64);
        }
        CHECK(rt_typed_words_u32_at(a32, -1) == UINT32_MAX && rt_typed_words_u64_at(a64, 3) == 0,
              "permissive getters retain their distinct contract");
        CHECK(rt_typed_words_u32_push(a32, 99) && rt_typed_words_u64_push(a64, 99), "grow current descriptors");
        CHECK(rt_typed_words_u32_checked_at(a32, 3) == 99 && rt_typed_words_u64_checked_at(a64, 3) == 99,
              "strict read uses current length after growth");
        check_strict_index_panic(a32, 4, 4, 32);
        check_strict_index_panic(a64, 4, 4, 64);
        rt_array_free(a32);
        rt_array_free(a64);
    }
    SplArray* empty = rt_array_new(0);
    check_strict_index_panic(empty, 0, 0, 32);
    check_strict_index_panic(empty, -1, 0, 64);
    rt_array_free(empty);
    check_strict_index_panic(NULL, 0, 0, 32);
    check_strict_index_panic((SplArray*)(intptr_t)9, 0, 0, 64);
    /* Hosted typed getters normalize byte-backed storage; a pure provider
     * must not inherit this storage convention without its own proof. */
    SplArray* b = rt_byte_array_new(2);
    CHECK(rt_typed_bytes_u8_push(b, 0) && rt_typed_bytes_u8_push(b, 255), "hosted byte storage");
    CHECK(rt_typed_words_u32_checked_at(b, 1) == 255 && rt_typed_words_u64_checked_at(b, 1) == 255,
          "strict hosted read preserves byte normalization");
    check_strict_index_panic(b, -1, 2, 32);
    check_strict_index_panic(b, 2, 2, 64);
    rt_array_free(b);
}

static void check_bytes_trap(void) {
    SplArray* b = rt_byte_array_new(4);
    RtCoreArray* array = rt_core_array_ptr(b);
    CHECK(array != NULL && (array->flags & RT_CORE_ARRAY_FLAG_BYTES), "actual byte-backed array");
    CHECK(rt_typed_bytes_u8_push(b, 1), "push a byte");
    CHECK(rt_typed_bytes_u8_push(b, 255), "push highest byte");
    CHECK(rt_typed_words_i64_at(b, 0) == 1 && rt_typed_words_i64_at(b, -1) == 255,
        "signed word read of bytes returns the unsigned byte");
    CHECK(rt_typed_words_u32_at(b, 0) == 1 && rt_typed_words_u32_at(b, -1) == 255,
        "u32 reads return the same byte");
    CHECK(rt_typed_words_u64_at(b, 0) == 1 && rt_typed_words_u64_at(b, -1) == 255,
        "u64 reads return the same byte");
    CHECK(rt_typed_words_i64_at(b, 2) == 0 && rt_typed_words_u32_at(b, INT64_MIN) == 0 &&
        rt_typed_words_u64_at(b, INT64_MAX) == 0, "byte-backed word reads reject out-of-range indices");
    CHECK(rt_array_len(b) == 2, "byte array length remains correct");
    fflush(stdout); fflush(stderr);
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); exit(2); }
    if (pid == 0) {
        int devnull = open("/dev/null", O_WRONLY);
        if (devnull >= 0) dup2(devnull, 2);
        (void)rt_core_array_ptr(b); /* cached */
        rt_typed_words_i64_set(b, 0, 1);
        _exit(0); /* reached only if the trap did not fire */
    }
    int status = 0;
    waitpid(pid, &status, 0);
    CHECK(!(WIFEXITED(status) && WEXITSTATUS(status) == 0), "a word write into a cached [u8] array must trap");
}

static atomic_int phase;
static void await_phase(int want) { while (atomic_load(&phase) != want) sched_yield(); }

static void* freeing_thread(void* arg) {
    await_phase(1);
    rt_array_free((SplArray*)arg);
    atomic_store(&phase, 2);
    return NULL;
}

static void check_second_thread(void) {
    SplArray* a = i64_array(8);
    CHECK(rt_typed_words_i64_set(a, 0, 1) && rt_typed_words_i64_set(a, 0, 2), "cached single-threaded");
    atomic_store(&phase, 0);
    pthread_t thread;
    if (pthread_create(&thread, NULL, freeing_thread, a) != 0) { perror("pthread_create"); exit(2); }
    uint64_t before = probes();
    CHECK(rt_typed_words_i64_set(a, 1, 3), "a store with a second thread alive");
    CHECK(probes() > before, "with a second thread alive the cache must not answer");
    before = probes();
    CHECK(rt_array_len(a) == 8, "length reads remain correct with a second thread alive");
    CHECK(probes() == before, "multi-threaded length repeats this thread's own answer");
    before = probes();
    CHECK(rt_core_numeric_arg(rt_array_get(a, 0)) == 2, "generic read with a second thread alive");
    CHECK(rt_array_set(a, 0, rt_value_int(3)), "generic store with a second thread alive");
    CHECK(probes() == before, "multi-threaded generic access repeats this thread's own answer");
    atomic_store(&phase, 1);
    await_phase(2);
    CHECK(!rt_typed_words_i64_set(a, 0, 4), "an array another thread freed must be refused");
    CHECK(rt_array_len(a) == 0, "length refuses an array freed by a second thread");
    CHECK(rt_array_get(a, 0) == rt_core_nil() && !rt_array_set(a, 0, rt_value_int(1)),
        "generic access refuses an array freed by a second thread");
    pthread_join(thread, NULL);
}

static uintptr_t fake_ptr(uint64_t i) {
    return (uintptr_t)(0x7100000000ULL + (i << 4)); /* never dereferenced by membership */
}
static int live(uintptr_t p) { return rt_core_is_registered_immortal_ptr((void*)p); }

static void check_registry(void) {
    uintptr_t p = fake_ptr(1), q = fake_ptr(2), never = fake_ptr(3);
    CHECK(!live(never), "a never-registered pointer is not live");
    CHECK(rt_core_register_immortal_ptr((void*)p) && rt_core_register_immortal_ptr((void*)q), "register p, q");
    CHECK(live(p) && live(p) && live(q), "p and q are live");
    CHECK(!live(never), "a never-registered pointer is not live after hits");
    CHECK(rt_core_immortal_registry_erase(p) == 1, "erase the cached p");
    CHECK(!live(p) && !live(p), "an erased pointer is not answered from the cache");
    CHECK(live(q), "q stays live after another pointer is erased");
    CHECK(rt_core_register_immortal_ptr((void*)p) && live(p), "p is live again after re-registration");
    int both = 1;
    for (int i = 0; i < 1000; i++) both &= live(p) && live(q);
    CHECK(both, "two pointers probed alternately both stay live");
    CHECK(rt_core_immortal_registry_erase(q) == 1 && !live(q) && live(p), "erase q");
    CHECK(rt_core_immortal_registry_erase(p) == 1 && !live(p), "erase p");
    CHECK(rt_core_immortal_registry_erase(p) == 0, "a second erase removes nothing");

    uintptr_t r = fake_ptr(10);
    CHECK(rt_core_register_immortal_ptr((void*)r) && live(r), "the parent caches r");
    fflush(stdout); fflush(stderr);
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); exit(2); }
    if (pid == 0) {
        spl_immortal_registry_freeze_for_fork_child_v1();
        int bad = 0;
        if (!live(r)) bad |= 1;
        if (rt_core_immortal_registry_erase(r) != 1) bad |= 2;
        if (live(r) || live(r)) bad |= 4;
        if (!rt_core_register_immortal_ptr((void*)r) || !live(r)) bad |= 8;
        _exit(bad);
    }
    int status = 0;
    waitpid(pid, &status, 0);
    CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 0, "fork child registry answers were wrong (bitmask %d)",
        WIFEXITED(status) ? WEXITSTATUS(status) : -1);
    CHECK(live(r) && rt_core_immortal_registry_erase(r) == 1, "the parent still owns r");
}

int main(void) {
    check_cost_and_values();
    check_generic_hot_access();
    check_cached_non_array();
    check_flat_scalars();
    check_bytes_trap();
    check_strict_word_index();
    check_registry();
    check_second_thread(); /* last: the process is multi-threaded afterwards */
    if (failures) {
        fprintf(stderr, "rt_typed_words_hot_path_selfcheck: %d check(s) FAILED\n", failures);
        return 1;
    }
    puts("rt_typed_words_hot_path_selfcheck: PASS");
    return 0;
}
#endif
