/* Transient scopes and other threads (hosted shape: runtime_memory.c without
 * SIMPLE_RUNTIME_MEMORY_OWNER). An owner thread makes blocks in its scope and
 * hands them to a partner, which frees, resizes or promotes them before the
 * scope ends or while it ends. Every block must be freed exactly once; the
 * address sanitizer run is the judge of that.
 *
 * While the scope ends, only a promote tells the partner whether the block is
 * still there: 1 = the partner owns it now, 0 = the scope freed it.
 *
 * One pair (two threads), then four pairs (eight threads). After that a thread
 * with and a thread without a scope of its own use their own blocks: those must
 * still be resized, promoted and really freed.
 */
#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: runtime_memory_scope_threads_test needs pthreads"); return 0; }
#else
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__GLIBC__)
#include <malloc.h>
#endif

uint8_t* rt_alloc(int64_t size);
void* rt_realloc(void* ptr, int64_t size);
void rt_free(uint8_t* ptr);
uint8_t* rt_struct_alloc(int64_t size);
int32_t rt_transient_raw_scope_begin(void);
int32_t rt_transient_raw_scope_end(void);
int32_t rt_transient_raw_scope_pause(void);
int32_t rt_transient_raw_promote(uintptr_t ptr);
int32_t spl_transient_raw_promote_all_v1(const uintptr_t* ptrs, int64_t count);
int32_t spl_raw_block_scope_owner_v1(uintptr_t ptr);
int64_t rt_transient_raw_words(int64_t value, const uintptr_t** words, uintptr_t* canonical);
int8_t rt_struct_receiver_valid(int64_t value, int64_t offset, int64_t width);

/* A thread that had a scope keeps its small table until the process ends. */
const char* __asan_default_options(void) { return "detect_leaks=0"; }

#define CHECK(c) do { \
    if (!(c)) { fprintf(stderr, "FAIL line %d: %s\n", __LINE__, #c); _Exit(1); } \
} while (0)

#define PAIRS 4
#define BLOCKS 64
#define ROUNDS 300

/* sched_yield, so that the threads really meet on a loaded host. */
typedef struct { int parties, waiting, generation; } Gate;
static void gate_wait(Gate* gate) {
    const int generation = __atomic_load_n(&gate->generation, __ATOMIC_ACQUIRE);
    if (__atomic_add_fetch(&gate->waiting, 1, __ATOMIC_ACQ_REL) == gate->parties) {
        __atomic_store_n(&gate->waiting, 0, __ATOMIC_RELAXED);
        __atomic_store_n(&gate->generation, generation + 1, __ATOMIC_RELEASE);
        return;
    }
    while (__atomic_load_n(&gate->generation, __ATOMIC_ACQUIRE) == generation) sched_yield();
}

/* All pairs step together: no thread allocates while a partner may still
 * hold the address of a block whose scope has ended. */
static Gate gate;

typedef struct {
    uint8_t* scoped[BLOCKS];    /* freed by the partner before the end */
    uint8_t* racing[BLOCKS];    /* promoted and freed by the partner during the end */
    int kept_racing[BLOCKS];    /* the partner got it */
    uint8_t* promoted[BLOCKS];  /* promoted by the owner, freed during the end */
    uint8_t* resized[2];        /* struct, raw: resized by the partner */
    uint8_t* handed[2];         /* struct, raw: promoted by the partner before the end */
} Pair;

static uint8_t* make(int i, int size) {
    uint8_t* block = i % 3 == 0 ? rt_struct_alloc(size) : rt_alloc(size);
    memset(block, 0x5A, (size_t)size);
    return block;
}

static uint8_t* grow(uint8_t* block) {
    uint8_t* next = (uint8_t*)rt_realloc(block, 4096);
    CHECK(next != NULL && next[0] == 0x5A && next[47] == 0x5A);
    next[4095] = 1;
    return next;
}

static void* owner(void* arg) {
    Pair* pair = (Pair*)arg;
    uint8_t* later[BLOCKS];
    for (int round = 0; round < ROUNDS; round++) {
        CHECK(rt_transient_raw_scope_begin() == 1);
        for (int i = 0; i < BLOCKS; i++) {
            pair->scoped[i] = make(i, 48);
            pair->racing[i] = make(i, 48);
            pair->promoted[i] = make(i, 48);
            CHECK(rt_transient_raw_promote((uintptr_t)pair->promoted[i]) == 1);
        }
        for (int kind = 0; kind < 2; kind++) {
            pair->resized[kind] = make(kind, 48);
            pair->handed[kind] = make(kind, 48);
        }
        gate_wait(&gate);           /* the partner uses the open scope */
        gate_wait(&gate);
        gate_wait(&gate);           /* the partner frees while the scope ends */
        CHECK(rt_transient_raw_scope_end() == 1);
        gate_wait(&gate);
        for (int kind = 0; kind < 2; kind++) {
            CHECK(pair->handed[kind][0] == 0x5A && pair->handed[kind][47] == 0x5A);
            rt_free(pair->handed[kind]);
        }
        gate_wait(&gate);
        /* The addresses come back: no older scope may own the new blocks. */
        for (int i = 0; i < BLOCKS; i++) later[i] = make(i, 48);
        CHECK(rt_transient_raw_scope_begin() == 1);
        CHECK(rt_transient_raw_scope_end() == 1);
        for (int i = 0; i < BLOCKS; i++) {
            CHECK(later[i][0] == 0x5A && later[i][47] == 0x5A);
            rt_free(later[i]);
        }
    }
    return NULL;
}

static void* partner(void* arg) {
    Pair* pair = (Pair*)arg;
    for (int round = 0; round < ROUNDS; round++) {
        gate_wait(&gate);
        for (int i = 0; i < BLOCKS; i++) rt_free(pair->scoped[i]);
        for (int kind = 0; kind < 2; kind++) {
            const uintptr_t* words = NULL;
            CHECK(rt_transient_raw_words((int64_t)(uintptr_t)pair->handed[kind], &words, NULL) == 6);
            CHECK(rt_transient_raw_promote((uintptr_t)pair->handed[kind]) == 1);
            rt_free(grow(pair->resized[kind]));
        }
        gate_wait(&gate);
        gate_wait(&gate);
        for (int i = 0; i < BLOCKS; i++) {
            pair->kept_racing[i] = rt_transient_raw_promote((uintptr_t)pair->racing[i]) == 1;
            rt_free(pair->promoted[i]);
        }
        gate_wait(&gate);
        for (int i = 0; i < BLOCKS; i++) {
            if (!pair->kept_racing[i]) continue;
            CHECK(pair->racing[i][0] == 0x5A && pair->racing[i][47] == 0x5A);
            rt_free(pair->racing[i]);
        }
        gate_wait(&gate);
    }
    return NULL;
}

static void run(int pairs) {
    static Pair data[PAIRS];
    pthread_t threads[2 * PAIRS];
    gate = (Gate){2 * pairs, 0, 0};
    for (int i = 0; i < pairs; i++) {
        CHECK(pthread_create(&threads[2 * i], NULL, owner, &data[i]) == 0);
        CHECK(pthread_create(&threads[2 * i + 1], NULL, partner, &data[i]) == 0);
    }
    for (int i = 0; i < 2 * pairs; i++) pthread_join(threads[i], NULL);
}

/* Heap bytes in use, or 0 where the C library cannot tell (a sanitizer's
 * allocator reports nothing here). */
static size_t heap_in_use(void) {
#if defined(__GLIBC__) && (__GLIBC__ > 2 || __GLIBC_MINOR__ >= 33)
    const struct mallinfo2 info = mallinfo2();
    return info.uordblks + info.hblkhd;
#else
    return 0;
#endif
}

static void own_blocks(int promote) {
    for (int kind = 0; kind < 2; kind++) {   /* 0 = struct, 1 = raw */
        uint8_t* block = make(kind, 48);
        if (promote) CHECK(rt_transient_raw_promote((uintptr_t)block) == 1);
        rt_free(block);
        block = grow(make(kind, 48));
        if (promote) CHECK(rt_transient_raw_promote((uintptr_t)block) == 1);
        rt_free(block);
    }
}

static void* own_work(void* with_scope) {
    size_t before = 0;
    for (int i = 0; i < 3000; i++) {
        if (i == 1000) before = heap_in_use();
        own_blocks(1);
        if (!with_scope) continue;
        uint8_t* outside[2] = {make(0, 48), make(1, 48)};
        CHECK(rt_transient_raw_scope_begin() == 1);
        own_blocks(0);
        own_blocks(1);
        for (int kind = 0; kind < 2; kind++) {
            CHECK(rt_transient_raw_promote((uintptr_t)outside[kind]) == 1);
            outside[kind] = grow(outside[kind]);
            make(kind, 48);         /* left for the end of the scope */
            grow(make(kind, 48));
        }
        CHECK(rt_transient_raw_scope_pause() == 1);
        own_blocks(1);
        CHECK(rt_transient_raw_scope_end() == 1);
        rt_free(outside[0]);
        rt_free(outside[1]);
    }
    CHECK(heap_in_use() <= before + 32 * 1024);
    return NULL;
}

/* Memory that did not come from rt_alloc, while another scope is open. */
static void* other_memory(void* unused) {
    (void)unused;
    const size_t before = heap_in_use();
    for (int i = 0; i < 1000; i++) rt_free((uint8_t*)malloc(1000));
    CHECK(heap_in_use() <= before + 32 * 1024);
    uint8_t* block = (uint8_t*)malloc(48);
    memset(block, 0x5A, 48);
    rt_free(grow(block));
    return NULL;
}

static uint8_t* left_open[2000];
static void* leave_open(void* unused) {
    (void)unused;
    CHECK(rt_transient_raw_scope_begin() == 1);
    for (int i = 0; i < 2000; i++) left_open[i] = make(i, 1000);
    return NULL;                    /* exits inside its scope */
}

static void* take_one(void* block) {
    CHECK(rt_struct_receiver_valid((int64_t)(uintptr_t)block, 0, 8) == 1);
    rt_free((uint8_t*)block);
    return NULL;
}

static void on_thread(void* (*work)(void*), void* arg) {
    pthread_t thread;
    CHECK(pthread_create(&thread, NULL, work, arg) == 0);
    pthread_join(thread, NULL);
}

static void other_blocks(void) {
    CHECK(rt_transient_raw_scope_begin() == 1);
    uint8_t* taken = rt_struct_alloc(48);
    uint8_t* mine = rt_struct_alloc(48);
    on_thread(other_memory, NULL);
    on_thread(take_one, taken);
    /* The entries of a struct go with its block, and only with it. */
    CHECK(rt_struct_receiver_valid((int64_t)(uintptr_t)taken, 0, 8) == 0);
    CHECK(rt_struct_receiver_valid((int64_t)(uintptr_t)mine, 0, 8) == 1);
    CHECK(rt_transient_raw_scope_end() == 1);
    CHECK(rt_struct_receiver_valid((int64_t)(uintptr_t)mine, 0, 8) == 0);
    other_memory(NULL);

    const size_t before = heap_in_use();
    on_thread(leave_open, NULL);
    for (int i = 0; i < 2000; i++) rt_free(left_open[i]);
    /* Its index stays (4096 entries), the 2 MB of blocks do not. */
    CHECK(heap_in_use() <= before + 256 * 1024);
}

/* The table of the owner grows (and moves) while the partner takes blocks out
 * of it: every second one is promoted, the others are freed. */
#define TAKEN 2048
#define GROWTH 60000
#define GROW_ROUNDS 25
static uint8_t* grown_taken[TAKEN];
static int grown_go;

static void* take_while_growing(void* unused) {
    (void)unused;
    for (int round = 1; round <= GROW_ROUNDS; round++) {
        while (__atomic_load_n(&grown_go, __ATOMIC_ACQUIRE) != round) sched_yield();
        for (int i = 0; i < TAKEN; i++) {
            if (i % 2 == 0) CHECK(rt_transient_raw_promote((uintptr_t)grown_taken[i]) == 1);
            else rt_free(grown_taken[i]);
        }
        __atomic_store_n(&grown_go, -round, __ATOMIC_RELEASE);
    }
    return NULL;
}

static void grow_while_taken(void) {
    pthread_t thread;
    CHECK(pthread_create(&thread, NULL, take_while_growing, NULL) == 0);
    for (int round = 1; round <= GROW_ROUNDS; round++) {
        CHECK(rt_transient_raw_scope_begin() == 1);
        for (int i = 0; i < TAKEN; i++) grown_taken[i] = make(1, 48);
        __atomic_store_n(&grown_go, round, __ATOMIC_RELEASE);
        for (int i = 0; i < GROWTH; i++) rt_alloc(8);
        while (__atomic_load_n(&grown_go, __ATOMIC_ACQUIRE) != -round) sched_yield();
        CHECK(rt_transient_raw_scope_end() == 1);
        for (int i = 0; i < TAKEN; i += 2) {
            CHECK(spl_raw_block_scope_owner_v1((uintptr_t)grown_taken[i]) == 0);
            CHECK(grown_taken[i][0] == 0x5A && grown_taken[i][47] == 0x5A);
            rt_free(grown_taken[i]);
        }
    }
    pthread_join(thread, NULL);
}

static void* free_one(void* block) {
    rt_free((uint8_t*)block);
    return NULL;
}

static uint8_t* borrowed[2];
static void* lend(void* unused) {
    (void)unused;
    CHECK(rt_transient_raw_scope_begin() == 1);
    borrowed[0] = make(1, 48);
    borrowed[1] = make(0, 48);
    return NULL;                    /* its scope stays open */
}

/* A block that is not the scope's own leaves nothing in the scope's table, so
 * nothing goes stale when another thread frees it. */
static void not_owned(void) {
    CHECK(rt_transient_raw_scope_begin() == 1);
    uint8_t* promoted = make(1, 48);
    CHECK(rt_transient_raw_promote((uintptr_t)promoted) == 1);
    CHECK(rt_transient_raw_scope_pause() == 1);
    uint8_t* paused = make(1, 48);
    CHECK(rt_transient_raw_promote((uintptr_t)paused) == 1);
    uint8_t* gone[2] = {promoted, paused};
    for (int i = 0; i < 2; i++) {
        CHECK(spl_raw_block_scope_owner_v1((uintptr_t)gone[i]) == 0);
        on_thread(free_one, gone[i]);
        CHECK(spl_raw_block_scope_owner_v1((uintptr_t)gone[i]) == -1);
        CHECK(rt_transient_raw_promote((uintptr_t)gone[i]) == 0);
    }
    CHECK(rt_transient_raw_scope_end() == 1);
}

/* A graph is promoted as a whole or not at all. */
static void whole_graph(void) {
    on_thread(lend, NULL);
    CHECK(rt_transient_raw_scope_begin() == 1);
    uint8_t* mine = make(1, 48);
    uintptr_t graph[4] = {(uintptr_t)mine, (uintptr_t)borrowed[0], (uintptr_t)borrowed[1], (uintptr_t)&graph};
    CHECK(spl_transient_raw_promote_all_v1(graph, 4) == 0);
    CHECK(spl_raw_block_scope_owner_v1((uintptr_t)mine) == 1);
    CHECK(spl_raw_block_scope_owner_v1((uintptr_t)borrowed[0]) == -1);
    CHECK(spl_transient_raw_promote_all_v1(graph, 3) == 1);
    CHECK(rt_transient_raw_scope_end() == 1);
    for (int i = 0; i < 3; i++) {
        CHECK(spl_raw_block_scope_owner_v1(graph[i]) == 0);
        rt_free((uint8_t*)graph[i]);
    }
}

int main(int argc, char** argv) {
    if (argc > 1) {
        run(atoi(argv[1]));
    } else {
        run(1);
        run(PAIRS);
    }
    on_thread(own_work, &gate);
    own_work(NULL);
    not_owned();
    whole_graph();
    grow_while_taken();
    other_blocks();
    on_thread(own_work, &gate);     /* beside a scope that never ends */
    own_work(NULL);
    puts("PASS runtime_memory_scope_threads_test");
    return 0;
}
#endif
