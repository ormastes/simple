/* Isolated-thread worker arguments must arrive bit-exact, whatever the i64
 * looks like, wherever the callable record lives and in whatever order spawns
 * run (isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12).
 *
 * The spawner boxes each i64 with rt_value_int_wide: an in-range value becomes
 * the immediate `v << 3`, a value outside the 61-bit payload a heap box. A
 * worker on the raw i64 ABI must receive v in both cases, a worker on the
 * RuntimeValue ABI the word itself. The original flake depended on where the
 * allocator put the record, so every case is repeated over heap records (with
 * allocation churn), static records and records mapped low enough that
 * addr << 3 is itself a user address.
 *
 * Link against the real core-C runtime objects, not stubs: the wide box and
 * its registry are the point. Runner: check-rt-thread-owner-contract.shs.
 * Usage: rt_thread_raw_worker_arg_selfcheck [first-seed] [seed-count] */
#ifdef NDEBUG
#error "This contract requires enabled assertions"
#endif
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "../runtime_value.h"

extern int64_t rt_thread_spawn_isolated(int64_t closure, int64_t data);
extern int64_t rt_thread_spawn_isolated_kind(int64_t kind, int64_t closure, int64_t data);
extern int64_t rt_thread_spawn_isolated_with_args(int64_t closure, int64_t a, int64_t b);
extern int64_t rt_thread_spawn_isolated_with_args_kind(int64_t kind, int64_t closure, int64_t a, int64_t b);
extern int64_t rt_thread_join(int64_t handle);
extern void rt_thread_free(int64_t handle);
extern int64_t rt_value_int(int64_t value);
extern int64_t rt_value_u64(int64_t bits);
extern int64_t rt_value_float(double value);
extern int64_t rt_value_bool(int64_t value);
extern int64_t rt_string_new(const uint8_t* bytes, uint64_t len);
extern int64_t rt_array_new(int64_t capacity);
extern int64_t rt_enum_new(int32_t enum_id, int32_t discriminant, int64_t payload);
extern int8_t rt_transient_array_scope_begin(void);
extern int8_t rt_transient_array_scope_end(void);

#define DIRECT_MARKER 0x5344495245435446LL
#define NIL ((int64_t)3)

/* ---- workers: the result is a mix of the exact words received ---- */
static int64_t mix(int64_t a, int64_t b) {
    uint64_t x = (uint64_t)a * UINT64_C(0x9E3779B97F4A7C15);
    uint64_t y = (uint64_t)b * UINT64_C(0xC2B2AE3D27D4EB4F);
    return (int64_t)(x ^ ((y << 23) | (y >> 41)));
}
static int64_t raw1(int64_t a) { return mix(a, 77); }
static int64_t raw2(int64_t a, int64_t b) { return mix(a, b); }
static int64_t rec1(int64_t env, int64_t a) { return mix(a, 77) + env; }
static int64_t rec2(int64_t env, int64_t a, int64_t b) { return mix(a, b) + env; }
static int64_t hostile2(int64_t a, int64_t b) { (void)a; (void)b; return -1; }

/* ---- deterministic order ---- */
static uint64_t rng_state;
static uint64_t rng(void) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 7;
    rng_state ^= rng_state << 17;
    return rng_state;
}

static unsigned long g_checked, g_failed;
static void check(const char* what, int64_t v, int64_t got, int64_t want) {
    g_checked++;
    if (got == want) return;
    if (g_failed++ < 60) {
        printf("  MISMATCH %s v=0x%016" PRIx64 " got=0x%016" PRIx64 " want=0x%016" PRIx64 "\n",
               what, (uint64_t)v, (uint64_t)got, (uint64_t)want);
    }
}
static int64_t join_free(int64_t h) {
    assert(h != 0);
    int64_t r = rt_thread_join(h);
    rt_thread_free(h);
    return r;
}

/* ---- record placement ---- */
#ifdef _WIN32
#include <windows.h>
static void* map_low(uintptr_t at) { return VirtualAlloc((void*)at, 4096, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE); }
#else
#include <sys/mman.h>
static void* map_low(uintptr_t at) {
    void* p = mmap((void*)at, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) return NULL;
    if ((uintptr_t)p != at) { munmap(p, 4096); return NULL; }
    return p;
}
#endif
static int64_t static_slots[8];
static int64_t* low_page;      /* A */
static int64_t* low_page_x8;   /* A << 3: a different, live record page */

/* Slots: [0..1] closure record 1-arg, [2..3] closure record 2-arg,
 *        [4..5] direct 1-arg, [6..7] direct 2-arg. */
static void fill(int64_t* s) {
    s[0] = (int64_t)(intptr_t)rec1; s[1] = 0;
    s[2] = (int64_t)(intptr_t)rec2; s[3] = 0;
    s[4] = (int64_t)(intptr_t)raw1; s[5] = DIRECT_MARKER;
    s[6] = (int64_t)(intptr_t)raw2; s[7] = DIRECT_MARKER;
}

#define NVALUES 40
static int64_t values[NVALUES];
static int build_values(const int64_t* live) {
    int n = 0;
    int64_t p = (int64_t)(intptr_t)live;
    const int64_t fixed[] = {
        0, 1, -1, 2, 3, 7, 8, 9, 11, 19, -7, -8, -9, 4095, 4096, 4097, 80, 256,
        (INT64_C(1) << 60) - 1, INT64_C(1) << 60, -(INT64_C(1) << 60), -(INT64_C(1) << 60) - 1,
        INT64_C(1) << 61, INT64_C(1) << 62, INT64_MAX, INT64_MIN, INT64_MIN + 1,
        INT64_C(1798000000000000000), /* 2026 in ns since the epoch */
        /* values equal to live addresses, plain and in tagged disguises */
        p, p | 1, p | 3, (int64_t)((uint64_t)p << 3), -p, p >> 3,
        (int64_t)(intptr_t)raw2, (int64_t)(intptr_t)raw2 | 1,
        (int64_t)(intptr_t)values,
        /* the handle word of a live wide box, passed as a plain integer */
        rt_value_int(INT64_MAX),
    };
    for (size_t i = 0; i < sizeof(fixed) / sizeof(fixed[0]); i++) values[n++] = fixed[i];
    assert(n <= NVALUES);
    return n;
}

static void one_case(int64_t* s, int64_t a, int64_t b, unsigned which) {
    const int64_t ba = rt_value_int(a), bb = rt_value_int(b);
    const int64_t addr = (int64_t)(intptr_t)s;
    switch (which) {
    case 0: /* raw i64 ABI: int-tagged two-word direct record */
        check("raw direct2", a, join_free(rt_thread_spawn_isolated_with_args((addr + 48) << 3, ba, bb)), mix(a, b));
        break;
    case 1:
        check("raw direct1", a, join_free(rt_thread_spawn_isolated((addr + 32) << 3, ba)), mix(a, 77));
        break;
    case 2: /* raw i64 ABI: closure record, the record address is the env */
        check("raw closure2", a, join_free(rt_thread_spawn_isolated_with_args((addr + 16) << 3, ba, bb)),
              mix(a, b) + addr + 16);
        break;
    case 3:
        check("raw closure1", a, join_free(rt_thread_spawn_isolated(addr << 3, ba)), mix(a, 77) + addr);
        break;
    case 4: /* raw i64 ABI: bare entry address (natively compiled fn value) */
        check("raw bare2", a, join_free(rt_thread_spawn_isolated_with_args((int64_t)(intptr_t)raw2, ba, bb)), mix(a, b));
        break;
    case 5:
        check("raw bare1", a, join_free(rt_thread_spawn_isolated((int64_t)(intptr_t)raw1, ba)), mix(a, 77));
        break;
    case 6: /* RuntimeValue ABI: worker gets the word itself, never decoded */
        check("value heap-tagged2", a,
              join_free(rt_thread_spawn_isolated_with_args((addr + 16) | 1, ba, bb)), mix(ba, bb) + addr + 16);
        break;
    case 7:
        check("value heap-tagged1", a, join_free(rt_thread_spawn_isolated(addr | 1, ba)), mix(ba, 77) + addr);
        break;
    case 8: /* ADDRESS: arbitrary unboxed words pass through unchanged */
        check("address direct2", a,
              join_free(rt_thread_spawn_isolated_with_args_kind(RT_WORKER_CLOSURE_ADDRESS, addr + 48, a, b)), mix(a, b));
        break;
    case 9:
        check("address closure1", a,
              join_free(rt_thread_spawn_isolated_kind(RT_WORKER_CLOSURE_ADDRESS, addr, a)), mix(a, 77) + addr);
        break;
    case 10: { /* the spawner's scope frees the boxes before the join */
        const int8_t open = rt_transient_array_scope_begin();
        assert(open);
        const int64_t h = rt_thread_spawn_isolated_with_args((addr + 48) << 3, rt_value_int(a), rt_value_int(b));
        assert(rt_transient_array_scope_end());
        check("raw direct2 scoped box", a, join_free(h), mix(a, b));
        break;
    }
    default: /* non-integer handles stay tagged on the raw path */
        check("raw nil", NIL, join_free(rt_thread_spawn_isolated_with_args((addr + 48) << 3, NIL, bb)), mix(NIL, b));
        break;
    }
}
#define NCASES 12u

/* Overlapping workers: BATCH spawns outstanding, joined in shuffled order,
 * from several spawner threads at once. Each spawner owns its records. */
#define BATCH 48
typedef struct { uint64_t rng; int nv; int rounds; unsigned long checked, failed; } Spawner;
static uint64_t spawner_rng(Spawner* sp) {
    sp->rng ^= sp->rng << 13;
    sp->rng ^= sp->rng >> 7;
    sp->rng ^= sp->rng << 17;
    return sp->rng;
}
static void spawner_run(Spawner* sp) {
    for (int round = 0; round < sp->rounds; round++) {
        int64_t handle[BATCH], want[BATCH];
        int64_t* rec[BATCH];
        for (int i = 0; i < BATCH; i++) {
            const int64_t a = values[spawner_rng(sp) % (uint64_t)sp->nv];
            const int64_t b = values[spawner_rng(sp) % (uint64_t)sp->nv];
            rec[i] = (int64_t*)malloc(8 * sizeof(int64_t));
            assert(rec[i]);
            fill(rec[i]);
            const int64_t addr = (int64_t)(intptr_t)rec[i];
            switch (spawner_rng(sp) % 4) {
            case 0:
                handle[i] = rt_thread_spawn_isolated_with_args((addr + 48) << 3, rt_value_int(a), rt_value_int(b));
                want[i] = mix(a, b);
                break;
            case 1:
                handle[i] = rt_thread_spawn_isolated_with_args((addr + 16) << 3, rt_value_int(a), rt_value_int(b));
                want[i] = mix(a, b) + addr + 16;
                break;
            case 2:
                handle[i] = rt_thread_spawn_isolated_with_args((int64_t)(intptr_t)raw2, rt_value_int(a), rt_value_int(b));
                want[i] = mix(a, b);
                break;
            default:
                handle[i] = rt_thread_spawn_isolated_with_args_kind(RT_WORKER_CLOSURE_ADDRESS, addr + 48, a, b);
                want[i] = mix(a, b);
                break;
            }
            assert(handle[i] != 0);
        }
        for (int i = BATCH - 1; i >= 0; i--) {
            const int j = (int)(spawner_rng(sp) % (uint64_t)(i + 1));
            sp->checked++;
            if (rt_thread_join(handle[j]) != want[j]) sp->failed++;
            rt_thread_free(handle[j]);
            free(rec[j]);
            handle[j] = handle[i]; want[j] = want[i]; rec[j] = rec[i];
        }
    }
}
#define SPAWNERS 4
#ifdef _WIN32
static DWORD WINAPI spawner_main(LPVOID raw) { spawner_run((Spawner*)raw); return 0; }
#else
#include <pthread.h>
static void* spawner_main(void* raw) { spawner_run((Spawner*)raw); return NULL; }
#endif
static void concurrent_spawners(uint64_t seed, int nv, int rounds) {
    Spawner sp[SPAWNERS];
#ifdef _WIN32
    HANDLE t[SPAWNERS];
#else
    pthread_t t[SPAWNERS];
#endif
    for (int i = 0; i < SPAWNERS; i++) {
        sp[i] = (Spawner){ .rng = (seed * 31 + (uint64_t)i + 1) * UINT64_C(0x2545F4914F6CDD1D), .nv = nv, .rounds = rounds };
#ifdef _WIN32
        t[i] = CreateThread(NULL, 0, spawner_main, &sp[i], 0, NULL);
        assert(t[i] != NULL);
#else
        const int rc = pthread_create(&t[i], NULL, spawner_main, &sp[i]);
        assert(rc == 0);
#endif
    }
    unsigned long failed = 0;
    for (int i = 0; i < SPAWNERS; i++) {
#ifdef _WIN32
        WaitForSingleObject(t[i], INFINITE);
        CloseHandle(t[i]);
#else
        pthread_join(t[i], NULL);
#endif
        g_checked += sp[i].checked;
        failed += sp[i].failed;
    }
    if (failed) printf("  MISMATCH concurrent spawners seed=%" PRIu64 " failed=%lu\n", seed, failed);
    g_failed += failed;
}

/* Only the two boxed i64 forms are decoded on the raw path. Every other value
 * reaches the worker as the very word the spawner passed, in either argument
 * position and for each raw callable shape. */
static void non_integer_values(void) {
    const uint8_t text[] = "worker text";
    const struct { const char* what; int64_t word; } cases[] = {
        {"raw text handle", rt_string_new(text, sizeof(text) - 1)},
        {"raw float box", rt_value_float(0.1)},
        {"raw array handle", rt_array_new(4)},
        {"raw enum handle", rt_enum_new(7, 1, NIL)},
        {"raw u64 box", rt_value_u64((int64_t)UINT64_C(0x8000000000000001))},
        {"raw true", rt_value_bool(1)},
        {"raw false", rt_value_bool(0)},
        {"raw nil", NIL},
    };
    const int64_t addr = (int64_t)(intptr_t)static_slots;
    const int64_t wide = rt_value_int(INT64_MAX);
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
        const int64_t w = cases[i].word;
        assert(((uint64_t)w & TAG_MASK) == (i < 5 ? TAG_HEAP : TAG_SPECIAL));
        check(cases[i].what, w, join_free(rt_thread_spawn_isolated((addr + 32) << 3, w)), mix(w, 77));
        check(cases[i].what, w, join_free(rt_thread_spawn_isolated((int64_t)(intptr_t)raw1, w)), mix(w, 77));
        check(cases[i].what, w, join_free(rt_thread_spawn_isolated_with_args((addr + 48) << 3, w, wide)),
              mix(w, INT64_MAX));
        check(cases[i].what, w, join_free(rt_thread_spawn_isolated_with_args((addr + 16) << 3, wide, w)),
              mix(INT64_MAX, w) + addr + 16);
    }
}

/* The bare-entry word W is 64-aligned here, so it also reads as the int-tagged
 * form of a record at W >> 3. With a live hostile record there, W must still
 * run the function it names. Returns 0 when this host refuses the mapping. */
#if defined(__clang__) || defined(__GNUC__)
__attribute__((aligned(64)))
#endif
static int64_t aligned_raw2(int64_t a, int64_t b) { return mix(a, b); }
static int hostile_shadow_record(void) {
    const uintptr_t word = (uintptr_t)aligned_raw2;
    if (word & 7u) return 0;
    const uintptr_t shadow = word >> 3;
    if (!map_low(shadow & ~(uintptr_t)4095)) return 0;
    if ((shadow & 7u) || (shadow & 4095u) > 4096 - 16) return 0;
    ((int64_t*)shadow)[0] = (int64_t)(intptr_t)hostile2;
    ((int64_t*)shadow)[1] = DIRECT_MARKER;
    check("bare entry over shadow record", 5,
          join_free(rt_thread_spawn_isolated_with_args((int64_t)word, 5 << 3, 6 << 3)), mix(5, 6));
    return 1;
}

/* ---- closure slot: only code and records of code may run ----
 * isolated_thread_closure_slot_integer_jump_2026-12-22: an integer in the slot
 * was jumped to, or read as a record. Each POSIX case runs in a child, so a
 * crash is one counted failure instead of the end of the run. */
#ifndef _WIN32
#include <signal.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
#endif
enum { SLOT_ARGS1, SLOT_ARGS2, SLOT_LEGACY, SLOT_ADDRESS };
static int64_t slot_spawn(int shape, int64_t word) {
    switch (shape) {
    case SLOT_ARGS1: return rt_thread_spawn_isolated(word, 5 << 3);
    case SLOT_ARGS2: return rt_thread_spawn_isolated_with_args(word, 5 << 3, 6 << 3);
    case SLOT_LEGACY: return rt_thread_spawn_isolated(0, word);
    default: return rt_thread_spawn_isolated_kind(RT_WORKER_CLOSURE_ADDRESS, word, 5);
    }
}
#define SLOT_SUM 11 /* 5 + 6, from an adding two-argument worker */
#if defined(__linux__)
static int64_t sum2(int64_t a, int64_t b) { return a + b; }
#endif
static int slot_outcome(int shape, int64_t word) { /* 0: rejected, SLOT_SUM: ran and added, 1: ran */
    const int64_t h = slot_spawn(shape, word);
    if (h == 0) return 0;
    return join_free(h) == SLOT_SUM ? SLOT_SUM : 1;
}
static void slot_case(const char* what, int shape, int64_t word, int want) {
#ifdef _WIN32
    check(what, word, slot_outcome(shape, word), want);
#else
    fflush(stdout);
    const pid_t child = fork();
    assert(child >= 0);
    if (child == 0) {
        signal(SIGSEGV, SIG_DFL); signal(SIGBUS, SIG_DFL); signal(SIGILL, SIG_DFL);
        alarm(5); /* a wild jump may also spin */
        _exit(slot_outcome(shape, word));
    }
    int status = 0;
    assert(waitpid(child, &status, 0) == child);
    /* got -N: died of signal N */
    check(what, word, WIFSIGNALED(status) ? -WTERMSIG(status) : WEXITSTATUS(status), want);
#endif
}
static void reject(const char* what, int shape, int64_t word) { slot_case(what, shape, word, 0); }

/* 1 when this host can tell mapped from unmapped and code from data. */
static int slot_probe_available(void) {
#if defined(_WIN32) || defined(__APPLE__)
    return 1;
#elif defined(__linux__)
    FILE* f = fopen("/proc/self/maps", "r");
    if (f) fclose(f);
    return f != NULL;
#else
    return 0;
#endif
}

static void closure_slot_rejects_non_callables(void) {
    static int64_t bad_entry[2] = {1000003, DIRECT_MARKER};
    static int64_t data_entry[2];
    data_entry[0] = (int64_t)(intptr_t)static_slots;
    int64_t* heap_bad = (int64_t*)malloc(2 * sizeof(int64_t));
    assert(heap_bad);
    heap_bad[0] = 1000003; heap_bad[1] = 0;
    const uint8_t text[] = "not a closure";
    const int64_t data = (int64_t)(intptr_t)static_slots;
    const struct { const char* what; int64_t payload; } payloads[] = {
        {"slot int unaligned", 1000003},
        {"slot int 4 mod 8", 1000004},
        {"slot int 8-aligned", 1000008},
        {"slot int large", (INT64_C(1) << 45) + 3},
        {"slot unaligned data address", data + 1},
        {"slot static record, integer entry", (int64_t)(intptr_t)bad_entry},
        {"slot heap record, integer entry", (int64_t)(intptr_t)heap_bad},
        {"slot record, data entry", (int64_t)(intptr_t)data_entry},
    };
    for (size_t i = 0; i < sizeof(payloads) / sizeof(payloads[0]); i++) {
        const int64_t p = payloads[i].payload;
        reject(payloads[i].what, SLOT_ARGS1, p << 3);
        reject(payloads[i].what, SLOT_ARGS2, p << 3);
        reject(payloads[i].what, SLOT_LEGACY, p << 3);
        reject(payloads[i].what, SLOT_ADDRESS, p);
    }
    /* heap handles that are not closures */
    const int64_t handles[] = {rt_string_new(text, sizeof(text) - 1), rt_array_new(4), rt_value_int(INT64_MAX)};
    for (size_t i = 0; i < sizeof(handles) / sizeof(handles[0]); i++) {
        reject("slot non-closure handle", SLOT_ARGS1, handles[i]);
        reject("slot non-closure handle", SLOT_ARGS2, handles[i]);
        reject("slot non-closure handle", SLOT_LEGACY, handles[i]);
    }
#if defined(__linux__)
    /* Out of file descriptors the probe cannot answer; a real record still runs. */
    heap_bad[0] = (int64_t)(intptr_t)sum2; heap_bad[1] = DIRECT_MARKER;
    struct rlimit limit, none;
    assert(getrlimit(RLIMIT_NOFILE, &limit) == 0);
    none = limit;
    none.rlim_cur = 0;
    assert(setrlimit(RLIMIT_NOFILE, &none) == 0);
    slot_case("slot record, probe unavailable", SLOT_ARGS2, (int64_t)(intptr_t)heap_bad << 3, SLOT_SUM);
    assert(setrlimit(RLIMIT_NOFILE, &limit) == 0);
#endif
    free(heap_bad);
}

/* Generated code on its own page, outside every loaded object: the reason an
 * unaligned payload could not simply be refused. Returns 0 when this host has
 * no machine code here or refuses the page. */
#if !defined(_WIN32) && !defined(__APPLE__) && (defined(__aarch64__) || defined(__x86_64__))
static int closure_slot_accepts_jit_code(int probe) {
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t* at = (uint8_t*)mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (at == MAP_FAILED) return 0;
#if defined(__aarch64__)
    const uint32_t add2[] = {0x8b010000u, 0xd65f03c0u}; /* add x0, x0, x1; ret */
#else
    const uint8_t add2[] = {0x48, 0x8d, 0x04, 0x37, 0xc3}; /* lea rax, [rdi + rsi]; ret */
#endif
    for (size_t i = 0; i < sizeof(add2); i++) {
        at[4 + i] = ((const uint8_t*)add2)[i];
        at[32 + i] = ((const uint8_t*)add2)[i];
    }
    if (mprotect(at, page, PROT_READ | PROT_EXEC) != 0) { munmap(at, 2 * page); return 0; }
    __builtin___clear_cache((char*)at, (char*)at + page);
    const int64_t code = (int64_t)(intptr_t)at;
    check("jit unaligned, VALUE", 0, join_free(rt_thread_spawn_isolated_with_args((code + 4) << 3, 5 << 3, 6 << 3)), 11);
    check("jit unaligned, ADDRESS", 0, join_free(rt_thread_spawn_isolated_with_args_kind(RT_WORKER_CLOSURE_ADDRESS, code + 4, 5, 6)), 11);
    int64_t* rec = (int64_t*)malloc(2 * sizeof(int64_t));
    assert(rec);
    rec[0] = code + 32; rec[1] = DIRECT_MARKER;
    check("jit entry in a record", 0, join_free(rt_thread_spawn_isolated_with_args((int64_t)(intptr_t)rec << 3, 5 << 3, 6 << 3)), 11);
    if (probe) { /* needs the mapping probe: 8-aligned code used to be read as a record */
        reject("jit neighbour data page", SLOT_ADDRESS, code + (int64_t)page + 4);
        reject("jit neighbour, second word out of reach", SLOT_ADDRESS, code + 2 * (int64_t)page - 8);
        slot_case("jit aligned, VALUE", SLOT_ARGS2, (code + 32) << 3, SLOT_SUM);
        assert(mprotect(at, page, PROT_NONE) == 0);
        reject("jit page made inaccessible", SLOT_ADDRESS, code + 4);
        reject("jit page made inaccessible", SLOT_ADDRESS, code + 32);
        assert(munmap(at, page) == 0);
        reject("jit page unmapped", SLOT_ADDRESS, code + 4);
        reject("jit page unmapped", SLOT_ADDRESS, code + 32);
        munmap(at + page, page);
    } else {
        munmap(at, 2 * page);
    }
    free(rec);
    return 1;
}
#else
static int closure_slot_accepts_jit_code(int probe) { (void)probe; return 0; }
#endif

int main(int argc, char** argv) {
    const uint64_t first = argc > 1 ? strtoull(argv[1], NULL, 0) : 1;
    const uint64_t count = argc > 2 ? strtoull(argv[2], NULL, 0) : 4;

    /* First, while this process has one thread: the cases fork. */
    fill(static_slots);
    const int probe = slot_probe_available();
    if (probe) closure_slot_rejects_non_callables();
    else puts("  NOTE no mapping probe on this host; closure-slot rejections did not run");
    if (!closure_slot_accepts_jit_code(probe)) puts("  NOTE generated-code page unavailable; that case did not run");
    printf("  closure slot: checked=%lu failed=%lu\n", g_checked, g_failed);

    for (uintptr_t at = 0x10030000u; at < 0x70000000u && !low_page_x8; at += 0x01000000u) {
        low_page = (int64_t*)map_low(at);
        if (low_page) low_page_x8 = (int64_t*)map_low(at << 3);
    }
    /* ASan and similar may own the low range; say so instead of hiding it. */
    if (!low_page_x8) puts("  NOTE low dual-decodable pages unavailable; heap/static placement only");
    if (low_page_x8) {
        /* Word (low_page + 48) << 3 is also the address of this other record. */
        fill(low_page);
        low_page_x8[48] = (int64_t)(intptr_t)hostile2;
        low_page_x8[49] = DIRECT_MARKER;
        check("dual word, ADDRESS", 5, join_free(rt_thread_spawn_isolated_with_args_kind(RT_WORKER_CLOSURE_ADDRESS,
              (int64_t)(intptr_t)(low_page + 6) << 3, 5, 6)), -1);
        check("dual word, VALUE", 5, join_free(rt_thread_spawn_isolated_with_args_kind(RT_WORKER_CLOSURE_VALUE,
              (int64_t)(intptr_t)(low_page + 6) << 3, 5 << 3, 6 << 3)), mix(5, 6));
    }

    for (uint64_t seed = first; seed < first + count; seed++) {
        rng_state = seed * UINT64_C(0x2545F4914F6CDD1D) + 1;
        void* churn[32] = {0};
        int64_t* heap = (int64_t*)malloc(8 * sizeof(int64_t));
        assert(heap);
        fill(heap);
        const int nv = build_values(heap);
        /* every (value, case) pair once per seed, in a shuffled order */
        const unsigned total = (unsigned)nv * NCASES;
        unsigned* order = (unsigned*)malloc(total * sizeof(unsigned));
        assert(order);
        for (unsigned i = 0; i < total; i++) order[i] = i;
        for (unsigned i = total - 1; i > 0; i--) {
            const unsigned j = (unsigned)(rng() % (i + 1));
            const unsigned t = order[i]; order[i] = order[j]; order[j] = t;
        }
        for (unsigned i = 0; i < total; i++) {
            const unsigned slot = (unsigned)(rng() % 32);
            free(churn[slot]);
            churn[slot] = malloc((size_t)(16 + rng() % 4096));
            int64_t* fresh = (int64_t*)malloc(8 * sizeof(int64_t));
            assert(fresh);
            fill(fresh);
            int64_t* places[4] = {heap, fresh, static_slots, low_page_x8 ? low_page : fresh};
            one_case(places[rng() % 4], values[order[i] / NCASES], values[rng() % (uint64_t)nv], order[i] % NCASES);
            free(fresh);
        }
        for (int i = 0; i < 32; i++) free(churn[i]);
        free(order);
        concurrent_spawners(seed, nv, 4);
        free(heap);
    }
    non_integer_values();
    const int shadow = hostile_shadow_record();
    if (!shadow) puts("  NOTE shadow-record mapping unavailable; that case did not run");

    printf("rt_thread_raw_worker_arg_selfcheck: %s seeds=%" PRIu64 "..%" PRIu64 " checked=%lu failed=%lu low_pages=%d shadow=%d\n",
           g_failed ? "FAIL" : "ok", first, first + count - 1, g_checked, g_failed, low_page_x8 != NULL, shadow);
    return g_failed ? 1 : 0;
}
