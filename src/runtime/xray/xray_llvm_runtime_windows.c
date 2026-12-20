/*
 * xray_llvm_runtime_windows.c -- Unified 64-bit Windows PE/COFF LLVM XRay
 * flag-guard runtime for multi-module `--xray` EXEs and DLLs
 * (x86_64/aarch64 windows-gnu and windows-msvc).
 *
 * MirToLlvm emits per-function 32-byte writable activation slots in COFF
 * section `.xray$m`. COFF alphabetical `$` merging places all `.o`/`.obj`
 * slots contiguously between `.xray$a` (`__simple_xray_slots_begin_v1`) and
 * `.xray$z` (`__simple_xray_slots_end_v1`) in the final PE `.xray` section,
 * with zero cross-object global symbol collisions across multi-module links.
 *
 * Exports BOTH:
 *   1. Legacy/in-process DLL control surface expected by XrayWinFlagLeafV1
 *      and check-xray-native-win64-inprocess-e2e.shs
 *      (`__simple_xray_descriptor_v1`, `__simple_xray_names_v1`,
 *       `__simple_xray_hook_v1`, `__simple_xray_ring_v2`).
 *   2. Standard LLVM XRay C control surface (`__xray_*`) and Simple stage-1
 *      channel adapter (`simple_xray_llvm_*`, `simple_xray_llvm_resident_*`).
 */
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

#ifdef _MSC_VER
#include <intrin.h>
#if defined(_M_X64) || defined(_M_ARM64)
_Static_assert(sizeof(long) == 4 && sizeof(long long) == 8,
               "Windows LLP64 integer sizes required for MSVC intrinsics");
#endif
#define SIMPLE_XRAY_ALIGN(N) __declspec(align(N))
#define SIMPLE_XRAY_EXPORT __declspec(dllexport)
#define SIMPLE_XRAY_THREAD_LOCAL __declspec(thread)
#else
#define SIMPLE_XRAY_ALIGN(N) __attribute__((aligned(N)))
#define SIMPLE_XRAY_EXPORT __declspec(dllexport)
#define SIMPLE_XRAY_THREAD_LOCAL _Thread_local
#endif

#if defined(_WIN32) && \
    (defined(_WIN64) || defined(__x86_64__) || defined(_M_X64) || \
     defined(__aarch64__) || defined(_M_ARM64))
#define SIMPLE_XRAY_WIN64_SUPPORTED 1
#endif

#if defined(_WIN32) && !defined(SIMPLE_XRAY_WIN64_SUPPORTED)
#error "xray_llvm_runtime_windows.c requires 64-bit Windows (x86_64 or arm64)"
#endif

#ifdef SIMPLE_XRAY_WIN64_SUPPORTED

#define SIMPLE_XRAY_SLOT_MAGIC_V1 0x5358525944534c31ULL      /* "SXRYDSL1" */
#define SIMPLE_XRAY_SLOT_WRAP_MAGIC_V1 0x5358525944534c32ULL /* "SXRYDSL2" */
#define SIMPLE_XRAY_DESC_CAP_V1 4096U
#define SIMPLE_XRAY_RING_CAP_V2 65536U
#define SIMPLE_XRAY_STATUS_INVALID_ID (-1)
#define XRAY_MAIN_OBJECT_MAX_ID ((1 << 24) - 1)

/* observer_native_channel_v1 layout, in i64 words (lockstep with Darwin/Linux). */
#define CH_GATE 0
#define CH_GENERATION 1
#define CH_CONTEXT 2
#define CH_CAPACITY 3
#define CH_WRITE 5
#define CH_READ 6
#define CH_LOST 7
#define CH_LOSS_INEXACT 8
#define CH_ARENA_BYTES 9
#define CH_HEADER_WORDS 16
#define CH_RECORD_WORDS 12
#define CH_MAX_RECORDS 4096
#define CH_RECORD_HEADER 6291457u /* schema 1 | record size 96 << 16 */

typedef struct SimpleWinXraySlotV1 {
    uint64_t magic;
    const void *func_addr;
    const char *func_name;
    int32_t func_id;
    int32_t enabled;
} SimpleWinXraySlotV1;

_Static_assert(sizeof(SimpleWinXraySlotV1) == 32,
               "SimpleWinXraySlotV1 must match 32-byte LLVM IR slot layout");

typedef struct SimpleWinXrayDescriptorV1 {
    int64_t count;
    void *slots[SIMPLE_XRAY_DESC_CAP_V1];
} SimpleWinXrayDescriptorV1;

_Static_assert(offsetof(SimpleWinXrayDescriptorV1, slots) == 8,
               "SimpleWinXrayDescriptorV1 slots must start at byte offset 8");

typedef struct SimpleWinXrayNamesV1 {
    int64_t count;
    const char *names[SIMPLE_XRAY_DESC_CAP_V1];
} SimpleWinXrayNamesV1;

_Static_assert(offsetof(SimpleWinXrayNamesV1, names) == 8,
               "SimpleWinXrayNamesV1 names must start at byte offset 8");

typedef struct SimpleXrayRingRecordV2 {
    uint64_t site;
    int32_t kind;
    int32_t pad;
    uint64_t seq;
    uint64_t ts;
} SimpleXrayRingRecordV2;

_Static_assert(sizeof(SimpleXrayRingRecordV2) == 32,
               "SimpleXrayRingRecordV2 must match 32-byte ring ABI v2");

typedef struct SimpleXrayRingV2 {
    uint64_t capacity;
    uint64_t write_idx;
    uint64_t dropped;
    SimpleXrayRingRecordV2 records[SIMPLE_XRAY_RING_CAP_V2];
} SimpleXrayRingV2;

_Static_assert(offsetof(SimpleXrayRingV2, records) == 24,
               "SimpleXrayRingV2 records must start at byte offset 24");

enum XRayEntryType {
    ENTRY = 0,
    EXIT = 1,
    TAIL = 2,
    LOG_ARGS_ENTRY = 3,
    CUSTOM_EVENT = 4,
    TYPED_EVENT = 5,
};

enum XRayPatchingStatus {
    NOT_INITIALIZED = 0,
    SUCCESS = 1,
    ONGOING = 2,
    FAILED = 3,
};

typedef void (*simple_xray_hook_fn_v1)(int64_t site, int32_t kind);
typedef void (*win_xray_handler_fn)(int32_t func_id, enum XRayEntryType kind);

/* COFF alphabetical section sentinels bounding all `.xray$m` slots. */
#ifdef _MSC_VER
#pragma section(".xray$a", read, write)
#pragma section(".xray$z", read, write)
__declspec(allocate(".xray$a")) SIMPLE_XRAY_ALIGN(8)
uint64_t __simple_xray_slots_begin_v1 = 0;

__declspec(allocate(".xray$z")) SIMPLE_XRAY_ALIGN(8)
uint64_t __simple_xray_slots_end_v1 = 0;
#else
__attribute__((section(".xray$a"), aligned(8), used))
uint64_t __simple_xray_slots_begin_v1 = 0;

__attribute__((section(".xray$z"), aligned(8), used))
uint64_t __simple_xray_slots_end_v1 = 0;
#endif

/* Exported global control / descriptor / ring state (single definition per image). */
SIMPLE_XRAY_EXPORT SimpleWinXrayDescriptorV1 __simple_xray_descriptor_v1 = { 0, { NULL } };
SIMPLE_XRAY_EXPORT SimpleWinXrayNamesV1 __simple_xray_names_v1 = { 0, { NULL } };
SIMPLE_XRAY_EXPORT simple_xray_hook_fn_v1 __simple_xray_hook_v1 = NULL;
SIMPLE_XRAY_EXPORT SimpleXrayRingV2 __simple_xray_ring_v2 = { 0 };

static void win_xray_store_u64_rel(volatile uint64_t *cell, uint64_t value);
static uint64_t win_xray_load_u64_acq(const volatile uint64_t *cell);

static void win_xray_init_ring_capacity(void) {
    win_xray_store_u64_rel(&__simple_xray_ring_v2.capacity, SIMPLE_XRAY_RING_CAP_V2);
}

#ifdef _MSC_VER
#pragma section(".CRT$XCU", read)
#ifdef _M_IX86
#pragma comment(linker, "/include:___simple_xray_ring_ctor_v2")
#else
#pragma comment(linker, "/include:__simple_xray_ring_ctor_v2")
#endif
__declspec(allocate(".CRT$XCU")) void (__cdecl *const __simple_xray_ring_ctor_v2)(void) = win_xray_init_ring_capacity;
#else
__attribute__((constructor, used))
static void __simple_xray_ring_ctor_v2(void) {
    win_xray_init_ring_capacity();
}
#endif

static SimpleWinXraySlotV1 **g_win_slots = NULL;
static uint32_t g_win_slot_count = 0;
static volatile int32_t g_win_index_lock = 0;
static volatile uint32_t g_win_index_state = 0; /* 0 = uninit, 1 = ready, 2 = failed */
static volatile uint32_t g_win_ring_wrap = 0;
static volatile win_xray_handler_fn g_win_user_handler = NULL;
static SIMPLE_XRAY_THREAD_LOCAL uint32_t g_win_in_handler = 0;

static int64_t *volatile g_simple_xray_arena = NULL;
static volatile uint64_t g_simple_xray_module_instance = 0;
static volatile uint64_t g_simple_xray_sequence = 0;
static volatile uint64_t g_xray_handler_mode = 0;

/* --- Portable atomic & architecture primitives (Clang/GNU and MSVC) --- */

static uint64_t win_xray_rdtsc(void) {
#if defined(__aarch64__)
    return (uint64_t)__builtin_arm_rsr64("cntvct_el0");
#elif defined(_M_ARM64)
    return (uint64_t)_ReadStatusReg(ARM64_CNTVCT);
#elif defined(__x86_64__) || defined(_M_X64)
#ifdef _MSC_VER
    return (uint64_t)__rdtsc();
#else
    return (uint64_t)__builtin_ia32_rdtsc();
#endif
#else
    return 0ULL;
#endif
}

static void win_xray_cpu_pause(void) {
#if defined(__x86_64__)
    __builtin_ia32_pause();
#elif defined(_M_X64)
    _mm_pause();
#elif defined(__aarch64__)
    __asm__ volatile("yield" ::: "memory");
#elif defined(_M_ARM64)
    __yield();
#endif
}

static uint32_t win_xray_load_u32_acq(const volatile uint32_t *cell) {
#ifdef _MSC_VER
    return (uint32_t)_InterlockedCompareExchange((volatile long *)cell, 0L, 0L);
#else
    return __atomic_load_n(cell, __ATOMIC_ACQUIRE);
#endif
}

static void win_xray_store_u32_rel(volatile uint32_t *cell, uint32_t value) {
#ifdef _MSC_VER
    (void)_InterlockedExchange((volatile long *)cell, (long)value);
#else
    __atomic_store_n(cell, value, __ATOMIC_RELEASE);
#endif
}

static int32_t win_xray_load_i32_acq(const volatile int32_t *cell) {
#ifdef _MSC_VER
    return (int32_t)_InterlockedCompareExchange((volatile long *)cell, 0L, 0L);
#else
    return __atomic_load_n(cell, __ATOMIC_ACQUIRE);
#endif
}

static void win_xray_store_i32_rel(volatile int32_t *cell, int32_t value) {
#ifdef _MSC_VER
    (void)_InterlockedExchange((volatile long *)cell, (long)value);
#else
    __atomic_store_n(cell, value, __ATOMIC_RELEASE);
#endif
}

static int32_t win_xray_xchg_i32_acq(volatile int32_t *cell, int32_t value) {
#ifdef _MSC_VER
    return (int32_t)_InterlockedExchange((volatile long *)cell, (long)value);
#else
    return __atomic_exchange_n(cell, value, __ATOMIC_ACQUIRE);
#endif
}

static int64_t win_xray_load_i64_seq(const volatile int64_t *cell) {
#ifdef _MSC_VER
    return (int64_t)_InterlockedCompareExchange64((volatile long long *)cell, 0LL, 0LL);
#else
    return __atomic_load_n(cell, __ATOMIC_SEQ_CST);
#endif
}

static int64_t win_xray_xchg_i64_seq(volatile int64_t *cell, int64_t value) {
#ifdef _MSC_VER
    return (int64_t)_InterlockedExchange64((volatile long long *)cell, (long long)value);
#else
    return __atomic_exchange_n(cell, value, __ATOMIC_SEQ_CST);
#endif
}

static void win_xray_add_i64_seq(volatile int64_t *cell, int64_t delta) {
#ifdef _MSC_VER
    (void)_InterlockedExchangeAdd64((volatile long long *)cell, (long long)delta);
#else
    (void)__atomic_add_fetch(cell, delta, __ATOMIC_SEQ_CST);
#endif
}

static int64_t win_xray_cas_i64_seq(volatile int64_t *cell, int64_t expected, int64_t value) {
#ifdef _MSC_VER
    return (int64_t)_InterlockedCompareExchange64(
        (volatile long long *)cell, (long long)value, (long long)expected);
#else
    __atomic_compare_exchange_n(cell, &expected, value, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
    return expected;
#endif
}

static uint64_t win_xray_load_u64_acq(const volatile uint64_t *cell) {
#ifdef _MSC_VER
    return (uint64_t)_InterlockedCompareExchange64((volatile long long *)cell, 0LL, 0LL);
#else
    return __atomic_load_n(cell, __ATOMIC_ACQUIRE);
#endif
}

static void win_xray_store_u64_relaxed(volatile uint64_t *cell, uint64_t value) {
#ifdef _MSC_VER
    *cell = value;
#else
    __atomic_store_n(cell, value, __ATOMIC_RELAXED);
#endif
}

static void win_xray_store_u64_rel(volatile uint64_t *cell, uint64_t value) {
#ifdef _MSC_VER
    (void)_InterlockedExchange64((volatile long long *)cell, (long long)value);
#else
    __atomic_store_n(cell, value, __ATOMIC_RELEASE);
#endif
}

static uint64_t win_xray_fetch_add_u64_rel(volatile uint64_t *cell, uint64_t delta) {
#ifdef _MSC_VER
    return (uint64_t)_InterlockedExchangeAdd64((volatile long long *)cell, (long long)delta);
#else
    return __atomic_fetch_add(cell, delta, __ATOMIC_RELAXED);
#endif
}

static uint64_t win_xray_cas_u64_acq_rel(volatile uint64_t *cell, uint64_t expected,
                                         uint64_t value) {
#ifdef _MSC_VER
    return (uint64_t)_InterlockedCompareExchange64(
        (volatile long long *)cell, (long long)value, (long long)expected);
#else
    __atomic_compare_exchange_n(cell, &expected, value, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    return expected;
#endif
}

static void *win_xray_load_ptr_acq(void *volatile *cell) {
#ifdef _MSC_VER
    return _InterlockedCompareExchangePointer(cell, NULL, NULL);
#else
    return __atomic_load_n(cell, __ATOMIC_ACQUIRE);
#endif
}

static void win_xray_store_ptr_rel(void *volatile *cell, void *value) {
#ifdef _MSC_VER
    (void)_InterlockedExchangePointer(cell, value);
#else
    __atomic_store_n(cell, value, __ATOMIC_RELEASE);
#endif
}

static void win_xray_release_fence(void) {
#ifdef _MSC_VER
    _ReadWriteBarrier();
#if defined(_M_ARM64)
    __dmb(_ARM64_BARRIER_ISHST);
#endif
#else
    __atomic_thread_fence(__ATOMIC_RELEASE);
#endif
}

/* Provenance-safe address barrier: prevents cross-object GEP/UB folding when
 * scanning COFF `.xray$a`..`.xray$z` section bounds under `-O2`. */
static uintptr_t win_xray_opaque_addr(const void *ptr) {
    uintptr_t addr = (uintptr_t)ptr;
#ifdef _MSC_VER
    volatile uintptr_t v = addr;
    return v;
#else
    __asm__ volatile("" : "+r"(addr));
    return addr;
#endif
}

static void win_xray_lock(void) {
    while (win_xray_xchg_i32_acq(&g_win_index_lock, 1) != 0) {
        win_xray_cpu_pause();
    }
}

static void win_xray_unlock(void) {
    win_xray_store_i32_rel(&g_win_index_lock, 0);
}

/* Returns 1 when ready (even with 0 slots), 0 when indexing failed (state 2). */
static int win_xray_ensure_index(uint32_t *out_count) {
    uint32_t st = win_xray_load_u32_acq(&g_win_index_state);
    if (st == 1u) {
        if (out_count != NULL) *out_count = win_xray_load_u32_acq(&g_win_slot_count);
        return 1;
    }
    if (st == 2u) {
        if (out_count != NULL) *out_count = 0u;
        return 0;
    }

    win_xray_lock();
    st = win_xray_load_u32_acq(&g_win_index_state);
    if (st == 0u) {
        uintptr_t begin = win_xray_opaque_addr(&__simple_xray_slots_begin_v1) + sizeof(uint64_t);
        uintptr_t end = win_xray_opaque_addr(&__simple_xray_slots_end_v1);
        uint32_t count = 0u;
        if (end > begin) {
            uintptr_t p = begin;
            while (p <= end && (end - p) >= sizeof(SimpleWinXraySlotV1)) {
                const SimpleWinXraySlotV1 *cand = (const SimpleWinXraySlotV1 *)p;
                if (cand->magic == SIMPLE_XRAY_SLOT_MAGIC_V1 && cand->func_addr != NULL) {
                    count++;
                    p += sizeof(SimpleWinXraySlotV1);
                } else if (cand->magic == SIMPLE_XRAY_SLOT_WRAP_MAGIC_V1) {
                    win_xray_store_u32_rel(&g_win_ring_wrap, 1u);
                    p += sizeof(SimpleWinXraySlotV1);
                } else {
                    p += 8u;
                }
            }
        }
        if (count > 0u) {
            SimpleWinXraySlotV1 **arr =
                (SimpleWinXraySlotV1 **)calloc(count, sizeof(SimpleWinXraySlotV1 *));
            if (arr != NULL) {
                uint32_t idx = 0u;
                uintptr_t p = begin;
                while (p <= end && (end - p) >= sizeof(SimpleWinXraySlotV1) && idx < count) {
                    SimpleWinXraySlotV1 *cand = (SimpleWinXraySlotV1 *)p;
                    if (cand->magic == SIMPLE_XRAY_SLOT_MAGIC_V1 && cand->func_addr != NULL) {
                        win_xray_store_i32_rel(&cand->func_id, (int32_t)(idx + 1u));
                        arr[idx] = cand;
                        if (idx < SIMPLE_XRAY_DESC_CAP_V1) {
                            __simple_xray_descriptor_v1.slots[idx] = (void *)&cand->enabled;
                            __simple_xray_names_v1.names[idx] = cand->func_name;
                        }
                        idx++;
                        p += sizeof(SimpleWinXraySlotV1);
                    } else if (cand->magic == SIMPLE_XRAY_SLOT_WRAP_MAGIC_V1) {
                        win_xray_store_u32_rel(&g_win_ring_wrap, 1u);
                        p += sizeof(SimpleWinXraySlotV1);
                    } else {
                        p += 8u;
                    }
                }
                uint32_t desc_n = idx < SIMPLE_XRAY_DESC_CAP_V1 ? idx : SIMPLE_XRAY_DESC_CAP_V1;
                __simple_xray_descriptor_v1.count = (int64_t)desc_n;
                __simple_xray_names_v1.count = (int64_t)desc_n;
                g_win_slots = arr;
                g_win_slot_count = idx;
                win_xray_store_u32_rel(&g_win_index_state, 1u);
                st = 1u;
            } else {
                win_xray_store_u32_rel(&g_win_index_state, 2u);
                st = 2u;
            }
        } else {
            __simple_xray_descriptor_v1.count = 0;
            __simple_xray_names_v1.count = 0;
            g_win_slots = NULL;
            g_win_slot_count = 0u;
            win_xray_store_u32_rel(&g_win_index_state, 1u);
            st = 1u;
        }
    }
    uint32_t count_out = (st == 1u) ? g_win_slot_count : 0u;
    win_xray_unlock();
    if (out_count != NULL) *out_count = count_out;
    return st == 1u;
}

#ifdef _MSC_VER
#pragma section(".CRT$XCU", read)
static void __cdecl win_xray_ctor_v1(void) {
    (void)win_xray_ensure_index(NULL);
}
__declspec(allocate(".CRT$XCU")) void (__cdecl *simple_xray_win_ctor_ptr_v1)(void) =
    win_xray_ctor_v1;
#ifdef _M_IX86
#pragma comment(linker, "/include:_simple_xray_win_ctor_ptr_v1")
#else
#pragma comment(linker, "/include:simple_xray_win_ctor_ptr_v1")
#endif
#else
__attribute__((constructor))
static void win_xray_ctor_v1(void) {
    (void)win_xray_ensure_index(NULL);
}
#endif

/* --- Channel producer (lockstep with xray_channel_producer_v1.h) --- */

static uint64_t win_xray_claim_handler_mode_v1(volatile uint64_t *cell, uint64_t want) {
    uint64_t mode = win_xray_load_u64_acq(cell);
    if (mode == 0ULL) {
        uint64_t old = win_xray_cas_u64_acq_rel(cell, 0ULL, want);
        mode = (old == 0ULL) ? want : old;
    }
    return mode;
}

static int win_xray_arena_install_ready_v1(int64_t *base, int64_t generation, int64_t context) {
    int64_t capacity = base[CH_CAPACITY];
    if (capacity <= 0 || capacity > CH_MAX_RECORDS) return 0;
    if (base[CH_GENERATION] != generation || base[CH_CONTEXT] != context) return 0;
    if (base[CH_ARENA_BYTES] != (CH_HEADER_WORDS + capacity * CH_RECORD_WORDS) * 8) return 0;
    return win_xray_load_i64_seq(&base[CH_GATE]) == 0;
}

static void win_xray_channel_loss(int64_t *base) {
    int64_t current = win_xray_load_i64_seq(&base[CH_LOST]);
    for (int attempt = 0; attempt < 8; attempt++) {
        if (current == INT64_MAX) break;
        int64_t seen = win_xray_cas_i64_seq(&base[CH_LOST], current, current + 1);
        if (seen == current) return;
        current = seen;
    }
    (void)win_xray_xchg_i64_seq(&base[CH_LOSS_INEXACT], 1);
}

static void win_xray_channel_produce_v1(int64_t *base, uint64_t kind, uint64_t module_instance,
                                        uint64_t function_site, volatile uint64_t *sequence_cell) {
    int64_t state = win_xray_cas_i64_seq(&base[CH_GATE], 0, 1);
    if ((state & 2) != 0) return;
    if (state != 0) {
        win_xray_channel_loss(base);
        return;
    }
    int64_t write = win_xray_load_i64_seq(&base[CH_WRITE]);
    int64_t read = win_xray_load_i64_seq(&base[CH_READ]);
    int64_t capacity = base[CH_CAPACITY];
    if (capacity <= 0) {
        win_xray_add_i64_seq(&base[CH_GATE], -1);
        return;
    }
    if (write == INT64_MAX) {
        (void)win_xray_xchg_i64_seq(&base[CH_GATE], 3);
        win_xray_channel_loss(base);
        win_xray_add_i64_seq(&base[CH_GATE], -1);
        return;
    }
    if (write - read >= capacity) {
        win_xray_channel_loss(base);
        win_xray_add_i64_seq(&base[CH_GATE], -1);
        return;
    }
    uint64_t sequence = win_xray_fetch_add_u64_rel(sequence_cell, 1ULL) + 1ULL;
    int64_t *slot = base + CH_HEADER_WORDS + (write % capacity) * CH_RECORD_WORDS;
    slot[0] = (int64_t)(CH_RECORD_HEADER | (kind << 32));
    slot[1] = base[CH_GENERATION];
    slot[2] = (int64_t)module_instance;
    slot[3] = (int64_t)function_site;
    slot[4] = base[CH_CONTEXT];
    slot[5] = (int64_t)sequence;
    slot[6] = (int64_t)win_xray_rdtsc();
    slot[7] = 0;
    slot[8] = 0;
    slot[9] = 0;
    slot[10] = 0;
    slot[11] = 0;
    (void)win_xray_xchg_i64_seq(&base[CH_WRITE], write + 1);
    win_xray_add_i64_seq(&base[CH_GATE], -1);
}

static void simple_win_xray_channel_handler(int32_t fid, enum XRayEntryType type) {
    if (fid <= 0 || fid > XRAY_MAIN_OBJECT_MAX_ID) return;
    uint64_t kind = 0ULL;
    switch (type) {
        case ENTRY:
        case LOG_ARGS_ENTRY:
            kind = 1ULL;
            break;
        case EXIT:
            kind = 2ULL;
            break;
        case TAIL:
            kind = 3ULL;
            break;
        default:
            return;
    }
    int64_t *base = (int64_t *)win_xray_load_ptr_acq((void *volatile *)&g_simple_xray_arena);
    if (base == NULL) return;
    uint64_t id = (uint64_t)(uint32_t)fid;
    win_xray_channel_produce_v1(
        base, kind,
        win_xray_load_u64_acq(&g_simple_xray_module_instance),
        id | (id << 32), &g_simple_xray_sequence);
}

/* --- Runtime entry point called by MirToLlvm flag-guard sleds --- */

SIMPLE_XRAY_EXPORT void __simple_xray_win_edge_v1(SimpleWinXraySlotV1 *slot, int32_t kind) {
    if (slot == NULL || g_win_in_handler != 0u) {
        return;
    }
    g_win_in_handler = 1u;
    int32_t fid = win_xray_load_i32_acq(&slot->func_id);
    if (fid <= 0) {
        (void)win_xray_ensure_index(NULL);
        fid = win_xray_load_i32_acq(&slot->func_id);
    }
    if (fid <= 0) {
        g_win_in_handler = 0u;
        return;
    }

    win_xray_handler_fn user_h =
        (win_xray_handler_fn)(uintptr_t)win_xray_load_ptr_acq((void *volatile *)&g_win_user_handler);
    if (user_h != NULL) {
        user_h(fid, (enum XRayEntryType)kind);
        g_win_in_handler = 0u;
        return;
    }

    simple_xray_hook_fn_v1 hook =
        (simple_xray_hook_fn_v1)(uintptr_t)win_xray_load_ptr_acq((void *volatile *)&__simple_xray_hook_v1);
    if (hook != NULL) {
        hook((int64_t)(fid - 1), kind);
        g_win_in_handler = 0u;
        return;
    }

    uint64_t cap = win_xray_load_u64_acq(&__simple_xray_ring_v2.capacity);
    if (cap == 0ULL) {
        cap = SIMPLE_XRAY_RING_CAP_V2;
        win_xray_store_u64_rel(&__simple_xray_ring_v2.capacity, cap);
    }
    uint64_t site0 = (uint64_t)(uint32_t)(fid - 1);
    if (win_xray_load_u32_acq(&g_win_ring_wrap) != 0u) {
        uint64_t claim = win_xray_fetch_add_u64_rel(&__simple_xray_ring_v2.write_idx, 1ULL);
        SimpleXrayRingRecordV2 *rec = &__simple_xray_ring_v2.records[claim % cap];
        win_xray_store_u64_relaxed(&rec->seq, 0ULL);
        win_xray_release_fence();
        rec->site = site0;
        rec->kind = kind;
        rec->pad = 0;
        rec->ts = win_xray_rdtsc();
        win_xray_store_u64_rel(&rec->seq, claim + 1ULL);
    } else {
        uint64_t idx = win_xray_fetch_add_u64_rel(&__simple_xray_ring_v2.write_idx, 1ULL);
        if (idx < cap) {
            SimpleXrayRingRecordV2 *rec = &__simple_xray_ring_v2.records[idx];
            rec->site = site0;
            rec->kind = kind;
            rec->pad = 0;
            rec->ts = win_xray_rdtsc();
            win_xray_store_u64_rel(&rec->seq, idx + 1ULL);
        } else {
            (void)win_xray_fetch_add_u64_rel(&__simple_xray_ring_v2.dropped, 1ULL);
        }
    }
    g_win_in_handler = 0u;
}

/* --- Standard XRay C control surface (Darwin parity) --- */

static enum XRayPatchingStatus win_xray_patch_impl(int32_t func_id, int enable) {
    uint32_t n = 0u;
    if (!win_xray_ensure_index(&n)) return FAILED;
    if (n == 0u || g_win_slots == NULL) return NOT_INITIALIZED;
    int32_t flag = enable ? 1 : 0;
    if (func_id != 0) {
        if (func_id < 1 || (uint32_t)func_id > n) return FAILED;
        SimpleWinXraySlotV1 *slot = g_win_slots[(uint32_t)func_id - 1u];
        if (slot == NULL) return FAILED;
        win_xray_store_i32_rel(&slot->enabled, flag);
        return SUCCESS;
    }
    for (uint32_t i = 0u; i < n; i++) {
        if (g_win_slots[i] != NULL) {
            win_xray_store_i32_rel(&g_win_slots[i]->enabled, flag);
        }
    }
    return SUCCESS;
}

SIMPLE_XRAY_EXPORT int64_t __simple_xray_slot_count_v1(void) {
    uint32_t n = 0u;
    return win_xray_ensure_index(&n) ? (int64_t)n : 0;
}

SIMPLE_XRAY_EXPORT int32_t __xray_set_handler(win_xray_handler_fn entry) {
    if (!win_xray_ensure_index(NULL)) return 0;
    win_xray_store_ptr_rel((void *volatile *)&g_win_user_handler, (void *)(uintptr_t)entry);
    return 1;
}

SIMPLE_XRAY_EXPORT int32_t __xray_remove_handler(void) {
    win_xray_store_ptr_rel((void *volatile *)&g_win_user_handler, NULL);
    return 1;
}

SIMPLE_XRAY_EXPORT size_t __xray_max_function_id(void) {
    uint32_t n = 0u;
    if (!win_xray_ensure_index(&n)) return 0u;
    return (size_t)n;
}

SIMPLE_XRAY_EXPORT uintptr_t __xray_function_address(int32_t func_id) {
    uint32_t n = 0u;
    if (!win_xray_ensure_index(&n)) return 0u;
    if (func_id < 1 || (uint32_t)func_id > n || g_win_slots == NULL) return 0u;
    SimpleWinXraySlotV1 *slot = g_win_slots[(uint32_t)func_id - 1u];
    return (slot != NULL) ? (uintptr_t)slot->func_addr : 0u;
}

SIMPLE_XRAY_EXPORT const char *__xray_function_name_v1(int32_t func_id) {
    uint32_t n = 0u;
    if (!win_xray_ensure_index(&n)) return "";
    if (func_id < 1 || (uint32_t)func_id > n || g_win_slots == NULL) return "";
    SimpleWinXraySlotV1 *slot = g_win_slots[(uint32_t)func_id - 1u];
    return (slot != NULL && slot->func_name != NULL) ? slot->func_name : "";
}

SIMPLE_XRAY_EXPORT enum XRayPatchingStatus __xray_patch_function(int32_t func_id) {
    if (func_id <= 0) return FAILED;
    return win_xray_patch_impl(func_id, 1);
}

SIMPLE_XRAY_EXPORT enum XRayPatchingStatus __xray_unpatch_function(int32_t func_id) {
    if (func_id <= 0) return FAILED;
    return win_xray_patch_impl(func_id, 0);
}

SIMPLE_XRAY_EXPORT enum XRayPatchingStatus __xray_patch(void) {
    return win_xray_patch_impl(0, 1);
}

SIMPLE_XRAY_EXPORT enum XRayPatchingStatus __xray_unpatch(void) {
    return win_xray_patch_impl(0, 0);
}

SIMPLE_XRAY_EXPORT int64_t __simple_xray_patch_all_v1(void) {
    if (__xray_patch() != SUCCESS) return -1;
    return __simple_xray_slot_count_v1();
}

SIMPLE_XRAY_EXPORT int64_t __simple_xray_unpatch_all_v1(void) {
    if (__xray_unpatch() != SUCCESS) return -1;
    return __simple_xray_slot_count_v1();
}

/* --- Simple stage-1 adapter leaves & resident hooks (Darwin parity) --- */

SIMPLE_XRAY_EXPORT int64_t simple_xray_llvm_max_function_id(void) {
    size_t max_id = __xray_max_function_id();
    if (max_id > (size_t)XRAY_MAIN_OBJECT_MAX_ID) return 0;
    return (int64_t)max_id;
}

SIMPLE_XRAY_EXPORT int64_t simple_xray_llvm_install(int64_t arena, int64_t generation,
                                                    int64_t context, int64_t module_instance) {
    if (arena <= 0 || (arena % 8) != 0 || generation <= 0 || context <= 0 ||
        module_instance <= 0) {
        return 0;
    }
    uint64_t previous_module = win_xray_load_u64_acq(&g_simple_xray_module_instance);
    if (previous_module != 0ULL && previous_module != (uint64_t)module_instance) {
        return 0;
    }
    int64_t *base = (int64_t *)(intptr_t)arena;
    if (!win_xray_arena_install_ready_v1(base, generation, context)) return 0;
    uint64_t mode = win_xray_claim_handler_mode_v1(&g_xray_handler_mode, 1ULL);
    if (mode != 1ULL) return 0;
    int64_t *previous = (int64_t *)win_xray_load_ptr_acq((void *volatile *)&g_simple_xray_arena);
    win_xray_store_u64_rel(&g_simple_xray_module_instance, (uint64_t)module_instance);
    win_xray_store_ptr_rel((void *volatile *)&g_simple_xray_arena, (void *)base);
    if (__xray_set_handler(simple_win_xray_channel_handler) != 1) {
        win_xray_store_ptr_rel((void *volatile *)&g_simple_xray_arena, (void *)previous);
        win_xray_store_u64_rel(&g_simple_xray_module_instance, previous_module);
        return 0;
    }
    return 1;
}

SIMPLE_XRAY_EXPORT int64_t simple_xray_llvm_patch_function(int64_t id) {
    int64_t max_id = simple_xray_llvm_max_function_id();
    if (id < 1 || id > max_id) return SIMPLE_XRAY_STATUS_INVALID_ID;
    return (int64_t)__xray_patch_function((int32_t)id);
}

SIMPLE_XRAY_EXPORT int64_t simple_xray_llvm_unpatch_function(int64_t id) {
    int64_t max_id = simple_xray_llvm_max_function_id();
    if (id < 1 || id > max_id) return SIMPLE_XRAY_STATUS_INVALID_ID;
    return (int64_t)__xray_unpatch_function((int32_t)id);
}

/* Resident mode-2 descriptor hooks remain Linux-ELF-only; provide fail-closed
 * definitions so Windows std.nogc_sync_mut.trace closures link cleanly. */
SIMPLE_XRAY_EXPORT int64_t simple_xray_llvm_resident_publish_v1(int64_t descriptor) {
    (void)descriptor;
    return 0;
}

SIMPLE_XRAY_EXPORT int64_t simple_xray_llvm_resident_close_v1(void) {
    return 0;
}

SIMPLE_XRAY_EXPORT int64_t simple_xray_llvm_resident_drained_v1(void) {
    return 1;
}

SIMPLE_XRAY_EXPORT int64_t simple_xray_llvm_resident_loss_inexact_v1(void) {
    return 0;
}

#else /* Non-Windows syntax-check stub: this runtime is PE/COFF-only. */

typedef int simple_xray_windows_runtime_unused_tu_anchor;

#endif
