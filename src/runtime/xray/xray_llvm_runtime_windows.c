/*
 * xray_llvm_runtime_windows.c -- Windows PE/COFF LLVM XRay flag-guard runtime
 * for multi-module `--xray` builds (x86_64-pc-windows-gnu / msvc).
 *
 * MirToLlvm emits per-function 32-byte writable activation slots in COFF
 * section `.xray$m`. COFF alphabetical `$` merging places all `.o` slots
 * contiguously between `.xray$a` (`__simple_xray_slots_begin_v1`) and
 * `.xray$z` (`__simple_xray_slots_end_v1`) in the final PE `.xray` section,
 * with zero cross-object global symbol collisions across multi-module links.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

#define SIMPLE_XRAY_SLOT_MAGIC_V1 0x5358525944534c31ULL /* "SXRYDSL1" */
#define SIMPLE_XRAY_RING_CAP_V2 4096U

typedef struct SimpleWinXraySlotV1 {
    uint64_t magic;
    const void *func_addr;
    const char *func_name;
    int32_t func_id;
    int32_t enabled;
} SimpleWinXraySlotV1;

_Static_assert(sizeof(SimpleWinXraySlotV1) == 32,
               "SimpleWinXraySlotV1 must match 32-byte LLVM IR slot layout");

typedef struct SimpleXrayRingRecordV2 {
    uint64_t site;
    int32_t kind;
    int32_t pad;
    uint64_t seq;
    uint64_t ts;
} SimpleXrayRingRecordV2;

typedef struct SimpleXrayRingV2 {
    uint64_t capacity;
    uint64_t write_idx;
    uint64_t dropped;
    SimpleXrayRingRecordV2 records[SIMPLE_XRAY_RING_CAP_V2];
} SimpleXrayRingV2;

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
__attribute__((section(".xray$a"), aligned(8), used))
uint64_t __simple_xray_slots_begin_v1 = 0;

__attribute__((section(".xray$z"), aligned(8), used))
uint64_t __simple_xray_slots_end_v1 = 0;

/* Exported global control / ring state (single definition per executable). */
simple_xray_hook_fn_v1 __simple_xray_hook_v1 = NULL;
SimpleXrayRingV2 __simple_xray_ring_v2 = { .capacity = SIMPLE_XRAY_RING_CAP_V2 };

static SimpleWinXraySlotV1 **g_win_slots = NULL;
static uint32_t g_win_slot_count = 0;
static volatile int32_t g_win_index_lock = 0;
static volatile uint32_t g_win_index_state = 0; /* 0 = uninit, 1 = ready, 2 = failed */
static win_xray_handler_fn g_win_user_handler = NULL;
static _Thread_local uint32_t g_win_in_handler = 0;

static uint64_t win_xray_rdtsc(void) {
#if defined(__x86_64__) || defined(_M_X64)
    return __builtin_ia32_rdtsc();
#else
    return 0;
#endif
}

static void win_xray_lock(void) {
    while (__atomic_exchange_n(&g_win_index_lock, 1, __ATOMIC_ACQUIRE) != 0) {
#if defined(__x86_64__) || defined(_M_X64)
        __builtin_ia32_pause();
#endif
    }
}

static void win_xray_unlock(void) {
    __atomic_store_n(&g_win_index_lock, 0, __ATOMIC_RELEASE);
}

static uint32_t win_xray_ensure_index(void) {
    if (__atomic_load_n(&g_win_index_state, __ATOMIC_ACQUIRE) == 1) {
        return g_win_slot_count;
    }
    win_xray_lock();
    if (g_win_index_state == 0) {
        const uint8_t *begin = (const uint8_t *)(&__simple_xray_slots_begin_v1 + 1);
        const uint8_t *end = (const uint8_t *)&__simple_xray_slots_end_v1;
        uint32_t count = 0;
        if (end > begin) {
            const uint8_t *p = begin;
            while (p + sizeof(SimpleWinXraySlotV1) <= end) {
                const SimpleWinXraySlotV1 *cand = (const SimpleWinXraySlotV1 *)p;
                if (cand->magic == SIMPLE_XRAY_SLOT_MAGIC_V1 && cand->func_addr != NULL) {
                    count++;
                    p += sizeof(SimpleWinXraySlotV1);
                } else {
                    p += 8;
                }
            }
        }
        if (count > 0) {
            SimpleWinXraySlotV1 **arr =
                (SimpleWinXraySlotV1 **)calloc(count, sizeof(SimpleWinXraySlotV1 *));
            if (arr != NULL) {
                uint32_t idx = 0;
                const uint8_t *p = begin;
                while (p + sizeof(SimpleWinXraySlotV1) <= end && idx < count) {
                    SimpleWinXraySlotV1 *cand = (SimpleWinXraySlotV1 *)(uintptr_t)p;
                    if (cand->magic == SIMPLE_XRAY_SLOT_MAGIC_V1 && cand->func_addr != NULL) {
                        cand->func_id = (int32_t)(idx + 1);
                        arr[idx++] = cand;
                        p += sizeof(SimpleWinXraySlotV1);
                    } else {
                        p += 8;
                    }
                }
                g_win_slots = arr;
                g_win_slot_count = idx;
                __atomic_store_n(&g_win_index_state, 1, __ATOMIC_RELEASE);
            } else {
                __atomic_store_n(&g_win_index_state, 2, __ATOMIC_RELEASE);
            }
        } else {
            g_win_slots = NULL;
            g_win_slot_count = 0;
            __atomic_store_n(&g_win_index_state, 1, __ATOMIC_RELEASE);
        }
    }
    uint32_t out = g_win_slot_count;
    win_xray_unlock();
    return out;
}

void __simple_xray_win_edge_v1(SimpleWinXraySlotV1 *slot, int32_t kind) {
    if (slot == NULL || g_win_in_handler != 0) {
        return;
    }
    g_win_in_handler = 1;
    int32_t fid = slot->func_id;
    if (fid <= 0) {
        win_xray_ensure_index();
        fid = slot->func_id;
    }
    win_xray_handler_fn user_h = __atomic_load_n(&g_win_user_handler, __ATOMIC_ACQUIRE);
    if (user_h != NULL) {
        user_h(fid, (enum XRayEntryType)kind);
        g_win_in_handler = 0;
        return;
    }
    simple_xray_hook_fn_v1 hook = __atomic_load_n(&__simple_xray_hook_v1, __ATOMIC_ACQUIRE);
    if (hook != NULL) {
        hook((int64_t)fid, kind);
        g_win_in_handler = 0;
        return;
    }
    uint64_t idx = __atomic_fetch_add(&__simple_xray_ring_v2.write_idx, 1, __ATOMIC_RELAXED);
    if (idx < __simple_xray_ring_v2.capacity) {
        SimpleXrayRingRecordV2 *rec = &__simple_xray_ring_v2.records[idx];
        rec->site = (uint64_t)(fid > 0 ? fid : 0);
        rec->kind = kind;
        rec->pad = 0;
        rec->ts = win_xray_rdtsc();
        __atomic_store_n(&rec->seq, idx + 1, __ATOMIC_RELEASE);
    } else {
        __atomic_fetch_add(&__simple_xray_ring_v2.dropped, 1, __ATOMIC_RELAXED);
    }
    g_win_in_handler = 0;
}

int64_t __simple_xray_slot_count_v1(void) {
    return (int64_t)win_xray_ensure_index();
}

int32_t __xray_set_handler(win_xray_handler_fn entry) {
    __atomic_store_n(&g_win_user_handler, entry, __ATOMIC_RELEASE);
    return 1;
}

int32_t __xray_remove_handler(void) {
    __atomic_store_n(&g_win_user_handler, NULL, __ATOMIC_RELEASE);
    return 1;
}

size_t __xray_max_function_id(void) {
    return (size_t)win_xray_ensure_index();
}

uintptr_t __xray_function_address(int32_t func_id) {
    uint32_t n = win_xray_ensure_index();
    if (func_id <= 0 || (uint32_t)func_id > n || g_win_slots == NULL) {
        return 0;
    }
    return (uintptr_t)g_win_slots[func_id - 1]->func_addr;
}

const char *__xray_function_name_v1(int32_t func_id) {
    uint32_t n = win_xray_ensure_index();
    if (func_id <= 0 || (uint32_t)func_id > n || g_win_slots == NULL) {
        return NULL;
    }
    return g_win_slots[func_id - 1]->func_name;
}

enum XRayPatchingStatus __xray_patch_function(int32_t func_id) {
    uint32_t n = win_xray_ensure_index();
    if (func_id <= 0 || (uint32_t)func_id > n || g_win_slots == NULL) {
        return FAILED;
    }
    __atomic_store_n(&g_win_slots[func_id - 1]->enabled, 1, __ATOMIC_RELEASE);
    return SUCCESS;
}

enum XRayPatchingStatus __xray_unpatch_function(int32_t func_id) {
    uint32_t n = win_xray_ensure_index();
    if (func_id <= 0 || (uint32_t)func_id > n || g_win_slots == NULL) {
        return FAILED;
    }
    __atomic_store_n(&g_win_slots[func_id - 1]->enabled, 0, __ATOMIC_RELEASE);
    return SUCCESS;
}

enum XRayPatchingStatus __xray_patch(void) {
    uint32_t n = win_xray_ensure_index();
    for (uint32_t i = 0; i < n; i++) {
        __atomic_store_n(&g_win_slots[i]->enabled, 1, __ATOMIC_RELEASE);
    }
    return SUCCESS;
}

enum XRayPatchingStatus __xray_unpatch(void) {
    uint32_t n = win_xray_ensure_index();
    for (uint32_t i = 0; i < n; i++) {
        __atomic_store_n(&g_win_slots[i]->enabled, 0, __ATOMIC_RELEASE);
    }
    return SUCCESS;
}

int64_t __simple_xray_patch_all_v1(void) {
    return __xray_patch() == SUCCESS ? (int64_t)win_xray_ensure_index() : -1;
}

int64_t __simple_xray_unpatch_all_v1(void) {
    return __xray_unpatch() == SUCCESS ? (int64_t)win_xray_ensure_index() : -1;
}
