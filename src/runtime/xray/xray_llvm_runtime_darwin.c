/*
 * xray_llvm_runtime_darwin.c -- Darwin Mach-O LLVM XRay flag-guard runtime
 * and stage-1 Simple trace adapter (aarch64-apple-darwin / x86_64-apple-darwin).
 *
 * On Apple Silicon macOS, ld64 emits ad-hoc linker-signed binaries with
 * __TEXT maxprot = r-x and packs __TEXT,__stubs onto the trailing 16 KiB page
 * of __TEXT,__text. Modifying __TEXT in place violates W^X / code-signing
 * invariants without special JIT/debugger entitlements.
 *
 * MirToLlvm therefore lowers Darwin `--xray` through per-function 32-byte
 * writable activation slots in (__DATA,__xray_fn_slots) (`xray_flag_guard`).
 * When dormant (`enabled == 0`), each instrumented function executes a single
 * predicted-not-taken branch with zero .text mutation. When patched
 * (`enabled != 0`), entry and exit edges invoke `__simple_darwin_xray_edge_v1`.
 *
 * Dual-mode host + `.dylib` architecture:
 *   1. Append-only segmented slot table (4096-entry chunks x 256 chunks) so
 *      concurrent `dlopen` never invalidates `darwin_xray_get_slot(fid)`.
 *   2. Dynamic Mach-O 64 image discovery via `_dyld_register_func_for_add_image`
 *      and `simple_xray_darwin_rescan_v1()` over `(__DATA,__xray_fn_slots)`.
 *   3. Main executable (`!defined(SIMPLE_XRAY_DARWIN_SHARED_LIB)`) exports
 *      `__simple_darwin_xray_host_edge_v1` and `__simple_darwin_xray_edge_v1`.
 *   4. Shared library (`#ifdef SIMPLE_XRAY_DARWIN_SHARED_LIB`) probes
 *      `dlsym(RTLD_MAIN_ONLY, "__simple_darwin_xray_host_edge_v1")` once via an
 *      atomic tri-state cache: forwarding to an `--xray` host if present, or
 *      falling back to its embedded standalone Darwin XRay runtime otherwise.
 *
 * Linked ONLY into `--xray` Darwin LLVM builds (driver_xray_llvm_link.spl);
 * never part of the core runtime archive, so OFF/release builds are unchanged.
 */
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

#include "xray_channel_producer_v1.h"

#define SIMPLE_XRAY_STATUS_INVALID_ID (-1)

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

#if defined(__APPLE__) && (defined(__aarch64__) || defined(__x86_64__))
#define SIMPLE_XRAY_DARWIN_LLVM_SUPPORTED 1
#endif

#ifdef SIMPLE_XRAY_DARWIN_LLVM_SUPPORTED

#include <dlfcn.h>
#include <mach-o/dyld.h>
#include <mach-o/getsect.h>
#include <mach-o/loader.h>
#include <pthread.h>

#define DARWIN_XRAY_EXPORT __attribute__((visibility("default"), used))
#define XRAY_MAIN_OBJECT_MAX_ID ((1 << 24) - 1)
#define DARWIN_XRAY_SLOT_MAGIC_V1 0x5358525944534c31ULL /* "SXRYDSL1" */
#define DARWIN_XRAY_CHUNK_SHIFT 12
#define DARWIN_XRAY_CHUNK_SIZE (1u << DARWIN_XRAY_CHUNK_SHIFT) /* 4096 */
#define DARWIN_XRAY_MAX_CHUNKS 256

typedef struct SimpleDarwinXraySlotV1 {
    uint64_t magic;
    const void *func_addr;
    const char *func_name;
    int32_t func_id;
    int32_t enabled;
} SimpleDarwinXraySlotV1;

_Static_assert(sizeof(SimpleDarwinXraySlotV1) == 32,
               "SimpleDarwinXraySlotV1 must match 32-byte LLVM IR slot layout");

typedef void (*darwin_xray_handler_fn)(int32_t, enum XRayEntryType);

typedef struct DarwinIndexedHeader {
    const struct mach_header *mh;
    uintptr_t sec_start;
    uintptr_t sec_end;
} DarwinIndexedHeader;

static pthread_mutex_t g_darwin_index_mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_once_t g_darwin_dyld_once = PTHREAD_ONCE_INIT;
static SimpleDarwinXraySlotV1 **g_darwin_chunks[DARWIN_XRAY_MAX_CHUNKS];
static uint32_t g_darwin_slot_count;
static uint32_t g_darwin_index_state; /* 0 = uninit, 1 = ready, 2 = failed */
static DarwinIndexedHeader *g_darwin_indexed_headers;
static size_t g_darwin_indexed_header_count;
static size_t g_darwin_indexed_header_cap;
static int g_darwin_dyld_hook_registered;
static int g_darwin_all_patched;

static darwin_xray_handler_fn g_darwin_user_handler;
static _Thread_local uint32_t g_darwin_in_handler;

static int64_t *g_simple_xray_arena;
static uint64_t g_simple_xray_module_instance;
static uint64_t g_simple_xray_sequence;
static uint64_t g_xray_handler_mode;

static int64_t g_counter_entries;
static int64_t g_counter_exits;
static int64_t g_counter_last_fid;

static SimpleDarwinXraySlotV1 *darwin_xray_get_slot(uint32_t fid) {
    if (fid == 0u) return NULL;
    uint32_t count = __atomic_load_n(&g_darwin_slot_count, __ATOMIC_ACQUIRE);
    if (fid > count) return NULL;
    uint32_t idx = fid - 1u;
    uint32_t chunk_idx = idx >> DARWIN_XRAY_CHUNK_SHIFT;
    uint32_t elem_idx = idx & (DARWIN_XRAY_CHUNK_SIZE - 1u);
    if (chunk_idx >= DARWIN_XRAY_MAX_CHUNKS) return NULL;
    SimpleDarwinXraySlotV1 **chunk =
        __atomic_load_n(&g_darwin_chunks[chunk_idx], __ATOMIC_ACQUIRE);
    if (chunk == NULL) return NULL;
    return __atomic_load_n(&chunk[elem_idx], __ATOMIC_ACQUIRE);
}

static int darwin_xray_header_seen_locked(const struct mach_header *mh) {
    for (size_t i = 0u; i < g_darwin_indexed_header_count; ++i) {
        if (g_darwin_indexed_headers[i].mh == mh) return 1;
    }
    return 0;
}

static int darwin_xray_record_header_locked(const struct mach_header *mh,
                                            uintptr_t sec_start,
                                            uintptr_t sec_end) {
    if (g_darwin_indexed_header_count == g_darwin_indexed_header_cap) {
        size_t next_cap =
            (g_darwin_indexed_header_cap == 0u) ? 16u : g_darwin_indexed_header_cap * 2u;
        if (next_cap < g_darwin_indexed_header_cap ||
            next_cap > SIZE_MAX / sizeof(DarwinIndexedHeader)) {
            return 0;
        }
        DarwinIndexedHeader *next_arr = (DarwinIndexedHeader *)realloc(
            g_darwin_indexed_headers, next_cap * sizeof(DarwinIndexedHeader));
        if (next_arr == NULL) return 0;
        g_darwin_indexed_headers = next_arr;
        g_darwin_indexed_header_cap = next_cap;
    }
    DarwinIndexedHeader entry;
    entry.mh = mh;
    entry.sec_start = sec_start;
    entry.sec_end = sec_end;
    g_darwin_indexed_headers[g_darwin_indexed_header_count++] = entry;
    return 1;
}

static int darwin_xray_append_slot_locked(SimpleDarwinXraySlotV1 *slot) {
    uint32_t old_count = __atomic_load_n(&g_darwin_slot_count, __ATOMIC_RELAXED);
    uint32_t table_cap = (uint32_t)DARWIN_XRAY_MAX_CHUNKS * (uint32_t)DARWIN_XRAY_CHUNK_SIZE;
    uint32_t max_id = (uint32_t)XRAY_MAIN_OBJECT_MAX_ID;
    uint32_t limit = (table_cap < max_id) ? table_cap : max_id;
    if (old_count >= limit) return 0;

    uint32_t idx = old_count;
    uint32_t chunk_idx = idx >> DARWIN_XRAY_CHUNK_SHIFT;
    uint32_t elem_idx = idx & (DARWIN_XRAY_CHUNK_SIZE - 1u);
    SimpleDarwinXraySlotV1 **chunk =
        __atomic_load_n(&g_darwin_chunks[chunk_idx], __ATOMIC_RELAXED);
    if (chunk == NULL) {
        chunk = (SimpleDarwinXraySlotV1 **)calloc(
            DARWIN_XRAY_CHUNK_SIZE, sizeof(SimpleDarwinXraySlotV1 *));
        if (chunk == NULL) return 0;
        __atomic_store_n(&g_darwin_chunks[chunk_idx], chunk, __ATOMIC_RELEASE);
    }

    int32_t fid = (int32_t)(old_count + 1u);
    __atomic_store_n(&slot->func_id, fid, __ATOMIC_RELEASE);
    if (__atomic_load_n(&g_darwin_all_patched, __ATOMIC_ACQUIRE) != 0) {
        __atomic_store_n(&slot->enabled, 1, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&chunk[elem_idx], slot, __ATOMIC_RELEASE);
    __atomic_store_n(&g_darwin_slot_count, old_count + 1u, __ATOMIC_RELEASE);
    return 1;
}

static int darwin_xray_index_header_locked(const struct mach_header *mh) {
    if (mh == NULL || mh->magic != MH_MAGIC_64) return 1;
    if (darwin_xray_header_seen_locked(mh)) return 1;

    unsigned long sec_bytes = 0u;
    uint8_t *raw = getsectiondata((const struct mach_header_64 *)mh,
                                  "__DATA", "__xray_fn_slots", &sec_bytes);
    uintptr_t sec_start = 0u;
    uintptr_t sec_end = 0u;
    if (raw != NULL && sec_bytes >= sizeof(SimpleDarwinXraySlotV1)) {
        sec_start = (uintptr_t)raw;
        if ((size_t)sec_bytes > UINTPTR_MAX - sec_start) return 0;
        sec_end = sec_start + (uintptr_t)sec_bytes;
    }
    if (!darwin_xray_record_header_locked(mh, sec_start, sec_end)) return 0;
    if (sec_start == 0u) return 1;

    size_t offset = 0u;
    while (offset + sizeof(SimpleDarwinXraySlotV1) <= (size_t)sec_bytes) {
        SimpleDarwinXraySlotV1 *slot =
            (SimpleDarwinXraySlotV1 *)(void *)(raw + offset);
        if (slot->magic == DARWIN_XRAY_SLOT_MAGIC_V1) {
            if (!darwin_xray_append_slot_locked(slot)) return 0;
            offset += sizeof(SimpleDarwinXraySlotV1);
        } else {
            offset += 8u;
        }
    }
    return 1;
}

static void darwin_xray_on_dyld_add_image(const struct mach_header *mh,
                                          intptr_t vmaddr_slide) {
    (void)vmaddr_slide;
    pthread_mutex_lock(&g_darwin_index_mutex);
    if (__atomic_load_n(&g_darwin_index_state, __ATOMIC_RELAXED) != 2u) {
        if (!darwin_xray_index_header_locked(mh)) {
            __atomic_store_n(&g_darwin_index_state, 2u, __ATOMIC_RELEASE);
        } else {
            __atomic_store_n(&g_darwin_index_state, 1u, __ATOMIC_RELEASE);
        }
    }
    pthread_mutex_unlock(&g_darwin_index_mutex);
}

static void darwin_xray_on_dyld_remove_image(const struct mach_header *mh,
                                             intptr_t vmaddr_slide) {
    (void)vmaddr_slide;
    if (mh == NULL) return;
    pthread_mutex_lock(&g_darwin_index_mutex);
    uintptr_t sec_start = 0u;
    uintptr_t sec_end = 0u;
    for (size_t i = 0u; i < g_darwin_indexed_header_count; ++i) {
        if (g_darwin_indexed_headers[i].mh == mh) {
            sec_start = g_darwin_indexed_headers[i].sec_start;
            sec_end = g_darwin_indexed_headers[i].sec_end;
            g_darwin_indexed_headers[i] =
                g_darwin_indexed_headers[g_darwin_indexed_header_count - 1u];
            --g_darwin_indexed_header_count;
            break;
        }
    }
    if (sec_start != 0u && sec_end > sec_start) {
        uint32_t count = __atomic_load_n(&g_darwin_slot_count, __ATOMIC_RELAXED);
        for (uint32_t idx = 0u; idx < count; ++idx) {
            uint32_t chunk_idx = idx >> DARWIN_XRAY_CHUNK_SHIFT;
            uint32_t elem_idx = idx & (DARWIN_XRAY_CHUNK_SIZE - 1u);
            SimpleDarwinXraySlotV1 **chunk =
                __atomic_load_n(&g_darwin_chunks[chunk_idx], __ATOMIC_RELAXED);
            if (chunk == NULL) continue;
            SimpleDarwinXraySlotV1 *slot =
                __atomic_load_n(&chunk[elem_idx], __ATOMIC_RELAXED);
            if (slot != NULL &&
                (uintptr_t)slot >= sec_start && (uintptr_t)slot < sec_end) {
                __atomic_store_n(&chunk[elem_idx], (SimpleDarwinXraySlotV1 *)NULL,
                                 __ATOMIC_RELEASE);
            }
        }
    }
    pthread_mutex_unlock(&g_darwin_index_mutex);
}

static void darwin_xray_register_dyld_hook(void) {
    __atomic_store_n(&g_darwin_dyld_hook_registered, 1, __ATOMIC_RELEASE);
    /* _dyld_register_func_for_add_image invokes callback synchronously for all
     * already-loaded images, so this runs outside g_darwin_index_mutex to avoid
     * lock-order inversion with dyld's internal lock. */
    _dyld_register_func_for_add_image(darwin_xray_on_dyld_add_image);
    _dyld_register_func_for_remove_image(darwin_xray_on_dyld_remove_image);
    pthread_mutex_lock(&g_darwin_index_mutex);
    if (__atomic_load_n(&g_darwin_index_state, __ATOMIC_RELAXED) == 0u) {
        __atomic_store_n(&g_darwin_index_state, 1u, __ATOMIC_RELEASE);
    }
    pthread_mutex_unlock(&g_darwin_index_mutex);
}

static int darwin_xray_ensure_indexed(void) {
    pthread_once(&g_darwin_dyld_once, darwin_xray_register_dyld_hook);
    return __atomic_load_n(&g_darwin_index_state, __ATOMIC_ACQUIRE) == 1u;
}

static void darwin_xray_dispatch_edge_v1(SimpleDarwinXraySlotV1 *slot,
                                         int32_t raw_kind) {
    if (slot == NULL || g_darwin_in_handler != 0u) return;
    int32_t fid = __atomic_load_n(&slot->func_id, __ATOMIC_ACQUIRE);
    if (fid <= 0) return;
    darwin_xray_handler_fn handler =
        __atomic_load_n(&g_darwin_user_handler, __ATOMIC_ACQUIRE);
    if (handler == NULL) return;
    g_darwin_in_handler = 1u;
    handler(fid, (enum XRayEntryType)raw_kind);
    g_darwin_in_handler = 0u;
}

#ifdef SIMPLE_XRAY_DARWIN_SHARED_LIB

typedef void (*darwin_xray_host_edge_fn)(SimpleDarwinXraySlotV1 *, int32_t);
static pthread_once_t g_darwin_host_probe_once = PTHREAD_ONCE_INIT;
static darwin_xray_host_edge_fn g_darwin_host_edge_fn;

static void darwin_xray_probe_host_edge_once(void) {
    void *sym = dlsym(RTLD_MAIN_ONLY, "__simple_darwin_xray_host_edge_v1");
    if (sym != NULL) {
        g_darwin_host_edge_fn = (darwin_xray_host_edge_fn)(uintptr_t)sym;
    }
}

DARWIN_XRAY_EXPORT void __simple_darwin_xray_edge_v1(SimpleDarwinXraySlotV1 *slot,
                                                     int32_t raw_kind) {
    pthread_once(&g_darwin_host_probe_once, darwin_xray_probe_host_edge_once);
    darwin_xray_host_edge_fn fn = g_darwin_host_edge_fn;
    if (fn != NULL) {
        fn(slot, raw_kind);
        return;
    }
    darwin_xray_dispatch_edge_v1(slot, raw_kind);
}

#else /* Main executable */

DARWIN_XRAY_EXPORT void __simple_darwin_xray_host_edge_v1(SimpleDarwinXraySlotV1 *slot,
                                                          int32_t raw_kind) {
    darwin_xray_dispatch_edge_v1(slot, raw_kind);
}

DARWIN_XRAY_EXPORT void __simple_darwin_xray_edge_v1(SimpleDarwinXraySlotV1 *slot,
                                                     int32_t raw_kind) {
    darwin_xray_dispatch_edge_v1(slot, raw_kind);
}

#endif

static void simple_darwin_xray_channel_handler(int32_t fid, enum XRayEntryType type) {
    if (fid <= 0 || fid > XRAY_MAIN_OBJECT_MAX_ID) return;
    uint64_t kind = 0u;
    switch (type) {
        case ENTRY:
        case LOG_ARGS_ENTRY:
            kind = 1u;
            break;
        case EXIT:
            kind = 2u;
            break;
        case TAIL:
            kind = 3u;
            break;
        default:
            return;
    }
    int64_t *base = __atomic_load_n(&g_simple_xray_arena, __ATOMIC_ACQUIRE);
    if (base == NULL) return;
    uint64_t id = (uint64_t)(uint32_t)fid;
    simple_xray_channel_produce_v1(
        base, kind,
        __atomic_load_n(&g_simple_xray_module_instance, __ATOMIC_RELAXED),
        id | (id << 32), &g_simple_xray_sequence);
}

static enum XRayPatchingStatus darwin_xray_patch_impl(int32_t func_id, int enable) {
    if (!darwin_xray_ensure_indexed()) return FAILED;
    int32_t flag = enable ? 1 : 0;
    pthread_mutex_lock(&g_darwin_index_mutex);
    if (__atomic_load_n(&g_darwin_index_state, __ATOMIC_ACQUIRE) != 1u) {
        pthread_mutex_unlock(&g_darwin_index_mutex);
        return FAILED;
    }
    uint32_t count = __atomic_load_n(&g_darwin_slot_count, __ATOMIC_RELAXED);
    if (func_id != 0) {
        if (func_id < 1 || (uint32_t)func_id > count) {
            pthread_mutex_unlock(&g_darwin_index_mutex);
            return FAILED;
        }
        SimpleDarwinXraySlotV1 *slot = darwin_xray_get_slot((uint32_t)func_id);
        if (slot == NULL) {
            pthread_mutex_unlock(&g_darwin_index_mutex);
            return FAILED;
        }
        __atomic_store_n(&slot->enabled, flag, __ATOMIC_RELEASE);
        pthread_mutex_unlock(&g_darwin_index_mutex);
        return SUCCESS;
    }
    if (count == 0u) {
        if (!enable) {
            __atomic_store_n(&g_darwin_all_patched, 0, __ATOMIC_RELEASE);
        }
        pthread_mutex_unlock(&g_darwin_index_mutex);
        return NOT_INITIALIZED;
    }
    __atomic_store_n(&g_darwin_all_patched, flag, __ATOMIC_RELEASE);
    for (uint32_t fid = 1u; fid <= count; ++fid) {
        SimpleDarwinXraySlotV1 *slot = darwin_xray_get_slot(fid);
        if (slot != NULL) {
            __atomic_store_n(&slot->enabled, flag, __ATOMIC_RELEASE);
        }
    }
    pthread_mutex_unlock(&g_darwin_index_mutex);
    return SUCCESS;
}

DARWIN_XRAY_EXPORT int __xray_set_handler(void (*entry)(int32_t, enum XRayEntryType)) {
    if (!darwin_xray_ensure_indexed()) return 0;
    __atomic_store_n(&g_darwin_user_handler, entry, __ATOMIC_RELEASE);
    return 1;
}

DARWIN_XRAY_EXPORT int __xray_remove_handler(void) {
    __atomic_store_n(&g_darwin_user_handler, (darwin_xray_handler_fn)NULL, __ATOMIC_RELEASE);
    return 1;
}

DARWIN_XRAY_EXPORT size_t __xray_max_function_id(void) {
    if (!darwin_xray_ensure_indexed()) return 0u;
    return (size_t)__atomic_load_n(&g_darwin_slot_count, __ATOMIC_ACQUIRE);
}

DARWIN_XRAY_EXPORT uintptr_t __xray_function_address(int32_t FuncId) {
    if (!darwin_xray_ensure_indexed()) return 0u;
    if (FuncId < 1) return 0u;
    pthread_mutex_lock(&g_darwin_index_mutex);
    uintptr_t addr = 0u;
    if (__atomic_load_n(&g_darwin_index_state, __ATOMIC_ACQUIRE) == 1u) {
        SimpleDarwinXraySlotV1 *slot = darwin_xray_get_slot((uint32_t)FuncId);
        if (slot != NULL) {
            addr = (uintptr_t)slot->func_addr;
        }
    }
    pthread_mutex_unlock(&g_darwin_index_mutex);
    return addr;
}

DARWIN_XRAY_EXPORT const char *__xray_function_name_v1(int32_t FuncId) {
    if (!darwin_xray_ensure_indexed()) return "";
    if (FuncId < 1) return "";
    pthread_mutex_lock(&g_darwin_index_mutex);
    const char *name = "";
    if (__atomic_load_n(&g_darwin_index_state, __ATOMIC_ACQUIRE) == 1u) {
        SimpleDarwinXraySlotV1 *slot = darwin_xray_get_slot((uint32_t)FuncId);
        if (slot != NULL && slot->func_name != NULL) {
            name = slot->func_name;
        }
    }
    pthread_mutex_unlock(&g_darwin_index_mutex);
    return name;
}

DARWIN_XRAY_EXPORT enum XRayPatchingStatus __xray_patch_function(int32_t FuncId) {
    if (FuncId <= 0) return FAILED;
    return darwin_xray_patch_impl(FuncId, 1);
}

DARWIN_XRAY_EXPORT enum XRayPatchingStatus __xray_unpatch_function(int32_t FuncId) {
    if (FuncId <= 0) return FAILED;
    return darwin_xray_patch_impl(FuncId, 0);
}

DARWIN_XRAY_EXPORT enum XRayPatchingStatus __xray_patch(void) {
    return darwin_xray_patch_impl(0, 1);
}

DARWIN_XRAY_EXPORT enum XRayPatchingStatus __xray_unpatch(void) {
    return darwin_xray_patch_impl(0, 0);
}

DARWIN_XRAY_EXPORT int64_t simple_xray_llvm_max_function_id(void) {
    size_t max_id = __xray_max_function_id();
    if (max_id > (size_t)XRAY_MAIN_OBJECT_MAX_ID) return 0;
    return (int64_t)max_id;
}

DARWIN_XRAY_EXPORT int64_t simple_xray_darwin_rescan_v1(void) {
    pthread_once(&g_darwin_dyld_once, darwin_xray_register_dyld_hook);
    pthread_mutex_lock(&g_darwin_index_mutex);
    int ok = (__atomic_load_n(&g_darwin_index_state, __ATOMIC_RELAXED) == 1u);
    uint32_t count = __atomic_load_n(&g_darwin_slot_count, __ATOMIC_RELAXED);
    pthread_mutex_unlock(&g_darwin_index_mutex);
    if (!ok) return 0;
    return (int64_t)count;
}

DARWIN_XRAY_EXPORT int64_t simple_xray_darwin_function_name_len_v1(int64_t id) {
    if (!darwin_xray_ensure_indexed()) return 0;
    if (id < 1 || (uint64_t)id > (uint64_t)UINT32_MAX) return 0;
    pthread_mutex_lock(&g_darwin_index_mutex);
    SimpleDarwinXraySlotV1 *slot = darwin_xray_get_slot((uint32_t)id);
    size_t len = 0u;
    if (slot != NULL && slot->func_name != NULL) {
        while (len < 4096u && slot->func_name[len] != '\0') {
            ++len;
        }
    }
    pthread_mutex_unlock(&g_darwin_index_mutex);
    return (int64_t)len;
}

DARWIN_XRAY_EXPORT int64_t simple_xray_darwin_function_name_byte_v1(int64_t id,
                                                                     int64_t idx) {
    if (!darwin_xray_ensure_indexed()) return -1;
    if (id < 1 || idx < 0 || idx >= 4096 || (uint64_t)id > (uint64_t)UINT32_MAX) {
        return -1;
    }
    pthread_mutex_lock(&g_darwin_index_mutex);
    SimpleDarwinXraySlotV1 *slot = darwin_xray_get_slot((uint32_t)id);
    int64_t result = -1;
    if (slot != NULL && slot->func_name != NULL) {
        for (int64_t i = 0; i <= idx; ++i) {
            unsigned char ch = (unsigned char)slot->func_name[i];
            if (ch == '\0') break;
            if (i == idx) {
                result = (int64_t)ch;
                break;
            }
        }
    }
    pthread_mutex_unlock(&g_darwin_index_mutex);
    return result;
}

DARWIN_XRAY_EXPORT int64_t simple_xray_llvm_install(int64_t arena, int64_t generation,
                                                    int64_t context,
                                                    int64_t module_instance) {
    if (arena <= 0 || (arena % 8) != 0 || generation <= 0 || context <= 0 ||
        module_instance <= 0) {
        return 0;
    }
    uint64_t previous_module =
        __atomic_load_n(&g_simple_xray_module_instance, __ATOMIC_RELAXED);
    if (previous_module != 0 && previous_module != (uint64_t)module_instance) {
        return 0;
    }
    int64_t *base = (int64_t *)(intptr_t)arena;
    if (!simple_xray_arena_install_ready_v1(base, generation, context)) return 0;
    if (!darwin_xray_ensure_indexed()) return 0;
    uint64_t mode = simple_xray_claim_handler_mode_v1(&g_xray_handler_mode, 1);
    if (mode != 1) return 0;
    int64_t *previous = __atomic_load_n(&g_simple_xray_arena, __ATOMIC_ACQUIRE);
    __atomic_store_n(&g_simple_xray_module_instance, (uint64_t)module_instance,
                     __ATOMIC_RELAXED);
    __atomic_store_n(&g_simple_xray_arena, base, __ATOMIC_RELEASE);
    if (__xray_set_handler(simple_darwin_xray_channel_handler) != 1) {
        __atomic_store_n(&g_simple_xray_arena, previous, __ATOMIC_RELEASE);
        __atomic_store_n(&g_simple_xray_module_instance, previous_module,
                         __ATOMIC_RELAXED);
        return 0;
    }
    return 1;
}

DARWIN_XRAY_EXPORT int64_t simple_xray_llvm_patch_function(int64_t id) {
    int64_t max_id = simple_xray_llvm_max_function_id();
    if (id < 1 || id > max_id) return SIMPLE_XRAY_STATUS_INVALID_ID;
    return (int64_t)__xray_patch_function((int32_t)id);
}

DARWIN_XRAY_EXPORT int64_t simple_xray_llvm_unpatch_function(int64_t id) {
    int64_t max_id = simple_xray_llvm_max_function_id();
    if (id < 1 || id > max_id) return SIMPLE_XRAY_STATUS_INVALID_ID;
    return (int64_t)__xray_unpatch_function((int32_t)id);
}

/* Built-in live runtime diagnostic counter handler for in-process verification.
 * Not rt_*: private XRay diagnostic leaves, not core runtime primitives. */
static void darwin_xray_counter_handler(int32_t fid, enum XRayEntryType type) {
    __atomic_store_n(&g_counter_last_fid, (int64_t)fid, __ATOMIC_RELAXED);
    if (type == ENTRY || type == LOG_ARGS_ENTRY) {
        __atomic_fetch_add(&g_counter_entries, 1, __ATOMIC_RELAXED);
    } else if (type == EXIT || type == TAIL) {
        __atomic_fetch_add(&g_counter_exits, 1, __ATOMIC_RELAXED);
    }
}

DARWIN_XRAY_EXPORT int64_t simple_xray_darwin_enable_counter_v1(void) {
    __atomic_store_n(&g_counter_entries, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&g_counter_exits, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&g_counter_last_fid, 0, __ATOMIC_RELEASE);
    if (__xray_set_handler(darwin_xray_counter_handler) != 1) return 0;
    return (__xray_patch() == SUCCESS) ? 1 : 0;
}

DARWIN_XRAY_EXPORT int64_t simple_xray_darwin_disable_counter_v1(void) {
    enum XRayPatchingStatus st = __xray_unpatch();
    __xray_remove_handler();
    return (st == SUCCESS) ? 1 : 0;
}

DARWIN_XRAY_EXPORT int64_t simple_xray_darwin_entry_count_v1(void) {
    return __atomic_load_n(&g_counter_entries, __ATOMIC_ACQUIRE);
}

DARWIN_XRAY_EXPORT int64_t simple_xray_darwin_exit_count_v1(void) {
    return __atomic_load_n(&g_counter_exits, __ATOMIC_ACQUIRE);
}

DARWIN_XRAY_EXPORT int64_t simple_xray_darwin_max_func_id_v1(void) {
    return simple_xray_llvm_max_function_id();
}

DARWIN_XRAY_EXPORT int64_t simple_xray_darwin_last_func_id_v1(void) {
    return __atomic_load_n(&g_counter_last_fid, __ATOMIC_ACQUIRE);
}

/* Resident mode-2 descriptor hooks remain Linux-ELF-only; provide fail-closed
 * definitions so Darwin std.nogc_sync_mut.trace closures link cleanly. */
DARWIN_XRAY_EXPORT int64_t simple_xray_llvm_resident_publish_v1(int64_t descriptor) {
    (void)descriptor;
    return 0;
}

DARWIN_XRAY_EXPORT int64_t simple_xray_llvm_resident_close_v1(void) {
    return 0;
}

DARWIN_XRAY_EXPORT int64_t simple_xray_llvm_resident_drained_v1(void) {
    return 1;
}

DARWIN_XRAY_EXPORT int64_t simple_xray_llvm_resident_loss_inexact_v1(void) {
    return 0;
}

#else /* Non-Apple syntax-check stub */

int simple_xray_darwin_runtime_unused_tu_anchor(void) {
    return 0;
}

#endif
