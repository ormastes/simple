#include "runtime_alloc_observer.h"
#if defined(SIMPLE_ALLOC_OBSERVER_V1) && SIMPLE_ALLOC_OBSERVER_V1
const volatile int rt_alloc_observer_memory_owner_v1 = 1;
#endif
/*
 * Simple Runtime — Memory FFI Functions
 *
 * C equivalents of src/compiler_rust/runtime/src/value/ffi/memory.rs.
 * Build: cc -c -fPIC -O2 -std=gnu11 runtime_memory.c -o runtime_memory.o
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "runtime_env_owned.h"
#include <string.h>
#include <limits.h>

#if defined(_WIN32)
#include <windows.h>
#else
#include <pthread.h>
#endif

#include "runtime_memory_guard.h"

#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
/* runtime_native.c owns transient graph reachability.  This allocator is only
 * the byte-storage owner and must never maintain a competing scope registry. */
extern int8_t rt_transient_raw_owner_register(void* ptr, uint64_t bytes);
extern int8_t rt_transient_raw_owner_register_state(
    void* ptr, uint64_t bytes, int8_t owned);
extern int8_t rt_transient_raw_owner_query(
    void* ptr, uint64_t* bytes, int8_t* owned);
extern void rt_transient_raw_owner_unregister(void* ptr);
extern int8_t rt_transient_raw_owner_thread_allows(void);
#endif

#if defined(_MSC_VER)
#define RT_MEMORY_THREAD_LOCAL __declspec(thread)
#else
#define RT_MEMORY_THREAD_LOCAL _Thread_local
#endif

typedef struct RtTransientRawAlloc {
    uintptr_t ptr;
    size_t bytes;
} RtTransientRawAlloc;

static RT_MEMORY_THREAD_LOCAL RtTransientRawAlloc* rt_transient_raw_allocs = NULL;
static RT_MEMORY_THREAD_LOCAL size_t rt_transient_raw_cap = 0;
static RT_MEMORY_THREAD_LOCAL size_t rt_transient_raw_len = 0;
static RT_MEMORY_THREAD_LOCAL size_t rt_transient_raw_tombs = 0;
static RT_MEMORY_THREAD_LOCAL int rt_transient_raw_active = 0;
static RT_MEMORY_THREAD_LOCAL int rt_transient_raw_paused = 0;

#define RT_TRANSIENT_RAW_TOMBSTONE ((uintptr_t)1)
#define RT_TRANSIENT_RAW_OWNED_BIT ((size_t)1 << (sizeof(size_t) * CHAR_BIT - 1))
#define RT_TRANSIENT_RAW_SIZE_MASK (~RT_TRANSIENT_RAW_OWNED_BIT)

void rt_free(uint8_t* ptr);
void spl_free_batch_v1(uint8_t** ptrs, size_t count);
static int rt_struct_alloc_lookup_size(void* ptr, size_t* bytes_out);
static int rt_persistent_raw_register(void* ptr, size_t bytes);
static void rt_persistent_raw_unregister(void* ptr);
static int rt_persistent_raw_lookup_size(void* ptr, size_t* bytes_out);

static size_t rt_transient_raw_hash(uintptr_t ptr) {
    uint64_t value = (uint64_t)ptr;
    value ^= value >> 33;
    value *= 0xff51afd7ed558ccdULL;
    value ^= value >> 33;
    return (size_t)value;
}

static int rt_transient_raw_insert(uintptr_t ptr, size_t bytes) {
    size_t mask = rt_transient_raw_cap - 1;
    size_t index = rt_transient_raw_hash(ptr) & mask;
    size_t first_tomb = SIZE_MAX;
    for (;;) {
        uintptr_t entry = rt_transient_raw_allocs[index].ptr;
        if (entry == 0) {
            size_t target = first_tomb == SIZE_MAX ? index : first_tomb;
            rt_transient_raw_allocs[target] = (RtTransientRawAlloc){ptr, bytes};
            if (first_tomb != SIZE_MAX) rt_transient_raw_tombs--;
            rt_transient_raw_len++;
            return 1;
        }
        if (entry == RT_TRANSIENT_RAW_TOMBSTONE) {
            if (first_tomb == SIZE_MAX) first_tomb = index;
        } else if (entry == ptr) {
            rt_transient_raw_allocs[index].bytes = bytes;
            return 1;
        }
        index = (index + 1) & mask;
    }
}

static int rt_transient_raw_grow(void) {
    size_t next_cap = rt_transient_raw_cap == 0 ? 256 : rt_transient_raw_cap * 2;
    /* Match the canonical native owner: retired module allocations need a
     * same-capacity rehash, not a permanently larger bookkeeping table. */
    if (rt_transient_raw_cap != 0 &&
        (rt_transient_raw_len + 1) * 10 < rt_transient_raw_cap * 6) {
        next_cap = rt_transient_raw_cap;
    }
    if (next_cap > SIZE_MAX / sizeof(RtTransientRawAlloc)) return 0;
    RtTransientRawAlloc* fresh = (RtTransientRawAlloc*)rt_observed_calloc_v1(
        next_cap, sizeof(RtTransientRawAlloc));
    if (!fresh) return 0;
    RtTransientRawAlloc* old = rt_transient_raw_allocs;
    size_t old_cap = rt_transient_raw_cap;
    rt_transient_raw_allocs = fresh;
    rt_transient_raw_cap = next_cap;
    rt_transient_raw_len = 0;
    rt_transient_raw_tombs = 0;
    for (size_t i = 0; i < old_cap; i++) {
        uintptr_t ptr = old[i].ptr;
        if (ptr != 0 && ptr != RT_TRANSIENT_RAW_TOMBSTONE) {
            rt_transient_raw_insert(ptr, old[i].bytes);
        }
    }
    free(old);
    return 1;
}

static RtTransientRawAlloc* rt_transient_raw_lookup(uintptr_t ptr) {
    if (!ptr || rt_transient_raw_cap == 0) return NULL;
    size_t mask = rt_transient_raw_cap - 1;
    size_t index = rt_transient_raw_hash(ptr) & mask;
    for (;;) {
        uintptr_t entry = rt_transient_raw_allocs[index].ptr;
        if (entry == 0) return NULL;
        if (entry == ptr) return &rt_transient_raw_allocs[index];
        index = (index + 1) & mask;
    }
}

static int rt_transient_raw_register_state(void* ptr, size_t bytes, int owned) {
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    return rt_transient_raw_owner_register_state(
        ptr, (uint64_t)bytes, owned ? 1 : 0) != 0;
#else
    if (!ptr || !rt_transient_raw_active) return ptr != NULL;
    if (bytes > RT_TRANSIENT_RAW_SIZE_MASK) return 0;
    if ((rt_transient_raw_len + rt_transient_raw_tombs + 1) * 10
            >= rt_transient_raw_cap * 7 && !rt_transient_raw_grow()) {
        return 0;
    }
    size_t stored = bytes | (owned ? RT_TRANSIENT_RAW_OWNED_BIT : 0);
    return rt_transient_raw_insert((uintptr_t)ptr, stored);
#endif
}

static int rt_transient_raw_register(void* ptr, size_t bytes) {
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    return rt_transient_raw_owner_register(ptr, (uint64_t)bytes) != 0;
#else
    return rt_transient_raw_register_state(ptr, bytes, !rt_transient_raw_paused);
#endif
}

static void rt_transient_raw_erase(void* ptr) {
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    rt_transient_raw_owner_unregister(ptr);
#else
    RtTransientRawAlloc* entry = rt_transient_raw_lookup((uintptr_t)ptr);
    if (!entry) return;
    entry->ptr = RT_TRANSIENT_RAW_TOMBSTONE;
    entry->bytes = 0;
    rt_transient_raw_len--;
    rt_transient_raw_tombs++;
#endif
}

int32_t rt_transient_raw_scope_begin(void) {
    if (rt_transient_raw_active || rt_transient_raw_len != 0) return 0;
    rt_transient_raw_active = 1;
    rt_transient_raw_paused = 0;
    return 1;
}

int32_t rt_transient_raw_scope_pause(void) {
    if (!rt_transient_raw_active) return 0;
    rt_transient_raw_paused = 1;
    return 1;
}

int64_t rt_transient_raw_words(
    int64_t value, const uintptr_t** words, uintptr_t* canonical_ptr) {
    if ((((uintptr_t)value) & (uintptr_t)7) > 1) return -1;
    uintptr_t ptr = ((uintptr_t)value) & ~(uintptr_t)7;
    if (ptr == 0) return -1;
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    uint64_t bytes = 0;
    if (rt_transient_raw_owner_query((void*)ptr, &bytes, NULL)) {
        if (words) *words = (const uintptr_t*)ptr;
        if (canonical_ptr) *canonical_ptr = ptr;
        return (int64_t)(bytes / sizeof(uintptr_t));
    }
#else
    RtTransientRawAlloc* entry = rt_transient_raw_lookup(ptr);
    if (entry) {
        if (words) *words = (const uintptr_t*)ptr;
        if (canonical_ptr) *canonical_ptr = ptr;
        return (int64_t)((entry->bytes & RT_TRANSIENT_RAW_SIZE_MASK) / sizeof(uintptr_t));
    }
#endif
    /* A lowering owner or persistent raw container (e.g. SymbolTable.scopes[0]
     * / Scope(0), or a promoted Scope-1 block queried in Scope 2) lives outside
     * the current transient allocation table, yet its fields are roots through
     * which scope-owned arrays, dicts, and strings must be discovered. */
    size_t raw_bytes = 0;
    if (rt_persistent_raw_lookup_size((void*)ptr, &raw_bytes)) {
        if (words) *words = (const uintptr_t*)ptr;
        if (canonical_ptr) *canonical_ptr = ptr;
        return (int64_t)(raw_bytes / sizeof(uintptr_t));
    }
    size_t struct_bytes = 0;
    if (!rt_struct_alloc_lookup_size((void*)ptr, &struct_bytes)) return -1;
    if (words) *words = (const uintptr_t*)ptr;
    if (canonical_ptr) *canonical_ptr = ptr;
    return (int64_t)(struct_bytes / sizeof(uintptr_t));
}

int32_t rt_transient_raw_promote(uintptr_t ptr) {
    ptr &= ~(uintptr_t)7;
    if (ptr == 0) return 0;
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    uint64_t bytes = 0;
    if (rt_transient_raw_owner_query((void*)ptr, &bytes, NULL)) {
        if (!rt_persistent_raw_register((void*)ptr, (size_t)bytes)) return 0;
        return rt_transient_raw_owner_register_state((void*)ptr, bytes, 0) != 0;
    }
#else
    RtTransientRawAlloc* entry = rt_transient_raw_lookup(ptr);
    if (entry) {
        size_t bytes = entry->bytes & RT_TRANSIENT_RAW_SIZE_MASK;
        if (!rt_persistent_raw_register((void*)ptr, bytes)) return 0;
        entry->bytes = bytes;
        return 1;
    }
#endif
    /* Persistent raw and struct roots are already outside the transient
     * owner's reclaim set.  Promotion is intentionally a validated no-op. */
    size_t raw_bytes = 0;
    if (rt_persistent_raw_lookup_size((void*)ptr, &raw_bytes)) return 1;
    size_t struct_bytes = 0;
    return rt_struct_alloc_lookup_size((void*)ptr, &struct_bytes) ? 1 : 0;
}

/* Entries an emptied table may keep between scopes (16 bytes each, 64 KiB). */
/* Owned allocations reclaimed per struct-registry lock acquisition. Bounds
 * both the stack buffer and how long other threads' registry reads wait. */
#define RT_TRANSIENT_RAW_RECLAIM_BATCH ((size_t)512)
#define RT_TRANSIENT_RAW_RETAIN_CAP ((size_t)1 << 12)

int32_t rt_transient_raw_scope_end(void) {
    if (!rt_transient_raw_active) return 0;
#if !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    /* The table only grows, so one huge scope (a big module's HIR lowering)
     * used to make EVERY later scope end -- including thousands of tiny
     * per-entry scopes -- scan and memset that high-water capacity. Measured
     * on a Windows stage2 native-build of the parser closure: 818 of 1167 HIR
     * samples (70%) were this loop. Mirror runtime_native.c's
     * rt_core_transient_raw_clear: an all-empty table is skipped outright,
     * and a table much larger than this scope's use is released so the next
     * scope regrows it in proportion to its own allocations. */
    const size_t used = rt_transient_raw_len + rt_transient_raw_tombs;
    if (used != 0) {
        /* Reclaim through spl_free_batch_v1: the same per-pointer rt_free
         * work, but the struct-registry write lock is taken once per batch
         * instead of once per allocation (that lock pair was ~2/3 of this
         * loop on aarch64). Freeing a batch only tombstones entries already
         * walked; the table never resizes here. */
        uint8_t* batch[RT_TRANSIENT_RAW_RECLAIM_BATCH];
        size_t batched = 0;
        for (size_t i = 0; i < rt_transient_raw_cap; i++) {
            RtTransientRawAlloc* entry = &rt_transient_raw_allocs[i];
            if (entry->ptr == 0 || entry->ptr == RT_TRANSIENT_RAW_TOMBSTONE) continue;
            if (entry->bytes & RT_TRANSIENT_RAW_OWNED_BIT) {
                batch[batched++] = (uint8_t*)entry->ptr;
                if (batched == RT_TRANSIENT_RAW_RECLAIM_BATCH) {
                    spl_free_batch_v1(batch, batched);
                    batched = 0;
                }
            }
        }
        if (batched != 0) spl_free_batch_v1(batch, batched);
        if (rt_transient_raw_cap > RT_TRANSIENT_RAW_RETAIN_CAP &&
                used * 8 < rt_transient_raw_cap) {
            free(rt_transient_raw_allocs);
            rt_transient_raw_allocs = NULL;
            rt_transient_raw_cap = 0;
        } else {
            memset(rt_transient_raw_allocs, 0,
                rt_transient_raw_cap * sizeof(RtTransientRawAlloc));
        }
    }
    rt_transient_raw_len = 0;
    rt_transient_raw_tombs = 0;
#endif
    rt_transient_raw_active = 0;
    rt_transient_raw_paused = 0;
    return 1;
}

/*
 * Hardened debug allocator (mirrors the hosted quarantine in
 * interpreter_extern/memory.rs; see
 * doc/05_design/runtime/memory_analysis/m2_guard_and_harden_design.md §3).
 *
 * Gated by SIMPLE_MEM_HARDEN=1, read via getenv exactly once (cached in a
 * static int; the result is fixed for the life of the process). When
 * enabled, every rt_alloc grows the block by one hidden size_t header so
 * rt_free can recover the block's length without changing the rt_free ABI.
 * rt_free then poisons the user bytes with 0xDE and defers the real free()
 * into a small fixed-size FIFO quarantine ring instead of releasing the
 * block immediately. A second free of a pointer still sitting in the ring
 * is a double free: it prints a diagnostic and exits the process with
 * RT_MEM_HARDEN_DOUBLE_FREE_EXIT (todo 704 -- a silent refusal here hid
 * real double frees that glibc caught without HARDEN).
 */

#define RT_MEM_HARDEN_POISON_BYTE 0xDE
#define RT_MEM_HARDEN_HEADER_BYTES (sizeof(size_t))
#define RT_MEM_QUARANTINE_SLOTS 64
/* Distinct from glibc's own double-free abort (SIGABRT, 134). */
#define RT_MEM_HARDEN_DOUBLE_FREE_EXIT 86

typedef struct RtMemQuarantineSlot {
    uint8_t* user_ptr;  /* pointer as handed out by rt_alloc / seen by rt_free */
    uint8_t* base_ptr;  /* real malloc'd base (user_ptr - header); NULL = empty slot */
    size_t size;        /* user-visible size, for poisoning + tamper scan */
    size_t seq;         /* rt_mem_quarantine_write value when it was quarantined */
} RtMemQuarantineSlot;

static RtMemQuarantineSlot rt_mem_quarantine[RT_MEM_QUARANTINE_SLOTS];
static size_t rt_mem_quarantine_write = 0;

static int rt_mem_harden_enabled(void) {
    static int cached = -1;
    if (cached < 0) {
        cached = rt_env_flag_is("SIMPLE_MEM_HARDEN", '1');
    }
    return cached;
}

static RtMemQuarantineSlot* rt_mem_quarantine_find(uint8_t* ptr) {
    for (size_t i = 0; i < RT_MEM_QUARANTINE_SLOTS; i++) {
        if (rt_mem_quarantine[i].base_ptr != NULL && rt_mem_quarantine[i].user_ptr == ptr) {
            return &rt_mem_quarantine[i];
        }
    }
    return NULL;
}

/* A second free of a block still in the quarantine ring. Fail loudly: the
 * allocation and first-free sites are not tracked, so the address, size and
 * free distance are what the diagnostic can name. */
static void rt_mem_harden_double_free(const RtMemQuarantineSlot* slot) {
    fprintf(stderr,
            "SIMPLE_MEM_HARDEN: double free of block %p (size %zu bytes); "
            "first freed %zu free(s) ago and still quarantined "
            "(alloc/free sites not tracked)\n",
            (void*)slot->user_ptr, slot->size,
            rt_mem_quarantine_write - slot->seq);
    fflush(stderr);
    _Exit(RT_MEM_HARDEN_DOUBLE_FREE_EXIT);
}

/* True when `ptr` is a live block rt_alloc registered (every rt_alloc
 * registers in the persistent or the transient raw registry). */
static int rt_mem_raw_tracked(void* ptr) {
    size_t bytes = 0;
    if (rt_persistent_raw_lookup_size(ptr, &bytes)) return 1;
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    return rt_transient_raw_owner_query(ptr, NULL, NULL) != 0;
#else
    return rt_transient_raw_lookup((uintptr_t)ptr) != NULL;
#endif
}

/* HARDEN only: before reading the hidden size header at ptr - 8, prove the
 * pointer is a live rt_alloc block. A quarantined pointer is a double free;
 * any other miss is a foreign or already-released pointer, whose "header"
 * would poison a garbage length and later free() an address malloc never
 * returned. Both exit RT_MEM_HARDEN_DOUBLE_FREE_EXIT. */
static void rt_mem_harden_require_tracked(uint8_t* ptr, const char* op) {
    RtMemQuarantineSlot* quarantined = rt_mem_quarantine_find(ptr);
    if (quarantined != NULL) rt_mem_harden_double_free(quarantined);
    if (rt_mem_raw_tracked(ptr)) return;
    fprintf(stderr,
            "SIMPLE_MEM_HARDEN: %s of untracked pointer %p (not a live rt_alloc "
            "block, not in the quarantine ring; alloc/free sites not tracked)\n",
            op, (void*)ptr);
    fflush(stderr);
    _Exit(RT_MEM_HARDEN_DOUBLE_FREE_EXIT);
}

/* FIFO by construction: slot index cycles 0..N-1 as writes happen, so the
 * occupant being overwritten at index i is always the one inserted exactly
 * (a multiple of RT_MEM_QUARANTINE_SLOTS) writes ago -- the oldest entry
 * currently mapped to that bucket. */
static void rt_mem_quarantine_push(uint8_t* user_ptr, uint8_t* base_ptr, size_t size) {
    size_t idx = rt_mem_quarantine_write % RT_MEM_QUARANTINE_SLOTS;
    RtMemQuarantineSlot* slot = &rt_mem_quarantine[idx];
    if (slot->base_ptr != NULL) {
        free(slot->base_ptr);
    }
    slot->user_ptr = user_ptr;
    slot->base_ptr = base_ptr;
    slot->size = size;
    slot->seq = rt_mem_quarantine_write;
    rt_mem_quarantine_write++;
}

/* Scans the quarantine ring for blocks whose bytes are no longer all
 * 0xDE poison -- i.e. something wrote to memory after it was "freed".
 * Returns the number of tampered blocks (not tampered bytes). */
int64_t rt_mem_guard_stats(void) {
    return rt_mem_guard_stats_native();
}

int64_t rt_mem_harden_check_native(void) {
    int64_t tampered = 0;
    for (size_t i = 0; i < RT_MEM_QUARANTINE_SLOTS; i++) {
        RtMemQuarantineSlot* slot = &rt_mem_quarantine[i];
        if (slot->base_ptr == NULL) continue;
        for (size_t j = 0; j < slot->size; j++) {
            if (slot->user_ptr[j] != (uint8_t)RT_MEM_HARDEN_POISON_BYTE) {
                tampered++;
                break;
            }
        }
    }
    return tampered;
}

static int rt_raw_register_alloc(void* ptr, size_t size) {
    if (!rt_transient_raw_register(ptr, size)) return 0;
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    int8_t transient_owned = 0;
    int tracked = rt_transient_raw_owner_query(ptr, NULL, &transient_owned) != 0;
    if (!tracked || !transient_owned) {
        if (!rt_persistent_raw_register(ptr, size)) {
            if (tracked) rt_transient_raw_owner_unregister(ptr);
            return 0;
        }
    }
#else
    if (!rt_transient_raw_active || rt_transient_raw_paused) {
        if (!rt_persistent_raw_register(ptr, size)) {
            rt_transient_raw_erase(ptr);
            return 0;
        }
    }
#endif
    return 1;
}

uint8_t* rt_alloc(int64_t size) {
    if (size <= 0) return NULL;
    if (rt_mem_guard_should_sample((size_t)size)) {
        void* guarded = rt_mem_guard_alloc_sampled((size_t)size);
        if (guarded != NULL) {
            if (!rt_raw_register_alloc(guarded, (size_t)size)) {
                rt_mem_guard_free_sampled(guarded);
                return NULL;
            }
            return (uint8_t*)guarded;
        }
        /* mmap/mprotect failed (or the slot table is full) -- fall through
         * to the normal allocator below rather than returning NULL for a
         * sampling decision that isn't itself an OOM. */
    }
    if (rt_mem_harden_enabled()) {
        size_t total = (size_t)size + RT_MEM_HARDEN_HEADER_BYTES;
        uint8_t* base = (uint8_t*)rt_observed_calloc_v1(1, total);
        if (!base) return NULL;
        *(size_t*)base = (size_t)size;
        uint8_t* user = base + RT_MEM_HARDEN_HEADER_BYTES;
        if (!rt_raw_register_alloc(user, (size_t)size)) {
            free(base);
            return NULL;
        }
        return user;
    }
    uint8_t* ptr = (uint8_t*)rt_observed_calloc_v1(1, (size_t)size);
    if (ptr && !rt_raw_register_alloc(ptr, (size_t)size)) {
        free(ptr);
        return NULL;
    }
    return ptr;
}

#define STRUCT_ALLOC_REGISTRY_HASH(ptr) rt_transient_raw_hash(ptr)
#define STRUCT_ALLOC_REGISTRY_TEST_EXPORTS 1
#if defined(SIMPLE_RUNTIME_MEMORY_TESTING)
#define STRUCT_ALLOC_REGISTRY_COUNT_WRITE_LOCKS 1
#endif
#include "struct_alloc_registry_impl.h"

#define PERSISTENT_RAW_REGISTRY_HASH(ptr) rt_transient_raw_hash(ptr)
#include "persistent_raw_registry_impl.h"

uint8_t* rt_struct_alloc(int64_t size) {
    if (size <= 0) return NULL;
    uint8_t* ptr = rt_alloc(size);
    if (ptr && !rt_struct_alloc_register(ptr, (size_t)size)) {
        rt_free(ptr);
        return NULL;
    }
    return ptr;
}

int8_t rt_struct_receiver_valid(
    int64_t receiver, int64_t byte_offset, int64_t access_width) {
    if (receiver == 0 || byte_offset < 0 || access_width <= 0) return 0;
    if ((((uintptr_t)receiver) & (uintptr_t)7) > 1) return 0;
    uintptr_t ptr = ((uintptr_t)receiver) & ~(uintptr_t)7;
    if (ptr == 0) return 0;

    int8_t valid = 0;
    rt_struct_alloc_read_lock_acquire();
    if (rt_struct_alloc_cap != 0) {
        size_t mask = rt_struct_alloc_cap - 1;
        size_t index = rt_struct_alloc_hash(ptr) & mask;
        for (size_t probes = 0; probes < rt_struct_alloc_cap; probes++) {
            uintptr_t entry = rt_struct_allocs[index].ptr;
            if (entry == 0) break;
            if (entry == ptr) {
                size_t offset = (size_t)byte_offset;
                size_t width = (size_t)access_width;
                size_t bytes = rt_struct_allocs[index].bytes;
                valid = offset <= bytes && width <= bytes - offset;
                break;
            }
            index = (index + 1) & mask;
        }
    }
    rt_struct_alloc_read_lock_release();
    return valid;
}

static void rt_free_struct_unregistered_checked(uint8_t* ptr, int harden_check);

/* Release rt_realloc's just-allocated `next` after its registry bookkeeping
 * failed (OOM while re-registering). `next` came from rt_alloc in this call,
 * but the failed path may already have erased it from the raw registry, so
 * the HARDEN membership check would misreport it as an untracked pointer. */
static void rt_realloc_abandon_next(uint8_t* next) {
    rt_struct_alloc_unregister(next);
    rt_free_struct_unregistered_checked(next, 0);
}

void* rt_realloc(void* ptr, int64_t size) {
    if (size < 0) return NULL;
    if (!ptr) return rt_alloc(size);
    /* A transient scope is process-exclusive and thread-affine.  Reject a
     * foreign-thread resize while its owner may trace or reclaim the pointer;
     * ownership may be transferred safely after scope end. */
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    if (!rt_transient_raw_owner_thread_allows()) return NULL;
#endif
    if (size == 0) {
        rt_free((uint8_t*)ptr);
        return NULL;
    }

    size_t old_size = 0;
    size_t persistent_old_size = 0;
    int persistent_tracked = rt_persistent_raw_lookup_size(ptr, &persistent_old_size);
    uint64_t transient_bytes = 0;
    int8_t transient_owned = 0;
    int transient_tracked = 0;
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    transient_tracked =
        rt_transient_raw_owner_query(ptr, &transient_bytes, &transient_owned) != 0;
#else
    {
        RtTransientRawAlloc* tracked = rt_transient_raw_lookup((uintptr_t)ptr);
        if (tracked) {
            transient_tracked = 1;
            transient_bytes = (uint64_t)(tracked->bytes & RT_TRANSIENT_RAW_SIZE_MASK);
            transient_owned = (tracked->bytes & RT_TRANSIENT_RAW_OWNED_BIT) != 0 ? 1 : 0;
        }
    }
#endif
#define RT_PRESERVE_TRANSIENT_REALLOC(next_ptr) \
    do { \
        if (transient_tracked) { \
            rt_transient_raw_erase(next_ptr); \
            if (!rt_transient_raw_register_state( \
                    next_ptr, (size_t)size, transient_owned != 0)) { \
                rt_realloc_abandon_next((uint8_t*)(next_ptr)); \
                return NULL; \
            } \
            if (transient_owned) { \
                rt_persistent_raw_unregister(next_ptr); \
            } else if (!rt_persistent_raw_register(next_ptr, (size_t)size)) { \
                rt_realloc_abandon_next((uint8_t*)(next_ptr)); \
                return NULL; \
            } \
        } else if (persistent_tracked) { \
            if (!rt_transient_raw_promote((uintptr_t)(next_ptr)) || \
                    !rt_persistent_raw_register(next_ptr, (size_t)size)) { \
                rt_realloc_abandon_next((uint8_t*)(next_ptr)); \
                return NULL; \
            } \
        } \
    } while (0)
    if (rt_struct_alloc_lookup_size(ptr, &old_size)) {
        void* next = rt_struct_alloc(size);
        if (!next) return NULL;
        RT_PRESERVE_TRANSIENT_REALLOC(next);
        memcpy(next, ptr, old_size < (size_t)size ? old_size : (size_t)size);
        rt_free((uint8_t*)ptr);
        return next;
    }

    RtMemGuardSlot* guard_slot = rt_mem_guard_find(ptr);
    if (guard_slot != NULL) {
        old_size = guard_slot->size;
        void* next = rt_alloc(size);
        if (!next) return NULL;
        RT_PRESERVE_TRANSIENT_REALLOC(next);
        memcpy(next, ptr, old_size < (size_t)size ? old_size : (size_t)size);
        rt_free((uint8_t*)ptr);
        return next;
    }

    if (rt_mem_harden_enabled()) {
        rt_mem_harden_require_tracked((uint8_t*)ptr, "rt_realloc");
        uint8_t* base = (uint8_t*)ptr - RT_MEM_HARDEN_HEADER_BYTES;
        old_size = *(size_t*)base;
        void* next = rt_alloc(size);
        if (!next) return NULL;
        RT_PRESERVE_TRANSIENT_REALLOC(next);
        memcpy(next, ptr, old_size < (size_t)size ? old_size : (size_t)size);
        rt_free((uint8_t*)ptr);
        return next;
    }

    if (transient_tracked) {
        old_size = (size_t)transient_bytes;
        void* next = rt_alloc(size);
        if (!next) return NULL;
        RT_PRESERVE_TRANSIENT_REALLOC(next);
        memcpy(next, ptr, old_size < (size_t)size ? old_size : (size_t)size);
        rt_free((uint8_t*)ptr);
        return next;
    }

    void* next = rt_observed_realloc_v1(ptr, (size_t)size);
    if (next && persistent_tracked) {
        if ((uintptr_t)next != (uintptr_t)ptr) {
            rt_persistent_raw_unregister(ptr);
        }
        (void)rt_persistent_raw_register(next, (size_t)size);
        if ((size_t)size > persistent_old_size) {
            memset((uint8_t*)next + persistent_old_size, 0,
                   (size_t)size - persistent_old_size);
        }
    }
#undef RT_PRESERVE_TRANSIENT_REALLOC
    return next;
}

/* rt_free after the struct-registry entry is gone: the caller already passed
 * the owner-thread check and unregistered `ptr`. `harden_check` is 0 only
 * for rt_realloc_abandon_next, whose block is known to come from rt_alloc. */
static void rt_free_struct_unregistered_checked(uint8_t* ptr, int harden_check) {
    if (rt_mem_guard_is_slot(ptr)) {
        /* Guard slots are never transient-scope-owned and never enter the
         * harden quarantine -- guard_free_sampled already PROT_NONEs the
         * whole mapping, which is the stronger (page-fault) protection. */
        rt_persistent_raw_unregister(ptr);
        rt_transient_raw_erase(ptr);
        rt_mem_guard_free_sampled(ptr);
        return;
    }
    if (rt_mem_harden_enabled()) {
        if (harden_check) rt_mem_harden_require_tracked(ptr, "rt_free");
        rt_persistent_raw_unregister(ptr);
        rt_transient_raw_erase(ptr);
        uint8_t* base = ptr - RT_MEM_HARDEN_HEADER_BYTES;
        size_t size = *(size_t*)base;
        memset(ptr, RT_MEM_HARDEN_POISON_BYTE, size);
        rt_mem_quarantine_push(ptr, base, size);
        return;
    }
    rt_persistent_raw_unregister(ptr);
    rt_transient_raw_erase(ptr);
    free(ptr);
}

static void rt_free_struct_unregistered(uint8_t* ptr) {
    rt_free_struct_unregistered_checked(ptr, 1);
}

void rt_free(uint8_t* ptr) {
    if (!ptr) return;
    /* See rt_realloc: a rejected foreign free is a deliberate no-op, keeping
     * the allocation live for its scope owner instead of creating a stale TLS
     * registry entry and a later double free. */
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    if (!rt_transient_raw_owner_thread_allows()) return;
#endif
    rt_struct_alloc_unregister(ptr);
    rt_free_struct_unregistered(ptr);
}

/* rt_free of every non-null pointer in `ptrs`, with the struct-registry write
 * lock taken once for the whole batch. Each pointer is unregistered before
 * any of them is freed, so no freed address stays admitted by the registry.
 * Transient scope ends reclaim through this (runtime_native.c's owner too). */
void spl_free_batch_v1(uint8_t** ptrs, size_t count) {
    if (!ptrs || count == 0) return;
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    if (!rt_transient_raw_owner_thread_allows()) return;
#endif
    rt_struct_alloc_lock_acquire();
    for (size_t i = 0; i < count; i++) rt_struct_alloc_unregister_locked(ptrs[i]);
    rt_struct_alloc_lock_release();
    rt_persistent_raw_lock_acquire();
    if (rt_persistent_raw_cap != 0 && rt_persistent_raw_len != 0) {
        for (size_t i = 0; i < count; i++) rt_persistent_raw_unregister_locked(ptrs[i]);
    }
    rt_persistent_raw_lock_release();
    for (size_t i = 0; i < count; i++) {
        if (ptrs[i]) rt_free_struct_unregistered(ptrs[i]);
    }
}

int64_t rt_ptr_read_i64(int64_t addr, int64_t offset) {
    if (addr <= 0 || offset < 0) abort();
    int64_t value;
    memcpy(&value, (char*)(uintptr_t)addr + offset, sizeof(value));
    return value;
}

int64_t rt_ptr_read_u8(int64_t addr, int64_t offset) {
    if (addr <= 0 || offset < 0) abort();
    return (int64_t)*(uint8_t*)((char*)(uintptr_t)addr + offset);
}

int32_t rt_ptr_read_i32(int64_t addr, int64_t offset) {
    if (addr <= 0 || offset < 0) abort();
    int32_t value;
    memcpy(&value, (char*)(uintptr_t)addr + offset, sizeof(value));
    return value;
}

void rt_ptr_write_u8(int64_t addr, int64_t offset, int64_t value) {
    if (addr <= 0 || offset < 0) abort();
    *(uint8_t*)((char*)(uintptr_t)addr + offset) = (uint8_t)value;
}

void rt_ptr_write_i32(int64_t addr, int64_t offset, int32_t value) {
    if (addr <= 0 || offset < 0) abort();
    *(int32_t*)((char*)(uintptr_t)addr + offset) = value;
}

void rt_ptr_write_i16(int64_t addr, int64_t offset, int32_t value) {
    if (addr <= 0 || offset < 0) abort();
    int16_t narrowed = (int16_t)value;
    memcpy((char*)(uintptr_t)addr + offset, &narrowed, sizeof(narrowed));
}

void rt_ptr_write_i64(int64_t addr, int64_t offset, int64_t value) {
    if (addr <= 0 || offset < 0) abort();
    *(int64_t*)((char*)(uintptr_t)addr + offset) = value;
}

/* All-i64 bulk copy: memcpy(addr + offset, src, len).
 *
 * The Rust runtime shim `rt_ptr_write_bytes_raw_shim`
 * (src/compiler_rust/runtime/src/value/sffi/memory.rs) declares this symbol
 * extern and its comment asserted "the C runtime already exports
 * rt_ptr_write_bytes_raw" -- it did not, and the seed failed to LINK with
 * `rust-lld: error: undefined symbol: rt_ptr_write_bytes_raw`. Defined here,
 * next to the other rt_ptr_write_* primitives.
 * Returns the number of bytes written, 0 for a rejected descriptor. */
int64_t rt_ptr_write_bytes_raw(int64_t addr, int64_t offset, const uint8_t* src, int64_t len) {
    if (len == 0) return 0;
    if (addr <= 0 || (intptr_t)src <= 0 || offset < 0 || len < 0) abort();
    memcpy((char*)(uintptr_t)addr + offset, src, (size_t)len);
    return len;
}

int64_t spl_f64_to_bits(double value) {
    int64_t bits;
    memcpy(&bits, &value, sizeof(bits));
    return bits;
}

double spl_bits_to_f64(int64_t bits) {
    double value;
    memcpy(&value, &bits, sizeof(value));
    return value;
}

int32_t spl_i64_is_zero(int64_t value) {
    return value == 0 ? 1 : 0;
}

uint8_t* rt_memset(uint8_t* dst, int8_t val, int64_t n) {
    memset(dst, (unsigned char)val, (size_t)n);
    return dst;
}

uint8_t* rt_memcpy(uint8_t* dst, const uint8_t* src, int64_t n) {
    memcpy(dst, src, (size_t)n);
    return dst;
}

uint8_t* copy_mem(uint8_t* dst, const uint8_t* src, int64_t n) {
    return rt_memcpy(dst, src, n);
}

/*
 * Memory-profiling capability surface.
 * Mirrors src/compiler_rust/compiler/src/interpreter_extern/memory.rs.
 * Feature bits: bit0 = header-bytes counters, bit1 = hosted-alloc-metadata,
 * bit2 = real-memory-usage. The C runtime frees via libc directly (no hosted
 * metadata map) and implements none of the profiling counters here, so the
 * feature mask is 0; only the ABI version is shared.
 */
int64_t rt_mem_profile_abi_version(void) {
    return 1;
}

int64_t rt_mem_profile_features(void) {
    return 0;
}
