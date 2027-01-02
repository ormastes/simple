#include "runtime_alloc_observer.h"
#include "runtime_oom_private.h"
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
#include "runtime_object_scope_private.h"
#include "rt_ptrmap.h"
#include "rt_pointer_hash_private.h"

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

#if !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
/* A scope table holds only the blocks its scope frees. A block made while the
 * scope is paused, or promoted, is in the persistent registry alone: a second
 * entry here would go stale when another thread frees the block.
 *
 * The tables of all open scopes, so that a thread can find the scope that owns
 * a block it did not make itself.
 *
 * An entry is the right to free the block. It ends in one of three ways,
 * each under rt_transient_scopes_lock except the first:
 *   - the owner thread frees the block and erases the entry;
 *   - another thread takes the entry (free, resize, or promote: then the block
 *     is in the persistent registry before);
 *   - the scope ends: it withdraws its table, and frees what is still owned.
 * So the end of the scope and another thread never both free a block. A free
 * that comes after the end is a free of a dead pointer, as in one thread.
 *
 * Lock exception (owner: runtime memory): taken at scope begin and end, when a
 * table grows, and for a block this thread does not know while another scope
 * is open. Allocation and free in the owner thread do not take it; they store
 * into the published table with atomics. A lock and not a CAS alone, because
 * a reader must not meet a table that is freed by growth or by the end.
 * Order: this lock, then the persistent registry's. */
typedef struct RtTransientScope {
    RtTransientRawAlloc* allocs;
    size_t cap;
    struct RtTransientScope* next;
    struct RtTransientScope* prev;
} RtTransientScope;

static RtTransientScope* rt_transient_scopes = NULL;
static size_t rt_transient_scopes_open = 0;
/* Heap block, so that a thread that exits inside a scope leaves a valid list. */
static RT_MEMORY_THREAD_LOCAL RtTransientScope* rt_transient_scope_mine = NULL;
static RT_MEMORY_THREAD_LOCAL int rt_transient_scope_published = 0;

#if defined(_WIN32)
static SRWLOCK rt_transient_scopes_lock = SRWLOCK_INIT;
#else
static pthread_mutex_t rt_transient_scopes_lock = PTHREAD_MUTEX_INITIALIZER;
#endif

static void rt_transient_scopes_lock_acquire(void) {
#if defined(_WIN32)
    AcquireSRWLockExclusive(&rt_transient_scopes_lock);
#else
    pthread_mutex_lock(&rt_transient_scopes_lock);
#endif
}

static void rt_transient_scopes_lock_release(void) {
#if defined(_WIN32)
    ReleaseSRWLockExclusive(&rt_transient_scopes_lock);
#else
    pthread_mutex_unlock(&rt_transient_scopes_lock);
#endif
}

static int rt_transient_scope_publish(void) {
    RtTransientScope* mine = rt_transient_scope_mine;
    if (!mine) {
        mine = (RtTransientScope*)calloc(1, sizeof(*mine));
        if (!mine) return 0;
        rt_transient_scope_mine = mine;
    }
    mine->allocs = rt_transient_raw_allocs;
    mine->cap = rt_transient_raw_cap;
    mine->prev = NULL;
    rt_transient_scopes_lock_acquire();
    mine->next = rt_transient_scopes;
    if (mine->next) mine->next->prev = mine;
    rt_transient_scopes = mine;
    __atomic_fetch_add(&rt_transient_scopes_open, 1, __ATOMIC_RELAXED);
    rt_transient_scopes_lock_release();
    rt_transient_scope_published = 1;
    return 1;
}

/* From here on only this thread can reach the blocks its scope still owns. */
static void rt_transient_scope_withdraw(void) {
    RtTransientScope* mine = rt_transient_scope_mine;
    rt_transient_scopes_lock_acquire();
    if (mine->next) mine->next->prev = mine->prev;
    if (mine->prev) mine->prev->next = mine->next;
    else rt_transient_scopes = mine->next;
    __atomic_fetch_sub(&rt_transient_scopes_open, 1, __ATOMIC_RELAXED);
    rt_transient_scopes_lock_release();
    rt_transient_scope_published = 0;
}

/* Is a scope of another thread open? One load, for the common "no". */
static int rt_transient_scopes_elsewhere(void) {
    return __atomic_load_n(&rt_transient_scopes_open, __ATOMIC_RELAXED) >
        (size_t)rt_transient_scope_published;
}
#endif

void rt_free(uint8_t* ptr);
void spl_free_batch_v1(uint8_t** ptrs, size_t count);
static int rt_struct_alloc_lookup_size(void* ptr, size_t* bytes_out);
static int rt_persistent_raw_register(void* ptr, size_t bytes);
static int rt_persistent_raw_unregister(void* ptr);
static int rt_persistent_raw_lookup_size(void* ptr, size_t* bytes_out);
static int rt_persistent_raw_lookup_stored(void* ptr, size_t* bytes_out);

static size_t rt_transient_raw_hash(uintptr_t ptr) {
    return (size_t)rt_pointer_hash(ptr);
}

static int rt_transient_raw_insert(uintptr_t ptr, size_t bytes) {
    size_t mask = rt_transient_raw_cap - 1;
    size_t index = rt_transient_raw_hash(ptr) & mask;
    size_t first_tomb = SIZE_MAX;
    for (;;) {
        uintptr_t entry = __atomic_load_n(&rt_transient_raw_allocs[index].ptr, __ATOMIC_RELAXED);
        if (entry == 0) {
            size_t target = first_tomb == SIZE_MAX ? index : first_tomb;
            __atomic_store_n(&rt_transient_raw_allocs[target].bytes, bytes, __ATOMIC_RELAXED);
            __atomic_store_n(&rt_transient_raw_allocs[target].ptr, ptr, __ATOMIC_RELEASE);
            if (first_tomb != SIZE_MAX) rt_transient_raw_tombs--;
            rt_transient_raw_len++;
            return 1;
        }
        if (entry == RT_TRANSIENT_RAW_TOMBSTONE) {
            if (first_tomb == SIZE_MAX) first_tomb = index;
        } else if (entry == ptr) {
            __atomic_store_n(&rt_transient_raw_allocs[index].bytes, bytes, __ATOMIC_RELAXED);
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
#if !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    /* For the whole copy: another thread may take entries of the old table. */
    rt_transient_scopes_lock_acquire();
#endif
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
#if !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    rt_transient_scope_mine->allocs = fresh;
    rt_transient_scope_mine->cap = next_cap;
    rt_transient_scopes_lock_release();
#endif
    free(old);
    return 1;
}

static RtTransientRawAlloc* rt_transient_raw_find(
        RtTransientRawAlloc* allocs, size_t cap, uintptr_t ptr) {
    if (!ptr || cap == 0) return NULL;
    size_t mask = cap - 1;
    size_t index = rt_transient_raw_hash(ptr) & mask;
    for (;;) {
        uintptr_t entry = __atomic_load_n(&allocs[index].ptr, __ATOMIC_ACQUIRE);
        if (entry == 0) return NULL;
        if (entry == ptr) return &allocs[index];
        index = (index + 1) & mask;
    }
}

static RtTransientRawAlloc* rt_transient_raw_lookup(uintptr_t ptr) {
    return rt_transient_raw_find(rt_transient_raw_allocs, rt_transient_raw_cap, ptr);
}

#if !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
typedef enum {
    RT_SCOPE_LOOK,      /* only its size word */
    RT_SCOPE_TAKE,      /* the caller frees the block, not the scope */
    RT_SCOPE_PROMOTE    /* the block becomes persistent */
} RtScopeRequest;

/* Finds the open scope of another thread that owns `ptr` and does `request`.
 * 1 = done, 0 = no such scope. The caller holds rt_transient_scopes_lock. */
static int rt_transient_raw_elsewhere_locked(void* ptr, RtScopeRequest request, size_t* stored_out) {
    for (RtTransientScope* scope = rt_transient_scopes; scope; scope = scope->next) {
        if (scope == rt_transient_scope_mine) continue;
        RtTransientRawAlloc* entry = rt_transient_raw_find(scope->allocs, scope->cap, (uintptr_t)ptr);
        if (!entry) continue;
        const size_t stored = __atomic_load_n(&entry->bytes, __ATOMIC_RELAXED);
        if (stored_out) *stored_out = stored;
        if (request == RT_SCOPE_LOOK) return 1;
        if (request == RT_SCOPE_PROMOTE && !rt_persistent_raw_register(ptr, stored)) return 0;
        /* The owner thread counts this slot as used until it rehashes. */
        __atomic_store_n(&entry->ptr, RT_TRANSIENT_RAW_TOMBSTONE, __ATOMIC_RELAXED);
        return 1;
    }
    return 0;
}

static int rt_transient_raw_elsewhere(void* ptr, RtScopeRequest request, size_t* stored_out) {
    if (!rt_transient_scopes_elsewhere()) return 0;
    rt_transient_scopes_lock_acquire();
    const int done = rt_transient_raw_elsewhere_locked(ptr, request, stored_out);
    rt_transient_scopes_lock_release();
    return done;
}
#endif

/* Blocks its scope does not own are not entered in the hosted table. */
static int rt_transient_raw_register_state(void* ptr, size_t bytes, int owned) {
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    return rt_transient_raw_owner_register_state(
        ptr, (uint64_t)bytes, owned ? 1 : 0) != 0;
#else
    if (!ptr || !rt_transient_raw_active || !owned) return ptr != NULL;
    if ((rt_transient_raw_len + rt_transient_raw_tombs + 1) * 10
            >= rt_transient_raw_cap * 7 && !rt_transient_raw_grow()) {
        return 0;
    }
    return rt_transient_raw_insert((uintptr_t)ptr, bytes);
#endif
}

static int rt_transient_raw_register(void* ptr, size_t bytes) {
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    return rt_transient_raw_owner_register(ptr, (uint64_t)bytes) != 0;
#else
    return rt_transient_raw_register_state(ptr, bytes, !rt_transient_raw_paused);
#endif
}

/* 1 = this call removed an entry owned by the scope of this thread (always 0
 * when runtime_native.c owns the table). */
static int rt_transient_raw_erase(void* ptr) {
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    rt_transient_raw_owner_unregister(ptr);
    return 0;
#else
    RtTransientRawAlloc* entry = rt_transient_raw_lookup((uintptr_t)ptr);
    if (!entry) return 0;
    __atomic_store_n(&entry->ptr, RT_TRANSIENT_RAW_TOMBSTONE, __ATOMIC_RELAXED);
    rt_transient_raw_len--;
    rt_transient_raw_tombs++;
    return 1;
#endif
}

int32_t rt_transient_raw_scope_begin(void) {
    if (rt_transient_raw_active || rt_transient_raw_len != 0) return 0;
#if !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    if (!rt_transient_scope_publish()) return 0;
#endif
    rt_transient_raw_active = 1;
    rt_transient_raw_paused = 0;
    return 1;
}

int32_t rt_transient_raw_scope_pause(void) {
    if (!rt_transient_raw_active) return 0;
    rt_transient_raw_paused = 1;
    return 1;
}

/* Registry lookup shared by the walk entry points: the block's word array and
 * its size word as registered (byte size plus an optional pointer map). */
static int rt_transient_raw_block_stored(int64_t value, uintptr_t* block, size_t* stored_out) {
    if ((((uintptr_t)value) & (uintptr_t)7) > 1) return 0;
    uintptr_t ptr = ((uintptr_t)value) & ~(uintptr_t)7;
    if (ptr == 0) return 0;
    *block = ptr;
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    uint64_t bytes = 0;
    if (rt_transient_raw_owner_query((void*)ptr, &bytes, NULL)) {
        *stored_out = (size_t)bytes;
        return 1;
    }
#else
    RtTransientRawAlloc* entry = rt_transient_raw_lookup(ptr);
    if (entry) {
        *stored_out = entry->bytes;
        return 1;
    }
#endif
    /* A lowering owner or persistent raw container (e.g. SymbolTable.scopes[0]
     * / Scope(0), or a promoted Scope-1 block queried in Scope 2) lives outside
     * the current transient allocation table, yet its fields are roots through
     * which scope-owned arrays, dicts, and strings must be discovered. */
    if (rt_persistent_raw_lookup_stored((void*)ptr, stored_out)) return 1;
#if !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    /* Nor may a value lose what it holds in the open scope of another thread. */
    if (rt_transient_raw_elsewhere((void*)ptr, RT_SCOPE_LOOK, stored_out)) return 1;
#endif
    size_t struct_bytes = 0;
    if (!rt_struct_alloc_lookup_size((void*)ptr, &struct_bytes)) return 0;
    *stored_out = struct_bytes;
    return 1;
}

static RT_MEMORY_THREAD_LOCAL uint64_t rt_ptrmap_census_blocks = 0;
static RT_MEMORY_THREAD_LOCAL uint64_t rt_ptrmap_census_hits = 0;
#define RT_PTRMAP_CENSUS_LOG_LIMIT ((uint64_t)4096)

/* Census mode: report each declared-scalar word of a mapped block that
 * resolves to a live raw block.  Such a word is either an integer that
 * aliases a block start (the defect the map removes) or a real reference
 * kept in a scalar-typed field (which enforcement would stop following). */
static void rt_ptrmap_census_block(uintptr_t block, size_t stored) {
    uint64_t bits = rt_ptrmap_bits(stored);
    size_t words = rt_ptrmap_size(stored) / sizeof(uintptr_t);
    rt_ptrmap_census_blocks++;
    /* Progress line at 1, 2, 4, ... mapped blocks, so a run with no hit is
     * distinguishable from a run in which no mapped block reached the walk
     * (that one prints nothing at all). Counters are per thread. */
    if ((rt_ptrmap_census_blocks & (rt_ptrmap_census_blocks - 1)) == 0) {
        fprintf(stderr, "[ptrmap-census] summary mapped_blocks=%llu hits=%llu\n",
            (unsigned long long)rt_ptrmap_census_blocks,
            (unsigned long long)rt_ptrmap_census_hits);
    }
    for (size_t i = 0; i < words; i++) {
        if (rt_ptrmap_word_walked(bits, i)) continue;
        uintptr_t word = ((const uintptr_t*)block)[i];
        uintptr_t target = 0;
        size_t target_stored = 0;
        if (!rt_transient_raw_block_stored((int64_t)word, &target, &target_stored)) continue;
        rt_ptrmap_census_hits++;
        if (rt_ptrmap_census_hits > RT_PTRMAP_CENSUS_LOG_LIMIT) continue;
        fprintf(stderr,
            "[ptrmap-census] block=%p words=%zu map=0x%llx slot=%zu word=0x%llx "
            "target_words=%zu target_mapped=%d hits=%llu blocks=%llu\n",
            (void*)block, words, (unsigned long long)bits, i,
            (unsigned long long)word, rt_ptrmap_size(target_stored) / sizeof(uintptr_t),
            rt_ptrmap_is_mapped(target_stored),
            (unsigned long long)rt_ptrmap_census_hits,
            (unsigned long long)rt_ptrmap_census_blocks);
    }
}

/* Mapped blocks visited and scalar words that resolved to a live block, on
 * this thread, since the counters were last read with reset != 0. */
void spl_transient_ptrmap_census_v1(uint64_t* blocks, uint64_t* hits, int32_t reset) {
    if (blocks) *blocks = rt_ptrmap_census_blocks;
    if (hits) *hits = rt_ptrmap_census_hits;
    if (reset) {
        rt_ptrmap_census_blocks = 0;
        rt_ptrmap_census_hits = 0;
    }
}

/* Recorded pointer map of the block `value` names, whatever the mode:
 * RT_PTRMAP_ALL for an unmapped block or a word that is no registered block.
 * For a walker that runs its own census of non-raw (heap object) targets. */
uint64_t spl_transient_ptrmap_recorded_v1(int64_t value) {
    uintptr_t ptr = 0;
    size_t stored = 0;
    if (!rt_transient_raw_block_stored(value, &ptr, &stored)) return RT_PTRMAP_ALL;
    return rt_ptrmap_bits(stored);
}

/* Census hit found by the walker: declared-scalar word `slot` of mapped
 * `block` holds `word`, which is a live runtime heap object. */
void spl_transient_ptrmap_census_note_v1(
    uintptr_t block, uint64_t words, uint64_t map, uint64_t slot, uint64_t word) {
    rt_ptrmap_census_hits++;
    if (rt_ptrmap_census_hits > RT_PTRMAP_CENSUS_LOG_LIMIT) return;
    fprintf(stderr,
        "[ptrmap-census] block=%p words=%llu map=0x%llx slot=%llu word=0x%llx "
        "target=heap-object hits=%llu blocks=%llu\n",
        (void*)block, (unsigned long long)words, (unsigned long long)map,
        (unsigned long long)slot, (unsigned long long)word,
        (unsigned long long)rt_ptrmap_census_hits,
        (unsigned long long)rt_ptrmap_census_blocks);
}

/* Reads (mode < 0) or sets the SIMPLE_TRANSIENT_PTRMAP mode of this
 * translation unit; returns the mode in effect before the call. */
int32_t spl_transient_ptrmap_mode_v1(int32_t mode) {
    int32_t previous = (int32_t)rt_ptrmap_mode();
    if (mode >= RT_PTRMAP_MODE_OFF && mode <= RT_PTRMAP_MODE_CENSUS) {
        rt_ptrmap_mode_cache = mode;
    }
    return previous;
}

/* rt_transient_raw_words plus the block's pointer map: bit i of *ptrmap set =
 * word i is walked.  *ptrmap is RT_PTRMAP_ALL for an unmapped block and
 * whenever maps are not enforced (rt_ptrmap.h). */
int64_t spl_transient_raw_words_ptrmap_v1(
    int64_t value, const uintptr_t** words, uintptr_t* canonical_ptr,
    uint64_t* ptrmap) {
    uintptr_t ptr = 0;
    size_t stored = 0;
    if (!rt_transient_raw_block_stored(value, &ptr, &stored)) return -1;
    if (words) *words = (const uintptr_t*)ptr;
    if (canonical_ptr) *canonical_ptr = ptr;
    if (ptrmap) {
        *ptrmap = RT_PTRMAP_ALL;
        if (rt_ptrmap_is_mapped(stored)) {
            int mode = rt_ptrmap_mode();
            if (mode == RT_PTRMAP_MODE_ENFORCE) {
                *ptrmap = rt_ptrmap_bits(stored);
            } else if (mode == RT_PTRMAP_MODE_CENSUS) {
                rt_ptrmap_census_block(ptr, stored);
            }
        }
    }
    return (int64_t)(rt_ptrmap_size(stored) / sizeof(uintptr_t));
}

int64_t rt_transient_raw_words(
    int64_t value, const uintptr_t** words, uintptr_t* canonical_ptr) {
    return spl_transient_raw_words_ptrmap_v1(value, words, canonical_ptr, NULL);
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
        if (!rt_persistent_raw_register((void*)ptr, entry->bytes)) return 0;
        return rt_transient_raw_erase((void*)ptr);
    }
#endif
    /* Persistent raw and struct roots are already outside the transient
     * owner's reclaim set.  Promotion is intentionally a validated no-op. */
    size_t raw_bytes = 0;
    if (rt_persistent_raw_lookup_size((void*)ptr, &raw_bytes)) return 1;
#if !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    /* A struct without a raw entry belongs to a scope that is ending: it can
     * no longer be kept, and the caller must know. */
    return rt_transient_raw_elsewhere((void*)ptr, RT_SCOPE_PROMOTE, NULL);
#else
    size_t struct_bytes = 0;
    return rt_struct_alloc_lookup_size((void*)ptr, &struct_bytes) ? 1 : 0;
#endif
}

/* rt_transient_raw_promote for a whole graph: 1 = every block is kept, 0 = at
 * least one cannot be kept, and then none was changed. */
int32_t spl_transient_raw_promote_all_v1(const uintptr_t* ptrs, int64_t count) {
    int ok = 1;
#if !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    /* Only a block in another thread's scope can go away between look and
     * change, so without such a scope the first pass has nothing to find. */
    if (rt_transient_scopes_elsewhere()) {
        rt_transient_scopes_lock_acquire();
        for (int64_t i = 0; ok && i < count; i++) {
            size_t bytes = 0;
            void* ptr = (void*)(ptrs[i] & ~(uintptr_t)7);
            ok = rt_transient_raw_lookup((uintptr_t)ptr) != NULL ||
                rt_persistent_raw_lookup_size(ptr, &bytes) ||
                rt_transient_raw_elsewhere_locked(ptr, RT_SCOPE_LOOK, NULL);
        }
        for (int64_t i = 0; ok && i < count; i++) {
            void* ptr = (void*)(ptrs[i] & ~(uintptr_t)7);
            if (rt_transient_raw_lookup((uintptr_t)ptr)) continue;
            size_t bytes = 0;
            if (rt_persistent_raw_lookup_size(ptr, &bytes)) continue;
            ok = rt_transient_raw_elsewhere_locked(ptr, RT_SCOPE_PROMOTE, NULL);
        }
        rt_transient_scopes_lock_release();
    }
#endif
    for (int64_t i = 0; ok && i < count; i++) ok = rt_transient_raw_promote(ptrs[i]);
    return ok;
}

/* Entries an emptied table may keep between scopes (16 bytes each, 64 KiB). */
/* Owned allocations reclaimed per struct-registry lock acquisition. Bounds
 * both the stack buffer and how long other threads' registry reads wait. */
#define RT_TRANSIENT_RAW_RECLAIM_BATCH ((size_t)512)
#define RT_TRANSIENT_RAW_RETAIN_CAP ((size_t)1 << 12)

#if defined(SIMPLE_RUNTIME_MEMORY_TESTING)
size_t rt_transient_raw_capacity_for_testing(void) { return rt_transient_raw_cap; }
#endif

#if !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
static int rt_mem_harden_enabled(void);
#endif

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
    rt_transient_scope_withdraw();
    const size_t used = rt_transient_raw_len + rt_transient_raw_tombs;
    const int detach_table = used != 0 && !rt_mem_harden_enabled();
    RtTransientRawAlloc* old_allocs = rt_transient_raw_allocs;
    size_t old_cap = rt_transient_raw_cap;
    if (detach_table) {
        /* Skip redundant per-entry hash lookups and tombstone writes while
         * tearing down a table that is immediately cleared or freed. When
         * SIMPLE_MEM_HARDEN=1 is active, keep the table attached so
         * rt_mem_harden_require_tracked() still validates each entry. */
        rt_transient_raw_allocs = NULL;
        rt_transient_raw_cap = 0;
        rt_transient_raw_len = 0;
        rt_transient_raw_tombs = 0;
    }
    if (used != 0) {
        /* Reclaim through spl_free_batch_v1: the same per-pointer rt_free
         * work, but the struct-registry write lock is taken once per batch
         * instead of once per allocation (that lock pair was ~2/3 of this
         * loop on aarch64). Freeing a batch only tombstones entries already
         * walked; the table never resizes here. */
        uint8_t* batch[RT_TRANSIENT_RAW_RECLAIM_BATCH];
        size_t batched = 0;
        for (size_t i = 0; i < old_cap; i++) {
            RtTransientRawAlloc* entry = &old_allocs[i];
            if (entry->ptr == 0 || entry->ptr == RT_TRANSIENT_RAW_TOMBSTONE) continue;
            batch[batched++] = (uint8_t*)entry->ptr;
            if (batched == RT_TRANSIENT_RAW_RECLAIM_BATCH) {
                spl_free_batch_v1(batch, batched);
                batched = 0;
            }
        }
        if (batched != 0) spl_free_batch_v1(batch, batched);
    }
    /* Shrink check runs for empty scopes too: an empty successor of one huge
     * scope must release the oversized index without visiting its slots. */
    if (old_cap > RT_TRANSIENT_RAW_RETAIN_CAP &&
            used * 8 < old_cap) {
        free(old_allocs);
        rt_transient_raw_allocs = NULL;
        rt_transient_raw_cap = 0;
    } else if (used != 0) {
        memset(old_allocs, 0,
            old_cap * sizeof(RtTransientRawAlloc));
        rt_transient_raw_allocs = old_allocs;
        rt_transient_raw_cap = old_cap;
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
 *
 * A block evicted from the ring is really free()d, so the ring forgets it.
 * Eviction records the address in a larger freed-address history (addresses
 * only, no memory retained); a later free of an untracked pointer found there
 * is reported as a double free of a block that already left the ring
 * (todo 698). If malloc has since handed that address back out through
 * rt_alloc, the pointer is live again and its free is indistinguishable from
 * a legitimate one -- that reuse window is inherent to raw pointers.
 *
 * Threads, without a lock: a ring slot is one atomic word. Who exchanges a
 * block out of its slot owns it and is the only one to free it; everybody
 * else only compares the word and does not read the block. The size stays in
 * the hidden header, with a bit that the first free of the block sets.
 */

#define RT_MEM_HARDEN_POISON_BYTE 0xDE
#define RT_MEM_HARDEN_HEADER_BYTES (sizeof(size_t))
#define RT_MEM_QUARANTINE_SLOTS 64
/* Distinct from glibc's own double-free abort (SIGABRT, 134). */
#define RT_MEM_HARDEN_DOUBLE_FREE_EXIT 86

#define RT_MEM_HARDEN_FREED_BIT (~(SIZE_MAX >> 1))
/* Beside it when the end of a memory scope freed the block. */
#define RT_MEM_HARDEN_SCOPE_BIT (RT_MEM_HARDEN_FREED_BIT >> 1)
#define RT_MEM_HARDEN_SIZE_MASK (RT_MEM_HARDEN_SCOPE_BIT - 1)
/* Low bit of a ring slot: rt_mem_harden_check_native reads the block, and
 * releases it if a newer free takes the slot meanwhile. */
#define RT_MEM_QUARANTINE_CHECKED ((uintptr_t)1)

/* Pointers as seen by rt_free; 0 = empty slot. */
static uintptr_t rt_mem_quarantine[RT_MEM_QUARANTINE_SLOTS];
static size_t rt_mem_quarantine_write = 0;

/* Freed-address history for blocks evicted from the quarantine ring. Only
 * written on eviction and only read on an untracked-pointer miss, so HARDEN's
 * hot path is unchanged and the disabled path never touches it. */
#define RT_MEM_FREED_HISTORY_SLOTS 4096
typedef struct RtMemFreedHistory {
    uintptr_t user_ptr;
    size_t size;        /* with RT_MEM_HARDEN_SCOPE_BIT */
    size_t seq;         /* rt_mem_quarantine_write value when it was quarantined */
} RtMemFreedHistory;
static RtMemFreedHistory rt_mem_freed_history[RT_MEM_FREED_HISTORY_SLOTS];
static size_t rt_mem_freed_history_write = 0;

static int rt_mem_harden_enabled(void) {
    static int cached = -1;
    int enabled = __atomic_load_n(&cached, __ATOMIC_RELAXED);
    if (enabled < 0) {
        enabled = rt_env_flag_is("SIMPLE_MEM_HARDEN", '1');
        __atomic_store_n(&cached, enabled, __ATOMIC_RELAXED);
    }
    return enabled;
}

static size_t* rt_mem_harden_header(uintptr_t user_ptr) {
    return (size_t*)(user_ptr - RT_MEM_HARDEN_HEADER_BYTES);
}

/* The number of the free that filled ring slot `index`, when `write` frees
 * have been made: the newest one below `write` that maps to the slot. */
static size_t rt_mem_quarantine_seq(size_t index, size_t write) {
    return write - 1 - (write - 1 - index) % RT_MEM_QUARANTINE_SLOTS;
}

/* What a report adds for a block with this header word. */
static const char* rt_mem_harden_freed_by(size_t header) {
    return header & RT_MEM_HARDEN_SCOPE_BIT
        ? "; it was freed by the end of a memory scope; promote it before the end" : "";
}

/* A second free of a block still in the quarantine ring. Fail loudly: the
 * allocation and first-free sites are not tracked, so the address, size and
 * free distance are what the diagnostic can name. */
static void rt_mem_harden_double_free(uintptr_t user_ptr, size_t header, size_t distance) {
    fprintf(stderr,
            "SIMPLE_MEM_HARDEN: double free of block %p (size %zu bytes); "
            "first freed %zu free(s) ago and still quarantined "
            "(alloc/free sites not tracked)%s\n",
            (void*)user_ptr, header & RT_MEM_HARDEN_SIZE_MASK, distance, rt_mem_harden_freed_by(header));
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
    for (size_t i = 0; i < RT_MEM_QUARANTINE_SLOTS; i++) {
        uintptr_t held = __atomic_load_n(&rt_mem_quarantine[i], __ATOMIC_RELAXED);
        while ((held & ~RT_MEM_QUARANTINE_CHECKED) == (uintptr_t)ptr) {
            uintptr_t mine = (uintptr_t)ptr;
            if (__atomic_compare_exchange_n(&rt_mem_quarantine[i], &mine, 0, 0,
                                            __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) {
                size_t write = __atomic_load_n(&rt_mem_quarantine_write, __ATOMIC_RELAXED);
                rt_mem_harden_double_free(
                    (uintptr_t)ptr, *rt_mem_harden_header((uintptr_t)ptr),
                    write - rt_mem_quarantine_seq(i, write));
            }
            held = mine; /* being checked: wait for the end of it */
        }
    }
    if (rt_mem_raw_tracked(ptr)) return;
    /* Newest-first: the most recent eviction of this address is the one the
     * second free refers to. */
    const size_t evictions = __atomic_load_n(&rt_mem_freed_history_write, __ATOMIC_ACQUIRE);
    for (size_t n = 0; n < RT_MEM_FREED_HISTORY_SLOTS && n < evictions; n++) {
        const RtMemFreedHistory* h = &rt_mem_freed_history[
            (evictions - 1 - n) % RT_MEM_FREED_HISTORY_SLOTS];
        if (__atomic_load_n(&h->user_ptr, __ATOMIC_ACQUIRE) != (uintptr_t)ptr) continue;
        const size_t header = __atomic_load_n(&h->size, __ATOMIC_RELAXED);
        fprintf(stderr,
                "SIMPLE_MEM_HARDEN: double free of block %p (size %zu bytes) in %s; "
                "first freed %zu free(s) ago and already left the quarantine ring "
                "(alloc/free sites not tracked)%s\n",
                (void*)ptr, header & RT_MEM_HARDEN_SIZE_MASK, op,
                __atomic_load_n(&rt_mem_quarantine_write, __ATOMIC_RELAXED) -
                    __atomic_load_n(&h->seq, __ATOMIC_RELAXED),
                rt_mem_harden_freed_by(header));
        fflush(stderr);
        _Exit(RT_MEM_HARDEN_DOUBLE_FREE_EXIT);
    }
    fprintf(stderr,
            "SIMPLE_MEM_HARDEN: %s of untracked pointer %p (not a live rt_alloc "
            "block, not in the quarantine ring; alloc/free sites not tracked)\n",
            op, (void*)ptr);
    fflush(stderr);
    _Exit(RT_MEM_HARDEN_DOUBLE_FREE_EXIT);
}

/* Really frees a block that the caller took out of the ring. */
static void rt_mem_quarantine_evict(uintptr_t user_ptr, size_t seq) {
    size_t* header = rt_mem_harden_header(user_ptr);
    RtMemFreedHistory* h = &rt_mem_freed_history[
        __atomic_fetch_add(&rt_mem_freed_history_write, 1, __ATOMIC_ACQ_REL) % RT_MEM_FREED_HISTORY_SLOTS];
    __atomic_store_n(&h->size, *header, __ATOMIC_RELAXED);
    __atomic_store_n(&h->seq, seq, __ATOMIC_RELAXED);
    __atomic_store_n(&h->user_ptr, user_ptr, __ATOMIC_RELEASE);
    free(header);
}

/* FIFO by construction: slot index cycles 0..N-1 as writes happen, so the
 * occupant being replaced at index i is always the one inserted exactly
 * (a multiple of RT_MEM_QUARANTINE_SLOTS) writes ago -- the oldest entry
 * currently mapped to that bucket. */
static void rt_mem_quarantine_push(uint8_t* user_ptr) {
    size_t write = __atomic_fetch_add(&rt_mem_quarantine_write, 1, __ATOMIC_RELAXED);
    uintptr_t evicted = __atomic_exchange_n(
        &rt_mem_quarantine[write % RT_MEM_QUARANTINE_SLOTS], (uintptr_t)user_ptr, __ATOMIC_ACQ_REL);
    if (evicted != 0 && !(evicted & RT_MEM_QUARANTINE_CHECKED)) {
        rt_mem_quarantine_evict(evicted, write - RT_MEM_QUARANTINE_SLOTS);
    }
}

/* Scans the quarantine ring for blocks whose bytes are no longer all
 * 0xDE poison -- i.e. something wrote to memory after it was "freed".
 * Returns the number of tampered blocks (not tampered bytes). A block that
 * another thread checks at the same time is counted there. */
int64_t rt_mem_guard_stats(void) {
    return rt_mem_guard_stats_native();
}

int64_t rt_mem_harden_check_native(void) {
    int64_t tampered = 0;
    for (size_t i = 0; i < RT_MEM_QUARANTINE_SLOTS; i++) {
        uintptr_t held = __atomic_load_n(&rt_mem_quarantine[i], __ATOMIC_RELAXED);
        uintptr_t checked = held | RT_MEM_QUARANTINE_CHECKED;
        if (held == 0 || held == checked) continue;
        if (!__atomic_compare_exchange_n(&rt_mem_quarantine[i], &held, checked, 0,
                                         __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) continue;
        const uint8_t* bytes = (const uint8_t*)held;
        const size_t size = *rt_mem_harden_header(held) & RT_MEM_HARDEN_SIZE_MASK;
        for (size_t j = 0; j < size; j++) {
            if (bytes[j] != (uint8_t)RT_MEM_HARDEN_POISON_BYTE) {
                tampered++;
                break;
            }
        }
        if (!__atomic_compare_exchange_n(&rt_mem_quarantine[i], &checked, held, 0,
                                         __ATOMIC_RELEASE, __ATOMIC_RELAXED)) {
            size_t write = __atomic_load_n(&rt_mem_quarantine_write, __ATOMIC_RELAXED);
            rt_mem_quarantine_evict(held, rt_mem_quarantine_seq(i, write) - RT_MEM_QUARANTINE_SLOTS);
        }
    }
    return tampered;
}

/* `size` is the registry size word: a byte size, or rt_ptrmap_pack(size, map). */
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

/* rt_alloc with the registry size word chosen by the caller. */
static uint8_t* rt_alloc_registered(int64_t size, uint64_t ptrmap) {
    if (size < 0) rt_oom_panic_size("allocation", size, 1);
    if (size == 0) return NULL;
    const size_t stored = rt_ptrmap_pack((size_t)size, ptrmap);
    if (rt_mem_guard_should_sample((size_t)size)) {
        void* guarded = rt_mem_guard_alloc_sampled((size_t)size);
        if (guarded != NULL) {
            if (!rt_raw_register_alloc(guarded, stored)) rt_oom_panic("allocation registry", (uint64_t)size);
            return (uint8_t*)guarded;
        }
        /* mmap/mprotect failed (or the slot table is full) -- fall through
         * to the normal allocator below rather than returning NULL for a
         * sampling decision that isn't itself an OOM. */
    }
    if (rt_mem_harden_enabled()) {
        size_t total = (size_t)size + RT_MEM_HARDEN_HEADER_BYTES;
        uint8_t* base = (uint8_t*)rt_oom_calloc("allocation", 1, total);
        *(size_t*)base = (size_t)size;
        uint8_t* user = base + RT_MEM_HARDEN_HEADER_BYTES;
        if (!rt_raw_register_alloc(user, stored)) rt_oom_panic("allocation registry", (uint64_t)size);
        return user;
    }
    uint8_t* ptr = (uint8_t*)rt_oom_calloc("allocation", 1, (size_t)size);
    if (!rt_raw_register_alloc(ptr, stored)) rt_oom_panic("allocation registry", (uint64_t)size);
    return ptr;
}

uint8_t* rt_alloc(int64_t size) {
    return rt_alloc_registered(size, RT_PTRMAP_ALL);
}

/* rt_alloc for a block whose word layout is known to the code generator:
 * bit i of `ptrmap` set = word i may hold a reference, clear = word i is a
 * declared scalar that the promote/adopt walk must not follow (rt_ptrmap.h).
 * A block that cannot carry a map is allocated exactly like rt_alloc. */
uint8_t* rt_alloc_ptrmap(int64_t size, int64_t ptrmap) {
    return rt_alloc_registered(size, (uint64_t)ptrmap);
}

#define STRUCT_ALLOC_REGISTRY_HASH(ptr) rt_transient_raw_hash(ptr)
#define STRUCT_ALLOC_REGISTRY_TEST_EXPORTS 1
#if defined(SIMPLE_RUNTIME_MEMORY_TESTING)
#define STRUCT_ALLOC_REGISTRY_COUNT_WRITE_LOCKS 1
#endif
#include "struct_alloc_registry_impl.h"

#define STRUCT_TYPE_REGISTRY_HASH(ptr) rt_transient_raw_hash(ptr)
#include "struct_type_registry_impl.h"

#define PERSISTENT_RAW_REGISTRY_HASH(ptr) rt_transient_raw_hash(ptr)
#include "persistent_raw_registry_impl.h"

/* Seed bridge to the same release decision used by the native runtime. */
int64_t spl_object_release_ok_v1(int64_t token, int64_t live_scope_id) {
    return spl_object_release_allowed(token, live_scope_id);
}

/* Todo 1149: who reclaims the raw block at `ptr` (untagged): 1 = the live
 * transient scope (its end frees it), 0 = a registered block no scope owns,
 * -1 = not a raw block this allocator registered. The Rust runtime's
 * rt_object_unscoped (value/collections.rs) asks this right after an object
 * local is made, so the compiler's block-end release never frees a block a
 * scope end already freed (the C twin in runtime_native.c reads its own
 * owner table). */
int32_t spl_raw_block_scope_owner_v1(uintptr_t ptr) {
    if (ptr == 0) return -1;
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    int8_t owned = 0;
    if (rt_transient_raw_owner_query((void*)ptr, NULL, &owned)) return owned ? 1 : 0;
#else
    RtTransientRawAlloc* entry = rt_transient_raw_lookup(ptr);
    if (entry) return 1;
#endif
    size_t bytes = 0;
    return rt_persistent_raw_lookup_size((void*)ptr, &bytes) ? 0 : -1;
}

/* Size word (rt_ptrmap.h encoding) of a PERSISTENT raw block, for the rc
 * graph walk in runtime_native.c.  1 = registered, 0 = not a persistent raw
 * block (scope-owned transient raw blocks belong to their scope). */
int32_t spl_persistent_raw_stored_v1(uintptr_t ptr, uint64_t* stored_out) {
    size_t stored = 0;
    if (!rt_persistent_raw_lookup_stored((void*)ptr, &stored)) return 0;
    if (stored_out) *stored_out = (uint64_t)stored;
    return 1;
}

/* Drops a raw block from the persistent registry (rc release claims it under
 * the heap lifecycle lock, before spl_free_claimed_raw_v1 frees it outside).
 * 0 = this thread may not free owner blocks (rt_free no-ops): the block
 * stays registered and the caller must not free it. */
int32_t spl_persistent_raw_unregister_v1(uintptr_t ptr) {
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    if (!rt_transient_raw_owner_thread_allows()) return 0;
#endif
    rt_persistent_raw_unregister((void*)ptr);
    return 1;
}

uint8_t* rt_struct_alloc(int64_t size) {
    if (size == 0) return NULL;
    uint8_t* ptr = rt_alloc(size);
    if (!rt_struct_alloc_register(ptr, (size_t)size)) rt_oom_panic("object registry", (uint64_t)size);
    return ptr;
}

uint8_t* rt_struct_alloc_typed(int64_t size, int64_t type_id) {
    if (size <= 0) return NULL;
    size_t actual_bytes = spl_struct_unpack_size((uint64_t)size);
    if (actual_bytes == 0) return NULL;
    uint64_t layout = spl_struct_unpack_layout((uint64_t)size);
    uint8_t* ptr = rt_alloc((int64_t)actual_bytes);
    if (type_id != 0 && !rt_struct_type_register_ptr_full(ptr, (uint64_t)type_id, actual_bytes, layout)) {
        rt_oom_panic("object registry", (uint64_t)actual_bytes);
    }
    return ptr;
}

int8_t rt_struct_check_type(int64_t value, int64_t expected_type_id) {
    uint64_t expected_nominal = RT_BASIC_NOMINAL_ID((uint64_t)expected_type_id);
    if (expected_nominal == 0) return 0;
    if ((((uintptr_t)value) & (uintptr_t)7) != 1) return 0;
    uintptr_t ptr = ((uintptr_t)value) & ~(uintptr_t)7;
    if (ptr < 4096) return 0;
    uint64_t actual_flags = 0;
    if (!rt_struct_type_lookup_ptr((void*)ptr, &actual_flags)) return 0;
    return RT_BASIC_NOMINAL_ID(actual_flags) == expected_nominal ? 1 : 0;
}

/* The nominal runtime type id (56-bit) a typed allocation registered for `value`
 * (tag 1), or 0 when untyped/anonymous. Internal tag-5 queries return positive
 * byte size iff `ptr` was registered with RT_BASIC_KIND_STRUCT; tag-7 queries
 * return its packed field-kind layout descriptor (0 when unmapped/non-struct). */
int64_t rt_struct_type_id(int64_t value) {
    uintptr_t tag = ((uintptr_t)value) & (uintptr_t)7;
    uintptr_t ptr = ((uintptr_t)value) & ~(uintptr_t)7;
    if (ptr < 4096) return 0;
    if (tag == (uintptr_t)RT_STRUCT_VALUE_BYTES_QUERY_TAG) {
        size_t bytes = 0;
        if (!rt_struct_value_lookup_info((void*)ptr, &bytes, NULL)) return 0;
        return (int64_t)bytes;
    }
    if (tag == (uintptr_t)RT_STRUCT_VALUE_LAYOUT_QUERY_TAG) {
        uint64_t layout = 0;
        if (!rt_struct_value_lookup_info((void*)ptr, NULL, &layout)) return 0;
        return (int64_t)layout;
    }
    if (tag != 1) return 0;
    uint64_t flags = 0;
    if (!rt_struct_type_lookup_ptr((void*)ptr, &flags)) return 0;
    return (int64_t)RT_BASIC_NOMINAL_ID(flags);
}

/* Nominal id of the record block `value` points to, recording `type_id` when
 * the block has none yet; 0 when `value` cannot be a record. Internal to the
 * runtimes (never emitted by codegen): the C and the Rust
 * `rt_struct_register_any_renderer` both call it. */
int64_t spl_struct_type_ensure_nominal_v1(int64_t value, int64_t type_id) {
    uintptr_t raw = (uintptr_t)value;
    uintptr_t tag = raw & (uintptr_t)7;
    uintptr_t ptr = raw & ~(uintptr_t)7;
    if ((tag != 0 && tag != 1) || ptr < 4096) return 0;
    uint64_t nom_id = RT_BASIC_NOMINAL_ID((uint64_t)type_id);
    if (nom_id == 0) return 0;
    uint64_t existing_flags = 0;
    if (rt_struct_type_lookup_ptr((void*)ptr, &existing_flags)) {
        uint64_t existing_nom = RT_BASIC_NOMINAL_ID(existing_flags);
        if (existing_nom != 0) return (int64_t)existing_nom;
    }
    (void)rt_struct_type_register_ptr((void*)ptr, nom_id);
    return (int64_t)nom_id;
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

void* rt_realloc(void* ptr, int64_t size) {
    if (size < 0) rt_oom_panic_size("reallocation", size, 1);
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
    transient_bytes = (uint64_t)rt_ptrmap_size((size_t)transient_bytes);
#else
    {
        RtTransientRawAlloc* tracked = rt_transient_raw_lookup((uintptr_t)ptr);
        if (tracked) {
            transient_tracked = 1;
            transient_bytes = (uint64_t)rt_ptrmap_size(tracked->bytes);
            transient_owned = 1;
        }
    }
    size_t elsewhere_bytes = 0;
    const int elsewhere = !persistent_tracked && !transient_tracked &&
        rt_transient_raw_elsewhere(ptr, RT_SCOPE_LOOK, &elsewhere_bytes);
#endif
#define RT_PRESERVE_TRANSIENT_REALLOC(next_ptr) \
    do { \
        if (transient_tracked) { \
            rt_transient_raw_erase(next_ptr); \
            if (!rt_transient_raw_register_state( \
                    next_ptr, (size_t)size, transient_owned != 0)) { \
                rt_oom_panic("allocation registry", (uint64_t)size); \
            } \
            if (transient_owned) { \
                rt_persistent_raw_unregister(next_ptr); \
            } else if (!rt_persistent_raw_register(next_ptr, (size_t)size)) { \
                rt_oom_panic("allocation registry", (uint64_t)size); \
            } \
        } else if (persistent_tracked) { \
            if (!rt_transient_raw_promote((uintptr_t)(next_ptr)) || \
                    !rt_persistent_raw_register(next_ptr, (size_t)size)) { \
                rt_oom_panic("allocation registry", (uint64_t)size); \
            } \
        } \
    } while (0)
    if (rt_struct_alloc_lookup_size(ptr, &old_size)) {
        void* next = rt_struct_alloc(size);
        RT_PRESERVE_TRANSIENT_REALLOC(next);
        memcpy(next, ptr, old_size < (size_t)size ? old_size : (size_t)size);
        rt_free((uint8_t*)ptr);
        return next;
    }

    RtMemGuardSlot* guard_slot = rt_mem_guard_find(ptr);
    if (guard_slot != NULL) {
        old_size = guard_slot->size;
        void* next = rt_alloc(size);
        RT_PRESERVE_TRANSIENT_REALLOC(next);
        memcpy(next, ptr, old_size < (size_t)size ? old_size : (size_t)size);
        rt_free((uint8_t*)ptr);
        return next;
    }

#if !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    if (elsewhere) {
        /* A copy: rt_free takes the old block out of the scope that owns it. */
        old_size = rt_ptrmap_size(elsewhere_bytes);
        void* next = rt_alloc(size);
        memcpy(next, ptr, old_size < (size_t)size ? old_size : (size_t)size);
        rt_free((uint8_t*)ptr);
        return next;
    }
#endif

    if (rt_mem_harden_enabled()) {
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
        if (!persistent_tracked && !transient_tracked) {
            const int forgotten = spl_object_entry_forget_v1(ptr, 1);
            if (!forgotten) return NULL;
            if (forgotten == SPL_OBJECT_ENTRY_REMOVED) {
                /* No hidden header, and no size: let realloc move the bytes. */
                void* moved = rt_oom_realloc("reallocation", ptr, (size_t)size);
                void* next = rt_alloc(size);
                /* As without the mode: the scope end leaves it alone. */
                if (!rt_transient_raw_promote((uintptr_t)next)) rt_oom_panic("allocation registry", (uint64_t)size);
                memcpy(next, moved, (size_t)size);
                free(moved);
                return next;
            }
        }
#endif
        rt_mem_harden_require_tracked((uint8_t*)ptr, "rt_realloc");
        uint8_t* base = (uint8_t*)ptr - RT_MEM_HARDEN_HEADER_BYTES;
        old_size = *(size_t*)base;
        void* next = rt_alloc(size);
        RT_PRESERVE_TRANSIENT_REALLOC(next);
        memcpy(next, ptr, old_size < (size_t)size ? old_size : (size_t)size);
        rt_free((uint8_t*)ptr);
        return next;
    }

    if (transient_tracked) {
        old_size = (size_t)transient_bytes;
        void* next = rt_alloc(size);
        RT_PRESERVE_TRANSIENT_REALLOC(next);
        memcpy(next, ptr, old_size < (size_t)size ? old_size : (size_t)size);
        rt_free((uint8_t*)ptr);
        return next;
    }

#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    if (!persistent_tracked && !spl_object_entry_forget_v1(ptr, 1)) return NULL;
#endif
    /* First: once realloc gives the old address back, another thread may get
     * and register it. (rt_oom_realloc does not return on failure.) */
    if (persistent_tracked) rt_persistent_raw_unregister(ptr);
    void* next = rt_oom_realloc("reallocation", ptr, (size_t)size);
    if (persistent_tracked) {
        if (!rt_persistent_raw_register(next, (size_t)size)) rt_oom_panic("allocation registry", (uint64_t)size);
        if ((size_t)size > persistent_old_size) {
            memset((uint8_t*)next + persistent_old_size, 0,
                   (size_t)size - persistent_old_size);
        }
    }
#undef RT_PRESERVE_TRANSIENT_REALLOC
    return next;
}

/* What the caller of rt_free_struct_unregistered already knows. */
typedef enum {
    RT_FREE_ANY,        /* nothing */
    RT_FREE_BATCH,      /* the end of a scope (or of a JIT sandbox run): the blocks are its own to free */
    RT_FREE_CLAIMED     /* it took the raw-registry entry: a raw block */
} RtFreeOrigin;

/* rt_free after the struct-registry entry is gone: the caller already passed
 * the owner-thread check and unregistered `ptr`. */
static void rt_free_struct_unregistered(uint8_t* ptr, RtFreeOrigin origin) {
    const int guard_slot = rt_mem_guard_is_slot(ptr);
    if (!guard_slot && rt_mem_harden_enabled()) {
        int proven = origin == RT_FREE_CLAIMED;
#if !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
        if (origin == RT_FREE_ANY) proven = rt_transient_raw_elsewhere(ptr, RT_SCOPE_TAKE, NULL);
#endif
        if (!proven) rt_mem_harden_require_tracked(ptr, "rt_free");
        if (origin != RT_FREE_BATCH) rt_persistent_raw_unregister(ptr);
        rt_transient_raw_erase(ptr);
        size_t size = __atomic_fetch_or(
            rt_mem_harden_header((uintptr_t)ptr),
            RT_MEM_HARDEN_FREED_BIT | (origin == RT_FREE_BATCH ? RT_MEM_HARDEN_SCOPE_BIT : 0), __ATOMIC_ACQ_REL);
        if (size & RT_MEM_HARDEN_FREED_BIT) {
            rt_mem_harden_double_free((uintptr_t)ptr, size, 0);
        }
        memset(ptr, RT_MEM_HARDEN_POISON_BYTE, size);
        rt_mem_quarantine_push(ptr);
        return;
    }
    const int registered = origin == RT_FREE_BATCH ? 0 : rt_persistent_raw_unregister(ptr);
    const int owned = rt_transient_raw_erase(ptr);
#if !defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    /* Memory that no scope owns either did not come from rt_alloc: just free. */
    if (!registered && !owned && origin == RT_FREE_ANY) rt_transient_raw_elsewhere(ptr, RT_SCOPE_TAKE, NULL);
#else
    (void)registered;
    (void)owned;
#endif
    if (guard_slot) {
        /* Guard slots never enter the harden quarantine -- guard_free_sampled already PROT_NONEs the
         * whole mapping, which is the stronger (page-fault) protection. */
        rt_mem_guard_free_sampled(ptr);
        return;
    }
    free(ptr);
}

void rt_free(uint8_t* ptr) {
    if (!ptr) return;
    /* See rt_realloc: a rejected foreign free is a deliberate no-op, keeping
     * the allocation live for its scope owner instead of creating a stale TLS
     * registry entry and a later double free. */
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    if (!rt_transient_raw_owner_thread_allows()) return;
    const int forgotten = spl_object_entry_forget_v1(ptr, 0);
    if (!forgotten) return;
#endif
    rt_struct_alloc_unregister(ptr);
    rt_struct_type_unregister_ptr(ptr);
#if defined(SIMPLE_RUNTIME_MEMORY_OWNER)
    /* An object header does not come from rt_alloc, so it has no hidden header. */
    if (forgotten == SPL_OBJECT_ENTRY_REMOVED && rt_mem_harden_enabled() && !rt_mem_raw_tracked(ptr)) {
        free(ptr);
        return;
    }
#endif
    rt_free_struct_unregistered(ptr, RT_FREE_ANY);
}

/* rt_free of a raw block after spl_persistent_raw_unregister_v1. */
void spl_free_claimed_raw_v1(void* ptr) {
    rt_struct_alloc_unregister(ptr);
    rt_struct_type_unregister_ptr(ptr);
    rt_free_struct_unregistered((uint8_t*)ptr, RT_FREE_CLAIMED);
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
    rt_struct_alloc_unregister_batch(ptrs, count);
    rt_struct_type_unregister_batch(ptrs, count);
    rt_persistent_raw_unregister_batch(ptrs, count);
    for (size_t i = 0; i < count; i++) {
        if (ptrs[i]) rt_free_struct_unregistered(ptrs[i], RT_FREE_BATCH);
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
    double f;
    memcpy(&f, &bits, sizeof(int64_t));
    return f;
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
