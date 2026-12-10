/*
 * Simple Runtime — Memory Allocation Tracker Implementation
 *
 * Open-addressing hash table keyed by (void* ptr).
 * The hash table itself uses raw malloc/realloc (NOT tracked) to avoid recursion.
 */

#include "runtime_crt_file.h"
#include "runtime_memtrack.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ===== Global state ===== */

int g_memtrack_enabled = 0;

/* ===== Allocation listener ===== */

static spl_alloc_listener_fn g_listener_fn   = NULL;
static void*                 g_listener_data = NULL;

/* ===== Hash table entry ===== */

typedef struct {
    void*       ptr;        /* key — NULL means empty slot */
    int64_t     size;
    const char* tag;        /* static string, not owned */
    int64_t     alloc_id;
    int         occupied;   /* 1 = live, 0 = empty, -1 = tombstone */
} MemtrackEntry;

/* ===== Hash table ===== */

#define MEMTRACK_INIT_CAP  4096
#define MEMTRACK_LOAD_PCT  70   /* grow at 70% load */

static MemtrackEntry* g_entries   = NULL;
static int64_t        g_cap       = 0;
static int64_t        g_len       = 0;      /* live entries */
static int64_t        g_tombstone = 0;
static int64_t        g_alloc_id  = 0;      /* monotonic counter */
static int64_t        g_live_bytes = 0;
static int64_t        g_peak_bytes = 0;

static void memtrack_update_peak(void) {
    if (g_live_bytes > g_peak_bytes) g_peak_bytes = g_live_bytes;
}

/* ===== Hash function (pointer -> index) ===== */

static inline uint64_t ptr_hash(void* p) {
    uint64_t x = (uint64_t)(uintptr_t)p;
    /* Murmur-style mix */
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}

/* ===== Internal helpers ===== */

static void memtrack_ensure_init(void) {
    if (g_entries) return;
    g_cap = MEMTRACK_INIT_CAP;
    g_entries = (MemtrackEntry*)calloc((size_t)g_cap, sizeof(MemtrackEntry));
    g_len = 0;
    g_tombstone = 0;
}

static void memtrack_resize(int64_t new_cap) {
    MemtrackEntry* old = g_entries;
    int64_t old_cap = g_cap;

    g_entries = (MemtrackEntry*)calloc((size_t)new_cap, sizeof(MemtrackEntry));
    g_cap = new_cap;
    g_len = 0;
    g_tombstone = 0;

    for (int64_t i = 0; i < old_cap; i++) {
        if (old[i].occupied == 1) {
            /* Re-insert into new table */
            uint64_t h = ptr_hash(old[i].ptr);
            int64_t idx = (int64_t)(h & (uint64_t)(new_cap - 1));
            for (;;) {
                if (g_entries[idx].occupied <= 0) {
                    g_entries[idx].ptr      = old[i].ptr;
                    g_entries[idx].size     = old[i].size;
                    g_entries[idx].tag      = old[i].tag;
                    g_entries[idx].alloc_id = old[i].alloc_id;
                    g_entries[idx].occupied = 1;
                    g_len++;
                    break;
                }
                idx = (idx + 1) & (new_cap - 1);
            }
        }
    }
    free(old);
}

static MemtrackEntry* memtrack_find(void* ptr) {
    if (!g_entries || g_len == 0) return NULL;
    uint64_t h = ptr_hash(ptr);
    int64_t idx = (int64_t)(h & (uint64_t)(g_cap - 1));
    for (;;) {
        MemtrackEntry* e = &g_entries[idx];
        if (e->occupied == 0) return NULL;  /* empty = not found */
        if (e->occupied == 1 && e->ptr == ptr) return e;
        idx = (idx + 1) & (g_cap - 1);
    }
}

/* ===== Public API ===== */

void spl_memtrack_enable(void) {
    memtrack_ensure_init();
    g_memtrack_enabled = 1;
}

void spl_memtrack_disable(void) {
    g_memtrack_enabled = 0;
}

int spl_memtrack_is_enabled(void) {
    return g_memtrack_enabled;
}

void spl_memtrack_record(void* ptr, int64_t size, const char* tag) {
    if (!ptr) return;
    memtrack_ensure_init();

    /* Grow if needed */
    if ((g_len + g_tombstone + 1) * 100 > g_cap * MEMTRACK_LOAD_PCT) {
        /* Tombstones are not live data: purge them at the current capacity
         * unless the live set itself needs the room. */
        if ((g_len + 1) * 100 * 2 > g_cap * MEMTRACK_LOAD_PCT) {
            memtrack_resize(g_cap * 2);
        } else {
            memtrack_resize(g_cap);
        }
    }

    uint64_t h = ptr_hash(ptr);
    int64_t idx = (int64_t)(h & (uint64_t)(g_cap - 1));
    for (;;) {
        MemtrackEntry* e = &g_entries[idx];
        if (e->occupied <= 0) {
            /* Empty or tombstone — insert */
            if (e->occupied == -1) g_tombstone--;
            e->ptr      = ptr;
            e->size     = size;
            e->tag      = tag;
            e->alloc_id = ++g_alloc_id;
            e->occupied = 1;
            g_len++;
            g_live_bytes += size;
            memtrack_update_peak();
            /* Notify listener */
            if (g_listener_fn) {
                SplAllocEvent ev;
                ev.kind     = SPL_ALLOC_MALLOC;
                ev.ptr      = ptr;
                ev.old_ptr  = NULL;
                ev.size     = size;
                ev.tag      = tag;
                ev.alloc_id = e->alloc_id;
                g_listener_fn(&ev, g_listener_data);
            }
            return;
        }
        if (e->ptr == ptr) {
            /* Same address reused (shouldn't normally happen without unrecord) */
            g_live_bytes -= e->size;
            e->size     = size;
            e->tag      = tag;
            e->alloc_id = ++g_alloc_id;
            g_live_bytes += size;
            memtrack_update_peak();
            /* Notify listener */
            if (g_listener_fn) {
                SplAllocEvent ev;
                ev.kind     = SPL_ALLOC_REALLOC;
                ev.ptr      = ptr;
                ev.old_ptr  = ptr;
                ev.size     = size;
                ev.tag      = tag;
                ev.alloc_id = e->alloc_id;
                g_listener_fn(&ev, g_listener_data);
            }
            return;
        }
        idx = (idx + 1) & (g_cap - 1);
    }
}

void spl_memtrack_unrecord(void* ptr) {
    if (!ptr) return;
    MemtrackEntry* e = memtrack_find(ptr);
    if (!e) return;
    /* Notify listener before removing */
    if (g_listener_fn) {
        SplAllocEvent ev;
        ev.kind     = SPL_ALLOC_FREE;
        ev.ptr      = NULL;
        ev.old_ptr  = ptr;
        ev.size     = 0;
        ev.tag      = e->tag;
        ev.alloc_id = e->alloc_id;
        g_listener_fn(&ev, g_listener_data);
    }
    e->ptr      = NULL;
    g_live_bytes -= e->size;
    e->occupied = -1;  /* tombstone */
    g_len--;
    g_tombstone++;
}

int64_t spl_memtrack_snapshot(void) {
    return g_alloc_id;
}

void spl_memtrack_dump_since(int64_t snapshot_id, const char* out_path) {
    if (!out_path) return;
#if defined(_WIN32)
    FILE* f = rt_crt_fopen(out_path, "wb"); /* explicit binary; "w" text-translates LF->CRLF */
#else
    FILE* f = rt_crt_fopen(out_path, "w");
#endif
    if (!f) return;

    if (g_entries) {
        for (int64_t i = 0; i < g_cap; i++) {
            MemtrackEntry* e = &g_entries[i];
            if (e->occupied == 1 && e->alloc_id > snapshot_id) {
                fprintf(f, "%lld %lld %s\n",
                        (long long)e->alloc_id,
                        (long long)e->size,
                        e->tag ? e->tag : "unknown");
            }
        }
    }

    fclose(f);
}

int64_t spl_memtrack_live_count(void) {
    return g_len;
}

int64_t spl_memtrack_live_bytes(void) {
    return g_live_bytes;
}

/* ABI compatibility for callers that request the hosted heap-counter names.
 * In core-C these are only opt-in/manual SPL memtrack totals. runtime_native.c
 * RuntimeValue allocations use raw allocation paths and are not covered.
 * These values must not classify production heap growth.
 *
 * WEAK on purpose (2026-08-16): the Rust runtime (`value/heap.rs`) defines
 * the same two symbols, strongly, with real allocator-registered accounting.
 * When this file is whole-archived into the mixed Rust+C cdylib
 * (`libsimple_runtime.so`), two strong definitions are a hard lld
 * duplicate-symbol error — first observed the moment `runtime-tls` forced
 * that cdylib to relink, having sat latent because the seed guard only
 * `cargo check`s (which never links). Weak here means: standalone C builds
 * keep these fallbacks; any link that also carries the Rust runtime gets the
 * Rust accounting, which is the correct precedence.
 *
 * MSVC has no weak attribute. This comment used to claim that was harmless
 * because "Windows builds do not whole-archive this file into the Rust
 * cdylib" -- that assumption was measured FALSE on 2026-08-30: the
 * x86_64-pc-windows-msvc seed link failed with
 *   runtime_sffi_c.lib(runtime_memtrack.o) : error LNK2005:
 *   rt_heap_live_bytes already defined in simple_runtime...rcgu.o
 * So on MSVC the build passes SIMPLE_RUNTIME_RUST_PROVIDES_HEAP_COUNTERS and
 * the fallbacks are omitted entirely, which is what "weak" would have bought.
 * Standalone C builds define nothing and keep the fallbacks, as before. */
#if defined(SIMPLE_RUNTIME_RUST_PROVIDES_HEAP_COUNTERS)
/* Rust's value::heap owns these; defining them here would be a duplicate. */
#elif (defined(__GNUC__) || defined(__clang__)) && !defined(_WIN32)
__attribute__((weak)) int64_t rt_heap_live_bytes(void) {
    return g_live_bytes;
}

__attribute__((weak)) int64_t rt_heap_peak_bytes(void) {
    return g_peak_bytes;
}
#else
/* MSVC (no weak attribute) and Windows-GNUC both land here. On MinGW a
 * GNU-style weak definition becomes a `.weak.NAME.ref` COFF alias that
 * ld.exe drops under --gc-sections, leaving rt_heap_*_bytes undefined at
 * link (measured 2026-08-31 on the hosted mingw link) — so Windows takes
 * the strong definition; the Rust-provider case is already excluded by
 * SIMPLE_RUNTIME_RUST_PROVIDES_HEAP_COUNTERS above. */
int64_t rt_heap_live_bytes(void) {
    return g_live_bytes;
}

int64_t rt_heap_peak_bytes(void) {
    return g_peak_bytes;
}
#endif

void spl_memtrack_reset(void) {
    if (g_entries) {
        free(g_entries);
        g_entries = NULL;
    }
    g_cap       = 0;
    g_len       = 0;
    g_tombstone = 0;
    g_alloc_id  = 0;
    g_live_bytes = 0;
    g_peak_bytes = 0;
}

int64_t spl_memtrack_count_since(int64_t snapshot_id) {
    int64_t count = 0;
    if (g_entries) {
        for (int64_t i = 0; i < g_cap; i++) {
            if (g_entries[i].occupied == 1 && g_entries[i].alloc_id > snapshot_id) {
                count++;
            }
        }
    }
    return count;
}

int64_t spl_memtrack_bytes_since(int64_t snapshot_id) {
    int64_t total = 0;
    if (g_entries) {
        for (int64_t i = 0; i < g_cap; i++) {
            if (g_entries[i].occupied == 1 && g_entries[i].alloc_id > snapshot_id) {
                total += g_entries[i].size;
            }
        }
    }
    return total;
}

/* ===== Allocation Listener ===== */

void spl_memtrack_set_listener(spl_alloc_listener_fn fn, void* user_data) {
    g_listener_fn   = fn;
    g_listener_data = user_data;
}

void spl_memtrack_clear_listener(void) {
    g_listener_fn   = NULL;
    g_listener_data = NULL;
}
