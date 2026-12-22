#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

/*
 * Simple Runtime Threading Library - Implementation
 *
 * Cross-platform threading primitives.
 * Supports pthread (Linux/macOS) and Windows threads.
 */

#include "runtime_thread.h"
#include "xray/xray_startup_owned_threads_v1.h"
#include "runtime_memtrack.h"
#include "runtime_value.h"
#include "rt_native_code_probe_private.h"

#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#if !defined(_WIN32) && !defined(_WIN64)
    #include <dlfcn.h>
#endif
#if defined(__linux__) || defined(__FreeBSD__) || defined(__NetBSD__) || defined(__OpenBSD__)
    #include <link.h>
    #define SPL_THREAD_HAVE_PHDR_ITERATE 1
#endif

/* ================================================================
 * Platform Detection
 * ================================================================ */

#if defined(_WIN32) || defined(_WIN64)
    #if !defined(_WIN32_WINNT) || _WIN32_WINNT < 0x0600
        #undef _WIN32_WINNT
        #define _WIN32_WINNT 0x0600
    #endif
    #define SPL_THREAD_WINDOWS
    #include <windows.h>
    #include <process.h>
#else
    #define SPL_THREAD_PTHREAD
    #include <pthread.h>
    #include <sched.h>
    #include <unistd.h>
    #include <time.h>
    #include <errno.h>
    #include <limits.h>
    #if defined(__linux__)
        #include <fcntl.h>
        #include <sys/syscall.h>
        #include <linux/futex.h>
    #endif
    #if defined(__APPLE__) || defined(__MACH__)
        #include <sys/sysctl.h>
    #endif
    #if defined(__APPLE__)
        #include <mach/mach.h>
        #include <mach/mach_vm.h>
    #endif
#endif

/* XRay thread-context integration is opt-in for the source-built Linux GNU
 * core-C runtime_thread object only. The adapter symbols are linked only by
 * that XRay-enabled path; ordinary, Windows and nativeAll builds retain no
 * dependency on them. */
#if defined(SIMPLE_XRAY_CONTEXT_HOOKS_V1)
#if !defined(__linux__) || !(defined(__GNUC__) || defined(__clang__)) || \
        defined(_WIN32) || defined(_WIN64)
#error "SIMPLE_XRAY_CONTEXT_HOOKS_V1 is supported only by Linux GNU C runtime_thread builds"
#endif
extern int64_t simple_xray_thread_attach_v1(void);
extern int64_t simple_xray_thread_task_root_v1(void);
extern void simple_xray_thread_detach_v1(void);

typedef struct {
    int attached;
} RtXrayThreadAttachmentV1;

static void rt_xray_thread_attachment_cleanup_v1(void *raw) {
    RtXrayThreadAttachmentV1 *attachment = (RtXrayThreadAttachmentV1 *)raw;
    if (attachment && attachment->attached) {
        simple_xray_thread_detach_v1();
        attachment->attached = 0;
    }
}

static int64_t rt_xray_thread_task_root_v1(void) {
    /* This is a cold scheduler boundary, not a traced callback. The provider
     * is idempotent within a session and migrates stale per-thread TLS only at
     * this controlled root. */
    return simple_xray_thread_task_root_v1();
}

typedef struct {
    void *(*entry_point)(void *);
    void *argument;
    RtXrayThreadAttachmentV1 attachment;
} RtXrayThreadLaunchV1;

static void rt_xray_thread_launch_cleanup_v1(void *raw) {
    RtXrayThreadLaunchV1 *launch = (RtXrayThreadLaunchV1 *)raw;
    if (!launch) return;
    rt_xray_thread_attachment_cleanup_v1(&launch->attachment);
    SPL_FREE(launch);
}

static void *rt_xray_thread_entry_v1(void *raw) {
    RtXrayThreadLaunchV1 *launch = (RtXrayThreadLaunchV1 *)raw;
    void *result = NULL;
    launch->attachment.attached = simple_xray_thread_attach_v1() == 1;
    pthread_cleanup_push(rt_xray_thread_launch_cleanup_v1, launch);
    if (rt_xray_thread_task_root_v1() == 1)
        launch->attachment.attached = 1;
    result = launch->entry_point(launch->argument);
    pthread_cleanup_pop(1);
    return result;
}
#endif

/* ================================================================
 * Internal Handle Storage
 * ================================================================ */

#define MAX_HANDLES 4096

typedef enum {
    HANDLE_FREE = 0,
    HANDLE_RESERVED,
    HANDLE_THREAD,
    HANDLE_MUTEX,
    HANDLE_CONDVAR,
    HANDLE_POOL_TASK
} HandleType;

typedef struct {
    HandleType type;
    void* ptr;
} HandleEntry;

static HandleEntry g_handles[MAX_HANDLES];

/* Freelist stack for O(1) handle alloc/free */
static int64_t g_freelist[MAX_HANDLES];
static int64_t g_freelist_top = -1;  /* -1 means empty (not yet initialized) */
static int g_freelist_initialized = 0;

static void rt_pool_mark_worker_blocked(void);
static void rt_pool_mark_worker_unblocked(void);

/* Read-write lock: allows concurrent get_handle reads */
#ifdef SPL_THREAD_PTHREAD
static pthread_rwlock_t g_handle_rwlock = PTHREAD_RWLOCK_INITIALIZER;
#define HANDLE_RDLOCK()   pthread_rwlock_rdlock(&g_handle_rwlock)
#define HANDLE_RDUNLOCK() pthread_rwlock_unlock(&g_handle_rwlock)
#define HANDLE_WRLOCK()   pthread_rwlock_wrlock(&g_handle_rwlock)
#define HANDLE_WRUNLOCK() pthread_rwlock_unlock(&g_handle_rwlock)
#else
static SRWLOCK g_handle_srwlock = SRWLOCK_INIT;
#define HANDLE_RDLOCK()   AcquireSRWLockShared(&g_handle_srwlock)
#define HANDLE_RDUNLOCK() ReleaseSRWLockShared(&g_handle_srwlock)
#define HANDLE_WRLOCK()   AcquireSRWLockExclusive(&g_handle_srwlock)
#define HANDLE_WRUNLOCK() ReleaseSRWLockExclusive(&g_handle_srwlock)
#endif

static void init_freelist(void) {
    if (!g_freelist_initialized) {
        /* Push all free slots onto the freelist (skip index 0 = invalid) */
        g_freelist_top = -1;
        for (int64_t i = MAX_HANDLES - 1; i >= 1; i--) {
            g_freelist[++g_freelist_top] = i;
        }
        g_freelist_initialized = 1;
    }
}

/* Public initialization function - called at startup */
void spl_thread_init(void) {
    /* Initialize handle array to zeros */
    for (int i = 0; i < MAX_HANDLES; i++) {
        g_handles[i].type = HANDLE_FREE;
        g_handles[i].ptr = NULL;
    }
    /* Initialize the freelist for O(1) handle allocation */
    init_freelist();
}

static int64_t reserve_handle(void) {
    HANDLE_WRLOCK();
    init_freelist();

    int64_t handle = 0;
    if (g_freelist_top >= 0) {
        handle = g_freelist[g_freelist_top--];
        g_handles[handle].type = HANDLE_RESERVED;
        g_handles[handle].ptr = NULL;
    }

    HANDLE_WRUNLOCK();

    return handle;
}

static void publish_handle(int64_t handle, HandleType type, void* ptr) {
    if (handle <= 0 || handle >= MAX_HANDLES) {
        return;
    }

    HANDLE_WRLOCK();

    if (g_handles[handle].type == HANDLE_RESERVED) {
        g_handles[handle].type = type;
        g_handles[handle].ptr = ptr;
    }

    HANDLE_WRUNLOCK();
}

static void cancel_reserved_handle(int64_t handle) {
    if (handle <= 0 || handle >= MAX_HANDLES) {
        return;
    }

    HANDLE_WRLOCK();

    if (g_handles[handle].type == HANDLE_RESERVED) {
        g_handles[handle].type = HANDLE_FREE;
        g_handles[handle].ptr = NULL;
        g_freelist[++g_freelist_top] = handle;
    }

    HANDLE_WRUNLOCK();
}

static int64_t alloc_handle(HandleType type, void* ptr) {
    HANDLE_WRLOCK();
    init_freelist();

    int64_t handle = 0;
    if (g_freelist_top >= 0) {
        handle = g_freelist[g_freelist_top--];
        g_handles[handle].type = type;
        g_handles[handle].ptr = ptr;
    }

    HANDLE_WRUNLOCK();

    return handle;
}

static void* get_handle(int64_t handle, HandleType expected_type) {
    if (handle <= 0 || handle >= MAX_HANDLES) {
        return NULL;
    }

    HANDLE_RDLOCK();

    void* ptr = NULL;
    if (g_handles[handle].type == expected_type) {
        ptr = g_handles[handle].ptr;
    }

    HANDLE_RDUNLOCK();

    return ptr;
}

static void free_handle(int64_t handle) {
    if (handle <= 0 || handle >= MAX_HANDLES) {
        return;
    }

    HANDLE_WRLOCK();

    if (g_handles[handle].type != HANDLE_FREE) {
        g_handles[handle].type = HANDLE_FREE;
        g_handles[handle].ptr = NULL;
        g_freelist[++g_freelist_top] = handle;
    }

    HANDLE_WRUNLOCK();
}

/* Scalar TLS has a raw i64 ABI, distinct from the tagged RuntimeValue TLS.
 * Each live handle owns one OS TLS/FLS key. 64-bit targets keep values in the
 * slot itself without heap allocation; 32-bit targets (and SCALAR_TLS_FORCE_BOXED)
 * keep a per-thread heap cell freed automatically on thread/fiber exit or key
 * destruction. Public handles combine a monotonically increasing serial with a
 * reusable table slot: stale handles never address a recycled OS key, and table
 * memory tracks peak live slots. The table lock stays held across OS key
 * access, so free cannot race it. */
#define SCALAR_TLS_SLOT_BITS 20
#define SCALAR_TLS_SLOT_COUNT (UINT64_C(1) << SCALAR_TLS_SLOT_BITS)
#define SCALAR_TLS_SLOT_MASK (SCALAR_TLS_SLOT_COUNT - 1)
#ifdef SPL_THREAD_PTHREAD
typedef pthread_key_t ScalarTlsOsKey;
#else
typedef DWORD ScalarTlsOsKey;
#endif

typedef enum {
    SCALAR_TLS_OWNER_NONE = 0,
    SCALAR_TLS_OWNER_I64  = 1,
    SCALAR_TLS_OWNER_VAL  = 2
} ScalarTlsKeyOwner;

typedef struct {
    ScalarTlsOsKey primary_key;
    ScalarTlsOsKey extra_key;
    int64_t handle;
    size_t next_free;
    bool active;
    bool has_extra_key;
    uint8_t primary_owner;
} ScalarTlsEntry;

#define RT_TLS_VALUE_NIL ((int64_t)RT_NIL)
_Static_assert(RT_TLS_VALUE_NIL == 0x3, "RT_NIL tag mismatch in scalar TLS");

static ScalarTlsEntry* g_scalar_tls_entries = NULL;
static size_t g_scalar_tls_capacity = 0;
static size_t g_scalar_tls_used = 0;
static size_t g_scalar_tls_free_head = SIZE_MAX;
static uint64_t g_scalar_tls_serial = 0;
#ifdef SPL_THREAD_PTHREAD
static pthread_rwlock_t g_scalar_tls_lock = PTHREAD_RWLOCK_INITIALIZER;
#define SCALAR_TLS_RDLOCK() pthread_rwlock_rdlock(&g_scalar_tls_lock)
#define SCALAR_TLS_RDUNLOCK() pthread_rwlock_unlock(&g_scalar_tls_lock)
#define SCALAR_TLS_WRLOCK() pthread_rwlock_wrlock(&g_scalar_tls_lock)
#define SCALAR_TLS_WRUNLOCK() pthread_rwlock_unlock(&g_scalar_tls_lock)
#else
static SRWLOCK g_scalar_tls_lock = SRWLOCK_INIT;
#define SCALAR_TLS_RDLOCK() AcquireSRWLockShared(&g_scalar_tls_lock)
#define SCALAR_TLS_RDUNLOCK() ReleaseSRWLockShared(&g_scalar_tls_lock)
#define SCALAR_TLS_WRLOCK() AcquireSRWLockExclusive(&g_scalar_tls_lock)
#define SCALAR_TLS_WRUNLOCK() ReleaseSRWLockExclusive(&g_scalar_tls_lock)
#endif

/* The hosted runtime stores i64 scalar values in TLS/FLS. 64-bit targets keep
 * the bits in the pointer-sized slot; 32-bit targets (i686 Windows, armv7)
 * keep a per-thread heap cell, allocated on first set and freed on thread exit
 * or rt_thread_local_free. On Win32, FLS invokes the callback on thread/fiber
 * exit and inside FlsFree() for every live non-NULL slot. */
#ifdef SCALAR_TLS_FORCE_BOXED
#define SCALAR_TLS_INLINE 0
#else
#define SCALAR_TLS_INLINE (sizeof(uintptr_t) >= sizeof(int64_t))
#endif

#ifndef SCALAR_TLS_CELL_ALLOC
#define SCALAR_TLS_CELL_ALLOC() ((int64_t*)malloc(sizeof(int64_t)))
#endif
#ifndef SCALAR_TLS_CELL_FREE
#define SCALAR_TLS_CELL_FREE(p) free(p)
#endif

#ifdef SIMPLE_SCALAR_TLS_SELFCHECK
#ifdef SPL_THREAD_PTHREAD
typedef long ScalarTlsCounter;
static void scalar_tls_counter_inc(ScalarTlsCounter* c) { __atomic_add_fetch(c, 1, __ATOMIC_SEQ_CST); }
static void scalar_tls_counter_dec(ScalarTlsCounter* c) { __atomic_sub_fetch(c, 1, __ATOMIC_SEQ_CST); }
static int64_t scalar_tls_counter_load(ScalarTlsCounter* c) { return (int64_t)__atomic_load_n(c, __ATOMIC_SEQ_CST); }
static void scalar_tls_counter_zero(ScalarTlsCounter* c) { __atomic_store_n(c, 0, __ATOMIC_SEQ_CST); }
#else
typedef volatile LONG ScalarTlsCounter;
static void scalar_tls_counter_inc(ScalarTlsCounter* c) { InterlockedIncrement(c); }
static void scalar_tls_counter_dec(ScalarTlsCounter* c) { InterlockedDecrement(c); }
static int64_t scalar_tls_counter_load(ScalarTlsCounter* c) { return (int64_t)InterlockedExchangeAdd(c, 0); }
static void scalar_tls_counter_zero(ScalarTlsCounter* c) { InterlockedExchange(c, 0); }
#endif

static ScalarTlsCounter g_scalar_tls_selfcheck_allocs = 0;
static ScalarTlsCounter g_scalar_tls_selfcheck_frees = 0;
static ScalarTlsCounter g_scalar_tls_selfcheck_live = 0;

static int64_t* scalar_tls_cell_alloc(void) {
    int64_t* cell = SCALAR_TLS_CELL_ALLOC();
    if (cell) {
        scalar_tls_counter_inc(&g_scalar_tls_selfcheck_allocs);
        scalar_tls_counter_inc(&g_scalar_tls_selfcheck_live);
    }
    return cell;
}

static void scalar_tls_cell_free(void* cell) {
    if (!cell) return;
    scalar_tls_counter_inc(&g_scalar_tls_selfcheck_frees);
    scalar_tls_counter_dec(&g_scalar_tls_selfcheck_live);
    SCALAR_TLS_CELL_FREE(cell);
}

int64_t spl_scalar_tls_selfcheck_allocs(void) { return scalar_tls_counter_load(&g_scalar_tls_selfcheck_allocs); }
int64_t spl_scalar_tls_selfcheck_frees(void) { return scalar_tls_counter_load(&g_scalar_tls_selfcheck_frees); }
int64_t spl_scalar_tls_selfcheck_live(void) { return scalar_tls_counter_load(&g_scalar_tls_selfcheck_live); }
void spl_scalar_tls_selfcheck_reset(void) {
    scalar_tls_counter_zero(&g_scalar_tls_selfcheck_allocs);
    scalar_tls_counter_zero(&g_scalar_tls_selfcheck_frees);
    scalar_tls_counter_zero(&g_scalar_tls_selfcheck_live);
}
#else
#define scalar_tls_cell_alloc() SCALAR_TLS_CELL_ALLOC()
static void scalar_tls_cell_free(void* cell) {
    if (cell) SCALAR_TLS_CELL_FREE(cell);
}
#endif

#ifdef SPL_THREAD_PTHREAD
#define SCALAR_TLS_RAW_GET(k) pthread_getspecific(k)
#define SCALAR_TLS_RAW_SET(k, v) (pthread_setspecific((k), (v)) == 0)
static void scalar_tls_pthread_free(void* cell) {
    scalar_tls_cell_free(cell);
}
#else
#define SCALAR_TLS_RAW_GET(k) FlsGetValue(k)
#define SCALAR_TLS_RAW_SET(k, v) (FlsSetValue((k), (v)) != 0)
/* FLS callbacks on 32-bit x86 use __stdcall (WINAPI), never raw __cdecl free. */
static VOID WINAPI scalar_tls_fls_free(PVOID cell) {
    scalar_tls_cell_free(cell);
}
#endif

static bool scalar_tls_alloc_os_key(ScalarTlsOsKey* out_key) {
#ifdef SPL_THREAD_PTHREAD
    return pthread_key_create(out_key, SCALAR_TLS_INLINE ? NULL : scalar_tls_pthread_free) == 0;
#else
    DWORD key = FlsAlloc(SCALAR_TLS_INLINE ? NULL : scalar_tls_fls_free);
    if (key == FLS_OUT_OF_INDEXES) return false;
    *out_key = key;
    return true;
#endif
}

static void scalar_tls_free_os_key(ScalarTlsOsKey key) {
#ifdef SPL_THREAD_PTHREAD
    if (!SCALAR_TLS_INLINE) {
        void* cell = SCALAR_TLS_RAW_GET(key);
        if (cell) {
            (void)SCALAR_TLS_RAW_SET(key, NULL);
            scalar_tls_cell_free(cell); /* calling thread's cell */
        }
    }
    (void)pthread_key_delete(key);
#else
    /* FlsFree invokes scalar_tls_fls_free for every live thread/fiber
     * with a non-NULL slot; freeing here first would double-free. */
    (void)FlsFree(key);
#endif
}

static int64_t scalar_tls_read_slot(ScalarTlsOsKey key, int64_t default_val, uint64_t inline_xor) {
    void* raw = SCALAR_TLS_RAW_GET(key);
    if (SCALAR_TLS_INLINE) {
        uintptr_t bits = (uintptr_t)raw;
        uint64_t raw_u64 = (uint64_t)bits ^ inline_xor;
        int64_t out = 0;
        memcpy(&out, &raw_u64, sizeof(out));
        return out;
    }
    if (!raw) return default_val;
    int64_t out = default_val;
    memcpy(&out, raw, sizeof(out));
    return out;
}

static void scalar_tls_write_slot(ScalarTlsOsKey key, int64_t value, uint64_t inline_xor) {
    if (SCALAR_TLS_INLINE) {
        uint64_t bits_u64 = 0;
        memcpy(&bits_u64, &value, sizeof(bits_u64));
        bits_u64 ^= inline_xor;
        (void)SCALAR_TLS_RAW_SET(key, (void*)(uintptr_t)bits_u64);
    } else {
        int64_t* cell = (int64_t*)SCALAR_TLS_RAW_GET(key);
        if (!cell) {
            cell = scalar_tls_cell_alloc();
            if (cell && !SCALAR_TLS_RAW_SET(key, cell)) {
                scalar_tls_cell_free(cell);
                cell = NULL;
            }
        }
        if (cell) *cell = value;
    }
}

int64_t rt_thread_local_new(void) {
    SCALAR_TLS_WRLOCK();
    size_t index = g_scalar_tls_free_head != SIZE_MAX
        ? g_scalar_tls_free_head : g_scalar_tls_used;
    if (index >= SCALAR_TLS_SLOT_COUNT ||
        g_scalar_tls_serial > ((uint64_t)INT64_MAX - index - 1) / SCALAR_TLS_SLOT_COUNT) {
        SCALAR_TLS_WRUNLOCK();
        return 0;
    }
    if (index >= g_scalar_tls_capacity) {
        size_t capacity = g_scalar_tls_capacity ? g_scalar_tls_capacity * 2 : 16;
        if (capacity <= index || capacity > SCALAR_TLS_SLOT_COUNT ||
            capacity > SIZE_MAX / sizeof(ScalarTlsEntry)) {
            SCALAR_TLS_WRUNLOCK();
            return 0;
        }
        ScalarTlsEntry* entries = (ScalarTlsEntry*)SPL_REALLOC(
            g_scalar_tls_entries, capacity * sizeof(ScalarTlsEntry), "scalar_tls_keys");
        if (!entries) {
            SCALAR_TLS_WRUNLOCK();
            return 0;
        }
        memset(entries + g_scalar_tls_capacity, 0,
               (capacity - g_scalar_tls_capacity) * sizeof(ScalarTlsEntry));
        g_scalar_tls_entries = entries;
        g_scalar_tls_capacity = capacity;
    }

    if (!scalar_tls_alloc_os_key(&g_scalar_tls_entries[index].primary_key)) {
        SCALAR_TLS_WRUNLOCK();
        return 0;
    }
    if (g_scalar_tls_free_head != SIZE_MAX) {
        g_scalar_tls_free_head = g_scalar_tls_entries[index].next_free;
    } else {
        g_scalar_tls_used++;
    }
    int64_t handle = (int64_t)(g_scalar_tls_serial * SCALAR_TLS_SLOT_COUNT + index + 1);
    g_scalar_tls_entries[index].handle = handle;
    g_scalar_tls_entries[index].active = true;
    g_scalar_tls_entries[index].has_extra_key = false;
    g_scalar_tls_entries[index].primary_owner = SCALAR_TLS_OWNER_NONE;
    g_scalar_tls_serial++;
    SCALAR_TLS_WRUNLOCK();
    return handle;
}

/* Live entry for `handle`, or NULL. Caller holds the table lock. */
static ScalarTlsEntry* scalar_tls_live(int64_t handle, size_t* out_index) {
    if (handle <= 0) return NULL;
    size_t index = (size_t)(((uint64_t)handle - 1) & SCALAR_TLS_SLOT_MASK);
    if (index >= g_scalar_tls_used) return NULL;
    ScalarTlsEntry* entry = &g_scalar_tls_entries[index];
    if (!entry->active || entry->handle != handle) return NULL;
    if (out_index) *out_index = index;
    return entry;
}

static int64_t scalar_tls_get_typed(
    int64_t handle,
    ScalarTlsKeyOwner owner,
    int64_t default_val,
    uint64_t inline_xor
) {
    int64_t value = default_val;
    SCALAR_TLS_RDLOCK();
    ScalarTlsEntry* entry = scalar_tls_live(handle, NULL);
    if (entry) {
        if (entry->primary_owner == (uint8_t)owner) {
            value = scalar_tls_read_slot(entry->primary_key, default_val, inline_xor);
        } else if (entry->primary_owner != SCALAR_TLS_OWNER_NONE && entry->has_extra_key) {
            value = scalar_tls_read_slot(entry->extra_key, default_val, inline_xor);
        }
    }
    SCALAR_TLS_RDUNLOCK();
    return value;
}

static void scalar_tls_set_typed(
    int64_t handle,
    int64_t value,
    ScalarTlsKeyOwner owner,
    int64_t default_val,
    uint64_t inline_xor
) {
    SCALAR_TLS_RDLOCK();
    ScalarTlsEntry* entry = scalar_tls_live(handle, NULL);
    if (!entry) {
        SCALAR_TLS_RDUNLOCK();
        return;
    }
    if (entry->primary_owner == (uint8_t)owner) {
        scalar_tls_write_slot(entry->primary_key, value, inline_xor);
        SCALAR_TLS_RDUNLOCK();
        return;
    }
    if (entry->primary_owner != SCALAR_TLS_OWNER_NONE && entry->has_extra_key) {
        scalar_tls_write_slot(entry->extra_key, value, inline_xor);
        SCALAR_TLS_RDUNLOCK();
        return;
    }
    /* Writing the unset default to a never-used lane leaves it implicit. */
    if (value == default_val) {
        SCALAR_TLS_RDUNLOCK();
        return;
    }
    SCALAR_TLS_RDUNLOCK();

    SCALAR_TLS_WRLOCK();
    entry = scalar_tls_live(handle, NULL);
    if (entry) {
        if (entry->primary_owner == SCALAR_TLS_OWNER_NONE) {
            entry->primary_owner = (uint8_t)owner;
        }
        if (entry->primary_owner == (uint8_t)owner) {
            scalar_tls_write_slot(entry->primary_key, value, inline_xor);
        } else {
            if (!entry->has_extra_key && scalar_tls_alloc_os_key(&entry->extra_key)) {
                entry->has_extra_key = true;
            }
            if (entry->has_extra_key) {
                scalar_tls_write_slot(entry->extra_key, value, inline_xor);
            }
        }
    }
    SCALAR_TLS_WRUNLOCK();
}

int64_t rt_thread_local_get_i64(int64_t handle) {
    return scalar_tls_get_typed(handle, SCALAR_TLS_OWNER_I64, 0, 0);
}

void rt_thread_local_set_i64(int64_t handle, int64_t value) {
    scalar_tls_set_typed(handle, value, SCALAR_TLS_OWNER_I64, 0, 0);
}

int64_t rt_thread_local_get(int64_t handle) {
    return scalar_tls_get_typed(
        handle, SCALAR_TLS_OWNER_VAL, RT_TLS_VALUE_NIL, (uint64_t)RT_TLS_VALUE_NIL);
}

void rt_thread_local_set(int64_t handle, int64_t value) {
    scalar_tls_set_typed(
        handle, value, SCALAR_TLS_OWNER_VAL, RT_TLS_VALUE_NIL, (uint64_t)RT_TLS_VALUE_NIL);
}

void rt_thread_local_free(int64_t handle) {
    size_t index = 0;
    SCALAR_TLS_WRLOCK();
    ScalarTlsEntry* entry = scalar_tls_live(handle, &index);
    if (entry) {
        scalar_tls_free_os_key(entry->primary_key);
        if (entry->has_extra_key) {
            scalar_tls_free_os_key(entry->extra_key);
            entry->has_extra_key = false;
        }
        entry->primary_owner = SCALAR_TLS_OWNER_NONE;
        entry->handle = 0;
        entry->active = false;
        entry->next_free = g_scalar_tls_free_head;
        g_scalar_tls_free_head = index;
    }
    SCALAR_TLS_WRUNLOCK();
}

/* ================================================================
 * Thread Management
 * ================================================================ */

#ifdef SPL_THREAD_WINDOWS
typedef struct {
    void* (*entry_point)(void*);
    void* arg;
} SplWinThreadStart;

static DWORD WINAPI spl_win_thread_trampoline(LPVOID raw) {
    SplWinThreadStart* start = (SplWinThreadStart*)raw;
    void* (*entry_point)(void*) = start->entry_point;
    void* arg = start->arg;
    SPL_FREE(start);
    (void)entry_point(arg);
    return 0;
}
#endif

spl_thread_handle spl_thread_create(void* (*entry_point)(void*), void* arg) {
    if (!entry_point) {
        return 0;
    }

#ifdef SPL_THREAD_PTHREAD
    pthread_t* thread = (pthread_t*)SPL_MALLOC(sizeof(pthread_t), "thread");
    if (!thread) {
        return 0;
    }

    SPL_NOTE_USER_THREADS();

#if defined(SIMPLE_XRAY_CONTEXT_HOOKS_V1)
    RtXrayThreadLaunchV1 *launch = (RtXrayThreadLaunchV1 *)SPL_MALLOC(
        sizeof(RtXrayThreadLaunchV1), "xray_thread_launch");
    if (!launch) {
        SPL_FREE(thread);
        return 0;
    }
    launch->entry_point = entry_point;
    launch->argument = arg;
    launch->attachment.attached = 0;
    if (SIMPLE_XRAY_STARTUP_PTHREAD_CREATE_V1(thread, NULL, rt_xray_thread_entry_v1, launch) != 0) {
        SPL_FREE(launch);
        SPL_FREE(thread);
        return 0;
    }
#else
    if (SIMPLE_XRAY_STARTUP_PTHREAD_CREATE_V1(thread, NULL, entry_point, arg) != 0) {
        SPL_FREE(thread);
        return 0;
    }
#endif

    return alloc_handle(HANDLE_THREAD, thread);

#else  /* Windows */
    SplWinThreadStart* start = (SplWinThreadStart*)SPL_MALLOC(
        sizeof(SplWinThreadStart), "thread_start");
    if (!start) {
        return 0;
    }
    start->entry_point = entry_point;
    start->arg = arg;

    HANDLE thread = CreateThread(
        NULL,           /* default security */
        0,              /* default stack size */
        spl_win_thread_trampoline,
        start,
        0,              /* run immediately */
        NULL            /* don't need thread ID */
    );

    if (thread == NULL) {
        SPL_FREE(start);
        return 0;
    }

    return alloc_handle(HANDLE_THREAD, thread);
#endif
}

bool spl_thread_join(spl_thread_handle handle) {
#ifdef SPL_THREAD_PTHREAD
    pthread_t* thread = (pthread_t*)get_handle(handle, HANDLE_THREAD);
    if (!thread) {
        return false;
    }

    bool success = (pthread_join(*thread, NULL) == 0);
    SPL_FREE(thread);
    free_handle(handle);
    return success;

#else  /* Windows */
    HANDLE thread = (HANDLE)get_handle(handle, HANDLE_THREAD);
    if (!thread) {
        return false;
    }

    DWORD result = WaitForSingleObject(thread, INFINITE);
    CloseHandle(thread);
    free_handle(handle);
    return (result == WAIT_OBJECT_0);
#endif
}

/* ================================================================
 * rt_thread_* — Isolated thread API (native codegen)
 *
 * Cranelift `Any` = (type_tag: i64, value: i64).
 * For closures, value is a heap pointer where [0] = fn_ptr.
 * The closure calling convention is entry(closure_ptr, data) for a closure
 * record and entry(data) for a direct-function record.
 * ================================================================ */

/* Runtime owner switch for the isolated-thread handle family.
 *
 * simple_native_all (Rust executor.rs) also exports this family, and rustc
 * merges identical bodies into aliases: rt_thread_id_limited and
 * rt_thread_is_done_limited live in the SAME NoDuplicates COMDAT section as
 * Rust's rt_thread_id / rt_thread_is_done. When an MSVC link let this C copy
 * win those two names under /FORCE:MULTIPLE, lld-link discarded that section
 * and the aliases with it ("relocation against symbol in discarded section").
 * --runtime-owner=c (default) instead cedes the Rust definitions, so the
 * aliases lead their own COMDAT (coff_runtime_owner.spl). --runtime-owner=rust
 * defines SIMPLE_RUNTIME_THREAD_RUST_OWNER: Rust owns the whole handle family
 * (spawn/join/is_done/id/free must agree on one handle layout) and these C
 * bodies stay compiled under private names, exactly like
 * SIMPLE_RUNTIME_FILE_VIEW_RUST_OWNER in runtime_file_view.c. */
#if defined(SIMPLE_RUNTIME_THREAD_RUST_OWNER)
#define rt_thread_spawn_isolated spl_c_thread_spawn_isolated
#define rt_thread_spawn_isolated_with_args spl_c_thread_spawn_isolated_with_args
#define rt_thread_spawn_isolated_kind spl_c_thread_spawn_isolated_kind
#define rt_thread_spawn_isolated_with_args_kind spl_c_thread_spawn_isolated_with_args_kind
#define rt_thread_join spl_c_thread_join
#define rt_thread_is_done spl_c_thread_is_done
#define rt_thread_id spl_c_thread_id
#define rt_thread_free spl_c_thread_free
#define rt_phase_cell_wait_u32_v1 spl_c_phase_cell_wait_u32_v1
#define rt_phase_cell_wake_v1 spl_c_phase_cell_wake_v1
#endif

typedef int64_t (*rt_closure_fn_t)(int64_t);
typedef int64_t (*rt_closure2_fn_t)(int64_t, int64_t);
typedef int64_t (*rt_closure_record2_fn_t)(int64_t, int64_t, int64_t);

#define RT_NATIVE_DIRECT_FUNCTION_RECORD_MARKER 0x5344495245435446LL

/* Registered runtime closures (runtime_native.c). Twin of executor.rs
 * native_callable (PR #8082). */
extern int64_t rt_closure_func_ptr(int64_t closure_value);
extern int64_t rt_closure_retain(int64_t closure_value);
extern int64_t rt_closure_release(int64_t closure_value);

/* A flag shared between threads. store_release/load_acquire: a reader that
 * sees the flag set also sees everything written before it was set. swap: the
 * one caller that gets 0 back owns the transition. */
#ifdef SPL_THREAD_PTHREAD
typedef int SplThreadFlag;
static void spl_thread_flag_store_release(SplThreadFlag* f, int v) { __atomic_store_n(f, v, __ATOMIC_RELEASE); }
static int spl_thread_flag_load_acquire(SplThreadFlag* f) { return __atomic_load_n(f, __ATOMIC_ACQUIRE); }
static int spl_thread_flag_swap(SplThreadFlag* f, int v) { return __atomic_exchange_n(f, v, __ATOMIC_ACQ_REL); }
#else
typedef volatile LONG SplThreadFlag;
static void spl_thread_flag_store_release(SplThreadFlag* f, int v) { InterlockedExchange(f, v); }
static int spl_thread_flag_load_acquire(SplThreadFlag* f) { return (int)InterlockedExchangeAdd(f, 0); }
static int spl_thread_flag_swap(SplThreadFlag* f, int v) { return (int)InterlockedExchange(f, v); }
#endif

/* Who may touch a field after the worker starts:
 *   result       worker writes, then sets done; readers go through join or done
 *   done         worker sets (release), any handle holder reads (acquire)
 *   joined       handle holders only; swapped, so one of them joins or detaches
 *   refs         atomic
 *   the rest     written before the handle is published, read-only afterwards */
typedef struct {
    rt_closure_fn_t  entry;
    rt_closure2_fn_t entry2;
    rt_closure_record2_fn_t entry_record2;
    int64_t          closure_ptr;
    /* Tagged registered closure pinned for the worker (0 = none); released
     * exactly once when td is freed. */
    int64_t          pinned_closure;
    /* Worker arguments as the worker receives them (already decoded). */
    int64_t          data1;
    int64_t          data2;
    int              arity;
    int64_t          result;
    SplThreadFlag    done;
    SplThreadFlag    joined;
    /* Two owners: the worker and the public handle. Whichever releases
     * last frees td, so free() before the worker finishes is safe. */
#ifdef SPL_THREAD_PTHREAD
    int              refs;
    pthread_t        thread;
#else
    volatile LONG    refs;
    HANDLE           thread;
#endif
} RtThreadData;

static int rt_thread_data_release(RtThreadData* td) {
#ifdef SPL_THREAD_PTHREAD
    return __atomic_sub_fetch(&td->refs, 1, __ATOMIC_ACQ_REL) == 0;
#else
    return InterlockedDecrement(&td->refs) == 0;
#endif
}

/* Frees td and drops the worker pin on its closure, exactly once. */
static void spl_thread_data_free(RtThreadData* td) {
    if (td->pinned_closure) rt_closure_release(td->pinned_closure);
#ifdef SPL_THREAD_WINDOWS
    if (td->thread) CloseHandle(td->thread);
#endif
    SPL_FREE(td);
}

/* rt_native_address_is_code is defined in rt_native_code_probe_private.h and
 * shared with runtime_pool.c so both pool and thread dispatch verify bare code
 * pointers against OS executable segments identically. */

/* Explicit worker-closure ABI kind (RT_WORKER_CLOSURE_*), chosen by the
 * SPAWNER from the static type of what it passes; never inferred from the
 * word's value. The pure decode is rt_native_function_word_decode in
 * runtime_value.h, shared with the pool submit (runtime_pool.c and the
 * pool-v1 path below). ADDRESS worker arguments pass through unchanged;
 * VALUE TAG_INT selects raw i64 args, TAG_HEAP RuntimeValue args. Any other
 * kind or tag is rejected (spawn returns 0). */
static int spl_worker_closure_word(int64_t kind, int64_t word, int64_t* payload, int* raw_worker_args) {
    return rt_native_function_word_decode(kind, word, payload, raw_worker_args);
}

#if defined(__linux__)
#define SPL_MAPPING_READ 1
#define SPL_MAPPING_EXEC 2
/* SPL_MAPPING_* bits of the mapping that holds addr, 0 when nothing readable or
 * executable is mapped there, -1 when /proc/self/maps cannot be read (no /proc,
 * a sandbox). Unlike the ELF segment probe this also sees JIT code and heap
 * pages. Not cached: mappings change. The kernel lists mappings in address
 * order and never omits one that exists for the whole walk. */
static int spl_linux_address_access(uint64_t addr) {
    const int saved_errno = errno;
    int fd;
    do { fd = open("/proc/self/maps", O_RDONLY | O_CLOEXEC); } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        errno = saved_errno;
        return -1;
    }
    addr &= ~(uint64_t)RT_NATIVE_PTR_TAG_BITS;
    enum { IN_LO, IN_HI, IN_PERMS, IN_REST } field = IN_LO;
    uint64_t lo = 0, hi = 0;
    int access = 0, perm = 0, lines = 0, answer = -1, found = 0;
    char buf[4096];
    while (!found) {
        const ssize_t n = read(fd, buf, sizeof(buf));
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) {
            if (n == 0 && lines > 0) answer = 0;
            break;
        }
        for (ssize_t i = 0; i < n && !found; i++) {
            const char c = buf[i];
            const uint64_t digit = (uint64_t)(c <= '9' ? c - '0' : c - 'a' + 10);
            switch (field) {
            case IN_LO: /* lo-hi rwxp offset ... */
                if (c == '-') field = IN_HI;
                else lo = (lo << 4) | digit;
                break;
            case IN_HI:
                if (c == ' ') field = IN_PERMS;
                else hi = (hi << 4) | digit;
                break;
            case IN_PERMS:
                if (c == 'r') access |= SPL_MAPPING_READ;
                if (c == 'x') access |= SPL_MAPPING_EXEC;
                if (++perm < 3) break;
                if (addr < hi) {
                    answer = addr >= lo ? access : 0;
                    found = 1;
                }
                field = IN_REST;
                break;
            case IN_REST:
                if (c != '\n') break;
                lines++;
                lo = hi = 0;
                access = perm = 0;
                field = IN_LO;
                break;
            }
        }
    }
    close(fd);
    errno = saved_errno;
    return answer;
}
#endif

/* 1 when two machine words at addr are committed and readable, 0 when they
 * provably are not, -1 when this host has no fault-free probe: the BSDs, and
 * Linux without a readable /proc/self/maps. */
static int spl_native_record_readable(int64_t addr) {
#if defined(_WIN32) || defined(_WIN64)
    uintptr_t cur = (uintptr_t)addr;
    uintptr_t end = cur + 2 * sizeof(int64_t);
    if (end < cur) return 0;
    while (cur < end) {
        MEMORY_BASIC_INFORMATION region;
        if (VirtualQuery((const void *)cur, &region, sizeof(region)) == 0 || region.State != MEM_COMMIT ||
            region.Protect == 0 || (region.Protect & (PAGE_GUARD | PAGE_NOACCESS))) {
            return 0;
        }
        uintptr_t region_end = (uintptr_t)region.BaseAddress + region.RegionSize;
        if (region_end <= cur) return 0;
        cur = region_end;
    }
    return 1;
#elif defined(__linux__)
    const uint64_t last = (uint64_t)addr + 2 * sizeof(int64_t) - 1;
    const int first_access = spl_linux_address_access((uint64_t)addr);
    if (first_access < 0) return -1;
    if (!(first_access & SPL_MAPPING_READ)) return 0;
    if (((uint64_t)addr >> 12) == (last >> 12)) return 1;
    const int last_access = spl_linux_address_access(last);
    return last_access < 0 ? -1 : (last_access & SPL_MAPPING_READ) != 0;
#elif defined(__APPLE__)
    int64_t words[2];
    mach_vm_size_t copied = 0;
    return mach_vm_read_overwrite(mach_task_self(),
                                  (mach_vm_address_t)((uint64_t)addr & ~(uint64_t)RT_NATIVE_PTR_TAG_BITS),
                                  sizeof(words), (mach_vm_address_t)(uintptr_t)words, &copied) == KERN_SUCCESS &&
           copied == sizeof(words);
#else
    (void)addr;
    return -1;
#endif
}

/* 1 when addr is executable, 0 when it provably is not, -1 when this host
 * cannot tell. rt_native_address_is_code already sees every mapping on Windows
 * and Darwin. On ELF hosts it sees loaded objects only, so a miss may be JIT
 * code: Linux asks /proc/self/maps, the BSDs have no probe here. */
static int spl_native_entry_is_code(int64_t addr) {
    if (rt_native_address_is_code(addr)) return 1;
#if defined(_WIN32) || defined(_WIN64) || defined(__APPLE__)
    return 0;
#elif defined(__linux__)
    const int access = spl_linux_address_access((uint64_t)addr);
    return access < 0 ? -1 : (access & SPL_MAPPING_EXEC) != 0;
#else
    return -1;
#endif
}

extern int64_t rt_value_unbox_int(int64_t value);

/* The word a worker receives for one boxed argument. The spawner boxes an i64
 * as the immediate v << 3, or as a heap box when |v| needs more than 61 bits
 * (rt_value_int_wide), so a raw i64 worker needs both forms undone. The heap
 * arm is registry-validated: nil, text and object handles pass through, and a
 * word that merely looks like a box is never dereferenced. Called once, on the
 * SPAWNER thread: the box may belong to the spawner's transient scope, which
 * can end before the worker runs. */
static int64_t rt_native_worker_arg(int64_t value, int raw_worker_args) {
    if (!raw_worker_args) return value;
    const uint64_t tag = (uint64_t)value & TAG_MASK;
    if (tag == TAG_INT) return value >> 3;
    if (tag == TAG_HEAP) return rt_value_unbox_int(value);
    return value;
}

#ifdef SPL_THREAD_PTHREAD
static void* rt_isolated_wrapper(void* raw) {
    RtThreadData* td = (RtThreadData*)raw;
#if defined(SIMPLE_XRAY_CONTEXT_HOOKS_V1)
    RtXrayThreadAttachmentV1 attachment = {
        .attached = simple_xray_thread_attach_v1() == 1};
    pthread_cleanup_push(rt_xray_thread_attachment_cleanup_v1, &attachment);
    if (rt_xray_thread_task_root_v1() == 1) attachment.attached = 1;
#endif
    if (td->arity == 2) {
        if (td->entry_record2) {
            td->result = td->entry_record2(td->closure_ptr, td->data1, td->data2);
        } else {
            td->result = td->entry2(td->data1, td->data2);
        }
    } else if (td->entry2) {
        td->result = td->entry2(td->closure_ptr, td->data1);
    } else {
        td->result = td->entry(td->data1);
    }
#if defined(SIMPLE_XRAY_CONTEXT_HOOKS_V1)
    pthread_cleanup_pop(1);
#endif
    spl_thread_flag_store_release(&td->done, 1);
    if (rt_thread_data_release(td)) spl_thread_data_free(td);
    return NULL;
}
#endif

#ifdef SPL_THREAD_WINDOWS
static DWORD WINAPI rt_isolated_wrapper_win(LPVOID raw) {
    RtThreadData* td = (RtThreadData*)raw;
    if (td->arity == 2) {
        if (td->entry_record2) {
            td->result = td->entry_record2(td->closure_ptr, td->data1, td->data2);
        } else {
            td->result = td->entry2(td->data1, td->data2);
        }
    } else if (td->entry2) {
        td->result = td->entry2(td->closure_ptr, td->data1);
    } else {
        td->result = td->entry(td->data1);
    }
    spl_thread_flag_store_release(&td->done, 1);
    if (rt_thread_data_release(td)) spl_thread_data_free(td);
    return 0;
}
#endif

/* Handle-family contract shared with the Rust owner (executor.rs), so the
 * C owner (--runtime-owner=c, the default) and the Rust owner are twins:
 *   spawn(closure, data)  the worker runs closure(data); thread.spl passes
 *                         (closure, nil). nil is tagged (0x3), so it must
 *                         never be read as the closure. A legacy
 *                         (0, closure) caller is still accepted.
 *   spawn_kind(kind, ..)  same, with the closure-word kind stated by the
 *                         spawner (RT_WORKER_CLOSURE_*). The unsuffixed
 *                         entries are the Simple-facing ones: kind VALUE.
 *   join(h)               waits once and returns the result; a repeat join
 *                         returns nil. The handle stays valid until free.
 *   free(h)               releases the handle (detaching an unjoined thread).
 *                         Of several concurrent joins one waits and gets the
 *                         result, the others return nil at once.
 *   id(h)                 C reports the OS thread id (also after join), Rust
 *                         a spawn counter.
 * Known divergence: Rust deep-copies `data` (clone_for_isolated_thread); C
 * shares `data`. Both lanes decode the closure word by its declared kind and
 * honour the resulting raw-argument ABI for one- and two-argument workers. */
static int spl_worker_callable(int64_t kind, int64_t word, int64_t* entry, int64_t* closure_ptr, int* raw) {
    /* Natively compiled Simple passes a non-capturing fn value (a lifted
     * lambda or a direct function) through the generic VALUE slot as its BARE
     * entry address -- no `<< 3`, no `| 1` (measured on the Windows Stage 2
     * cranelift build of avx_server_loadgen: the word was
     * &__lambda_lift_0 = 0x...37251). Tag-decoding that word is wrong for
     * every alignment: an odd entry has TAG_HEAP's bit set and lost it
     * (jumped to entry-1, SIGSEGV), an 8-aligned entry reads as TAG_INT and
     * becomes entry>>3. Meanwhile, concrete fn(i64, i64) -> i64 workers and
     * lifted direct workers receive raw i64 arguments, while generic extern
     * marshaling (rt_thread_spawn_isolated_with_args<F, A, B>) boxed i64 args
     * as TAG_INT (v << 3) and left heap/text handles tagged (TAG_HEAP).
     * Setting raw = 1 unboxes integer args via rt_native_worker_arg while
     * leaving other heap and special handles untouched, and keeping tagged
     * RtCoreClosure boxed closures on the *raw = 0 path above. */
    /* A Simple closure value is a TAG_HEAP-tagged registered RtCoreClosure
     * whose word 0 is the kind/scope header, not an entry. Its func_ptr is the
     * boxed entry `(closure, tagged...) -> tagged`: the tagged closure word is
     * the hidden first argument and worker arguments stay tagged.
     * Registry-validated (rt_closure_func_ptr answers 0 for anything else), so
     * a native record is never misread. Twin of executor.rs native_callable.
     * bug: seed_jit_spawned_thread_never_runs_join_segv_2026-11-09 */
    if (kind == RT_WORKER_CLOSURE_VALUE && (((uint64_t)word) & TAG_MASK) == TAG_HEAP) {
        int64_t boxed = rt_closure_func_ptr(word);
        if (boxed != 0) {
            if (boxed < 4096) return 0;
            *entry = boxed;
            *closure_ptr = word;
            *raw = 0;
            return 1;
        }
    }
    if (kind == RT_WORKER_CLOSURE_VALUE && rt_native_address_is_code(word)) {
        *entry = word;
        *closure_ptr = 0;
        *raw = 1;
        return 1;
    }
    int64_t payload = 0;
    if (!spl_worker_closure_word(kind, word, &payload, raw)) return 0;
    *closure_ptr = 0;
    /* The payload must name code or a readable record whose word 0 names code;
     * an ordinary integer in this slot names neither. Where the host cannot
     * tell (-1), the word is taken as the spawner declared it.
     * bug: isolated_thread_closure_slot_integer_jump_2026-12-22 */
    if (rt_native_address_is_code(payload)) {
        *entry = payload;
        return 1;
    }
    if (((uint64_t)payload & TAG_MASK) != 0) { /* too unaligned for a record */
        if (spl_native_entry_is_code(payload) == 0) return 0;
        *entry = payload;
        return 1;
    }
    if (spl_native_record_readable(payload) != 0) {
        const int64_t* record = (const int64_t*)(intptr_t)payload;
        if (record[0] >= 4096 && spl_native_entry_is_code(record[0]) != 0) {
            *entry = record[0];
            if (record[1] != RT_NATIVE_DIRECT_FUNCTION_RECORD_MARKER) *closure_ptr = payload;
            return 1;
        }
    }
    /* Record first, so a record on an executable heap page is not run as code. */
    if (spl_native_entry_is_code(payload) == 1) {
        *entry = payload;
        return 1;
    }
    return 0;
}

/* A registered heap closure (tagged) is pinned until the worker is done, so
 * the spawner's transient scope may end first (pool parity). On retain failure
 * frees td and returns 0. */
static int spl_thread_pin_closure(RtThreadData* td, int64_t closure_ptr) {
    td->pinned_closure = 0;
    if ((((uint64_t)closure_ptr) & TAG_MASK) == TAG_HEAP) {
        if (!rt_closure_retain(closure_ptr)) {
            SPL_FREE(td);
            return 0;
        }
        td->pinned_closure = closure_ptr;
    }
    return 1;
}

static int64_t spl_thread_start(RtThreadData* td) {
#ifdef SPL_THREAD_WINDOWS
    td->thread = NULL; /* spl_thread_data_free closes it when set */
#endif
    int64_t handle = reserve_handle();
    if (handle <= 0) {
        spl_thread_data_free(td);
        return 0;
    }
    td->result      = 0;
    td->done        = 0;
    td->joined      = 0;
    td->refs        = 2;
#ifdef SPL_THREAD_PTHREAD
    SPL_NOTE_USER_THREADS();
    if (SIMPLE_XRAY_STARTUP_PTHREAD_CREATE_V1(&td->thread, NULL, rt_isolated_wrapper, td) != 0) {
        cancel_reserved_handle(handle);
        spl_thread_data_free(td);
        return 0;
    }
#else
    td->thread = CreateThread(NULL, 0, rt_isolated_wrapper_win, td, 0, NULL);
    if (td->thread == NULL) {
        cancel_reserved_handle(handle);
        spl_thread_data_free(td);
        return 0;
    }
#endif
    publish_handle(handle, HANDLE_THREAD, td);
    return handle;
}

int64_t rt_thread_spawn_isolated_kind(int64_t kind, int64_t closure, int64_t data) {
    int64_t entry = 0, closure_ptr = 0;
    int raw = 0;
    if (!spl_worker_callable(kind, closure, &entry, &closure_ptr, &raw)) return 0;

    RtThreadData* td = (RtThreadData*)SPL_MALLOC(sizeof(RtThreadData), "rt_thread");
    if (!td) return 0;
    td->entry       = closure_ptr ? NULL : (rt_closure_fn_t)(intptr_t)entry;
    td->entry2      = closure_ptr ? (rt_closure2_fn_t)(intptr_t)entry : NULL;
    td->entry_record2 = NULL;
    td->closure_ptr = closure_ptr;
    /* A registered heap closure (tagged) is pinned until the worker is done,
     * so the spawner's transient scope may end first (pool parity). */
    if (!spl_thread_pin_closure(td, closure_ptr)) return 0;
    td->data1       = rt_native_worker_arg(data, raw);
    td->data2       = 0;
    td->arity       = 1;
    return spl_thread_start(td);
}

int64_t rt_thread_spawn_isolated(int64_t closure, int64_t data) {
    if ((uint64_t)closure < 4096ULL) {
        /* Legacy (0, closure) spelling. */
        return rt_thread_spawn_isolated_kind(RT_WORKER_CLOSURE_VALUE, data, (int64_t)RT_NIL);
    }
    return rt_thread_spawn_isolated_kind(RT_WORKER_CLOSURE_VALUE, closure, data);
}

int64_t rt_thread_spawn_isolated_with_args_kind(int64_t kind, int64_t fn_ptr, int64_t data1, int64_t data2) {
    int64_t entry = 0, closure_ptr = 0;
    int raw = 0;
    if (!spl_worker_callable(kind, fn_ptr, &entry, &closure_ptr, &raw)) return 0;

    RtThreadData* td = (RtThreadData*)SPL_MALLOC(sizeof(RtThreadData), "rt_thread2");
    if (!td) return 0;
    td->entry       = NULL;
    td->entry2      = closure_ptr ? NULL : (rt_closure2_fn_t)(intptr_t)entry;
    td->entry_record2 = closure_ptr ? (rt_closure_record2_fn_t)(intptr_t)entry : NULL;
    td->closure_ptr = closure_ptr;
    /* A registered heap closure (tagged) is pinned until the worker is done,
     * so the spawner's transient scope may end first (pool parity). */
    if (!spl_thread_pin_closure(td, closure_ptr)) return 0;
    td->data1       = rt_native_worker_arg(data1, raw);
    td->data2       = rt_native_worker_arg(data2, raw);
    td->arity       = 2;
    return spl_thread_start(td);
}

int64_t rt_thread_spawn_isolated_with_args(int64_t fn_ptr, int64_t data1, int64_t data2) {
    return rt_thread_spawn_isolated_with_args_kind(RT_WORKER_CLOSURE_VALUE, fn_ptr, data1, data2);
}

int64_t rt_thread_join(int64_t handle) {
    RtThreadData* td = (RtThreadData*)get_handle(handle, HANDLE_THREAD);
    if (!td) return 0;
    if (spl_thread_flag_swap(&td->joined, 1)) return (int64_t)RT_NIL;
#ifdef SPL_THREAD_PTHREAD
    pthread_join(td->thread, NULL);
#else
    WaitForSingleObject(td->thread, INFINITE);
#endif
    return td->result;
}

int64_t rt_thread_is_done(int64_t handle) {
    RtThreadData* td = (RtThreadData*)get_handle(handle, HANDLE_THREAD);
    if (!td) return 1;
    return spl_thread_flag_load_acquire(&td->done) ? 1 : 0;
}

int64_t rt_thread_id(int64_t handle) {
    RtThreadData* td = (RtThreadData*)get_handle(handle, HANDLE_THREAD);
    if (!td) return 0;
#ifdef SPL_THREAD_PTHREAD
    return (int64_t)(intptr_t)td->thread;
#else
    return (int64_t)GetThreadId(td->thread);
#endif
}

void rt_thread_free(int64_t handle) {
    RtThreadData* td = (RtThreadData*)get_handle(handle, HANDLE_THREAD);
    if (!td) return;
    free_handle(handle);
    const int was_joined = spl_thread_flag_swap(&td->joined, 1);
#ifdef SPL_THREAD_PTHREAD
    if (!was_joined) pthread_detach(td->thread);
#else
    (void)was_joined; /* the thread handle is closed with td */
#endif
    /* An unjoined worker may still be running: it frees td on exit. */
    if (rt_thread_data_release(td)) spl_thread_data_free(td);
}

#if defined(SIMPLE_RUNTIME_THREAD_RUST_OWNER)
#undef rt_thread_spawn_isolated
#undef rt_thread_spawn_isolated_with_args
#undef rt_thread_spawn_isolated_kind
#undef rt_thread_spawn_isolated_with_args_kind
#undef rt_thread_join
#undef rt_thread_is_done
#undef rt_thread_id
#undef rt_thread_free
#endif

void rt_thread_sleep(int64_t millis) {
    rt_pool_mark_worker_blocked();
    spl_thread_sleep(millis);
    rt_pool_mark_worker_unblocked();
}

void rt_thread_yield(void) {
    spl_thread_yield();
}

/* ================================================================
 * 32-bit Phase-Cell Futex / Parking Wait & Wake Primitives (v1)
 * ================================================================ */

static uint32_t spl_phase_atomic_load_u32_seqcst(const volatile uint32_t* word) {
#if defined(_MSC_VER)
    MemoryBarrier();
    uint32_t v = *word;
    MemoryBarrier();
    return v;
#else
    return __atomic_load_n(word, __ATOMIC_SEQ_CST);
#endif
}

static void spl_phase_atomic_seqcst_fence(void) {
#if defined(_MSC_VER)
    MemoryBarrier();
#else
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
#endif
}

#if defined(SPL_THREAD_WINDOWS)
typedef BOOL (WINAPI *SplWaitOnAddressFn)(volatile VOID*, PVOID, SIZE_T, DWORD);
typedef VOID (WINAPI *SplWakeByAddressFn)(PVOID);

static INIT_ONCE g_spl_win_wait_once = INIT_ONCE_STATIC_INIT;
static SplWaitOnAddressFn g_spl_wait_on_address = NULL;
static SplWakeByAddressFn g_spl_wake_by_address_single = NULL;
static SplWakeByAddressFn g_spl_wake_by_address_all = NULL;

#define SPL_PHASE_PARK_BUCKETS 64
typedef struct {
    SRWLOCK lock;
    CONDITION_VARIABLE cond;
    uint32_t waiters;
} SplWinPhaseParkBucket;
static SplWinPhaseParkBucket g_spl_win_phase_buckets[SPL_PHASE_PARK_BUCKETS];

static BOOL CALLBACK spl_win_phase_park_init_cb(PINIT_ONCE once, PVOID param, PVOID* ctx) {
    (void)once;
    (void)param;
    (void)ctx;
    for (size_t i = 0; i < SPL_PHASE_PARK_BUCKETS; i++) {
        InitializeSRWLock(&g_spl_win_phase_buckets[i].lock);
        InitializeConditionVariable(&g_spl_win_phase_buckets[i].cond);
        g_spl_win_phase_buckets[i].waiters = 0;
    }
    HMODULE mod = GetModuleHandleW(L"api-ms-win-core-synch-l1-2-0.dll");
    if (!mod) {
        mod = LoadLibraryW(L"api-ms-win-core-synch-l1-2-0.dll");
    }
    if (!mod) {
        mod = GetModuleHandleW(L"kernel32.dll");
    }
    if (mod) {
        g_spl_wait_on_address = (SplWaitOnAddressFn)(void*)GetProcAddress(mod, "WaitOnAddress");
        g_spl_wake_by_address_single = (SplWakeByAddressFn)(void*)GetProcAddress(mod, "WakeByAddressSingle");
        g_spl_wake_by_address_all = (SplWakeByAddressFn)(void*)GetProcAddress(mod, "WakeByAddressAll");
    }
    return TRUE;
}

static size_t spl_phase_bucket_index(uintptr_t addr) {
    return (size_t)(((addr >> 2) * (uintptr_t)2654435761U) & (SPL_PHASE_PARK_BUCKETS - 1));
}
#elif !defined(__linux__)
#define SPL_PHASE_PARK_BUCKETS 64
typedef struct {
    pthread_mutex_t mutex;
    pthread_cond_t cond;
    uint32_t waiters;
} SplPosixPhaseParkBucket;

static SplPosixPhaseParkBucket g_spl_posix_phase_buckets[SPL_PHASE_PARK_BUCKETS];
static pthread_once_t g_spl_posix_phase_once = PTHREAD_ONCE_INIT;

static void spl_posix_phase_buckets_init(void) {
    for (size_t i = 0; i < SPL_PHASE_PARK_BUCKETS; i++) {
        pthread_mutex_init(&g_spl_posix_phase_buckets[i].mutex, NULL);
        pthread_cond_init(&g_spl_posix_phase_buckets[i].cond, NULL);
        g_spl_posix_phase_buckets[i].waiters = 0;
    }
}

static size_t spl_phase_bucket_index(uintptr_t addr) {
    return (size_t)(((addr >> 2) * (uintptr_t)2654435761U) & (SPL_PHASE_PARK_BUCKETS - 1));
}
#endif

int64_t rt_phase_cell_wait_u32_v1(int64_t word_ptr, int64_t expected_u32, int64_t timeout_ns) {
    if (word_ptr == 0) {
        return -1;
    }
    uintptr_t addr = (uintptr_t)(uint64_t)word_ptr;
    if ((addr & (uintptr_t)3U) != 0) {
        return -1;
    }
    const volatile uint32_t* word = (const volatile uint32_t*)addr;
    uint32_t expected = (uint32_t)(uint64_t)expected_u32;

    if (spl_phase_atomic_load_u32_seqcst(word) != expected) {
        return 1;
    }
    if (timeout_ns == 0) {
        return 2;
    }

#if defined(__linux__)
    struct timespec ts;
    struct timespec* pts = NULL;
    bool has_deadline = false;
    int64_t deadline_ns = 0;
    if (timeout_ns > 0) {
        struct timespec now;
        if (clock_gettime(CLOCK_MONOTONIC, &now) != 0) {
            return -1;
        }
        int64_t now_ns = (int64_t)now.tv_sec * 1000000000LL + (int64_t)now.tv_nsec;
        deadline_ns = (timeout_ns > INT64_MAX - now_ns) ? INT64_MAX : (now_ns + timeout_ns);
        has_deadline = true;
    }
    for (;;) {
        if (spl_phase_atomic_load_u32_seqcst(word) != expected) {
            return 1;
        }
        if (has_deadline) {
            struct timespec now;
            if (clock_gettime(CLOCK_MONOTONIC, &now) != 0) {
                return -1;
            }
            int64_t now_ns = (int64_t)now.tv_sec * 1000000000LL + (int64_t)now.tv_nsec;
            int64_t rem = deadline_ns - now_ns;
            if (rem <= 0) {
                return 2;
            }
            int64_t secs = rem / 1000000000LL;
            if (secs > (int64_t)LONG_MAX) {
                secs = (int64_t)LONG_MAX;
            }
            ts.tv_sec = (time_t)secs;
            ts.tv_nsec = (long)(rem % 1000000000LL);
            pts = &ts;
        }
        long r = syscall(SYS_futex, (void*)addr, FUTEX_WAIT_PRIVATE, (uint32_t)expected, pts, NULL, 0);
        if (r == 0) {
            return 0;
        }
        if (errno == EAGAIN) {
            return 1;
        }
        if (errno == ETIMEDOUT) {
            return 2;
        }
        if (errno == EINTR) {
            continue;
        }
        return -1;
    }
#elif defined(SPL_THREAD_WINDOWS)
    InitOnceExecuteOnce(&g_spl_win_wait_once, spl_win_phase_park_init_cb, NULL, NULL);
    DWORD wait_ms = INFINITE;
    if (timeout_ns > 0) {
        uint64_t u_ns = (uint64_t)timeout_ns;
        uint64_t ms64 = (u_ns / 1000000ULL) + ((u_ns % 1000000ULL) != 0ULL ? 1ULL : 0ULL);
        if (ms64 == 0ULL) ms64 = 1ULL;
        if (ms64 >= (uint64_t)INFINITE) ms64 = (uint64_t)(INFINITE - 1U);
        wait_ms = (DWORD)ms64;
    }
    if (g_spl_wait_on_address && g_spl_wake_by_address_single && g_spl_wake_by_address_all) {
        uint32_t captured = expected;
        BOOL ok = g_spl_wait_on_address((volatile VOID*)addr, &captured, sizeof(uint32_t), wait_ms);
        if (ok) {
            return 0;
        }
        DWORD err = GetLastError();
        if (err == ERROR_TIMEOUT) {
            return (spl_phase_atomic_load_u32_seqcst(word) != expected) ? 1 : 2;
        }
        return -1;
    }
    SplWinPhaseParkBucket* bucket = &g_spl_win_phase_buckets[spl_phase_bucket_index(addr)];
    AcquireSRWLockExclusive(&bucket->lock);
    if (spl_phase_atomic_load_u32_seqcst(word) != expected) {
        ReleaseSRWLockExclusive(&bucket->lock);
        return 1;
    }
    bucket->waiters++;
    BOOL ok = SleepConditionVariableSRW(&bucket->cond, &bucket->lock, wait_ms, 0);
    bucket->waiters--;
    uint32_t cur = spl_phase_atomic_load_u32_seqcst(word);
    ReleaseSRWLockExclusive(&bucket->lock);
    if (ok) {
        return 0;
    }
    if (GetLastError() == ERROR_TIMEOUT) {
        return (cur != expected) ? 1 : 2;
    }
    return -1;
#else
    pthread_once(&g_spl_posix_phase_once, spl_posix_phase_buckets_init);
    SplPosixPhaseParkBucket* bucket = &g_spl_posix_phase_buckets[spl_phase_bucket_index(addr)];
    pthread_mutex_lock(&bucket->mutex);
    if (spl_phase_atomic_load_u32_seqcst(word) != expected) {
        pthread_mutex_unlock(&bucket->mutex);
        return 1;
    }
    bucket->waiters++;
    if (timeout_ns < 0) {
        int rc = pthread_cond_wait(&bucket->cond, &bucket->mutex);
        bucket->waiters--;
        pthread_mutex_unlock(&bucket->mutex);
        return (rc == 0) ? 0 : -1;
    }
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) != 0) {
        bucket->waiters--;
        pthread_mutex_unlock(&bucket->mutex);
        return -1;
    }
    int64_t add_sec = timeout_ns / 1000000000LL;
    int64_t add_nsec = timeout_ns % 1000000000LL;
    int64_t max_time_sec = (sizeof(time_t) >= 8) ? INT64_MAX : (int64_t)INT32_MAX;
    if (add_sec >= max_time_sec - (int64_t)ts.tv_sec) {
        ts.tv_sec = (time_t)max_time_sec;
        ts.tv_nsec = 999999999L;
    } else {
        ts.tv_sec += (time_t)add_sec;
        ts.tv_nsec += (long)add_nsec;
        if (ts.tv_nsec >= 1000000000L) {
            if ((int64_t)ts.tv_sec < max_time_sec) {
                ts.tv_sec += 1;
                ts.tv_nsec -= 1000000000L;
            } else {
                ts.tv_nsec = 999999999L;
            }
        }
    }
    int rc = pthread_cond_timedwait(&bucket->cond, &bucket->mutex, &ts);
    bucket->waiters--;
    uint32_t cur = spl_phase_atomic_load_u32_seqcst(word);
    pthread_mutex_unlock(&bucket->mutex);
    if (rc == 0) {
        return 0;
    }
    if (rc == ETIMEDOUT) {
        return (cur != expected) ? 1 : 2;
    }
    return -1;
#endif
}

int64_t rt_phase_cell_wake_v1(int64_t word_ptr, int64_t count) {
    if (word_ptr == 0) {
        return -1;
    }
    uintptr_t addr = (uintptr_t)(uint64_t)word_ptr;
    if ((addr & (uintptr_t)3U) != 0) {
        return -1;
    }
    if (count == 0) {
        return 0;
    }
    spl_phase_atomic_seqcst_fence();

#if defined(__linux__)
    int wake_n = (count < 0 || count > (int64_t)INT_MAX) ? INT_MAX : (int)count;
    long r = syscall(SYS_futex, (void*)addr, FUTEX_WAKE_PRIVATE, wake_n, NULL, NULL, 0);
    if (r < 0) {
        return -1;
    }
    return (int64_t)r;
#elif defined(SPL_THREAD_WINDOWS)
    InitOnceExecuteOnce(&g_spl_win_wait_once, spl_win_phase_park_init_cb, NULL, NULL);
    if (g_spl_wait_on_address && g_spl_wake_by_address_single && g_spl_wake_by_address_all) {
        if (count == 1) {
            g_spl_wake_by_address_single((PVOID)addr);
            return 1;
        }
        g_spl_wake_by_address_all((PVOID)addr);
        return 1;
    }
    SplWinPhaseParkBucket* bucket = &g_spl_win_phase_buckets[spl_phase_bucket_index(addr)];
    AcquireSRWLockExclusive(&bucket->lock);
    uint32_t w = bucket->waiters;
    if (w > 0) {
        WakeAllConditionVariable(&bucket->cond);
    }
    ReleaseSRWLockExclusive(&bucket->lock);
    return (int64_t)w;
#else
    pthread_once(&g_spl_posix_phase_once, spl_posix_phase_buckets_init);
    SplPosixPhaseParkBucket* bucket = &g_spl_posix_phase_buckets[spl_phase_bucket_index(addr)];
    pthread_mutex_lock(&bucket->mutex);
    uint32_t w = bucket->waiters;
    if (w > 0) {
        pthread_cond_broadcast(&bucket->cond);
    }
    pthread_mutex_unlock(&bucket->mutex);
    return (int64_t)w;
#endif
}

#if defined(SIMPLE_RUNTIME_THREAD_RUST_OWNER)
#undef rt_phase_cell_wait_u32_v1
#undef rt_phase_cell_wake_v1
#endif

/* ================================================================
 * rt_pool_* — Runtime-owned closure task pool (native codegen)
 * ================================================================ */

typedef struct RtPoolTask {
    rt_closure_fn_t entry;
    int64_t closure_ptr;
    int64_t (*scalar_entry)(int64_t);
    int64_t scalar_input;
    int64_t (*boxed_entry)(int64_t, int64_t);
    int64_t boxed_closure;
    int zero_arg_returns_native_i64;
    int64_t result;
    int done;
    int joined;
    int released;
    int64_t public_handle;
    struct RtPoolStateV1* state_v1;
    struct RtPoolTask* next;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_t lock;
    pthread_cond_t done_cond;
#else
    CRITICAL_SECTION lock;
    CONDITION_VARIABLE done_cond;
#endif
} RtPoolTask;

static void rt_pool_task_lock(RtPoolTask* task) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&task->lock);
#else
    EnterCriticalSection(&task->lock);
#endif
}

static void rt_pool_task_unlock(RtPoolTask* task) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_unlock(&task->lock);
#else
    LeaveCriticalSection(&task->lock);
#endif
}

#define RT_POOL_V1_DIRECT_FUNCTION_MARKER INT64_C(0x5344495245435446)

static int64_t rt_pool_v1_scalar_task_dispatch(int64_t raw_task) {
    RtPoolTask* task = (RtPoolTask*)(intptr_t)raw_task;
    if (!task || !task->scalar_entry) return 0;
    return task->scalar_entry(task->scalar_input);
}

/* A compiled function value is either the direct-function record
 * [entry, MARKER] (raw i64 convention: an extern fn, an LLVM fn value) or a
 * registered runtime closure whose func_ptr is the boxed entry
 * `(closure, tagged...) -> tagged` (cranelift fn values and lambdas). The
 * pool adapts the closure at this boundary: tag the input, untag the
 * result. Anything else is refused at submit, never called. The closure is
 * pinned at submit (rt_closure_retain) and released once the task has run or
 * is disposed unrun, so the submitter's scope may end before the task runs.
 * Captured heap objects are not pinned. */
extern int64_t rt_closure_func_ptr(int64_t closure_value);
extern int64_t rt_closure_retain(int64_t closure_value);
extern int64_t rt_closure_release(int64_t closure_value);
extern int64_t rt_value_int(int64_t value);
extern int64_t rt_value_unbox_int(int64_t value);
#include "rt_pool_closure_result_abi_v1.h"

static int64_t spl_pool_v1_boxed_task_dispatch(int64_t raw_task) {
    RtPoolTask* task = (RtPoolTask*)(intptr_t)raw_task;
    if (!task || !task->boxed_entry) return 0;
    int64_t closure = task->boxed_closure;
    int64_t result = rt_value_unbox_int(task->boxed_entry(closure, rt_value_int(task->scalar_input)));
    /* The pin taken at submit ends with the run (exactly once: dispose skips a
     * task whose closure was already released here). */
    task->boxed_closure = 0;
    rt_closure_release(closure);
    return result;
}

/* Zero-argument boxed dispatch for rt_pool_submit: a registered closure's
 * func_ptr is the boxed entry `(closure) -> tagged`. */
static int64_t spl_pool_boxed0_task_dispatch(int64_t raw_task) {
    RtPoolTask* task = (RtPoolTask*)(intptr_t)raw_task;
    if (!task || !task->boxed_entry) return 0;
    int64_t closure = task->boxed_closure;
    int64_t (*entry0)(int64_t) = (int64_t (*)(int64_t))(intptr_t)task->boxed_entry;
    /* The original registered closure stays pinned through the call and decode. */
    int64_t result = entry0(closure);
    if (!task->zero_arg_returns_native_i64) result = rt_value_unbox_int(result);
    task->boxed_closure = 0;
    rt_closure_release(closure);
    return result;
}

typedef struct RtPoolStateV1 {
    int64_t capacity;
    int64_t outstanding;
    int64_t pending;
    int64_t running;
    int64_t completed;
    int closed;
    int destroying;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_t lock;
    pthread_cond_t changed;
#else
    CRITICAL_SECTION lock;
    CONDITION_VARIABLE changed;
#endif
} RtPoolStateV1;

/* V1 handles carry a generation and kind, and every lookup pins its object.
 * This registry is deliberately private: the legacy lane's small integer
 * handle table has neither generations nor lifetime pins. */
#define RT_POOL_V1_MAX_HANDLES 65536
#define RT_POOL_V1_MAX_CAPACITY 65534
typedef enum { RT_POOL_V1_FREE = 0, RT_POOL_V1_STATE = 1, RT_POOL_V1_TASK = 2 } RtPoolV1Kind;
typedef struct {
    void* ptr;
    uint32_t generation;
    uint32_t pins;
    RtPoolV1Kind kind;
    int removing;
} RtPoolV1HandleEntry;
static RtPoolV1HandleEntry g_pool_v1_handles[RT_POOL_V1_MAX_HANDLES];
#ifdef SPL_THREAD_PTHREAD
static pthread_mutex_t g_pool_v1_handle_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t g_pool_v1_handle_changed = PTHREAD_COND_INITIALIZER;
#else
static SRWLOCK g_pool_v1_handle_lock = SRWLOCK_INIT;
static CONDITION_VARIABLE g_pool_v1_handle_changed = CONDITION_VARIABLE_INIT;
#endif

static int64_t rt_pool_v1_handle_encode(uint32_t slot, uint32_t generation) {
    return (int64_t)(((uint64_t)generation << 32) | (uint64_t)slot);
}

static int rt_pool_v1_handle_decode(int64_t handle, uint32_t* slot, uint32_t* generation) {
    uint64_t raw = (uint64_t)handle;
    *slot = (uint32_t)(raw & 0xffffffffu);
    *generation = (uint32_t)(raw >> 32);
    return *slot > 0 && *slot < RT_POOL_V1_MAX_HANDLES && *generation != 0;
}

static int64_t rt_pool_v1_handle_alloc(RtPoolV1Kind kind, void* ptr) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_v1_handle_lock);
#else
    AcquireSRWLockExclusive(&g_pool_v1_handle_lock);
#endif
    int64_t handle = 0;
    for (uint32_t slot = 1; slot < RT_POOL_V1_MAX_HANDLES; slot++) {
        RtPoolV1HandleEntry* entry = &g_pool_v1_handles[slot];
        if (entry->kind == RT_POOL_V1_FREE && entry->ptr == NULL && !entry->removing) {
            entry->generation++;
            if (entry->generation == 0) entry->generation = 1;
            entry->ptr = ptr;
            entry->kind = kind;
            entry->pins = 0;
            handle = rt_pool_v1_handle_encode(slot, entry->generation);
            break;
        }
    }
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_unlock(&g_pool_v1_handle_lock);
#else
    ReleaseSRWLockExclusive(&g_pool_v1_handle_lock);
#endif
    return handle;
}

static void* rt_pool_v1_handle_acquire(int64_t handle, RtPoolV1Kind kind) {
    uint32_t slot, generation;
    if (!rt_pool_v1_handle_decode(handle, &slot, &generation)) return NULL;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_v1_handle_lock);
#else
    AcquireSRWLockExclusive(&g_pool_v1_handle_lock);
#endif
    RtPoolV1HandleEntry* entry = &g_pool_v1_handles[slot];
    void* ptr = NULL;
    if (!entry->removing && entry->kind == kind && entry->generation == generation && entry->ptr != NULL) {
        entry->pins++;
        ptr = entry->ptr;
    }
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_unlock(&g_pool_v1_handle_lock);
#else
    ReleaseSRWLockExclusive(&g_pool_v1_handle_lock);
#endif
    return ptr;
}

static void rt_pool_v1_handle_release(int64_t handle) {
    uint32_t slot, generation;
    if (!rt_pool_v1_handle_decode(handle, &slot, &generation)) return;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_v1_handle_lock);
#else
    AcquireSRWLockExclusive(&g_pool_v1_handle_lock);
#endif
    RtPoolV1HandleEntry* entry = &g_pool_v1_handles[slot];
    if (entry->generation == generation && entry->pins > 0) entry->pins--;
#ifdef SPL_THREAD_PTHREAD
    pthread_cond_broadcast(&g_pool_v1_handle_changed);
    pthread_mutex_unlock(&g_pool_v1_handle_lock);
#else
    WakeAllConditionVariable(&g_pool_v1_handle_changed);
    ReleaseSRWLockExclusive(&g_pool_v1_handle_lock);
#endif
}

static int rt_pool_v1_handle_remove(int64_t handle, RtPoolV1Kind kind, void* ptr) {
    uint32_t slot, generation;
    if (!rt_pool_v1_handle_decode(handle, &slot, &generation)) return 0;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_v1_handle_lock);
#else
    AcquireSRWLockExclusive(&g_pool_v1_handle_lock);
#endif
    RtPoolV1HandleEntry* entry = &g_pool_v1_handles[slot];
    if (entry->kind != kind || entry->generation != generation || entry->ptr != ptr || entry->removing) {
#ifdef SPL_THREAD_PTHREAD
        pthread_mutex_unlock(&g_pool_v1_handle_lock);
#else
        ReleaseSRWLockExclusive(&g_pool_v1_handle_lock);
#endif
        return 0;
    }
    entry->removing = 1;
    /* The remover owns one acquisition pin; wait for every competing caller. */
#ifdef SPL_THREAD_PTHREAD
    while (entry->pins > 1) pthread_cond_wait(&g_pool_v1_handle_changed, &g_pool_v1_handle_lock);
#else
    while (entry->pins > 1) SleepConditionVariableSRW(&g_pool_v1_handle_changed,
        &g_pool_v1_handle_lock, INFINITE, 0);
#endif
    entry->ptr = NULL;
    entry->kind = RT_POOL_V1_FREE;
    entry->pins = 0;
    entry->removing = 0;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_unlock(&g_pool_v1_handle_lock);
#else
    ReleaseSRWLockExclusive(&g_pool_v1_handle_lock);
#endif
    return 1;
}

#define RT_POOL_MAX_WORKERS 64

typedef struct RtPoolQueue {
    RtPoolTask* head;
    RtPoolTask* tail;
} RtPoolQueue;

typedef struct RtPoolWorkerArg {
    int worker_id;
} RtPoolWorkerArg;

static RtPoolQueue g_pool_queues[RT_POOL_MAX_WORKERS];
static int g_pool_started = 0;
static int g_pool_worker_count = 0;
static int g_pool_configured_worker_count = 0;
static int g_pool_next_worker = 0;
static int g_pool_busy_workers = 0;
static int g_pool_pending_tasks = 0;
static int g_pool_blocked_workers = 0;
static int64_t g_pool_submitted_tasks = 0;
static int64_t g_pool_completed_tasks = 0;

#if defined(_MSC_VER) && !defined(__clang__)
#define RT_POOL_TLS __declspec(thread)
#else
/* clang targeting windows-gnu (llvm-mingw) ignores __declspec(thread) with a
 * warning, silently making the variable process-global. */
#define RT_POOL_TLS _Thread_local
#endif
#ifdef SPL_THREAD_WINDOWS
static RT_POOL_TLS int g_pool_worker_tls = 0;
static RT_POOL_TLS int g_pool_worker_blocked_tls = 0;
#else
static __thread int g_pool_worker_tls = 0;
static __thread int g_pool_worker_blocked_tls = 0;
#endif

#ifdef SPL_THREAD_PTHREAD
static pthread_mutex_t g_pool_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t g_pool_not_empty = PTHREAD_COND_INITIALIZER;
#else
static CRITICAL_SECTION g_pool_lock;
static CONDITION_VARIABLE g_pool_not_empty;
static INIT_ONCE g_pool_once = INIT_ONCE_STATIC_INIT;
#endif

static int rt_pool_default_worker_count(void) {
    int64_t count = spl_thread_cpu_count();
    if (count < 1) return 1;
    if (count > 64) return 64;
    return (int)count;
}

#include "rt_pool_core.h"

static void* rt_pool_worker_main(void* raw);
#ifdef SPL_THREAD_WINDOWS
static DWORD WINAPI rt_pool_worker_main_win(LPVOID raw);
#endif

static int rt_pool_spawn_worker(int worker_id) {
    RtPoolWorkerArg* arg = (RtPoolWorkerArg*)SPL_MALLOC(sizeof(RtPoolWorkerArg), "rt_pool_worker_arg");
    if (!arg) return 0;
    arg->worker_id = worker_id;
#ifdef SPL_THREAD_PTHREAD
    pthread_t thread;
    SPL_NOTE_USER_THREADS();
    if (SIMPLE_XRAY_STARTUP_PTHREAD_CREATE_V1(&thread, NULL, rt_pool_worker_main, arg) == 0) {
        pthread_detach(thread);
        return 1;
    }
    SPL_FREE(arg);
    return 0;
#else
    HANDLE thread = CreateThread(NULL, 0, rt_pool_worker_main_win, arg, 0, NULL);
    if (thread) {
        CloseHandle(thread);
        return 1;
    }
    SPL_FREE(arg);
    return 0;
#endif
}

static void rt_pool_state_v1_started(RtPoolTask* task) {
    RtPoolStateV1* state = task ? task->state_v1 : NULL;
    if (!state) return;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&state->lock);
    if (state->pending > 0) state->pending--;
    state->running++;
    pthread_cond_broadcast(&state->changed);
    pthread_mutex_unlock(&state->lock);
#else
    EnterCriticalSection(&state->lock);
    if (state->pending > 0) state->pending--;
    state->running++;
    WakeAllConditionVariable(&state->changed);
    LeaveCriticalSection(&state->lock);
#endif
}

static void rt_pool_state_v1_completed(RtPoolTask* task) {
    RtPoolStateV1* state = task ? task->state_v1 : NULL;
    if (!state) return;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&state->lock);
    if (state->running > 0) state->running--;
    state->completed++;
    pthread_cond_broadcast(&state->changed);
    pthread_mutex_unlock(&state->lock);
#else
    EnterCriticalSection(&state->lock);
    if (state->running > 0) state->running--;
    state->completed++;
    WakeAllConditionVariable(&state->changed);
    LeaveCriticalSection(&state->lock);
#endif
}

/* Caller holds g_pool_lock. */
static RtPoolTask* rt_pool_take_task_locked(int worker_id) {
    int count = g_pool_worker_count > 0 ? g_pool_worker_count : 1;
    RtPoolTask* task = rt_pool_queue_pop_head(&g_pool_queues[worker_id % count]);
    for (int offset = 1; task == NULL && offset < count; offset++) {
        int victim = (worker_id + offset) % count;
        task = rt_pool_queue_pop_head(&g_pool_queues[victim]);
    }
    if (task != NULL) {
        if (g_pool_pending_tasks > 0) g_pool_pending_tasks--;
        g_pool_busy_workers++;
    }
    return task;
}

static RtPoolTask* rt_pool_pop_task(int worker_id) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_lock);
    while (!rt_pool_has_tasks_locked()) {
        pthread_cond_wait(&g_pool_not_empty, &g_pool_lock);
    }
    RtPoolTask* task = rt_pool_take_task_locked(worker_id);
    pthread_mutex_unlock(&g_pool_lock);
    if (task != NULL) rt_pool_state_v1_started(task);
    return task;
#else
    EnterCriticalSection(&g_pool_lock);
    while (!rt_pool_has_tasks_locked()) {
        SleepConditionVariableCS(&g_pool_not_empty, &g_pool_lock, INFINITE);
    }
    RtPoolTask* task = rt_pool_take_task_locked(worker_id);
    LeaveCriticalSection(&g_pool_lock);
    if (task != NULL) rt_pool_state_v1_started(task);
    return task;
#endif
}

static void rt_pool_complete_task(RtPoolTask* task, int64_t result) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_lock);
    if (g_pool_busy_workers > 0) g_pool_busy_workers--;
    g_pool_completed_tasks++;
    pthread_mutex_unlock(&g_pool_lock);
    pthread_mutex_lock(&task->lock);
    task->result = result;
    task->done = 1;
    /* Publish state completion while the task is still pinned by its lock.
     * A waiter may release and free the task immediately after done becomes
     * observable. */
    rt_pool_state_v1_completed(task);
    pthread_cond_broadcast(&task->done_cond);
    pthread_mutex_unlock(&task->lock);
#else
    EnterCriticalSection(&g_pool_lock);
    if (g_pool_busy_workers > 0) g_pool_busy_workers--;
    g_pool_completed_tasks++;
    LeaveCriticalSection(&g_pool_lock);
    EnterCriticalSection(&task->lock);
    task->result = result;
    task->done = 1;
    rt_pool_state_v1_completed(task);
    WakeAllConditionVariable(&task->done_cond);
    LeaveCriticalSection(&task->lock);
#endif
}

static void* rt_pool_worker_main(void* raw) {
    RtPoolWorkerArg* arg = (RtPoolWorkerArg*)raw;
    int worker_id = arg ? arg->worker_id : 0;
    if (arg) SPL_FREE(arg);
#if defined(SIMPLE_XRAY_CONTEXT_HOOKS_V1)
    RtXrayThreadAttachmentV1 attachment = {
        .attached = simple_xray_thread_attach_v1() == 1};
    pthread_cleanup_push(rt_xray_thread_attachment_cleanup_v1, &attachment);
#endif
    g_pool_worker_tls = 1;
    g_pool_worker_blocked_tls = 0;
    for (;;) {
        RtPoolTask* task = rt_pool_pop_task(worker_id);
        if (task && task->entry) {
#if defined(SIMPLE_XRAY_CONTEXT_HOOKS_V1)
            if (rt_xray_thread_task_root_v1() == 1) attachment.attached = 1;
#endif
            rt_pool_complete_task(task, task->entry(task->closure_ptr));
        }
    }
#if defined(SIMPLE_XRAY_CONTEXT_HOOKS_V1)
    pthread_cleanup_pop(1);
#endif
    return NULL;
}

#ifdef SPL_THREAD_WINDOWS
static DWORD WINAPI rt_pool_worker_main_win(LPVOID raw) {
    rt_pool_worker_main(raw);
    return 0;
}

static BOOL CALLBACK rt_pool_init_once(PINIT_ONCE once, PVOID param, PVOID* context) {
    (void)once; (void)param; (void)context;
    InitializeCriticalSection(&g_pool_lock);
    InitializeConditionVariable(&g_pool_not_empty);
    return TRUE;
}
#endif

static int rt_pool_start(void) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_lock);
    if (g_pool_started) {
        int count = g_pool_worker_count;
        pthread_mutex_unlock(&g_pool_lock);
        return count;
    }
    g_pool_started = 1;
    g_pool_worker_count = rt_pool_effective_worker_count();
    pthread_mutex_unlock(&g_pool_lock);

    int requested = g_pool_worker_count;
    int started = 0;
    for (int i = 0; i < requested; i++) {
        if (rt_pool_spawn_worker(started)) started++;
    }
    pthread_mutex_lock(&g_pool_lock);
    g_pool_worker_count = started;
    pthread_mutex_unlock(&g_pool_lock);
    return started;
#else
    InitOnceExecuteOnce(&g_pool_once, rt_pool_init_once, NULL, NULL);
    EnterCriticalSection(&g_pool_lock);
    if (g_pool_started) {
        int count = g_pool_worker_count;
        LeaveCriticalSection(&g_pool_lock);
        return count;
    }
    g_pool_started = 1;
    g_pool_worker_count = rt_pool_effective_worker_count();
    LeaveCriticalSection(&g_pool_lock);

    int requested = g_pool_worker_count;
    int started = 0;
    for (int i = 0; i < requested; i++) {
        if (rt_pool_spawn_worker(started)) started++;
    }
    EnterCriticalSection(&g_pool_lock);
    g_pool_worker_count = started;
    LeaveCriticalSection(&g_pool_lock);
    return started;
#endif
}

static void rt_pool_mark_worker_blocked(void) {
#ifdef SPL_THREAD_PTHREAD
    if (!g_pool_worker_tls || g_pool_worker_blocked_tls) return;
    pthread_mutex_lock(&g_pool_lock);
    g_pool_blocked_workers++;
    pthread_mutex_unlock(&g_pool_lock);
    g_pool_worker_blocked_tls = 1;
#else
    if (!g_pool_worker_tls || g_pool_worker_blocked_tls) return;
    EnterCriticalSection(&g_pool_lock);
    g_pool_blocked_workers++;
    LeaveCriticalSection(&g_pool_lock);
    g_pool_worker_blocked_tls = 1;
#endif
}

static void rt_pool_mark_worker_unblocked(void) {
#ifdef SPL_THREAD_PTHREAD
    if (!g_pool_worker_tls || !g_pool_worker_blocked_tls) return;
    pthread_mutex_lock(&g_pool_lock);
    if (g_pool_blocked_workers > 0) g_pool_blocked_workers--;
    pthread_mutex_unlock(&g_pool_lock);
    g_pool_worker_blocked_tls = 0;
#else
    if (!g_pool_worker_tls || !g_pool_worker_blocked_tls) return;
    EnterCriticalSection(&g_pool_lock);
    if (g_pool_blocked_workers > 0) g_pool_blocked_workers--;
    LeaveCriticalSection(&g_pool_lock);
    g_pool_worker_blocked_tls = 0;
#endif
}

static int rt_pool_maybe_spawn_compensation_worker(void) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_lock);
    int should_spawn =
        g_pool_started &&
        g_pool_pending_tasks > 0 &&
        g_pool_blocked_workers > 0 &&
        g_pool_worker_count < RT_POOL_MAX_WORKERS;
    int worker_id = g_pool_worker_count;
    pthread_mutex_unlock(&g_pool_lock);

    if (!should_spawn) return 0;
    if (!rt_pool_spawn_worker(worker_id)) return 0;

    pthread_mutex_lock(&g_pool_lock);
    if (g_pool_worker_count == worker_id) {
        g_pool_worker_count++;
    }
    int spawned = g_pool_worker_count > worker_id ? 1 : 0;
    pthread_mutex_unlock(&g_pool_lock);
    return spawned;
#else
    InitOnceExecuteOnce(&g_pool_once, rt_pool_init_once, NULL, NULL);
    EnterCriticalSection(&g_pool_lock);
    int should_spawn =
        g_pool_started &&
        g_pool_pending_tasks > 0 &&
        g_pool_blocked_workers > 0 &&
        g_pool_worker_count < RT_POOL_MAX_WORKERS;
    int worker_id = g_pool_worker_count;
    LeaveCriticalSection(&g_pool_lock);

    if (!should_spawn) return 0;
    if (!rt_pool_spawn_worker(worker_id)) return 0;

    EnterCriticalSection(&g_pool_lock);
    if (g_pool_worker_count == worker_id) {
        g_pool_worker_count++;
    }
    int spawned = g_pool_worker_count > worker_id ? 1 : 0;
    LeaveCriticalSection(&g_pool_lock);
    return spawned;
#endif
}

int64_t rt_pool_set_parallelism(int64_t workers) {
    int requested = rt_pool_clamp_worker_count(workers);
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_lock);
    if (!g_pool_started) {
        g_pool_configured_worker_count = requested;
        g_pool_worker_count = requested;
        pthread_mutex_unlock(&g_pool_lock);
        return requested;
    }
    int current = g_pool_worker_count;
    if (requested <= current) {
        pthread_mutex_unlock(&g_pool_lock);
        return current;
    }
    pthread_mutex_unlock(&g_pool_lock);
#else
    InitOnceExecuteOnce(&g_pool_once, rt_pool_init_once, NULL, NULL);
    EnterCriticalSection(&g_pool_lock);
    if (!g_pool_started) {
        g_pool_configured_worker_count = requested;
        g_pool_worker_count = requested;
        LeaveCriticalSection(&g_pool_lock);
        return requested;
    }
    int current = g_pool_worker_count;
    if (requested <= current) {
        LeaveCriticalSection(&g_pool_lock);
        return current;
    }
    LeaveCriticalSection(&g_pool_lock);
#endif
    int added = 0;
    for (int i = current; i < requested; i++) {
        if (rt_pool_spawn_worker(current + added)) added++;
    }
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_lock);
    g_pool_worker_count += added;
    int actual = g_pool_worker_count;
    pthread_mutex_unlock(&g_pool_lock);
#else
    EnterCriticalSection(&g_pool_lock);
    g_pool_worker_count += added;
    int actual = g_pool_worker_count;
    LeaveCriticalSection(&g_pool_lock);
#endif
    return actual;
}

int64_t rt_pool_get_parallelism(void) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_lock);
    int count = g_pool_started ? g_pool_worker_count : rt_pool_effective_worker_count();
    pthread_mutex_unlock(&g_pool_lock);
    return count;
#else
    InitOnceExecuteOnce(&g_pool_once, rt_pool_init_once, NULL, NULL);
    EnterCriticalSection(&g_pool_lock);
    int count = g_pool_started ? g_pool_worker_count : rt_pool_effective_worker_count();
    LeaveCriticalSection(&g_pool_lock);
    return count;
#endif
}

static void rt_pool_push_task(RtPoolTask* task) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_lock);
    int count = g_pool_worker_count > 0 ? g_pool_worker_count : 1;
    int target = g_pool_next_worker % count;
    g_pool_next_worker = (g_pool_next_worker + 1) % count;
    rt_pool_queue_push_tail(&g_pool_queues[target], task);
    g_pool_submitted_tasks++;
    g_pool_pending_tasks++;
    pthread_cond_signal(&g_pool_not_empty);
    pthread_mutex_unlock(&g_pool_lock);
    rt_pool_maybe_spawn_compensation_worker();
#else
    EnterCriticalSection(&g_pool_lock);
    int count = g_pool_worker_count > 0 ? g_pool_worker_count : 1;
    int target = g_pool_next_worker % count;
    g_pool_next_worker = (g_pool_next_worker + 1) % count;
    rt_pool_queue_push_tail(&g_pool_queues[target], task);
    g_pool_submitted_tasks++;
    g_pool_pending_tasks++;
    WakeConditionVariable(&g_pool_not_empty);
    LeaveCriticalSection(&g_pool_lock);
    rt_pool_maybe_spawn_compensation_worker();
#endif
}

int64_t rt_pool_uses_global_fifo_queue(void) {
    return 0;
}

int64_t rt_pool_uses_work_stealing(void) {
    return 1;
}

/* Kept out of line so the per-loop-back-edge rt_pool_safepoint call on a
 * non-worker thread is a TLS load and a return, with no stack frame. */
static RT_POOL_NOINLINE int64_t pool_safepoint_yield_worker(void) {
    rt_pool_mark_worker_blocked();
    int64_t spawned = rt_pool_maybe_spawn_compensation_worker();
#ifdef SPL_THREAD_PTHREAD
    sched_yield();
#else
    Sleep(0);
#endif
    rt_pool_mark_worker_unblocked();
    return spawned;
}

int64_t rt_pool_safepoint(void) {
    if (RT_POOL_UNLIKELY(!g_pool_worker_tls)) return 0;
    return pool_safepoint_yield_worker();
}

/* Nonzero when the calling thread is a pool worker. The answer is constant
 * for the life of a thread: the flag is set once, in rt_pool_worker_main
 * before the first task runs, and never cleared. Compiled code may therefore
 * read it once per function activation and skip the per-back-edge
 * rt_pool_safepoint call (a no-op on every other thread) while it is 0. */
int64_t rt_pool_worker_active(void) {
    return g_pool_worker_tls ? 1 : 0;
}

int64_t rt_pool_submit(int64_t arg0, int64_t arg1) {
    int64_t closure_ptr = (arg1 != 0) ? arg1 : arg0;
    if (!closure_ptr) return 0;
    /* A native Simple closure value is a TAG_HEAP-tagged RtCoreClosure whose
     * first word is not an entry: dispatch it boxed, pinned until it runs. */
    int64_t boxed = rt_closure_func_ptr(closure_ptr);
    rt_closure_fn_t fn_ptr = NULL;
    if (boxed) {
        if (!rt_closure_retain(closure_ptr)) return 0;
    } else {
        /* Legacy raw record: first word is `int64_t entry(record)`. */
        if (((uint64_t)closure_ptr) & 7ULL) return 0;
        fn_ptr = *(rt_closure_fn_t*)(intptr_t)closure_ptr;
        if (!fn_ptr) return 0;
    }

    RtPoolTask* task = (RtPoolTask*)SPL_MALLOC(sizeof(RtPoolTask), "rt_pool_task");
    if (!task) {
        if (boxed) rt_closure_release(closure_ptr);
        return 0;
    }
    memset(task, 0, sizeof(*task));
    if (boxed) {
        task->boxed_entry = (int64_t (*)(int64_t, int64_t))(intptr_t)boxed;
        task->boxed_closure = closure_ptr;
        task->zero_arg_returns_native_i64 = spl_pool_closure_returns_native_i64(closure_ptr);
        task->entry = spl_pool_boxed0_task_dispatch;
        task->closure_ptr = (int64_t)(intptr_t)task;
    } else {
        task->entry = fn_ptr;
        task->closure_ptr = closure_ptr;
    }
    task->result = 0;
    task->done = 0;
    task->joined = 0;
    task->released = 0;
    task->public_handle = 0;
    task->state_v1 = NULL;
    task->next = NULL;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_init(&task->lock, NULL);
    pthread_cond_init(&task->done_cond, NULL);
#else
    InitializeCriticalSection(&task->lock);
    InitializeConditionVariable(&task->done_cond);
#endif

    int64_t handle = alloc_handle(HANDLE_POOL_TASK, task);
    if (!handle) {
#ifdef SPL_THREAD_PTHREAD
        pthread_cond_destroy(&task->done_cond);
        pthread_mutex_destroy(&task->lock);
#else
        DeleteCriticalSection(&task->lock);
#endif
        if (task->boxed_closure) rt_closure_release(task->boxed_closure);
        SPL_FREE(task);
        return 0;
    }

    if (rt_pool_start() <= 0) {
#ifdef SPL_THREAD_PTHREAD
        pthread_mutex_lock(&g_pool_lock);
        g_pool_submitted_tasks++;
        pthread_mutex_unlock(&g_pool_lock);
#else
        InitOnceExecuteOnce(&g_pool_once, rt_pool_init_once, NULL, NULL);
        EnterCriticalSection(&g_pool_lock);
        g_pool_submitted_tasks++;
        LeaveCriticalSection(&g_pool_lock);
#endif
        rt_pool_complete_task(task, task->entry(task->closure_ptr));
        return handle;
    }

    rt_pool_push_task(task);
    return handle;
}

int64_t rt_pool_is_done(int64_t handle) {
    RtPoolTask* task = (RtPoolTask*)get_handle(handle, HANDLE_POOL_TASK);
    if (!task) return 1;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&task->lock);
    int done = task->done;
    pthread_mutex_unlock(&task->lock);
#else
    EnterCriticalSection(&task->lock);
    int done = task->done;
    LeaveCriticalSection(&task->lock);
#endif
    return done ? 1 : 0;
}

int64_t rt_pool_join(int64_t handle) {
    RtPoolTask* task = (RtPoolTask*)get_handle(handle, HANDLE_POOL_TASK);
    if (!task) return 0;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&task->lock);
    while (!task->done) {
        pthread_cond_wait(&task->done_cond, &task->lock);
    }
    int64_t result = task->result;
    pthread_mutex_unlock(&task->lock);
    pthread_cond_destroy(&task->done_cond);
    pthread_mutex_destroy(&task->lock);
#else
    EnterCriticalSection(&task->lock);
    while (!task->done) {
        SleepConditionVariableCS(&task->done_cond, &task->lock, INFINITE);
    }
    int64_t result = task->result;
    LeaveCriticalSection(&task->lock);
    DeleteCriticalSection(&task->lock);
#endif
    SPL_FREE(task);
    free_handle(handle);
    return result;
}

static void rt_pool_v1_task_dispose(RtPoolTask* task) {
    if (!task) return;
    /* Never ran (refused, or handle allocation failed): drop the submit pin. */
    if (task->boxed_closure) rt_closure_release(task->boxed_closure);
#ifdef SPL_THREAD_PTHREAD
    pthread_cond_destroy(&task->done_cond);
    pthread_mutex_destroy(&task->lock);
#else
    DeleteCriticalSection(&task->lock);
#endif
    SPL_FREE(task);
}

static RtPoolTask* rt_pool_v1_scalar_task_create(int64_t kind, int64_t function_value, int64_t input) {
    /* Decoded by the submitter's declared kind, never by the word's value
     * (pool_native_function_payload_value_heuristic_2026-11-06); bare native
     * compiled function pointers in executable segments are admitted on
     * RT_WORKER_CLOSURE_VALUE just like spl_worker_callable. */
    int is_direct = 0;
    int64_t scalar_addr = 0;
    int64_t boxed = 0;
    if (!rt_pool_resolve_scalar_callable_v1(
            kind, function_value, RT_POOL_V1_DIRECT_FUNCTION_MARKER,
            &is_direct, &scalar_addr, &boxed)) {
        return NULL;
    }
    /* The task runs later, possibly after the submitter's scope ended: pin
     * the closure until the task has run (or is disposed unrun). */
    if (!is_direct && !rt_closure_retain(function_value)) return NULL;
    RtPoolTask* task = (RtPoolTask*)SPL_MALLOC(sizeof(RtPoolTask), "rt_pool_v1_task");
    if (!task) {
        if (!is_direct) rt_closure_release(function_value);
        return NULL;
    }
    memset(task, 0, sizeof(*task));
    task->scalar_input = input;
    if (is_direct) {
        task->scalar_entry = (int64_t (*)(int64_t))(intptr_t)scalar_addr;
        task->entry = rt_pool_v1_scalar_task_dispatch;
    } else {
        task->boxed_entry = (int64_t (*)(int64_t, int64_t))(intptr_t)boxed;
        task->boxed_closure = function_value;
        task->entry = spl_pool_v1_boxed_task_dispatch;
    }
    task->closure_ptr = (int64_t)(intptr_t)task;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_init(&task->lock, NULL);
    pthread_cond_init(&task->done_cond, NULL);
#else
    InitializeCriticalSection(&task->lock);
    InitializeConditionVariable(&task->done_cond);
#endif
    return task;
}

int64_t rt_pool_state_create_v1(int64_t capacity) {
    if (capacity < 1 || capacity > RT_POOL_V1_MAX_CAPACITY) return 0;
    RtPoolStateV1* state = (RtPoolStateV1*)SPL_MALLOC(sizeof(RtPoolStateV1), "rt_pool_v1_state");
    if (!state) return 0;
    memset(state, 0, sizeof(*state));
    state->capacity = capacity;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_init(&state->lock, NULL);
    pthread_cond_init(&state->changed, NULL);
#else
    InitializeCriticalSection(&state->lock);
    InitializeConditionVariable(&state->changed);
#endif
    int64_t handle = rt_pool_v1_handle_alloc(RT_POOL_V1_STATE, state);
    if (!handle) {
#ifdef SPL_THREAD_PTHREAD
        pthread_cond_destroy(&state->changed);
        pthread_mutex_destroy(&state->lock);
#else
        DeleteCriticalSection(&state->lock);
#endif
        SPL_FREE(state);
    }
    return handle;
}

/* Pool submit with an explicit function-value kind (RT_WORKER_CLOSURE_*),
 * chosen by the submitter: ADDRESS for a machine-address record (runtime and
 * test callers), VALUE for a tagged Simple function value. Unknown kinds and
 * tags are rejected (-3). Twin of runtime_pool.c.
 * Counter ordering is intentionally NOT shared (rt_pool_core.h): this lane
 * decides rejection and bumps outstanding/pending in one locked step, then
 * rolls back inline if the refcounted v1 handle alloc fails; runtime_pool.c
 * rolls back through rt_pool_submit_rollback after a close-wait on its slot
 * table. Keep each lane's sequence matched to its own handle table. */
int64_t rt_pool_state_try_submit_i64_kind_v1(int64_t state_handle, int64_t kind, int64_t entry_fn, int64_t input_i64) {
    RtPoolStateV1* state = (RtPoolStateV1*)rt_pool_v1_handle_acquire(state_handle, RT_POOL_V1_STATE);
    if (!state) return -3;
    RtPoolTask* task = rt_pool_v1_scalar_task_create(kind, entry_fn, input_i64);
    if (!task) {
        rt_pool_v1_handle_release(state_handle);
        return -3;
    }
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&state->lock);
#else
    EnterCriticalSection(&state->lock);
#endif
    int rejection = state->closed || state->destroying ? -2 :
        (state->outstanding >= state->capacity ? -1 : 0);
    if (!rejection) {
        task->state_v1 = state;
        state->outstanding++;
        state->pending++;
    }
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_unlock(&state->lock);
#else
    LeaveCriticalSection(&state->lock);
#endif
    if (rejection) {
        rt_pool_v1_task_dispose(task);
        rt_pool_v1_handle_release(state_handle);
        return rejection;
    }
    int64_t task_handle = rt_pool_v1_handle_alloc(RT_POOL_V1_TASK, task);
    if (!task_handle) {
#ifdef SPL_THREAD_PTHREAD
        pthread_mutex_lock(&state->lock);
#else
        EnterCriticalSection(&state->lock);
#endif
        state->outstanding--;
        state->pending--;
#ifdef SPL_THREAD_PTHREAD
        pthread_mutex_unlock(&state->lock);
#else
        LeaveCriticalSection(&state->lock);
#endif
        rt_pool_v1_task_dispose(task);
        rt_pool_v1_handle_release(state_handle);
        return -3;
    }
    task->public_handle = task_handle;
    if (rt_pool_start() <= 0) {
#ifdef SPL_THREAD_PTHREAD
        pthread_mutex_lock(&g_pool_lock);
        g_pool_submitted_tasks++;
        pthread_mutex_unlock(&g_pool_lock);
#else
        InitOnceExecuteOnce(&g_pool_once, rt_pool_init_once, NULL, NULL);
        EnterCriticalSection(&g_pool_lock);
        g_pool_submitted_tasks++;
        LeaveCriticalSection(&g_pool_lock);
#endif
        rt_pool_state_v1_started(task);
        rt_pool_complete_task(task, task->entry(task->closure_ptr));
    } else {
        rt_pool_push_task(task);
    }
    rt_pool_v1_handle_release(state_handle);
    return task_handle;
}

/* Simple-facing legacy entry (extern name kept for deployed binaries): the
 * Simple pool facade passes a tagged function value, so the kind is VALUE. */
int64_t rt_pool_state_try_submit_i64_v1(int64_t state_handle, int64_t entry_fn, int64_t input_i64) {
    return rt_pool_state_try_submit_i64_kind_v1(state_handle, RT_WORKER_CLOSURE_VALUE, entry_fn, input_i64);
}

int64_t rt_pool_task_status_i64_v1(int64_t task_handle) {
    RtPoolTask* task = (RtPoolTask*)rt_pool_v1_handle_acquire(task_handle, RT_POOL_V1_TASK);
    if (!task) return -1;
    rt_pool_task_lock(task);
    int64_t status = task->released ? 3 : (task->joined ? 2 : (task->done ? 1 : 0));
    rt_pool_task_unlock(task);
    rt_pool_v1_handle_release(task_handle);
    return status;
}

int64_t rt_pool_task_join_i64_v1(int64_t task_handle) {
    RtPoolTask* task = (RtPoolTask*)rt_pool_v1_handle_acquire(task_handle, RT_POOL_V1_TASK);
    if (!task) return 0;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&task->lock);
    while (!task->done) pthread_cond_wait(&task->done_cond, &task->lock);
#else
    EnterCriticalSection(&task->lock);
    while (!task->done) SleepConditionVariableCS(&task->done_cond, &task->lock, INFINITE);
#endif
    task->joined = 1;
    int64_t result = task->result;
    rt_pool_task_unlock(task);
    rt_pool_v1_handle_release(task_handle);
    return result;
}

int64_t rt_pool_task_release_i64_v1(int64_t task_handle) {
    RtPoolTask* task = (RtPoolTask*)rt_pool_v1_handle_acquire(task_handle, RT_POOL_V1_TASK);
    if (!task || !task->state_v1) return -1;
    RtPoolStateV1* state = task->state_v1;
    rt_pool_task_lock(task);
    int rejection = !task->done ? -3 : (task->released ? -2 : 0);
    if (!rejection) task->released = 1;
    rt_pool_task_unlock(task);
    if (rejection) {
        rt_pool_v1_handle_release(task_handle);
        return rejection;
    }
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&state->lock);
#else
    EnterCriticalSection(&state->lock);
#endif
    if (state->outstanding > 0) state->outstanding--;
#ifdef SPL_THREAD_PTHREAD
    pthread_cond_broadcast(&state->changed);
    pthread_mutex_unlock(&state->lock);
#else
    WakeAllConditionVariable(&state->changed);
    LeaveCriticalSection(&state->lock);
#endif
    if (!rt_pool_v1_handle_remove(task_handle, RT_POOL_V1_TASK, task)) {
        rt_pool_v1_handle_release(task_handle);
        return -1;
    }
    rt_pool_v1_task_dispose(task);
    return 1;
}

int64_t rt_pool_state_close_v1(int64_t state_handle) {
    RtPoolStateV1* state = (RtPoolStateV1*)rt_pool_v1_handle_acquire(state_handle, RT_POOL_V1_STATE);
    if (!state) return 0;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&state->lock);
    state->closed = 1;
    pthread_cond_broadcast(&state->changed);
    pthread_mutex_unlock(&state->lock);
#else
    EnterCriticalSection(&state->lock);
    state->closed = 1;
    WakeAllConditionVariable(&state->changed);
    LeaveCriticalSection(&state->lock);
#endif
    rt_pool_v1_handle_release(state_handle);
    return 1;
}

int64_t rt_pool_state_join_idle_v1(int64_t state_handle) {
    RtPoolStateV1* state = (RtPoolStateV1*)rt_pool_v1_handle_acquire(state_handle, RT_POOL_V1_STATE);
    if (!state) return 0;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&state->lock);
    while (state->pending > 0 || state->running > 0) pthread_cond_wait(&state->changed, &state->lock);
    pthread_mutex_unlock(&state->lock);
#else
    EnterCriticalSection(&state->lock);
    while (state->pending > 0 || state->running > 0)
        SleepConditionVariableCS(&state->changed, &state->lock, INFINITE);
    LeaveCriticalSection(&state->lock);
#endif
    rt_pool_v1_handle_release(state_handle);
    return 1;
}

static int64_t rt_pool_state_counter_v1(int64_t state_handle, int which) {
    RtPoolStateV1* state = (RtPoolStateV1*)rt_pool_v1_handle_acquire(state_handle, RT_POOL_V1_STATE);
    if (!state) return -1;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&state->lock);
#else
    EnterCriticalSection(&state->lock);
#endif
    int64_t value = which == 0 ? state->outstanding :
        (which == 1 ? state->pending : (which == 2 ? state->running : state->completed));
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_unlock(&state->lock);
#else
    LeaveCriticalSection(&state->lock);
#endif
    rt_pool_v1_handle_release(state_handle);
    return value;
}

int64_t rt_pool_state_outstanding_v1(int64_t state_handle) { return rt_pool_state_counter_v1(state_handle, 0); }
int64_t rt_pool_state_pending_v1(int64_t state_handle) { return rt_pool_state_counter_v1(state_handle, 1); }
int64_t rt_pool_state_running_v1(int64_t state_handle) { return rt_pool_state_counter_v1(state_handle, 2); }
int64_t rt_pool_state_completed_v1(int64_t state_handle) { return rt_pool_state_counter_v1(state_handle, 3); }

int64_t rt_pool_state_destroy_v1(int64_t state_handle) {
    RtPoolStateV1* state = (RtPoolStateV1*)rt_pool_v1_handle_acquire(state_handle, RT_POOL_V1_STATE);
    if (!state) return 0;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&state->lock);
#else
    EnterCriticalSection(&state->lock);
#endif
    int can_destroy = state->closed && !state->destroying && state->outstanding == 0 &&
        state->pending == 0 && state->running == 0;
    if (can_destroy) state->destroying = 1;
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_unlock(&state->lock);
#else
    LeaveCriticalSection(&state->lock);
#endif
    if (!can_destroy) {
        rt_pool_v1_handle_release(state_handle);
        return 0;
    }
    if (!rt_pool_v1_handle_remove(state_handle, RT_POOL_V1_STATE, state)) {
        rt_pool_v1_handle_release(state_handle);
        return 0;
    }
#ifdef SPL_THREAD_PTHREAD
    pthread_cond_destroy(&state->changed);
    pthread_mutex_destroy(&state->lock);
#else
    DeleteCriticalSection(&state->lock);
#endif
    SPL_FREE(state);
    return 1;
}

int64_t rt_pool_submitted_count(void) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_lock);
    int64_t count = g_pool_submitted_tasks;
    pthread_mutex_unlock(&g_pool_lock);
    return count;
#else
    InitOnceExecuteOnce(&g_pool_once, rt_pool_init_once, NULL, NULL);
    EnterCriticalSection(&g_pool_lock);
    int64_t count = g_pool_submitted_tasks;
    LeaveCriticalSection(&g_pool_lock);
    return count;
#endif
}

int64_t rt_pool_completed_count(void) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_lock);
    int64_t count = g_pool_completed_tasks;
    pthread_mutex_unlock(&g_pool_lock);
    return count;
#else
    InitOnceExecuteOnce(&g_pool_once, rt_pool_init_once, NULL, NULL);
    EnterCriticalSection(&g_pool_lock);
    int64_t count = g_pool_completed_tasks;
    LeaveCriticalSection(&g_pool_lock);
    return count;
#endif
}

int64_t rt_pool_pending_count(void) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_lock);
    int64_t count = g_pool_pending_tasks;
    pthread_mutex_unlock(&g_pool_lock);
    return count;
#else
    InitOnceExecuteOnce(&g_pool_once, rt_pool_init_once, NULL, NULL);
    EnterCriticalSection(&g_pool_lock);
    int64_t count = g_pool_pending_tasks;
    LeaveCriticalSection(&g_pool_lock);
    return count;
#endif
}

int64_t rt_pool_busy_count(void) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_lock);
    int64_t count = g_pool_busy_workers;
    pthread_mutex_unlock(&g_pool_lock);
    return count;
#else
    InitOnceExecuteOnce(&g_pool_once, rt_pool_init_once, NULL, NULL);
    EnterCriticalSection(&g_pool_lock);
    int64_t count = g_pool_busy_workers;
    LeaveCriticalSection(&g_pool_lock);
    return count;
#endif
}

int64_t rt_pool_blocked_count(void) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_lock(&g_pool_lock);
    int64_t count = g_pool_blocked_workers;
    pthread_mutex_unlock(&g_pool_lock);
    return count;
#else
    InitOnceExecuteOnce(&g_pool_once, rt_pool_init_once, NULL, NULL);
    EnterCriticalSection(&g_pool_lock);
    int64_t count = g_pool_blocked_workers;
    LeaveCriticalSection(&g_pool_lock);
    return count;
#endif
}

bool spl_thread_detach(spl_thread_handle handle) {
#ifdef SPL_THREAD_PTHREAD
    pthread_t* thread = (pthread_t*)get_handle(handle, HANDLE_THREAD);
    if (!thread) {
        return false;
    }

    bool success = (pthread_detach(*thread) == 0);
    SPL_FREE(thread);
    free_handle(handle);
    return success;

#else  /* Windows */
    HANDLE thread = (HANDLE)get_handle(handle, HANDLE_THREAD);
    if (!thread) {
        return false;
    }

    CloseHandle(thread);
    free_handle(handle);
    return true;
#endif
}

int64_t spl_thread_current_id(void) {
#ifdef SPL_THREAD_PTHREAD
    return (int64_t)pthread_self();
#else
    return (int64_t)GetCurrentThreadId();
#endif
}

void spl_thread_sleep(int64_t millis) {
    if (millis <= 0) {
        return;
    }

#ifdef SPL_THREAD_PTHREAD
    struct timespec ts;
    ts.tv_sec = millis / 1000;
    ts.tv_nsec = (millis % 1000) * 1000000;
    nanosleep(&ts, NULL);
#else
    Sleep((DWORD)millis);
#endif
}

void spl_thread_yield(void) {
#ifdef SPL_THREAD_PTHREAD
    sched_yield();
#else
    SwitchToThread();
#endif
}

/* ================================================================
 * Mutex
 * ================================================================ */

#ifdef SPL_THREAD_PTHREAD
/* Resolves a pthread handle; NULL means invalid, and callers report failure. */
static pthread_mutex_t* pthread_mutex_of(spl_mutex_handle handle) {
    return (pthread_mutex_t*)get_handle(handle, HANDLE_MUTEX);
}

static pthread_cond_t* pthread_cond_of(spl_condvar_handle handle) {
    return (pthread_cond_t*)get_handle(handle, HANDLE_CONDVAR);
}
#endif

spl_mutex_handle spl_mutex_create(void) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_t* mutex = (pthread_mutex_t*)SPL_MALLOC(sizeof(pthread_mutex_t), "mutex");
    if (!mutex) {
        return 0;
    }

    if (pthread_mutex_init(mutex, NULL) != 0) {
        SPL_FREE(mutex);
        return 0;
    }

    return alloc_handle(HANDLE_MUTEX, mutex);

#else  /* Windows */
    CRITICAL_SECTION* cs = (CRITICAL_SECTION*)SPL_MALLOC(sizeof(CRITICAL_SECTION), "cs_mutex");
    if (!cs) {
        return 0;
    }

    InitializeCriticalSection(cs);
    return alloc_handle(HANDLE_MUTEX, cs);
#endif
}

bool spl_mutex_lock(spl_mutex_handle handle) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_t* mutex = pthread_mutex_of(handle);
    return mutex && (pthread_mutex_lock(mutex) == 0);

#else  /* Windows */
    CRITICAL_SECTION* cs = (CRITICAL_SECTION*)get_handle(handle, HANDLE_MUTEX);
    if (!cs) {
        return false;
    }

    EnterCriticalSection(cs);
    return true;
#endif
}

bool spl_mutex_try_lock(spl_mutex_handle handle) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_t* mutex = pthread_mutex_of(handle);
    return mutex && (pthread_mutex_trylock(mutex) == 0);

#else  /* Windows */
    CRITICAL_SECTION* cs = (CRITICAL_SECTION*)get_handle(handle, HANDLE_MUTEX);
    if (!cs) {
        return false;
    }

    return TryEnterCriticalSection(cs);
#endif
}

bool spl_mutex_unlock(spl_mutex_handle handle) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_t* mutex = pthread_mutex_of(handle);
    return mutex && (pthread_mutex_unlock(mutex) == 0);

#else  /* Windows */
    CRITICAL_SECTION* cs = (CRITICAL_SECTION*)get_handle(handle, HANDLE_MUTEX);
    if (!cs) {
        return false;
    }

    LeaveCriticalSection(cs);
    return true;
#endif
}

void spl_mutex_destroy(spl_mutex_handle handle) {
#ifdef SPL_THREAD_PTHREAD
    pthread_mutex_t* mutex = (pthread_mutex_t*)get_handle(handle, HANDLE_MUTEX);
    if (mutex) {
        pthread_mutex_destroy(mutex);
        SPL_FREE(mutex);
        free_handle(handle);
    }

#else  /* Windows */
    CRITICAL_SECTION* cs = (CRITICAL_SECTION*)get_handle(handle, HANDLE_MUTEX);
    if (cs) {
        DeleteCriticalSection(cs);
        SPL_FREE(cs);
        free_handle(handle);
    }
#endif
}

/* ================================================================
 * Condition Variable
 * ================================================================ */

spl_condvar_handle spl_condvar_create(void) {
#ifdef SPL_THREAD_PTHREAD
    pthread_cond_t* cond = (pthread_cond_t*)SPL_MALLOC(sizeof(pthread_cond_t), "condvar");
    if (!cond) {
        return 0;
    }

    if (pthread_cond_init(cond, NULL) != 0) {
        SPL_FREE(cond);
        return 0;
    }

    return alloc_handle(HANDLE_CONDVAR, cond);

#else  /* Windows */
    CONDITION_VARIABLE* cv = (CONDITION_VARIABLE*)SPL_MALLOC(sizeof(CONDITION_VARIABLE), "cv_condvar");
    if (!cv) {
        return 0;
    }

    InitializeConditionVariable(cv);
    return alloc_handle(HANDLE_CONDVAR, cv);
#endif
}

bool spl_condvar_wait(spl_condvar_handle cv_handle, spl_mutex_handle mutex_handle) {
#ifdef SPL_THREAD_PTHREAD
    pthread_cond_t* cond = (pthread_cond_t*)get_handle(cv_handle, HANDLE_CONDVAR);
    pthread_mutex_t* mutex = (pthread_mutex_t*)get_handle(mutex_handle, HANDLE_MUTEX);

    if (!cond || !mutex) {
        return false;
    }

    return (pthread_cond_wait(cond, mutex) == 0);

#else  /* Windows */
    CONDITION_VARIABLE* cv = (CONDITION_VARIABLE*)get_handle(cv_handle, HANDLE_CONDVAR);
    CRITICAL_SECTION* cs = (CRITICAL_SECTION*)get_handle(mutex_handle, HANDLE_MUTEX);

    if (!cv || !cs) {
        return false;
    }

    return SleepConditionVariableCS(cv, cs, INFINITE);
#endif
}

bool spl_condvar_wait_timeout(spl_condvar_handle cv_handle, spl_mutex_handle mutex_handle, int64_t timeout_ms) {
#ifdef SPL_THREAD_PTHREAD
    pthread_cond_t* cond = (pthread_cond_t*)get_handle(cv_handle, HANDLE_CONDVAR);
    pthread_mutex_t* mutex = (pthread_mutex_t*)get_handle(mutex_handle, HANDLE_MUTEX);

    if (!cond || !mutex) {
        return false;
    }

    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    ts.tv_sec += timeout_ms / 1000;
    ts.tv_nsec += (timeout_ms % 1000) * 1000000;
    if (ts.tv_nsec >= 1000000000) {
        ts.tv_sec++;
        ts.tv_nsec -= 1000000000;
    }

    int result = pthread_cond_timedwait(cond, mutex, &ts);
    return (result == 0);

#else  /* Windows */
    CONDITION_VARIABLE* cv = (CONDITION_VARIABLE*)get_handle(cv_handle, HANDLE_CONDVAR);
    CRITICAL_SECTION* cs = (CRITICAL_SECTION*)get_handle(mutex_handle, HANDLE_MUTEX);

    if (!cv || !cs) {
        return false;
    }

    return SleepConditionVariableCS(cv, cs, (DWORD)timeout_ms);
#endif
}

bool spl_condvar_signal(spl_condvar_handle handle) {
#ifdef SPL_THREAD_PTHREAD
    pthread_cond_t* cond = pthread_cond_of(handle);
    return cond && (pthread_cond_signal(cond) == 0);

#else  /* Windows */
    CONDITION_VARIABLE* cv = (CONDITION_VARIABLE*)get_handle(handle, HANDLE_CONDVAR);
    if (!cv) {
        return false;
    }

    WakeConditionVariable(cv);
    return true;
#endif
}

bool spl_condvar_broadcast(spl_condvar_handle handle) {
#ifdef SPL_THREAD_PTHREAD
    pthread_cond_t* cond = pthread_cond_of(handle);
    return cond && (pthread_cond_broadcast(cond) == 0);

#else  /* Windows */
    CONDITION_VARIABLE* cv = (CONDITION_VARIABLE*)get_handle(handle, HANDLE_CONDVAR);
    if (!cv) {
        return false;
    }

    WakeAllConditionVariable(cv);
    return true;
#endif
}

void spl_condvar_destroy(spl_condvar_handle handle) {
#ifdef SPL_THREAD_PTHREAD
    pthread_cond_t* cond = (pthread_cond_t*)get_handle(handle, HANDLE_CONDVAR);
    if (cond) {
        pthread_cond_destroy(cond);
        SPL_FREE(cond);
        free_handle(handle);
    }

#else  /* Windows */
    CONDITION_VARIABLE* cv = (CONDITION_VARIABLE*)get_handle(handle, HANDLE_CONDVAR);
    if (cv) {
        /* Windows condition variables don't need explicit cleanup */
        SPL_FREE(cv);
        free_handle(handle);
    }
#endif
}

/* ================================================================
 * Platform Detection
 * ================================================================ */

/* The core-C capsule already gets this compatibility ABI from
 * runtime_legacy_core.c.  Keep one owner when runtime_thread.c is added to
 * that archive; regular hosted runtime builds still use this implementation.
 *
 * A `_WIN32` exception used to widen this to `#if !defined(
 * SIMPLE_CORE_C_STANDALONE) || defined(_WIN32)`, on the premise that "the
 * hosted Windows lane compiles with -DSIMPLE_CORE_C_STANDALONE=1 but does
 * NOT include runtime_legacy_core.c". That premise does not hold for any
 * lane that actually exists: every caller that defines
 * SIMPLE_CORE_C_STANDALONE (native_project/tools.rs's build_c_runtime_library,
 * used by both build_core_c_runtime_library and build_stage4_c_runtime_library,
 * and the standalone script build-core-c-bootstrap-runtime-capsule.shs) puts
 * runtime_legacy_core.c in the SAME unconditional input list, on every
 * platform including Windows -- so on Windows this TU's own copy collided
 * with legacy_core.c's, both landing in simple_runtime.lib and both getting
 * pulled into the same link: `error LNK2005: spl_thread_cpu_count ... already
 * defined in simple_runtime.lib(runtime_thread.obj)` (measured 2026-08-31,
 * once the Stage 2 sanity gate's Windows-ABI-env bug was fixed and it could
 * finally exercise the MSVC/clang-cl lane instead of silently falling back to
 * GNU). Restored to the single, unconditional guard below; legacy_core.c is
 * the sole owner on every platform whenever SIMPLE_CORE_C_STANDALONE is set.
 *
 * AMENDED 2026-09-02. "Every caller that defines SIMPLE_CORE_C_STANDALONE puts
 * runtime_legacy_core.c in the SAME unconditional input list" is true of the
 * two callers it names -- both are Rust/seed-side -- and FALSE of the
 * pure-Simple one. compile_runtime_objects
 * (src/compiler/70.backend/backend/runtime_compiler.spl) pushes
 * runtime_legacy_core only when include_stage4_legacy_compat is set, while it
 * passes -DSIMPLE_CORE_C_STANDALONE=1 whenever include_dynload is set. The
 * core-c-bootstrap bundle used by the Stage 2 receiver probe sets the second
 * and not the first, so NOBODY owned this symbol and the link failed with
 * `runtime_thread.obj : error LNK2019: unresolved external symbol
 * spl_thread_cpu_count referenced in function rt_pool_get_parallelism`
 * -> LNK1120 (measured 2026-09-02, clang-cl/link.exe 14.44). Another instance
 * of the self-hosted-vs-seed source-list divergence recorded in
 * doc/08_tracking/bug/c_runtime_source_list_divergence_2026-08-30.md.
 *
 * Rather than guess from the platform -- which is what produced the reverted
 * _WIN32 exception above -- ownership is now stated by the only component that
 * actually knows the source list: a caller that sets SIMPLE_CORE_C_STANDALONE
 * WITHOUT including runtime_legacy_core.c defines
 * SIMPLE_RUNTIME_THREAD_CPU_COUNT_OWNER=1 and gets the definition here.
 * CROSS-PLATFORM: every existing caller leaves the new macro undefined, so the
 * condition is byte-identical to before on all of them, Unix and Windows
 * alike; the LNK2005 collision the paragraph above describes cannot return,
 * because the lanes that ship legacy_core.c never define it. */
#if !defined(SIMPLE_CORE_C_STANDALONE) ||     defined(SIMPLE_RUNTIME_THREAD_CPU_COUNT_OWNER)
int64_t spl_thread_cpu_count(void) {
#ifdef SPL_THREAD_PTHREAD
    #if defined(__APPLE__) || defined(__MACH__)
        int count;
        size_t size = sizeof(count);
        if (sysctlbyname("hw.logicalcpu", &count, &size, NULL, 0) == 0) {
            return (int64_t)count;
        }
        return 4;  /* fallback */
    #else
        long count = sysconf(_SC_NPROCESSORS_ONLN);
        return (count > 0) ? (int64_t)count : 4;
    #endif

#else  /* Windows */
    SYSTEM_INFO sysinfo;
    GetSystemInfo(&sysinfo);
    return (int64_t)sysinfo.dwNumberOfProcessors;
#endif
}
#endif

/* ================================================================
 * Thread Pool Worker Spawn Helper
 * ================================================================ */

/*
 * Forward declaration for Simple worker_loop_entry function.
 * This function is defined in thread_pool.spl and compiled to C.
 * In interpreter mode, this function may not be available.
 */
#if defined(__APPLE__)
/* Mach-O rejects an unresolved `weak` declaration while linking a dylib.
 * `weak_import` is Darwin's spelling for an optional undefined provider: the
 * address is null when the Simple thread-pool module is outside the retained
 * shared-library closure. */
extern void worker_loop_entry(int64_t pool_id) __attribute__((weak_import));
#elif defined(_MSC_VER)
/* MSVC resolves an absent provider to a non-null fallback. Detect that
 * fallback explicitly so an interpreter does not spawn a no-op worker.
 * x64 C symbols are undecorated. */
/* Keep the fallback distinct from a linked empty worker under /OPT:ICF. */
static volatile unsigned char worker_loop_entry_fallback_marker;
void worker_loop_entry_default(int64_t pool_id) {
    (void)pool_id;
    (void)worker_loop_entry_fallback_marker;
}
#pragma comment(linker, "/alternatename:worker_loop_entry=worker_loop_entry_default")
extern void worker_loop_entry(int64_t pool_id);
#else
extern void worker_loop_entry(int64_t pool_id) __attribute__((weak));
#endif

static bool worker_loop_entry_available(void) {
#if defined(_MSC_VER)
    /* The linker alias is invisible to the optimizer. A volatile load keeps
     * distinct declarations from being folded into an always-true comparison. */
    void (*volatile entry)(int64_t) = worker_loop_entry;
    return entry != worker_loop_entry_default;
#else
    return worker_loop_entry != NULL;
#endif
}

/* Thread worker wrapper for pthread */
#ifdef SPL_THREAD_PTHREAD
static void* worker_thread_wrapper(void* arg) {
    int64_t pool_id = (int64_t)(intptr_t)arg;
#if defined(SIMPLE_XRAY_CONTEXT_HOOKS_V1)
    RtXrayThreadAttachmentV1 attachment = {
        .attached = simple_xray_thread_attach_v1() == 1};
    pthread_cleanup_push(rt_xray_thread_attachment_cleanup_v1, &attachment);
#endif

    /* Call Simple worker function if linked */
    if (worker_loop_entry_available()) {
        worker_loop_entry(pool_id);
    }

#if defined(SIMPLE_XRAY_CONTEXT_HOOKS_V1)
    pthread_cleanup_pop(1);
#endif
    return NULL;
}
#else  /* Windows */
static DWORD WINAPI worker_thread_wrapper(LPVOID arg) {
    int64_t pool_id = (int64_t)(intptr_t)arg;

    /* Call Simple worker function if linked */
    if (worker_loop_entry_available()) {
        worker_loop_entry(pool_id);
    }

    return 0;
}
#endif

spl_thread_handle spl_thread_pool_spawn_worker(int64_t pool_id) {
    /* Check if worker function is available (compiled mode only) */
    if (!worker_loop_entry_available()) {
        return 0;  /* Not available in interpreter mode */
    }

    /* Use standard thread creation with wrapper */
#ifdef SPL_THREAD_PTHREAD
    pthread_t* thread = (pthread_t*)SPL_MALLOC(sizeof(pthread_t), "thread");
    if (!thread) {
        return 0;
    }

    SPL_NOTE_USER_THREADS();

    int result = SIMPLE_XRAY_STARTUP_PTHREAD_CREATE_V1(thread, NULL, worker_thread_wrapper,
                                (void*)(intptr_t)pool_id);
    if (result != 0) {
        SPL_FREE(thread);
        return 0;
    }

    return alloc_handle(HANDLE_THREAD, thread);

#else  /* Windows */
    HANDLE thread = CreateThread(
        NULL,                       /* default security attributes */
        0,                          /* default stack size */
        worker_thread_wrapper,      /* thread function */
        (LPVOID)(intptr_t)pool_id, /* argument to thread function */
        0,                          /* default creation flags */
        NULL                        /* thread identifier not needed */
    );

    if (thread == NULL) {
        return 0;
    }

    return alloc_handle(HANDLE_THREAD, thread);
#endif
}
