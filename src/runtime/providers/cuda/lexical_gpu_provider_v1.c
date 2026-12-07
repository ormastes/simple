#ifndef _WIN32
#define _POSIX_C_SOURCE 200809L
#endif
#include "lexical_gpu_provider_v1.h"
#include "lexical_gpu_kernel_ptx.h"

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <dlfcn.h>
#include <pthread.h>
#include <time.h>
#endif

#include <limits.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* CUDA Driver API boundary: zero CUDA SDK headers, zero __attribute__((constructor)),
 * zero TLS CUDA context leakage across caller threads. Mirrors bitmap_provider_v1.c. */

#define OK SIMPLE_GPU_LEXICAL_STATUS_OK
#define UNAVAILABLE SIMPLE_GPU_LEXICAL_STATUS_UNAVAILABLE
#define BYPASSED SIMPLE_GPU_LEXICAL_STATUS_BYPASSED
#define INVALID SIMPLE_GPU_LEXICAL_STATUS_INVALID
#define FAILED SIMPLE_GPU_LEXICAL_STATUS_FAILED

#define CTA_THREADS 128u
#define WARPS_PER_CTA (CTA_THREADS / 32u)

typedef uint64_t DevPtr;

struct driver_table {
    void *lib;
    int (*Init)(unsigned);
    int (*DeviceGetCount)(int *);
    int (*DeviceGet)(int *, int);
    int (*DeviceGetName)(char *, int, int);
    int (*DeviceGetAttribute)(int *, int, int);
    int (*CtxCreate)(void **, unsigned, int);
    int (*CtxDestroy)(void *);
    int (*CtxPushCurrent)(void *);
    int (*CtxPopCurrent)(void **);
    int (*CtxSynchronize)(void);
    int (*ModuleLoadData)(void **, const void *);
    int (*ModuleUnload)(void *);
    int (*ModuleGetFunction)(void **, void *, const char *);
    int (*MemAlloc)(DevPtr *, size_t);
    int (*MemFree)(DevPtr);
    int (*MemHostAlloc)(void **, size_t, unsigned int);
    int (*MemFreeHost)(void *);
    int (*MemcpyHtoDAsync)(DevPtr, const void *, size_t, void *);
    int (*MemcpyDtoHAsync)(void *, DevPtr, size_t, void *);
    int (*LaunchKernel)(void *, unsigned, unsigned, unsigned,
                        unsigned, unsigned, unsigned,
                        unsigned, void *, void **, void **);
    int (*EventCreate)(void **, unsigned);
    int (*EventRecord)(void *, void *);
    int (*EventSynchronize)(void *);
    int (*EventElapsedTime)(float *, void *, void *);
    int (*EventDestroy)(void *);
};

#ifdef _WIN32
static const char *const cuda_driver_candidates[] = {"nvcuda.dll"};
static void *lib_open(const char *path) {
    return (void *)LoadLibraryExA(path, NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
}
static void *lib_symbol(void *lib, const char *name) {
    return (void *)(uintptr_t)GetProcAddress((HMODULE)lib, name);
}
static int lib_close(void *lib) { return FreeLibrary((HMODULE)lib) ? 0 : 1; }
#else
static const char *const cuda_driver_candidates[] = {"libcuda.so.1", "libcuda.so"};
static void *lib_open(const char *path) { return dlopen(path, RTLD_NOW | RTLD_LOCAL); }
static void *lib_symbol(void *lib, const char *name) { return dlsym(lib, name); }
static int lib_close(void *lib) { return dlclose(lib); }
#endif

static _Atomic(struct driver_table *) driver_published;
static struct driver_table driver_unloaded;
static _Atomic(int32_t) force_unavailable_flag;
static _Thread_local char last_error_buf[512];

static struct driver_table *published_driver(void) {
    return atomic_load_explicit(&driver_published, memory_order_acquire);
}

static struct driver_table *driver_view(void) {
    struct driver_table *t = published_driver();
    return t ? t : &driver_unloaded;
}

#define driver (*driver_view())

#ifdef _WIN32
static CRITICAL_SECTION state_mutex;
static INIT_ONCE mutex_once = INIT_ONCE_STATIC_INIT;
static BOOL CALLBACK init_mutex_cb(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    (void)once; (void)param; (void)ctx;
    InitializeCriticalSection(&state_mutex);
    return TRUE;
}
static void lock_state(void) {
    InitOnceExecuteOnce(&mutex_once, init_mutex_cb, NULL, NULL);
    EnterCriticalSection(&state_mutex);
}
static void unlock_state(void) { LeaveCriticalSection(&state_mutex); }
static uint64_t now_ns(void) {
    LARGE_INTEGER freq, ctr;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&ctr);
    return (uint64_t)((double)ctr.QuadPart * 1000000000.0 / (double)freq.QuadPart);
}
#else
static pthread_mutex_t state_mutex = PTHREAD_MUTEX_INITIALIZER;
static void lock_state(void) { pthread_mutex_lock(&state_mutex); }
static void unlock_state(void) { pthread_mutex_unlock(&state_mutex); }
static uint64_t now_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) return 0;
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
#endif

static struct {
    int initialized;
    int context_fault;
    int device_idx;
    char device_name[128];
    void *context;
    void *module;
    void *function;
    void *ev_start;
    void *ev_after_h2d;
    void *ev_after_kernel;
    void *ev_after_d2h;

    uint8_t *host_src;
    size_t host_src_cap;
    DevPtr dev_src;
    size_t dev_src_cap;

    uint32_t *host_starts;
    uint32_t *host_lens;
    uint32_t *host_prefix;
    size_t host_file_cap;
    DevPtr dev_starts;
    DevPtr dev_lens;
    DevPtr dev_prefix;
    size_t dev_file_cap;

    uint32_t *host_out;
    size_t host_out_cap_words;
    DevPtr dev_out;
    size_t dev_out_cap_words;
} g_state;

static void set_error(const char *msg) {
    if (!msg) {
        last_error_buf[0] = '\0';
        return;
    }
    snprintf(last_error_buf, sizeof(last_error_buf), "%s", msg);
}

static struct driver_table *load_driver_table(const char *path, char *err, size_t err_size) {
    void *lib = lib_open(path);
    if (!lib) {
        snprintf(err, err_size, "CUDA-E001: could not load %s", path);
        return NULL;
    }
    struct driver_table *t = (struct driver_table *)calloc(1, sizeof(*t));
    if (!t) {
        lib_close(lib);
        snprintf(err, err_size, "CUDA-E001: out of memory loading %s", path);
        return NULL;
    }
    t->lib = lib;
    const char *missing = NULL;
#define LOAD(field, sym)                                                     \
    do {                                                                     \
        if (!missing) {                                                      \
            void *p = lib_symbol(lib, sym);                                  \
            memcpy(&t->field, &p, sizeof(p));                                \
            if (!t->field) missing = sym;                                    \
        }                                                                    \
    } while (0)
    LOAD(Init, "cuInit");
    LOAD(DeviceGetCount, "cuDeviceGetCount");
    LOAD(DeviceGet, "cuDeviceGet");
    LOAD(DeviceGetName, "cuDeviceGetName");
    LOAD(DeviceGetAttribute, "cuDeviceGetAttribute");
    LOAD(CtxCreate, "cuCtxCreate_v2");
    LOAD(CtxDestroy, "cuCtxDestroy_v2");
    LOAD(CtxPushCurrent, "cuCtxPushCurrent_v2");
    LOAD(CtxPopCurrent, "cuCtxPopCurrent_v2");
    LOAD(CtxSynchronize, "cuCtxSynchronize");
    LOAD(ModuleLoadData, "cuModuleLoadData");
    LOAD(ModuleUnload, "cuModuleUnload");
    LOAD(ModuleGetFunction, "cuModuleGetFunction");
    LOAD(MemAlloc, "cuMemAlloc_v2");
    LOAD(MemFree, "cuMemFree_v2");
    LOAD(MemHostAlloc, "cuMemHostAlloc");
    LOAD(MemFreeHost, "cuMemFreeHost");
    LOAD(MemcpyHtoDAsync, "cuMemcpyHtoDAsync_v2");
    LOAD(MemcpyDtoHAsync, "cuMemcpyDtoHAsync_v2");
    LOAD(LaunchKernel, "cuLaunchKernel");
    LOAD(EventCreate, "cuEventCreate");
    LOAD(EventRecord, "cuEventRecord");
    LOAD(EventSynchronize, "cuEventSynchronize");
    LOAD(EventElapsedTime, "cuEventElapsedTime");
    LOAD(EventDestroy, "cuEventDestroy_v2");
#undef LOAD
    if (missing) {
        snprintf(err, err_size, "CUDA-E002: %s missing symbol %s", path, missing);
        lib_close(lib);
        free(t);
        return NULL;
    }
    return t;
}

static int ensure_driver_loaded(void) {
    if (published_driver()) {
        set_error(NULL);
        return 1;
    }
    size_t n = sizeof(cuda_driver_candidates) / sizeof(cuda_driver_candidates[0]);
    for (size_t i = 0; i < n; i++) {
        char err[512] = "";
        struct driver_table *t = load_driver_table(cuda_driver_candidates[i], err, sizeof(err));
        if (!t) {
            set_error(err);
            continue;
        }
        struct driver_table *expected = NULL;
        if (!atomic_compare_exchange_strong_explicit(&driver_published, &expected, t,
                                                     memory_order_acq_rel, memory_order_acquire)) {
            lib_close(t->lib);
            free(t);
        }
        set_error(NULL);
        return 1;
    }
    return 0;
}

static int enter_ctx(void) {
    return g_state.context && !g_state.context_fault && !driver.CtxPushCurrent(g_state.context);
}

static int leave_ctx(int status) {
    void *popped = NULL;
    if (driver.CtxPopCurrent(&popped) || popped != g_state.context) {
        g_state.context_fault = 1;
        return FAILED;
    }
    return status;
}

static void free_buffers_locked(void) {
    if (g_state.host_src) { driver.MemFreeHost(g_state.host_src); g_state.host_src = NULL; }
    g_state.host_src_cap = 0;
    if (g_state.dev_src) { driver.MemFree(g_state.dev_src); g_state.dev_src = 0; }
    g_state.dev_src_cap = 0;

    if (g_state.host_starts) { driver.MemFreeHost(g_state.host_starts); g_state.host_starts = NULL; }
    if (g_state.host_lens) { driver.MemFreeHost(g_state.host_lens); g_state.host_lens = NULL; }
    if (g_state.host_prefix) { driver.MemFreeHost(g_state.host_prefix); g_state.host_prefix = NULL; }
    g_state.host_file_cap = 0;
    if (g_state.dev_starts) { driver.MemFree(g_state.dev_starts); g_state.dev_starts = 0; }
    if (g_state.dev_lens) { driver.MemFree(g_state.dev_lens); g_state.dev_lens = 0; }
    if (g_state.dev_prefix) { driver.MemFree(g_state.dev_prefix); g_state.dev_prefix = 0; }
    g_state.dev_file_cap = 0;

    if (g_state.host_out) { driver.MemFreeHost(g_state.host_out); g_state.host_out = NULL; }
    g_state.host_out_cap_words = 0;
    if (g_state.dev_out) { driver.MemFree(g_state.dev_out); g_state.dev_out = 0; }
    g_state.dev_out_cap_words = 0;
}

static void shutdown_locked(void) {
    if (g_state.context && !g_state.context_fault) {
        if (enter_ctx()) {
            driver.CtxSynchronize();
            free_buffers_locked();
            if (g_state.ev_start) { driver.EventDestroy(g_state.ev_start); g_state.ev_start = NULL; }
            if (g_state.ev_after_h2d) { driver.EventDestroy(g_state.ev_after_h2d); g_state.ev_after_h2d = NULL; }
            if (g_state.ev_after_kernel) { driver.EventDestroy(g_state.ev_after_kernel); g_state.ev_after_kernel = NULL; }
            if (g_state.ev_after_d2h) { driver.EventDestroy(g_state.ev_after_d2h); g_state.ev_after_d2h = NULL; }
            if (g_state.module) { driver.ModuleUnload(g_state.module); g_state.module = NULL; }
            g_state.function = NULL;
            (void)leave_ctx(OK);
        }
        driver.CtxDestroy(g_state.context);
    }
    memset(&g_state, 0, sizeof(g_state));
}

static int init_locked(int *was_cold) {
    if (atomic_load_explicit(&force_unavailable_flag, memory_order_acquire) != 0) {
        set_error("CUDA lexical provider forced unavailable via test seam");
        return UNAVAILABLE;
    }
    if (g_state.initialized) {
        if (was_cold) *was_cold = 0;
        return OK;
    }
    if (was_cold) *was_cold = 1;
    if (!ensure_driver_loaded()) {
        return UNAVAILABLE;
    }
    int count = 0;
    int dev = 0;
    if (driver.Init(0) != 0 || driver.DeviceGetCount(&count) != 0 || count <= 0 ||
        driver.DeviceGet(&dev, 0) != 0) {
        set_error("CUDA-E003: no CUDA device available");
        return UNAVAILABLE;
    }
    g_state.device_idx = dev;
    g_state.device_name[0] = '\0';
    if (driver.DeviceGetName(g_state.device_name, (int)sizeof(g_state.device_name), dev) != 0) {
        snprintf(g_state.device_name, sizeof(g_state.device_name), "CUDA Device %d", dev);
    }
    if (driver.CtxCreate(&g_state.context, 0, dev) != 0 || !g_state.context) {
        memset(&g_state, 0, sizeof(g_state));
        set_error("CUDA-E004: cuCtxCreate_v2 failed");
        return FAILED;
    }
    int rc = OK;
    if (driver.ModuleLoadData(&g_state.module, simple_gpu_lexical_ptx) != 0 ||
        driver.ModuleGetFunction(&g_state.function, g_state.module, "lexical_scan_blocks_v1") != 0 ||
        driver.EventCreate(&g_state.ev_start, 0) != 0 ||
        driver.EventCreate(&g_state.ev_after_h2d, 0) != 0 ||
        driver.EventCreate(&g_state.ev_after_kernel, 0) != 0 ||
        driver.EventCreate(&g_state.ev_after_d2h, 0) != 0) {
        set_error("CUDA-E005: failed to load lexical_scan_blocks_v1 PTX or create events");
        rc = FAILED;
    }
    rc = leave_ctx(rc);
    if (rc != OK) {
        shutdown_locked();
        return rc;
    }
    g_state.initialized = 1;
    return OK;
}

static int ensure_capacity_locked(size_t src_bytes, size_t file_count, size_t out_words, int *grew) {
    size_t need_src = src_bytes > 0 ? src_bytes : 64u;
    size_t need_files = file_count > 0 ? file_count : 1u;
    size_t need_out = out_words > 0 ? out_words : LEXICAL_GPU_BLOCK_WORDS_V1;
    if (grew) *grew = 0;

    if (need_src > g_state.host_src_cap || need_src > g_state.dev_src_cap) {
        size_t cap = 4096u;
        while (cap < need_src) cap *= 2u;
        if (g_state.host_src) { driver.MemFreeHost(g_state.host_src); g_state.host_src = NULL; }
        if (g_state.dev_src) { driver.MemFree(g_state.dev_src); g_state.dev_src = 0; }
        g_state.host_src_cap = 0;
        g_state.dev_src_cap = 0;
        if (driver.MemHostAlloc((void **)&g_state.host_src, cap, 0) != 0 ||
            driver.MemAlloc(&g_state.dev_src, cap) != 0) {
            return FAILED;
        }
        g_state.host_src_cap = cap;
        g_state.dev_src_cap = cap;
        if (grew) *grew = 1;
    }

    if (need_files > g_state.host_file_cap || need_files > g_state.dev_file_cap) {
        size_t cap = 64u;
        while (cap < need_files) cap *= 2u;
        if (g_state.host_starts) { driver.MemFreeHost(g_state.host_starts); g_state.host_starts = NULL; }
        if (g_state.host_lens) { driver.MemFreeHost(g_state.host_lens); g_state.host_lens = NULL; }
        if (g_state.host_prefix) { driver.MemFreeHost(g_state.host_prefix); g_state.host_prefix = NULL; }
        if (g_state.dev_starts) { driver.MemFree(g_state.dev_starts); g_state.dev_starts = 0; }
        if (g_state.dev_lens) { driver.MemFree(g_state.dev_lens); g_state.dev_lens = 0; }
        if (g_state.dev_prefix) { driver.MemFree(g_state.dev_prefix); g_state.dev_prefix = 0; }
        g_state.host_file_cap = 0;
        g_state.dev_file_cap = 0;
        if (driver.MemHostAlloc((void **)&g_state.host_starts, cap * sizeof(uint32_t), 0) != 0 ||
            driver.MemHostAlloc((void **)&g_state.host_lens, cap * sizeof(uint32_t), 0) != 0 ||
            driver.MemHostAlloc((void **)&g_state.host_prefix, (cap + 1u) * sizeof(uint32_t), 0) != 0 ||
            driver.MemAlloc(&g_state.dev_starts, cap * sizeof(uint32_t)) != 0 ||
            driver.MemAlloc(&g_state.dev_lens, cap * sizeof(uint32_t)) != 0 ||
            driver.MemAlloc(&g_state.dev_prefix, (cap + 1u) * sizeof(uint32_t)) != 0) {
            return FAILED;
        }
        g_state.host_file_cap = cap;
        g_state.dev_file_cap = cap;
        if (grew) *grew = 1;
    }

    if (need_out > g_state.host_out_cap_words || need_out > g_state.dev_out_cap_words) {
        size_t cap = 4096u * LEXICAL_GPU_BLOCK_WORDS_V1;
        while (cap < need_out) cap *= 2u;
        if (g_state.host_out) { driver.MemFreeHost(g_state.host_out); g_state.host_out = NULL; }
        if (g_state.dev_out) { driver.MemFree(g_state.dev_out); g_state.dev_out = 0; }
        g_state.host_out_cap_words = 0;
        g_state.dev_out_cap_words = 0;
        if (driver.MemHostAlloc((void **)&g_state.host_out, cap * sizeof(uint32_t), 0) != 0 ||
            driver.MemAlloc(&g_state.dev_out, cap * sizeof(uint32_t)) != 0) {
            return FAILED;
        }
        g_state.host_out_cap_words = cap;
        g_state.dev_out_cap_words = cap;
        if (grew) *grew = 1;
    }

    return OK;
}

__attribute__((visibility("default")))
const char *simple_gpu_lexical_last_error(void) {
    return last_error_buf;
}

__attribute__((visibility("default")))
int64_t simple_gpu_lexical_set_force_unavailable(int64_t force) {
    atomic_store_explicit(&force_unavailable_flag, force ? 1 : 0, memory_order_release);
    return force ? 1 : 0;
}

__attribute__((visibility("default")))
int64_t simple_gpu_lexical_is_available(void) {
    if (atomic_load_explicit(&force_unavailable_flag, memory_order_acquire) != 0) {
        return 0;
    }
    if (!ensure_driver_loaded()) {
        return 0;
    }
    int count = 0;
    if (driver.Init(0) != 0 || driver.DeviceGetCount(&count) != 0 || count <= 0) {
        return 0;
    }
    return 1;
}

__attribute__((visibility("default")))
int64_t simple_gpu_lexical_init(void) {
    lock_state();
    int cold = 0;
    int rc = init_locked(&cold);
    unlock_state();
    return (int64_t)rc;
}

__attribute__((visibility("default")))
int64_t simple_gpu_lexical_shutdown(void) {
    lock_state();
    shutdown_locked();
    unlock_state();
    return OK;
}

__attribute__((visibility("default")))
int64_t simple_gpu_lexical_device_name(char *out_buf, int64_t cap, int64_t *out_len) {
    if (out_len) *out_len = 0;
    if (!out_buf || cap <= 0) return INVALID;
    out_buf[0] = '\0';
    lock_state();
    int cold = 0;
    int rc = init_locked(&cold);
    if (rc != OK) {
        unlock_state();
        return (int64_t)rc;
    }
    size_t n = strlen(g_state.device_name);
    if (n >= (size_t)cap) n = (size_t)cap - 1u;
    memcpy(out_buf, g_state.device_name, n);
    out_buf[n] = '\0';
    if (out_len) *out_len = (int64_t)n;
    unlock_state();
    return OK;
}

__attribute__((visibility("default")))
int64_t simple_gpu_lexical_scan_batch(
    const uint8_t *source_bytes,
    uint64_t total_bytes,
    const uint32_t *file_starts,
    const uint32_t *file_lengths,
    uint32_t file_count,
    uint32_t *out_blocks,
    uint64_t out_blocks_cap_words,
    SimpleGpuLexicalReceiptV1 *out_receipt
) {
    if (out_receipt) {
        memset(out_receipt, 0, sizeof(*out_receipt));
        out_receipt->status = INVALID;
    }
    if (!out_receipt) return INVALID;
    if (atomic_load_explicit(&force_unavailable_flag, memory_order_acquire) != 0) {
        out_receipt->status = UNAVAILABLE;
        return UNAVAILABLE;
    }
    if (total_bytes > (uint64_t)UINT32_MAX || file_count == 0u || !file_starts || !file_lengths) {
        return INVALID;
    }
    if (total_bytes > 0u && !source_bytes) {
        return INVALID;
    }

    uint64_t total_blocks_u64 = 0u;
    for (uint32_t f = 0; f < file_count; f++) {
        uint64_t s = file_starts[f];
        uint64_t l = file_lengths[f];
        if (s > total_bytes || l > total_bytes - s) {
            return INVALID;
        }
        total_blocks_u64 += (l + 31ULL) >> 5ULL;
    }
    if (total_blocks_u64 > (uint64_t)UINT32_MAX) {
        return INVALID;
    }
    uint32_t total_blocks = (uint32_t)total_blocks_u64;
    if (out_blocks_cap_words < (uint64_t)total_blocks * LEXICAL_GPU_BLOCK_WORDS_V1) {
        return INVALID;
    }
    if (total_blocks > 0u && !out_blocks) {
        return INVALID;
    }

    uint64_t t_start = now_ns();
    lock_state();
    int was_cold = 0;
    int rc = init_locked(&was_cold);
    if (rc != OK) {
        unlock_state();
        out_receipt->status = rc;
        return rc;
    }

    if (total_blocks == 0u) {
        uint64_t t_end = now_ns();
        unlock_state();
        out_receipt->status = OK;
        out_receipt->total_bytes = (int64_t)total_bytes;
        out_receipt->file_count = (int64_t)file_count;
        out_receipt->total_blocks = 0;
        out_receipt->total_structural = 0;
        out_receipt->total_us = (int64_t)((t_end - t_start) / 1000ULL);
        out_receipt->warm_reuse = was_cold ? 0 : 1;
        return OK;
    }

    if (!enter_ctx()) {
        unlock_state();
        out_receipt->status = FAILED;
        return FAILED;
    }

    int grew = 0;
    if (ensure_capacity_locked((size_t)total_bytes, (size_t)file_count,
                               (size_t)total_blocks * LEXICAL_GPU_BLOCK_WORDS_V1, &grew) != OK) {
        (void)leave_ctx(FAILED);
        unlock_state();
        out_receipt->status = FAILED;
        return FAILED;
    }

    if (total_bytes > 0u) {
        memcpy(g_state.host_src, source_bytes, (size_t)total_bytes);
    }
    memcpy(g_state.host_starts, file_starts, (size_t)file_count * sizeof(uint32_t));
    memcpy(g_state.host_lens, file_lengths, (size_t)file_count * sizeof(uint32_t));
    uint32_t prefix = 0u;
    g_state.host_prefix[0] = 0u;
    for (uint32_t f = 0; f < file_count; f++) {
        prefix += (file_lengths[f] + 31u) >> 5u;
        g_state.host_prefix[f + 1u] = prefix;
    }

    size_t out_bytes = (size_t)total_blocks * LEXICAL_GPU_BLOCK_WORDS_V1 * sizeof(uint32_t);
    uint32_t grid_x = (total_blocks + WARPS_PER_CTA - 1u) / WARPS_PER_CTA;
    void *kargs[] = {
        &g_state.dev_src,
        &g_state.dev_starts,
        &g_state.dev_lens,
        &g_state.dev_prefix,
        &file_count,
        &total_blocks,
        &g_state.dev_out
    };

    int err = 0;
    err |= driver.EventRecord(g_state.ev_start, NULL);
    if (total_bytes > 0u) {
        err |= driver.MemcpyHtoDAsync(g_state.dev_src, g_state.host_src, (size_t)total_bytes, NULL);
    }
    err |= driver.MemcpyHtoDAsync(g_state.dev_starts, g_state.host_starts,
                                  (size_t)file_count * sizeof(uint32_t), NULL);
    err |= driver.MemcpyHtoDAsync(g_state.dev_lens, g_state.host_lens,
                                  (size_t)file_count * sizeof(uint32_t), NULL);
    err |= driver.MemcpyHtoDAsync(g_state.dev_prefix, g_state.host_prefix,
                                  (size_t)(file_count + 1u) * sizeof(uint32_t), NULL);
    err |= driver.EventRecord(g_state.ev_after_h2d, NULL);
    err |= driver.LaunchKernel(g_state.function, grid_x, 1u, 1u, CTA_THREADS, 1u, 1u,
                               0u, NULL, kargs, NULL);
    err |= driver.EventRecord(g_state.ev_after_kernel, NULL);
    err |= driver.MemcpyDtoHAsync(g_state.host_out, g_state.dev_out, out_bytes, NULL);
    err |= driver.EventRecord(g_state.ev_after_d2h, NULL);

    uint64_t t_sync0 = now_ns();
    err |= driver.EventSynchronize(g_state.ev_after_d2h);
    uint64_t t_sync1 = now_ns();

    float ms_h2d = 0.0f, ms_kern = 0.0f, ms_d2h = 0.0f;
    if (err == 0) {
        err |= driver.EventElapsedTime(&ms_h2d, g_state.ev_start, g_state.ev_after_h2d);
        err |= driver.EventElapsedTime(&ms_kern, g_state.ev_after_h2d, g_state.ev_after_kernel);
        err |= driver.EventElapsedTime(&ms_d2h, g_state.ev_after_kernel, g_state.ev_after_d2h);
    }

    int leave_rc = leave_ctx(err == 0 ? OK : FAILED);
    if (leave_rc != OK) {
        unlock_state();
        out_receipt->status = leave_rc;
        return leave_rc;
    }

    memcpy(out_blocks, g_state.host_out, out_bytes);
    int64_t total_structural = 0;
    for (uint32_t b = 0; b < total_blocks; b++) {
        total_structural += (int64_t)g_state.host_out[(size_t)b * LEXICAL_GPU_BLOCK_WORDS_V1 + LEX_GPU_WORD_STRUCTURAL_COUNT];
    }
    unlock_state();

    uint64_t t_end = now_ns();
    int64_t h2d_us = (int64_t)(ms_h2d * 1000.0 + 0.5);
    int64_t kernel_us = (int64_t)(ms_kern * 1000.0 + 0.5);
    int64_t d2h_us = (int64_t)(ms_d2h * 1000.0 + 0.5);
    int64_t wait_us = (int64_t)((t_sync1 - t_sync0) / 1000ULL);
    int64_t gpu_sum_us = h2d_us + kernel_us + d2h_us;
    int64_t sync_us = wait_us > gpu_sum_us ? (wait_us - gpu_sum_us) : 0;

    out_receipt->status = OK;
    out_receipt->total_bytes = (int64_t)total_bytes;
    out_receipt->file_count = (int64_t)file_count;
    out_receipt->total_blocks = (int64_t)total_blocks;
    out_receipt->total_structural = total_structural;
    out_receipt->h2d_us = h2d_us;
    out_receipt->kernel_us = kernel_us;
    out_receipt->d2h_us = d2h_us;
    out_receipt->sync_us = sync_us;
    out_receipt->total_us = (int64_t)((t_end - t_start) / 1000ULL);
    out_receipt->warm_reuse = (was_cold || grew) ? 0 : 1;
    return OK;
}

__attribute__((visibility("default")))
int64_t simple_cpu_lexical_scan_batch_c(
    const uint8_t *source_bytes,
    uint64_t total_bytes,
    const uint32_t *file_starts,
    const uint32_t *file_lengths,
    uint32_t file_count,
    uint32_t *out_blocks,
    uint64_t out_blocks_cap_words,
    SimpleGpuLexicalReceiptV1 *out_receipt
) {
    if (!out_receipt) return INVALID;
    memset(out_receipt, 0, sizeof(*out_receipt));
    out_receipt->status = INVALID;
    if (total_bytes > (uint64_t)UINT32_MAX || file_count == 0u || !file_starts || !file_lengths) {
        return INVALID;
    }
    if (total_bytes > 0u && !source_bytes) return INVALID;
    uint64_t total_blocks_u64 = 0u;
    for (uint32_t f = 0; f < file_count; f++) {
        uint64_t s = file_starts[f];
        uint64_t l = file_lengths[f];
        if (s > total_bytes || l > total_bytes - s) return INVALID;
        total_blocks_u64 += (l + 31ULL) >> 5ULL;
    }
    if (out_blocks_cap_words < total_blocks_u64 * LEXICAL_GPU_BLOCK_WORDS_V1) return INVALID;
    if (total_blocks_u64 > 0u && !out_blocks) return INVALID;

    uint64_t t0 = now_ns();
    uint32_t block_idx = 0u;
    int64_t total_structural = 0;
    for (uint32_t f = 0; f < file_count; f++) {
        uint32_t start = file_starts[f];
        uint32_t len = file_lengths[f];
        uint32_t blocks = (len + 31u) >> 5u;
        for (uint32_t lb = 0; lb < blocks; lb++) {
            uint32_t rel = lb << 5u;
            uint32_t rem = len - rel;
            uint32_t valid = rem >= 32u ? 32u : rem;
            const uint8_t *p = source_bytes + start + rel;
            uint32_t m_sq = 0, m_dq = 0, m_bs = 0, m_hash = 0;
            uint32_t m_nl = 0, m_sl = 0, m_st = 0, m_br = 0, m_str = 0;
            uint32_t str_cnt = 0;
            for (uint32_t i = 0; i < valid; i++) {
                uint8_t b = p[i];
                uint32_t bit = 1u << i;
                if (b == 0x27u) m_sq |= bit;
                else if (b == 0x22u) m_dq |= bit;
                else if (b == 0x5Cu) m_bs |= bit;
                else if (b == 0x23u) m_hash |= bit;
                else if (b == 0x0Au) m_nl |= bit;
                else if (b == 0x2Fu) m_sl |= bit;
                else if (b == 0x2Au) m_st |= bit;
                else if (b == 123u || b == 125u) { m_br |= bit; m_str |= bit; str_cnt++; }
                else if (b == 40u || b == 41u || b == 91u || b == 93u || b == 44u || b == 58u) {
                    m_str |= bit;
                    str_cnt++;
                }
            }
            uint32_t *dst = out_blocks + (size_t)block_idx * LEXICAL_GPU_BLOCK_WORDS_V1;
            dst[0] = valid;
            dst[1] = m_sq;
            dst[2] = m_dq;
            dst[3] = m_bs;
            dst[4] = m_hash;
            dst[5] = m_nl;
            dst[6] = m_sl;
            dst[7] = m_st;
            dst[8] = m_br;
            dst[9] = m_str;
            dst[10] = str_cnt;
            dst[11] = f;
            total_structural += (int64_t)str_cnt;
            block_idx++;
        }
    }
    uint64_t t1 = now_ns();
    out_receipt->status = OK;
    out_receipt->total_bytes = (int64_t)total_bytes;
    out_receipt->file_count = (int64_t)file_count;
    out_receipt->total_blocks = (int64_t)block_idx;
    out_receipt->total_structural = total_structural;
    out_receipt->total_us = (int64_t)((t1 - t0) / 1000ULL);
    return OK;
}
