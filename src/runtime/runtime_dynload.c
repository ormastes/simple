#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE
#endif
/* Hosted dynamic loading for pure-Simple native binaries. */

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#include "platform/spl_win_utf16_private.h"
#else
#include <dlfcn.h>
#ifndef RTLD_DEFAULT
#if defined(__APPLE__) || defined(__FreeBSD__)
#define RTLD_DEFAULT ((void*)(intptr_t)-2)
#else
#define RTLD_DEFAULT ((void*)0)
#endif
#endif
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <sched.h>
#include <sys/stat.h>
#include <unistd.h>
#if defined(__linux__)
#include <linux/memfd.h>
#include <sys/syscall.h>
#endif
#if defined(__APPLE__)
#include <crt_externs.h>
#include <spawn.h>
#include <sys/wait.h>
#endif
#endif

#include "runtime.h"
#include "simple_gpu_provider_abi_v1.h"
#include "simple_gpu_provider_identity_v1.h"
#include "simple_gpu_provider_receipt_v1.h"
#ifdef _WIN32
static HMODULE runtime_dynload_open_utf8(const char *path);
#endif
#include "runtime_dynload_snapshot_private.h"

#include <stdatomic.h>
#include <limits.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_MSC_VER) && !defined(__clang__)
#define SIMPLE_GPU_THREAD_LOCAL __declspec(thread)
#else
#define SIMPLE_GPU_THREAD_LOCAL _Thread_local
#endif

enum { SIMPLE_GPU_PATH_COPY_CAPACITY_V1 = 4096 };
static SIMPLE_GPU_THREAD_LOCAL char
    simple_gpu_path_copy_v1[SIMPLE_GPU_PATH_COPY_CAPACITY_V1];
static SIMPLE_GPU_THREAD_LOCAL uint64_t simple_cuda_context_scope_v1;

static SIMPLE_GPU_THREAD_LOCAL uint64_t simple_cuda_context_owner_v1;
/* Only assigned under the loader lock, and never revived for a new thread. */
static uint64_t simple_cuda_context_owner_serial_v1;

enum { SIMPLE_GPU_PROVIDER_ABI_V1 = 1 };

typedef enum SimpleGpuProviderPhaseV1 {
    SIMPLE_GPU_PROVIDER_EMPTY_V1 = 0,
    SIMPLE_GPU_PROVIDER_LOADING_V1 = 1,
    SIMPLE_GPU_PROVIDER_ACTIVE_V1 = 2,
    SIMPLE_GPU_PROVIDER_RETIRING_V1 = 3,
    SIMPLE_GPU_PROVIDER_CLOSING_V1 = 4,
    SIMPLE_GPU_PROVIDER_FAILED_V1 = 5
} SimpleGpuProviderPhaseV1;

typedef struct SimpleGpuProviderState {
    int64_t backend_bit;
    const char *path_env;
    const char *digest_env;
    const char *receipt_env;
    void *handle;
    int64_t abi_version;
    int64_t backend_bits;
    char *path;
    uint64_t generation;
    uint64_t in_flight;
    uint64_t retained;
    uint64_t capability_bits;
    uint64_t provider_identity;
    uint8_t artifact_digest[32];
    int snapshot_fd;
    SimpleGpuProviderAbiV1 api_storage;
    const SimpleGpuProviderAbiV1 *api;
    int authenticated;
    SimpleGpuProviderPhaseV1 phase;
    /* Thread that set LOADING; meaningful only while phase == LOADING. */
#ifdef _WIN32
    DWORD loader_thread;
#else
    pthread_t loader_thread;
#endif
} SimpleGpuProviderState;

typedef struct SimpleGpuCallPinV1 {
    SimpleGpuProviderState *state;
    void *symbol;
    uint64_t generation;
    int active;
} SimpleGpuCallPinV1;

static SimpleGpuProviderState simple_gpu_providers[] = {
    {.backend_bit = SIMPLE_GPU_BACKEND_CUDA,
        .path_env = "SIMPLE_CUDA_PROVIDER_PATH",
        .digest_env = "SIMPLE_CUDA_PROVIDER_SHA256",
        .receipt_env = "SIMPLE_CUDA_PROVIDER_RECEIPT", .snapshot_fd = -1},
    {.backend_bit = SIMPLE_GPU_BACKEND_VULKAN,
        .path_env = "SIMPLE_VULKAN_PROVIDER_PATH",
        .digest_env = "SIMPLE_VULKAN_PROVIDER_SHA256",
        .receipt_env = "SIMPLE_VULKAN_PROVIDER_RECEIPT", .snapshot_fd = -1},
    {.backend_bit = SIMPLE_GPU_BACKEND_METAL,
        .path_env = "SIMPLE_METAL_PROVIDER_PATH",
        .digest_env = "SIMPLE_METAL_PROVIDER_SHA256",
        .receipt_env = "SIMPLE_METAL_PROVIDER_RECEIPT", .snapshot_fd = -1},
    {.backend_bit = SIMPLE_GPU_BACKEND_DIRECTX,
        .path_env = "SIMPLE_DIRECTX_PROVIDER_PATH",
        .digest_env = "SIMPLE_DIRECTX_PROVIDER_SHA256",
        .receipt_env = "SIMPLE_DIRECTX_PROVIDER_RECEIPT", .snapshot_fd = -1}
};
static atomic_flag simple_gpu_provider_lock = ATOMIC_FLAG_INIT;
#if defined(__linux__)
/* dlopen may retain NODELETE/external references after a successful close.
 * Never reuse an authenticated /proc/self/fd pathname in this process. */
/* Leave ordinary low descriptors available while supporting processes whose
 * RLIMIT_NOFILE is 1024 or lower. The floor rises after every admission. */
static uint64_t simple_dynload_snapshot_fd_floor_v1 = 64;
#endif

#ifndef _WIN32
static pthread_once_t simple_gpu_atfork_once = PTHREAD_ONCE_INIT;
static void simple_gpu_register_atfork_once(void);
#endif

static void simple_gpu_lock(void) {
#ifndef _WIN32
    (void)pthread_once(&simple_gpu_atfork_once, simple_gpu_register_atfork_once);
#endif
    while (atomic_flag_test_and_set_explicit(
        &simple_gpu_provider_lock, memory_order_acquire)) { }
}

static void simple_gpu_unlock(void) {
    atomic_flag_clear_explicit(&simple_gpu_provider_lock, memory_order_release);
}

#ifdef _WIN32
static void simple_gpu_mark_loader(SimpleGpuProviderState *state) {
    state->loader_thread = GetCurrentThreadId();
}
static int simple_gpu_is_loader(const SimpleGpuProviderState *state) {
    return state->loader_thread == GetCurrentThreadId();
}
static void simple_gpu_yield(void) { SwitchToThread(); }
#else
static void simple_gpu_mark_loader(SimpleGpuProviderState *state) {
    state->loader_thread = pthread_self();
}
static int simple_gpu_is_loader(const SimpleGpuProviderState *state) {
    return pthread_equal(state->loader_thread, pthread_self());
}
static void simple_gpu_yield(void) { sched_yield(); }

/* A fork child has only the forking thread: a load another thread had in
 * flight can never finish there, and the lock may be held by a thread that
 * no longer exists. Release the lock and fail any in-flight load so the
 * child's callers see "unavailable" instead of waiting forever. */
static void simple_gpu_atfork_child(void) {
    size_t i;
    atomic_flag_clear_explicit(&simple_gpu_provider_lock, memory_order_release);
    simple_cuda_context_scope_v1 = 0;
    simple_cuda_context_owner_v1 = 0;
    for (i = 0; i < sizeof(simple_gpu_providers) / sizeof(simple_gpu_providers[0]); i++) {
        if (simple_gpu_providers[i].phase == SIMPLE_GPU_PROVIDER_LOADING_V1)
            simple_gpu_providers[i].phase = SIMPLE_GPU_PROVIDER_FAILED_V1;
    }
}

static void simple_gpu_register_atfork_once(void) {
    (void)pthread_atfork(NULL, NULL, simple_gpu_atfork_child);
}
#endif

#if defined(__linux__)
/* dlopen caches loaded objects by pathname even after a caller closes its
 * snapshot fd. Share one monotonically increasing fd namespace across GPU,
 * generic SFFI, and SQLite snapshots so a reused /proc/self/fd path cannot
 * admit an older mapped object under a newer digest. */
static int simple_dynload_unique_snapshot_linux_v1(int snapshot) {
    int unique_snapshot = -1;
    simple_gpu_lock();
    if (simple_dynload_snapshot_fd_floor_v1 <= INT_MAX) {
        unique_snapshot = fcntl(snapshot, F_DUPFD_CLOEXEC,
            (int)simple_dynload_snapshot_fd_floor_v1);
        if (unique_snapshot >= 0)
            simple_dynload_snapshot_fd_floor_v1 = (uint64_t)unique_snapshot + 1;
    }
    simple_gpu_unlock();
    close(snapshot);
    return unique_snapshot;
}
#endif

/* Shared UTF-8 loader belongs to both the registry and legacy wrappers. */
#ifdef _WIN32
#ifndef LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR
#define LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR 0x00000100
#endif
#ifndef LOAD_LIBRARY_SEARCH_APPLICATION_DIR
#define LOAD_LIBRARY_SEARCH_APPLICATION_DIR 0x00000200
#endif
#ifndef LOAD_LIBRARY_SEARCH_USER_DIRS
#define LOAD_LIBRARY_SEARCH_USER_DIRS 0x00000400
#endif
#ifndef LOAD_LIBRARY_SEARCH_SYSTEM32
#define LOAD_LIBRARY_SEARCH_SYSTEM32 0x00000800
#endif
#ifndef LOAD_LIBRARY_SEARCH_DEFAULT_DIRS
#define LOAD_LIBRARY_SEARCH_DEFAULT_DIRS 0x00001000
#endif

enum { SIMPLE_DYNLOAD_DIR_CACHE_CAP_W = 32 };
static wchar_t *simple_dynload_dir_cache_w[SIMPLE_DYNLOAD_DIR_CACHE_CAP_W];
static size_t simple_dynload_dir_cache_len_w = 0;
static LONG simple_dynload_dir_cache_spin_w = 0;

static wchar_t *simple_dynload_full_path_w(const wchar_t *wide_path) {
    DWORD needed;
    wchar_t *full;
    if (!wide_path || !wide_path[0]) return NULL;
    needed = GetFullPathNameW(wide_path, 0, NULL, NULL);
    if (needed == 0) return NULL;
    full = (wchar_t *)malloc((size_t)needed * sizeof(wchar_t));
    if (!full) return NULL;
    if (GetFullPathNameW(wide_path, needed, full, NULL) == 0) {
        free(full);
        return NULL;
    }
    return full;
}

static void simple_dynload_register_parent_dll_dir_w(const wchar_t *wide_path) {
    typedef void *(WINAPI *spl_add_dll_dir_fn)(const wchar_t *);
    union { FARPROC proc; spl_add_dll_dir_fn fn; } add_dir;
    const wchar_t *last_sep = NULL;
    const wchar_t *p;
    HMODULE kernel32;
    size_t dir_len, i;
    wchar_t *wide_dir;
    const wchar_t *arg = NULL;
    int seen = 0;
    if (!wide_path || !wide_path[0]) return;
    for (p = wide_path; *p; ++p) {
        if (*p == L'\\' || *p == L'/') last_sep = p;
    }
    if (!last_sep || last_sep == wide_path) return;
    dir_len = (size_t)(last_sep - wide_path);
    wide_dir = (wchar_t *)malloc((dir_len + 1) * sizeof(wchar_t));
    if (!wide_dir) return;
    memcpy(wide_dir, wide_path, dir_len * sizeof(wchar_t));
    wide_dir[dir_len] = L'\0';
    arg = wide_dir;
    while (InterlockedCompareExchange(&simple_dynload_dir_cache_spin_w, 1, 0) != 0) {}
    for (i = 0; i < simple_dynload_dir_cache_len_w; ++i) {
        if (simple_dynload_dir_cache_w[i] &&
                wcscmp(simple_dynload_dir_cache_w[i], wide_dir) == 0) {
            seen = 1;
            break;
        }
    }
    if (!seen && simple_dynload_dir_cache_len_w < SIMPLE_DYNLOAD_DIR_CACHE_CAP_W) {
        simple_dynload_dir_cache_w[simple_dynload_dir_cache_len_w++] = wide_dir;
        wide_dir = NULL;
    }
    InterlockedExchange(&simple_dynload_dir_cache_spin_w, 0);
    if (seen) {
        free(wide_dir);
        return;
    }
    kernel32 = GetModuleHandleW(L"kernel32.dll");
    if (kernel32) {
        add_dir.proc = GetProcAddress(kernel32, "AddDllDirectory");
        if (add_dir.fn && arg) (void)add_dir.fn(arg);
    }
    free(wide_dir);
}

static HMODULE runtime_dynload_open_utf8(const char *path) {
    wchar_t *wide_path;
    wchar_t *load_path;
    HMODULE handle;
    DWORD flags;
    int has_sep = 0;
    const char *p;
    if (!path || !path[0]) return NULL;
    for (p = path; *p; ++p) {
        if (*p == '\\' || *p == '/') { has_sep = 1; break; }
    }
    wide_path = spl_win_utf8_to_wide(path, -1, MB_ERR_INVALID_CHARS,
        malloc, free, NULL);
    if (!wide_path) return NULL;
    if (has_sep) {
        load_path = simple_dynload_full_path_w(wide_path);
        free(wide_path);
        if (!load_path) return NULL;
        simple_dynload_register_parent_dll_dir_w(load_path);
        flags = LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR |
                LOAD_LIBRARY_SEARCH_DEFAULT_DIRS;
    } else {
        load_path = wide_path;
        flags = LOAD_LIBRARY_SEARCH_DEFAULT_DIRS;
    }
    handle = LoadLibraryExW(load_path, NULL, flags);
    free(load_path);
    return handle;
}
#endif

static void *simple_gpu_open(const char *path) {
#ifdef _WIN32
    return (void *)runtime_dynload_open_utf8(path);
#else
    return dlopen(path, RTLD_NOW | RTLD_LOCAL);
#endif
}

static void *simple_gpu_symbol(void *handle, const char *name) {
    if (!handle || !name) return NULL;
#ifdef _WIN32
    return (void *)GetProcAddress((HMODULE)handle, name);
#else
    return dlsym(handle, name);
#endif
}

static int simple_gpu_close(void *handle) {
    if (!handle) return 1;
#ifdef _WIN32
    return FreeLibrary((HMODULE)handle) != 0;
#else
    return dlclose(handle) == 0;
#endif
}

static void simple_gpu_snapshot_close_v1(int snapshot_fd) {
#ifdef _WIN32
    (void)snapshot_fd;
#else
    if (snapshot_fd >= 0) close(snapshot_fd);
#endif
}

static SimpleGpuProviderState *simple_gpu_state(int64_t backend_bit) {
    size_t i;
    for (i = 0; i < sizeof(simple_gpu_providers) / sizeof(simple_gpu_providers[0]); i++) {
        if (simple_gpu_providers[i].backend_bit == backend_bit) return &simple_gpu_providers[i];
    }
    return NULL;
}

static const char *const simple_cuda_required[] = {
    "rt_cuda_provider_available", "rt_cuda_provider_device_count", "rt_cuda_init",
    "rt_cuda_device_get", "rt_cuda_device_compute_capability", "rt_cuda_ctx_create",
    "rt_cuda_ctx_set_current", "rt_cuda_ctx_destroy", "rt_cuda_ctx_synchronize",
    "rt_cuda_mem_alloc", "rt_cuda_mem_free", "rt_cuda_memcpy_htod",
    "rt_cuda_memcpy_dtoh", "rt_cuda_memcpy_dtod", "rt_cuda_memset",
    "rt_cuda_memset_d32", "rt_cuda_module_load_data_bytes", "rt_cuda_module_unload",
    "rt_cuda_launch_kernel_name", "rt_cuda_sync", "rt_cuda_device_name",
    "rt_cuda_get_error_string"
};

static const char *const simple_vulkan_required[] = {
    "rt_vulkan_provider_is_available", "rt_vulkan_provider_device_count",
    "rt_vk_provider_available", "rt_vulkan_init", "rt_vulkan_shutdown",
    "rt_vulkan_select_device", "rt_vulkan_alloc_buffer", "rt_vulkan_free_buffer",
    "rt_vulkan_copy_to_buffer_raw", "rt_vulkan_copy_from_buffer_raw",
    "rt_vulkan_copy_from_buffer_strided_raw", "rt_vulkan_copy_from_buffer_regions_raw",
    "rt_vulkan_compile_spirv_raw", "rt_vulkan_destroy_shader",
    "rt_vulkan_create_compute_pipeline_raw", "rt_vulkan_destroy_pipeline",
    "rt_vulkan_create_descriptor_set", "rt_vulkan_bind_buffer",
    "rt_vulkan_destroy_descriptor_set", "rt_vulkan_begin_compute",
    "rt_vulkan_bind_pipeline", "rt_vulkan_bind_descriptors",
    "rt_vulkan_push_constants_raw", "rt_vulkan_dispatch", "rt_vulkan_end_compute",
    "rt_vulkan_discard_command", "rt_vulkan_fence_submission_supported",
    "rt_vulkan_accepted_compute_submit_count", "rt_vulkan_submit_and_wait_fence",
    "rt_vulkan_submit_no_wait", "rt_vulkan_wait_fence", "rt_vulkan_destroy_fence",
    "rt_vulkan_wait_idle", "rt_vulkan_device_name", "rt_vulkan_device_type",
    "rt_vulkan_selected_device_type", "rt_vulkan_device_driver_identity",
    "rt_vulkan_selected_device_driver_identity",
    "rt_vulkan_selected_device_driver_identity_hash", "rt_vulkan_get_last_error",
    "rt_vulkan_init_headless_present", "rt_vulkan_init_window_present",
    "rt_vulkan_init_external_window_present", "rt_vulkan_present_buffer",
    "rt_vulkan_present_buffer_regions_raw", "rt_vulkan_last_present_copy_bytes",
    "rt_vulkan_last_present_copy_rects", "rt_vulkan_destroy_swapchain"
};

static const char *const simple_metal_required[] = {
    "rt_metal_init", "rt_metal_is_available", "rt_metal_device_count",
    "rt_metal_device_name", "rt_metal_device_memory", "rt_metal_create_device",
    "rt_metal_destroy_device", "rt_metal_alloc_buffer", "rt_metal_free_buffer",
    "rt_metal_destroy_shader", "rt_metal_destroy_pipeline", "rt_metal_dispatch_compute",
    "rt_metal_create_compute_encoder", "rt_metal_end_compute_encoder",
    "rt_metal_destroy_compute_encoder", "rt_metal_set_buffer", "rt_metal_get_last_error",
    "rt_metal_create_render_pipeline", "rt_metal_destroy_render_pipeline",
    "rt_metal_create_texture", "rt_metal_free_texture", "rt_metal_begin_render_pass",
    "rt_metal_end_render_pass", "rt_metal_draw_indexed", "rt_metal_draw_primitives",
    "rt_metal_create_command_queue", "rt_metal_destroy_command_queue",
    "rt_metal_create_command_buffer", "rt_metal_commit_command_buffer",
    "rt_metal_wait_completed", "rt_metal_destroy_command_buffer",
    "rt_metal_create_sampler", "rt_metal_destroy_sampler", "rt_metal_set_viewport",
    "rt_metal_set_scissor", "rt_metal_create_swapchain", "rt_metal_destroy_swapchain",
    "rt_metal_present", "rt_metal_run_blit_frame", "rt_metal_run_compute_frame",
    "rt_metal_compile_shader_raw", "rt_metal_create_compute_pipeline_raw",
    "rt_metal_load_library_raw", "rt_metal_buffer_upload_raw",
    "rt_metal_buffer_download_raw", "rt_metal_set_bytes_raw"
};

static const char *const simple_directx_required[] = {
    "spl_dx_init", "spl_dx_is_available", "spl_dx_create_device",
    "spl_dx_destroy_device", "spl_dx_alloc_rw_buffer", "spl_dx_compile_cs",
    "spl_dx_dispatch_compute", "spl_dx_free_buffer", "spl_dx_wait_idle"
};

static int simple_gpu_has_required(void *handle, const char *const *names, size_t count) {
    size_t i;
    for (i = 0; i < count; i++) if (!simple_gpu_symbol(handle, names[i])) return 0;
    return 1;
}

static int simple_gpu_hex_nibble(char value) {
    if (value >= '0' && value <= '9') return value - '0';
    if (value >= 'a' && value <= 'f') return value - 'a' + 10;
    if (value >= 'A' && value <= 'F') return value - 'A' + 10;
    return -1;
}

static int simple_gpu_digest_matches_expected(
        const char *expected, const uint8_t digest[32]) {
    size_t i;
    if (!expected || strlen(expected) != 64 || !digest) return 0;
    for (i = 0; i < 32; i++) {
        int high = simple_gpu_hex_nibble(expected[i * 2]);
        int low = simple_gpu_hex_nibble(expected[i * 2 + 1]);
        if (high < 0 || low < 0 || digest[i] != (uint8_t)((high << 4) | low))
            return 0;
    }
    return 1;
}

#if defined(__linux__)
static int simple_gpu_snapshot_linux_v1(const char *path) {
    int snapshot = simple_dynload_snapshot_memfd_linux_v1(path, "simple-gpu-provider-v1");
    if (snapshot < 0) return -1;
    return simple_dynload_unique_snapshot_linux_v1(snapshot);
}
#endif

/* Reads the admission receipt named by SIMPLE_<BACKEND>_PROVIDER_RECEIPT and
 * takes the expected artifact digest from it (simple_gpu_provider_receipt_v1.h).
 * Returns 0 when the receipt is unreadable, oversized, carries no valid digest,
 * or disagrees with the digest env: the caller must then refuse the load. */
static int simple_gpu_receipt_digest_v1(const char *receipt_path,
        const char *digest_env_value, char out_hex[65]) {
    char text[16384];
    size_t length;
    FILE *file = fopen(receipt_path, "rb");
    out_hex[0] = '\0';
    if (!file) return 0;
    length = fread(text, 1, sizeof(text) - 1, file);
    if (length == sizeof(text) - 1 && fgetc(file) != EOF) length = 0;
    fclose(file);
    if (length == 0) return 0;
    text[length] = '\0';
    return simple_gpu_receipt_expected_digest_v1(text, digest_env_value, out_hex);
}

static void *simple_gpu_open_with_authentication_v1(
        const char *path, const char *digest_env, const char *receipt_env,
        uint8_t digest[32], int *authenticated, int *retained_snapshot_fd) {
    const char *expected = digest_env ? getenv(digest_env) : NULL;
    const char *receipt_path = receipt_env ? getenv(receipt_env) : NULL;
    char receipt_hex[65];
    void *handle;
    *authenticated = 0;
    *retained_snapshot_fd = -1;
    if (receipt_path && receipt_path[0]) {
        if (!simple_gpu_receipt_digest_v1(receipt_path, expected, receipt_hex))
            return NULL;
        expected = receipt_hex;
    }
    if (!expected || !expected[0]) return simple_gpu_open(path);
#if defined(__linux__)
    {
        int snapshot = simple_gpu_snapshot_linux_v1(path);
        char snapshot_path[64];
        if (snapshot < 0 || snprintf(snapshot_path, sizeof(snapshot_path),
                "/proc/self/fd/%d", snapshot) <= 0 ||
                !rt_sha256_file_raw_v1(snapshot_path, digest) ||
                !simple_gpu_digest_matches_expected(expected, digest)) {
            if (snapshot >= 0) close(snapshot);
            return NULL;
        }
        handle = simple_gpu_open(snapshot_path);
        if (!handle) close(snapshot);
        else *retained_snapshot_fd = snapshot;
        *authenticated = handle != NULL;
        return handle;
    }
#else
    /* No non-Linux platform currently offers this owner an immutable mapped
     * snapshot primitive. Never upgrade a before/after pathname hash into
     * exact-byte authority; generic ABI admission stays unavailable. */
    (void)path; (void)digest; (void)handle;
    return NULL;
#endif
}

static const SimpleGpuProviderAbiV1 *simple_gpu_validate_api(
        int64_t backend_bit, void *handle, int authenticated) {
    SimpleGpuProviderQueryV1 query;
    const SimpleGpuProviderAbiV1 *api;
    size_t required_size = offsetof(SimpleGpuProviderAbiV1, completion_release) +
        sizeof(((SimpleGpuProviderAbiV1 *)0)->completion_release);
    if (!authenticated || sizeof(void *) != 8 || sizeof(uintptr_t) != 8)
        return NULL;
    query = (SimpleGpuProviderQueryV1)simple_gpu_symbol(
        handle, "simple_gpu_provider_query_v1");
    if (!query || !(api = query()) || api->struct_size < required_size ||
            api->abi_major != SIMPLE_GPU_PROVIDER_ABI_MAJOR ||
            api->abi_minor > SIMPLE_GPU_PROVIDER_ABI_MINOR ||
            api->backend_bits != (uint64_t)backend_bit ||
            api->provider_identity == 0 || api->provider_identity > INT64_MAX ||
            api->operation_count < SIMPLE_GPU_OP_COUNT || !api->operations ||
            !api->shutdown || !api->session_open || !api->session_close ||
            !api->submit || !api->wait || !api->readback ||
            !api->resource_alloc || !api->resource_release ||
            !api->completion_release) return NULL;
    return api;
}

static int simple_gpu_validate_surface(
        int64_t backend_bit, void *handle,
        int64_t *abi_version, int64_t *backend_bits) {
    typedef int64_t (*QueryFn)(void);
    QueryFn abi = (QueryFn)simple_gpu_symbol(handle, "rt_simple_gpu_provider_abi_version");
    QueryFn bits = (QueryFn)simple_gpu_symbol(handle, "rt_simple_gpu_provider_backend_bits");
    const char *const *required = NULL;
    size_t count = 0;
    if (!abi || !bits || abi() != SIMPLE_GPU_PROVIDER_ABI_V1) return 0;
    *abi_version = SIMPLE_GPU_PROVIDER_ABI_V1;
    *backend_bits = bits();
    if ((*backend_bits & backend_bit) == 0) return 0;
    if (backend_bit == SIMPLE_GPU_BACKEND_CUDA) {
        required = simple_cuda_required;
        count = sizeof(simple_cuda_required) / sizeof(simple_cuda_required[0]);
    } else if (backend_bit == SIMPLE_GPU_BACKEND_VULKAN) {
        required = simple_vulkan_required;
        count = sizeof(simple_vulkan_required) / sizeof(simple_vulkan_required[0]);
    } else if (backend_bit == SIMPLE_GPU_BACKEND_METAL) {
        required = simple_metal_required;
        count = sizeof(simple_metal_required) / sizeof(simple_metal_required[0]);
    } else if (backend_bit == SIMPLE_GPU_BACKEND_DIRECTX) {
        required = simple_directx_required;
        count = sizeof(simple_directx_required) / sizeof(simple_directx_required[0]);
    }
    return required && simple_gpu_has_required(handle, required, count);
}

static void simple_gpu_clear_state_locked(SimpleGpuProviderState *state) {
    state->handle = NULL;
    state->abi_version = 0;
    state->backend_bits = 0;
    state->path = NULL;
    state->in_flight = 0;
    state->retained = 0;
    state->capability_bits = 0;
    state->provider_identity = 0;
    memset(state->artifact_digest, 0, sizeof(state->artifact_digest));
    state->snapshot_fd = -1;
    memset(&state->api_storage, 0, sizeof(state->api_storage));
    state->api = NULL;
    state->authenticated = 0;
    state->phase = SIMPLE_GPU_PROVIDER_EMPTY_V1;
}

static int simple_gpu_load_v1(SimpleGpuProviderState *state) {
    const char *path;
    char *path_copy = NULL;
    void *handle;
    int64_t abi_version = 0;
    int64_t backend_bits = 0;
    int valid = 0;
    int authenticated = 0;
    uint8_t artifact_digest[32] = {0};
    const SimpleGpuProviderAbiV1 *api = NULL;
    int close_ok;
    int snapshot_fd = -1;

    simple_gpu_lock();
    /* A concurrent first call must not report "unavailable" while another
     * thread is still loading: yield and re-check the lock-guarded phase until
     * the loader publishes ACTIVE or a terminal state. A re-entrant call from
     * the loader itself (e.g. a provider constructor calling back) cannot wait
     * on itself, so it reports "unavailable" as before. */
    while (state->phase == SIMPLE_GPU_PROVIDER_LOADING_V1) {
        if (simple_gpu_is_loader(state)) {
            simple_gpu_unlock();
            return 0;
        }
        simple_gpu_unlock();
        simple_gpu_yield();
        simple_gpu_lock();
    }
    if (state->phase == SIMPLE_GPU_PROVIDER_ACTIVE_V1) {
        simple_gpu_unlock();
        return 1;
    }
    if (state->phase != SIMPLE_GPU_PROVIDER_EMPTY_V1) {
        simple_gpu_unlock();
        return 0;
    }
    state->phase = SIMPLE_GPU_PROVIDER_LOADING_V1;
    simple_gpu_mark_loader(state);
    simple_gpu_unlock();

    path = getenv(state->path_env);
    if (path && path[0]) {
        path_copy = (char *)malloc(strlen(path) + 1);
        if (path_copy) memcpy(path_copy, path, strlen(path) + 1);
    }
    handle = path_copy ? simple_gpu_open_with_authentication_v1(
        path_copy, state->digest_env, state->receipt_env, artifact_digest,
        &authenticated, &snapshot_fd) : NULL;
    if (handle) valid = simple_gpu_validate_surface(
        state->backend_bit, handle, &abi_version, &backend_bits);
    if (handle && authenticated)
        api = simple_gpu_validate_api(state->backend_bit, handle, authenticated);
    /* The legacy per-symbol surface remains available for existing backends.
     * Generic sessions are admitted only through the authenticated table. */
    if (api) {
        valid = 1;
        abi_version = SIMPLE_GPU_PROVIDER_ABI_V1;
        backend_bits = state->backend_bit;
    }

    simple_gpu_lock();
    if (state->phase != SIMPLE_GPU_PROVIDER_LOADING_V1) {
        simple_gpu_unlock();
        close_ok = handle ? simple_gpu_close(handle) : 1;
        if (close_ok) simple_gpu_snapshot_close_v1(snapshot_fd);
        free(path_copy);
        return 0;
    }
    if (valid && state->generation != UINT64_MAX) {
        state->handle = handle;
        state->abi_version = abi_version;
        state->backend_bits = backend_bits;
        state->path = path_copy;
        state->snapshot_fd = snapshot_fd;
        if (api) {
            state->api_storage = *api;
            state->api = &state->api_storage;
        } else state->api = NULL;
        state->authenticated = api != NULL;
        if (api) {
            state->capability_bits = api->capability_bits;
            state->provider_identity = api->provider_identity;
            memcpy(state->artifact_digest, artifact_digest, 32);
        }
        state->generation++;
        state->phase = SIMPLE_GPU_PROVIDER_ACTIVE_V1;
        simple_gpu_unlock();
        return 1;
    }
    if (!handle) {
        state->phase = SIMPLE_GPU_PROVIDER_FAILED_V1;
        simple_gpu_unlock();
        free(path_copy);
        return 0;
    }
    state->handle = handle;
    state->path = path_copy;
    state->snapshot_fd = snapshot_fd;
    state->phase = SIMPLE_GPU_PROVIDER_CLOSING_V1;
    simple_gpu_unlock();
    close_ok = simple_gpu_close(handle);
    simple_gpu_lock();
    if (close_ok) {
        simple_gpu_clear_state_locked(state);
        state->phase = SIMPLE_GPU_PROVIDER_FAILED_V1;
    } else {
        state->phase = SIMPLE_GPU_PROVIDER_FAILED_V1;
    }
    simple_gpu_unlock();
    if (close_ok) {
        simple_gpu_snapshot_close_v1(snapshot_fd);
        free(path_copy);
    }
    return 0;
}

static int simple_gpu_ensure_active_v1(int64_t backend_bit) {
    SimpleGpuProviderState *state = simple_gpu_state(backend_bit);
    int active;
    if (!state) return 0;
    simple_gpu_lock();
    active = state->phase == SIMPLE_GPU_PROVIDER_ACTIVE_V1;
    simple_gpu_unlock();
    return active || simple_gpu_load_v1(state);
}

static int simple_gpu_call_acquire_v1(
        int64_t backend_bit, const char *name, SimpleGpuCallPinV1 *out) {
    SimpleGpuProviderState *state;
    void *symbol;
    if (!out) return 0;
    memset(out, 0, sizeof(*out));
    if (!simple_gpu_ensure_active_v1(backend_bit)) return 0;
    simple_gpu_lock();
    state = simple_gpu_state(backend_bit);
    if (!state || state->phase != SIMPLE_GPU_PROVIDER_ACTIVE_V1 ||
            state->generation == 0 || state->in_flight == UINT64_MAX) {
        simple_gpu_unlock();
        return 0;
    }
    symbol = simple_gpu_symbol(state->handle, name);
    if (!symbol) {
        simple_gpu_unlock();
        return 0;
    }
    state->in_flight++;
    out->state = state;
    out->symbol = symbol;
    out->generation = state->generation;
    out->active = 1;
    simple_gpu_unlock();
    return 1;
}

static void simple_gpu_call_release_v1(SimpleGpuCallPinV1 *pin) {
    /* This pin covers synchronous host execution only. Device resources and
     * asynchronous completions need their own fence-backed lifetime owner. */
    if (!pin || !pin->active || !pin->state) return;
    simple_gpu_lock();
    if (pin->state->generation == pin->generation &&
            pin->state->in_flight > 0)
        pin->state->in_flight--;
    simple_gpu_unlock();
    pin->active = 0;
}

enum { SIMPLE_GPU_OWNER_CAPACITY_V1 = 256 };
enum { SIMPLE_GPU_RESOURCE_MAX_BYTES_V1 = 1073741824 };

static uint64_t simple_gpu_readback_checksum_v1(
        const uint8_t *bytes, uint64_t length) {
    uint64_t value = UINT64_C(14695981039346656037);
    uint64_t i;
    for (i = 0; i < length; i++) {
        value ^= bytes[i];
        value *= UINT64_C(1099511628211);
    }
    return value;
}

typedef struct SimpleGpuOwnedSessionV1 {
    uint64_t token;
    uint64_t generation;
    uint64_t provider_handle;
    uint64_t device;
    uint32_t resources;
    uint32_t completions;
    int quarantined;
    int busy;
    SimpleGpuProviderState *state;
    int mapping_only;
    uint64_t context_scope;
    int context_scope_phase;
    int64_t scoped_context;
    int64_t prior_context;
    int64_t owned_context;
    uint64_t context_owner;
} SimpleGpuOwnedSessionV1;

typedef struct SimpleGpuOwnedResourceV1 {
    uint64_t token;
    uint64_t session_token;
    uint64_t provider_handle;
    uint64_t size_bytes;
    uint64_t generation;
    int quarantined;
    int busy;
    SimpleGpuProviderState *state;
} SimpleGpuOwnedResourceV1;

typedef struct SimpleGpuOwnedCompletionV1 {
    uint64_t token;
    uint64_t session_token;
    uint64_t provider_handle;
    uint64_t correlation_id;
    uint64_t generation;
    uint64_t terminal_resource_token;
    uint64_t checksum;
    uint64_t readback_length;
    int terminal;
    int readback_observed;
    int quarantined;
    int busy;
    SimpleGpuProviderState *state;
} SimpleGpuOwnedCompletionV1;

static SimpleGpuOwnedSessionV1 simple_gpu_sessions[SIMPLE_GPU_OWNER_CAPACITY_V1];
static SimpleGpuOwnedResourceV1 simple_gpu_resources[SIMPLE_GPU_OWNER_CAPACITY_V1];
static SimpleGpuOwnedCompletionV1 simple_gpu_completions[SIMPLE_GPU_OWNER_CAPACITY_V1];

static int simple_gpu_resource_has_completion_locked_v1(
        SimpleGpuOwnedSessionV1 *session, SimpleGpuOwnedResourceV1 *resource) {
    size_t i;
    for (i = 0; i < SIMPLE_GPU_OWNER_CAPACITY_V1; i++) {
        SimpleGpuOwnedCompletionV1 *completion = &simple_gpu_completions[i];
        if (completion->token && completion->token != UINT64_MAX &&
                completion->state == session->state &&
                completion->session_token == session->token &&
                completion->generation == session->generation &&
                completion->terminal_resource_token == resource->token)
            return 1;
    }
    return 0;
}

static int simple_gpu_token_exists_locked_v1(uint64_t token) {
    size_t i;
    for (i = 0; i < SIMPLE_GPU_OWNER_CAPACITY_V1; i++)
        if (simple_gpu_sessions[i].token == token ||
                simple_gpu_sessions[i].context_scope == token ||
                simple_gpu_resources[i].token == token ||
                simple_gpu_completions[i].token == token) return 1;
    return 0;
}

static uint64_t simple_gpu_next_token_locked_v1(void) {
    int attempt;
    for (attempt = 0; attempt < 16; attempt++) {
        uint64_t value = 0;
#ifdef _WIN32
        typedef BOOLEAN (WINAPI *RandomFn)(PVOID, ULONG);
        HMODULE library = LoadLibraryA("advapi32.dll");
        RandomFn fill = library ? (RandomFn)GetProcAddress(library, "SystemFunction036") : NULL;
        if (!fill || !fill(&value, (ULONG)sizeof(value))) {
            if (library) FreeLibrary(library);
            return 0;
        }
        FreeLibrary(library);
#else
        int fd = open("/dev/urandom", O_RDONLY | O_CLOEXEC);
        size_t offset = 0;
        if (fd < 0) return 0;
        while (offset < sizeof(value)) {
            ssize_t got = read(fd, (uint8_t *)&value + offset,
                sizeof(value) - offset);
            if (got < 0 && errno == EINTR) continue;
            if (got <= 0) { close(fd); return 0; }
            offset += (size_t)got;
        }
        close(fd);
#endif
        value &= UINT64_C(0x7fffffffffffffff);
        if (value != 0 && value != UINT64_MAX &&
                !simple_gpu_token_exists_locked_v1(value)) return value;
    }
    return 0;
}

static int simple_gpu_api_acquire_v1(
        int64_t backend_bit, SimpleGpuCallPinV1 *out,
        const SimpleGpuProviderAbiV1 **api) {
    SimpleGpuProviderState *state;
    if (!out || !api) return 0;
    memset(out, 0, sizeof(*out));
    *api = NULL;
    if (!simple_gpu_ensure_active_v1(backend_bit)) return 0;
    simple_gpu_lock();
    state = simple_gpu_state(backend_bit);
    if (!state || state->phase != SIMPLE_GPU_PROVIDER_ACTIVE_V1 ||
            !state->authenticated || !state->api || state->generation == 0 ||
            state->in_flight == UINT64_MAX) {
        simple_gpu_unlock();
        return 0;
    }
    state->in_flight++;
    out->state = state;
    out->generation = state->generation;
    out->active = 1;
    *api = state->api;
    simple_gpu_unlock();
    return 1;
}

static SimpleGpuOwnedSessionV1 *simple_gpu_session_locked_v1(
        int64_t backend_bit, uint64_t token) {
    size_t i;
    for (i = 0; i < SIMPLE_GPU_OWNER_CAPACITY_V1; i++) {
        SimpleGpuOwnedSessionV1 *entry = &simple_gpu_sessions[i];
        if (entry->token == token && entry->state && !entry->mapping_only &&
                entry->state->backend_bit == backend_bit &&
                entry->generation == entry->state->generation)
            return entry;
    }
    return NULL;
}

/* Mapping-only owners share the bounded token inventory with operational
 * sessions. They never call a provider session API or admit resources. */
int64_t rt_cuda_provider_mapping_retain_v1(int64_t identity, int64_t generation) {
    size_t slot;
    uint64_t token = 0;
    SimpleGpuProviderState *state;
    if (identity <= 0 || generation <= 0) return 0;
    simple_gpu_lock();
    state = simple_gpu_state(SIMPLE_GPU_BACKEND_CUDA);
    if (state && state->handle && state->phase == SIMPLE_GPU_PROVIDER_ACTIVE_V1 &&
            state->authenticated && state->provider_identity == (uint64_t)identity &&
            state->generation == (uint64_t)generation && state->retained != UINT64_MAX) {
        for (slot = 0; slot < SIMPLE_GPU_OWNER_CAPACITY_V1; slot++)
            if (simple_gpu_sessions[slot].token == 0) break;
        if (slot < SIMPLE_GPU_OWNER_CAPACITY_V1) token = simple_gpu_next_token_locked_v1();
        if (token) {
            simple_gpu_sessions[slot] = (SimpleGpuOwnedSessionV1){
                .token = token, .generation = state->generation, .state = state, .mapping_only = 1};
            state->retained++;
        }
    }
    simple_gpu_unlock();
    return (int64_t)token;
}

static SimpleGpuOwnedSessionV1 *simple_cuda_mapping_locked_v1(
        int64_t token, int64_t identity, int64_t generation) {
    SimpleGpuProviderState *state = simple_gpu_state(SIMPLE_GPU_BACKEND_CUDA);
    size_t slot;
    if (token <= 0 || identity <= 0 || generation <= 0 ||
            !state || !state->handle || state->phase != SIMPLE_GPU_PROVIDER_ACTIVE_V1 ||
            !state->authenticated || state->provider_identity != (uint64_t)identity ||
            state->generation != (uint64_t)generation || state->retained == 0) return NULL;
    for (slot = 0; slot < SIMPLE_GPU_OWNER_CAPACITY_V1; slot++) {
        SimpleGpuOwnedSessionV1 *entry = &simple_gpu_sessions[slot];
        if (entry->token == (uint64_t)token && entry->mapping_only && entry->state == state &&
                entry->generation == (uint64_t)generation) return entry;
    }
    return NULL;
}

int64_t rt_cuda_provider_mapping_release_v1(int64_t token, int64_t identity, int64_t generation) {
    SimpleGpuOwnedSessionV1 *entry;
    int64_t result = SIMPLE_GPU_STATUS_INVALID;
    simple_gpu_lock();
    entry = simple_cuda_mapping_locked_v1(token, identity, generation);
    if (entry && entry->context_scope == 0 && entry->owned_context == 0) {
        entry->state->retained--;
        memset(entry, 0, sizeof(*entry));
        result = SIMPLE_GPU_STATUS_OK;
    } else if (entry) {
        result = SIMPLE_GPU_STATUS_BUSY;
    }
    simple_gpu_unlock();
    return result;
}

static int simple_cuda_mapping_can_witness_locked_v1(SimpleGpuOwnedSessionV1 *entry) {
    return entry && entry->context_scope == 0 &&
        (entry->owned_context == 0 || entry->context_owner == simple_cuda_context_owner_v1);
}

int64_t rt_cuda_provider_mapping_selected_identity_v1(
        int64_t token, int64_t identity, int64_t generation) {
    typedef int64_t (*CountFn)(void);
    typedef int64_t (*DeviceFn)(int64_t);
    SimpleGpuOwnedSessionV1 *entry;
    SimpleGpuCallPinV1 pin = {0};
    CountFn count;
    DeviceFn get_device, query_identity;
    int64_t selected = 0;

    simple_gpu_lock();
    entry = simple_cuda_mapping_locked_v1(token, identity, generation);
    if (!simple_cuda_mapping_can_witness_locked_v1(entry) || entry->state->in_flight == UINT64_MAX) {
        simple_gpu_unlock();
        return 0;
    }
    count = (CountFn)simple_gpu_symbol(entry->state->handle, "rt_cuda_provider_device_count");
    get_device = (DeviceFn)simple_gpu_symbol(entry->state->handle, "rt_cuda_device_get");
    query_identity = (DeviceFn)simple_gpu_symbol(entry->state->handle, "rt_cuda_device_identity");
    if (!count || !get_device || !query_identity) {
        simple_gpu_unlock();
        return 0;
    }
    pin.state = entry->state;
    pin.generation = entry->generation;
    pin.active = 1;
    pin.state->in_flight++;
    simple_gpu_unlock();

    /* The existing raw CudaSession creates its owned context with handle 0.
     * Keep that concrete selection contract even if the provider reports
     * additional visible devices. */
    if (count() > 0 && get_device(0) == 0) selected = query_identity(0);
    simple_gpu_lock();
    entry = simple_cuda_mapping_locked_v1(token, identity, generation);
    if (!simple_cuda_mapping_can_witness_locked_v1(entry)) selected = 0;
    simple_gpu_unlock();
    simple_gpu_call_release_v1(&pin);
    return selected > 0 ? selected : 0;
}

enum {
    SIMPLE_CUDA_STACK_SUPPORTED_V1 = 0,
    SIMPLE_CUDA_STACK_CURRENT_V1 = 1,
    SIMPLE_CUDA_STACK_PUSH_V1 = 2,
    SIMPLE_CUDA_STACK_POP_V1 = 3
};
enum {
    SIMPLE_CUDA_SCOPE_CHANGING_V1 = 1,
    SIMPLE_CUDA_SCOPE_OPEN_V1 = 2,
    SIMPLE_CUDA_SCOPE_UNCERTAIN_V1 = 3
};
typedef int64_t (*SimpleCudaContextStackFnV1)(int64_t, int64_t);

static SimpleCudaContextStackFnV1 simple_cuda_context_stack_locked_v1(
        SimpleGpuOwnedSessionV1 *entry) {
    return (SimpleCudaContextStackFnV1)simple_gpu_symbol(
        entry->state->handle, "simple_cuda_processing_context_stack_v1");
}

static void simple_cuda_context_scope_clear_locked_v1(SimpleGpuOwnedSessionV1 *entry) {
    entry->context_scope = 0;
    entry->context_scope_phase = 0;
    entry->scoped_context = 0;
    entry->prior_context = 0;
    simple_cuda_context_scope_v1 = 0;
}

static uint64_t simple_cuda_context_scope_reserve_locked_v1(SimpleGpuOwnedSessionV1 *entry) {
    uint64_t guard = simple_gpu_next_token_locked_v1();
    if (guard) {
        entry->context_scope = guard;
        entry->context_scope_phase = SIMPLE_CUDA_SCOPE_CHANGING_V1;
        simple_cuda_context_scope_v1 = guard;
    }
    return guard;
}

typedef int64_t (*SimpleCudaContextFnV1)(int64_t);

/* Optional raw surface used by the detached Processing scope. Typed CUDA
 * providers can remain admitted without these symbols. */
static const char *const simple_cuda_detached_processing_required_v1[] = {
    "rt_cuda_ctx_destroy", "rt_cuda_ctx_synchronize", "rt_cuda_sync",
    "rt_cuda_mem_alloc", "rt_cuda_mem_free", "rt_cuda_memcpy_htod", "rt_cuda_memcpy_dtoh",
    "rt_cuda_memset_d32", "rt_cuda_module_load_data", "rt_cuda_module_unload", "rt_cuda_launch_kernel"
};

int64_t rt_cuda_provider_context_create_detached_v1(int64_t mapping, int64_t identity,
        int64_t generation) {
    SimpleGpuOwnedSessionV1 *entry;
    SimpleCudaContextStackFnV1 stack;
    SimpleCudaContextFnV1 create;
    int64_t prior, context = 0, status = 0;
    if (simple_cuda_context_scope_v1 != 0) return SIMPLE_GPU_STATUS_BUSY;
    simple_gpu_lock();
    entry = simple_cuda_mapping_locked_v1(mapping, identity, generation);
    if (entry && (entry->context_scope != 0 || entry->owned_context != 0)) {
        simple_gpu_unlock();
        return SIMPLE_GPU_STATUS_BUSY;
    }
    if (!entry || !(stack = simple_cuda_context_stack_locked_v1(entry)) ||
            !(create = (SimpleCudaContextFnV1)simple_gpu_symbol(entry->state->handle, "rt_cuda_ctx_create")) ||
            !simple_gpu_has_required(entry->state->handle, simple_cuda_detached_processing_required_v1,
                sizeof(simple_cuda_detached_processing_required_v1) / sizeof(simple_cuda_detached_processing_required_v1[0])) ||
            (!simple_cuda_context_owner_v1 && simple_cuda_context_owner_serial_v1 == UINT64_MAX) ||
            !simple_cuda_context_scope_reserve_locked_v1(entry)) {
        simple_gpu_unlock();
        return 0;
    }
    if (!simple_cuda_context_owner_v1)
        simple_cuda_context_owner_v1 = ++simple_cuda_context_owner_serial_v1;
    simple_gpu_unlock();

    if (stack(SIMPLE_CUDA_STACK_SUPPORTED_V1, 0) == 1) {
        prior = stack(SIMPLE_CUDA_STACK_CURRENT_V1, 0);
        if (prior < 0) {
            status = SIMPLE_GPU_STATUS_FAILED;
        } else {
            /* This is the same exact device-handle-0 route as CudaSession.
             * After create has been attempted, a driver error can leave the
             * stack or ownership uncertain even if no handle was returned. */
            context = create(0);
            if (context > 0 && context != prior &&
                    stack(SIMPLE_CUDA_STACK_CURRENT_V1, 0) == context &&
                    stack(SIMPLE_CUDA_STACK_POP_V1, 0) == context &&
                    stack(SIMPLE_CUDA_STACK_CURRENT_V1, 0) == prior)
                status = context;
            else
                status = SIMPLE_GPU_STATUS_UNCERTAIN;
        }
    }
    simple_gpu_lock();
    if (status > 0 || status == SIMPLE_GPU_STATUS_UNCERTAIN) {
        entry->context_owner = simple_cuda_context_owner_v1;
        if (context > 0) entry->owned_context = context;
    }
    if (status == SIMPLE_GPU_STATUS_UNCERTAIN)
        entry->context_scope_phase = SIMPLE_CUDA_SCOPE_UNCERTAIN_V1;
    else
        simple_cuda_context_scope_clear_locked_v1(entry);
    simple_gpu_unlock();
    return status;
}

int64_t rt_cuda_provider_context_destroy_detached_v1(int64_t mapping, int64_t identity,
        int64_t generation, int64_t context) {
    SimpleGpuOwnedSessionV1 *entry;
    SimpleCudaContextStackFnV1 stack;
    SimpleCudaContextFnV1 destroy;
    int64_t prior, status;
    if (context <= 0 || !simple_cuda_context_owner_v1) return SIMPLE_GPU_STATUS_INVALID;
    if (simple_cuda_context_scope_v1 != 0) return SIMPLE_GPU_STATUS_BUSY;
    simple_gpu_lock();
    entry = simple_cuda_mapping_locked_v1(mapping, identity, generation);
    if (!entry || entry->owned_context != context ||
            entry->context_owner != simple_cuda_context_owner_v1) {
        simple_gpu_unlock();
        return SIMPLE_GPU_STATUS_INVALID;
    }
    if (entry->context_scope != 0) {
        simple_gpu_unlock();
        return SIMPLE_GPU_STATUS_BUSY;
    }
    if (!(stack = simple_cuda_context_stack_locked_v1(entry)) ||
            !(destroy = (SimpleCudaContextFnV1)simple_gpu_symbol(entry->state->handle, "rt_cuda_ctx_destroy")) ||
            !simple_cuda_context_scope_reserve_locked_v1(entry)) {
        simple_gpu_unlock();
        return SIMPLE_GPU_STATUS_UNAVAILABLE;
    }
    simple_gpu_unlock();

    prior = stack(SIMPLE_CUDA_STACK_CURRENT_V1, 0);
    if (prior < 0)
        status = SIMPLE_GPU_STATUS_FAILED;
    else if (prior == context)
        status = SIMPLE_GPU_STATUS_INVALID;
    else if (destroy(context) == 0 && stack(SIMPLE_CUDA_STACK_CURRENT_V1, 0) == prior)
        status = SIMPLE_GPU_STATUS_OK;
    else
        status = SIMPLE_GPU_STATUS_UNCERTAIN;
    simple_gpu_lock();
    if (status == SIMPLE_GPU_STATUS_UNCERTAIN) {
        entry->context_scope_phase = SIMPLE_CUDA_SCOPE_UNCERTAIN_V1;
    } else {
        if (status == SIMPLE_GPU_STATUS_OK) {
            entry->owned_context = 0;
            entry->context_owner = 0;
        }
        simple_cuda_context_scope_clear_locked_v1(entry);
    }
    simple_gpu_unlock();
    return status;
}

int64_t rt_cuda_provider_context_scope_enter_v1(int64_t mapping, int64_t identity,
        int64_t generation, int64_t context) {
    SimpleGpuOwnedSessionV1 *entry;
    SimpleCudaContextStackFnV1 stack;
    uint64_t guard;
    int64_t prior = -1, status = 0;
    if (simple_cuda_context_scope_v1 != 0) return SIMPLE_GPU_STATUS_BUSY;
    if (context <= 0) return SIMPLE_GPU_STATUS_INVALID;
    simple_gpu_lock();
    entry = simple_cuda_mapping_locked_v1(mapping, identity, generation);
    if (entry && entry->context_scope != 0) {
        simple_gpu_unlock();
        return SIMPLE_GPU_STATUS_BUSY;
    }
    if (entry && entry->owned_context != 0 && (entry->owned_context != context ||
            entry->context_owner != simple_cuda_context_owner_v1)) {
        simple_gpu_unlock();
        return SIMPLE_GPU_STATUS_INVALID;
    }
    if (entry && entry->owned_context == 0) {
        size_t slot;
        for (slot = 0; slot < SIMPLE_GPU_OWNER_CAPACITY_V1; slot++) {
            if (simple_gpu_sessions[slot].owned_context == context) {
                simple_gpu_unlock();
                return SIMPLE_GPU_STATUS_INVALID;
            }
        }
    }
    if (!entry || !(stack = simple_cuda_context_stack_locked_v1(entry)) ||
            !(guard = simple_cuda_context_scope_reserve_locked_v1(entry))) {
        simple_gpu_unlock();
        return 0;
    }
    entry->scoped_context = context;
    simple_gpu_unlock();

    /* The mapping cannot be released while this guard is reserved. No
     * provider callback runs under the loader lock. */
    if (stack(SIMPLE_CUDA_STACK_SUPPORTED_V1, 0) == 1) {
        prior = stack(SIMPLE_CUDA_STACK_CURRENT_V1, 0);
        if (prior < 0)
            status = SIMPLE_GPU_STATUS_FAILED;
        else if (prior == context)
            status = SIMPLE_GPU_STATUS_INVALID;
        else if (stack(SIMPLE_CUDA_STACK_PUSH_V1, context) == 0 &&
                stack(SIMPLE_CUDA_STACK_CURRENT_V1, 0) == context)
            status = (int64_t)guard;
        else
            status = SIMPLE_GPU_STATUS_UNCERTAIN;
    }
    simple_gpu_lock();
    if (status <= 0 && status != SIMPLE_GPU_STATUS_UNCERTAIN) {
        simple_cuda_context_scope_clear_locked_v1(entry);
    } else {
        entry->prior_context = prior;
        entry->context_scope_phase = status > 0 ?
            SIMPLE_CUDA_SCOPE_OPEN_V1 : SIMPLE_CUDA_SCOPE_UNCERTAIN_V1;
    }
    simple_gpu_unlock();
    return status;
}

int64_t rt_cuda_provider_context_scope_leave_v1(int64_t mapping, int64_t identity,
        int64_t generation, int64_t guard) {
    SimpleGpuOwnedSessionV1 *entry;
    SimpleCudaContextStackFnV1 stack;
    int64_t context, prior, current, status;
    if (guard <= 0 || simple_cuda_context_scope_v1 != (uint64_t)guard)
        return SIMPLE_GPU_STATUS_INVALID;
    simple_gpu_lock();
    entry = simple_cuda_mapping_locked_v1(mapping, identity, generation);
    if (!entry || entry->context_scope != (uint64_t)guard) {
        simple_gpu_unlock();
        return SIMPLE_GPU_STATUS_INVALID;
    }
    if (entry->context_scope_phase != SIMPLE_CUDA_SCOPE_OPEN_V1) {
        status = entry->context_scope_phase == SIMPLE_CUDA_SCOPE_UNCERTAIN_V1 ?
            SIMPLE_GPU_STATUS_UNCERTAIN : SIMPLE_GPU_STATUS_BUSY;
        simple_gpu_unlock();
        return status;
    }
    stack = simple_cuda_context_stack_locked_v1(entry);
    entry->context_scope_phase = SIMPLE_CUDA_SCOPE_CHANGING_V1;
    context = entry->scoped_context;
    prior = entry->prior_context;
    simple_gpu_unlock();

    current = stack ? stack(SIMPLE_CUDA_STACK_CURRENT_V1, 0) : -1;
    if (current >= 0 && current != context) {
        /* No CUDA mutation. The owner of the intervening stack frame can
         * restore this guard's top before a retry. */
        status = SIMPLE_GPU_STATUS_INVALID;
    } else if (current == context && stack(SIMPLE_CUDA_STACK_POP_V1, 0) == context &&
            stack(SIMPLE_CUDA_STACK_CURRENT_V1, 0) == prior) {
        status = SIMPLE_GPU_STATUS_OK;
    } else {
        status = SIMPLE_GPU_STATUS_UNCERTAIN;
    }
    simple_gpu_lock();
    if (status == SIMPLE_GPU_STATUS_OK)
        simple_cuda_context_scope_clear_locked_v1(entry);
    else
        entry->context_scope_phase = status == SIMPLE_GPU_STATUS_INVALID ?
            SIMPLE_CUDA_SCOPE_OPEN_V1 : SIMPLE_CUDA_SCOPE_UNCERTAIN_V1;
    simple_gpu_unlock();
    return status;
}

static SimpleGpuOwnedResourceV1 *simple_gpu_resource_locked_v1(
        SimpleGpuOwnedSessionV1 *session, uint64_t token) {
    size_t i;
    for (i = 0; i < SIMPLE_GPU_OWNER_CAPACITY_V1; i++) {
        SimpleGpuOwnedResourceV1 *entry = &simple_gpu_resources[i];
        if (entry->token == token && entry->state == session->state &&
                entry->session_token == session->token &&
                entry->generation == session->generation)
            return entry;
    }
    return NULL;
}

static SimpleGpuOwnedCompletionV1 *simple_gpu_completion_locked_v1(
        SimpleGpuOwnedSessionV1 *session, uint64_t token) {
    size_t i;
    for (i = 0; i < SIMPLE_GPU_OWNER_CAPACITY_V1; i++) {
        SimpleGpuOwnedCompletionV1 *entry = &simple_gpu_completions[i];
        if (entry->token == token && entry->state == session->state &&
                entry->session_token == session->token &&
                entry->generation == session->generation)
            return entry;
    }
    return NULL;
}

static int simple_gpu_session_children_quarantined_locked_v1(
        SimpleGpuOwnedSessionV1 *session) {
    size_t i;
    uint32_t resources = 0, completions = 0;
    for (i = 0; i < SIMPLE_GPU_OWNER_CAPACITY_V1; i++) {
        if (simple_gpu_resources[i].state == session->state &&
                simple_gpu_resources[i].session_token == session->token) {
            if (!simple_gpu_resources[i].quarantined) return 0;
            resources++;
        }
        if (simple_gpu_completions[i].state == session->state &&
                simple_gpu_completions[i].session_token == session->token) {
            if (!simple_gpu_completions[i].quarantined) return 0;
            completions++;
        }
    }
    return resources == session->resources && completions == session->completions;
}

static void simple_gpu_session_children_clear_locked_v1(
        SimpleGpuOwnedSessionV1 *session) {
    size_t i;
    for (i = 0; i < SIMPLE_GPU_OWNER_CAPACITY_V1; i++) {
        if (simple_gpu_resources[i].state == session->state &&
                simple_gpu_resources[i].session_token == session->token) {
            memset(&simple_gpu_resources[i], 0, sizeof(simple_gpu_resources[i]));
            if (session->state->retained) session->state->retained--;
        }
        if (simple_gpu_completions[i].state == session->state &&
                simple_gpu_completions[i].session_token == session->token) {
            memset(&simple_gpu_completions[i], 0, sizeof(simple_gpu_completions[i]));
            if (session->state->retained) session->state->retained--;
        }
    }
    session->resources = 0;
    session->completions = 0;
}

int64_t rt_gpu_provider_session_open(int64_t backend_bit, int64_t device) {
    SimpleGpuCallPinV1 pin;
    const SimpleGpuProviderAbiV1 *api;
    SimpleGpuHandleV1 provider_handle = 0;
    size_t slot;
    uint64_t token, result_token = 0;
    SimpleGpuStatusV1 status, cleanup_status = SIMPLE_GPU_STATUS_OK;
    if (device < 0 || !simple_gpu_api_acquire_v1(backend_bit, &pin, &api)) return 0;
    simple_gpu_lock();
    for (slot = 0; slot < SIMPLE_GPU_OWNER_CAPACITY_V1; slot++)
        if (simple_gpu_sessions[slot].token == 0) break;
    token = slot < SIMPLE_GPU_OWNER_CAPACITY_V1 ? simple_gpu_next_token_locked_v1() : 0;
    if (token) simple_gpu_sessions[slot].token = UINT64_MAX;
    simple_gpu_unlock();
    if (!token) { simple_gpu_call_release_v1(&pin); return 0; }
    status = api->session_open((uint64_t)backend_bit, (uint64_t)device, &provider_handle);
    simple_gpu_lock();
    if (status == SIMPLE_GPU_STATUS_OK && provider_handle &&
            pin.state->generation == pin.generation &&
            pin.state->phase == SIMPLE_GPU_PROVIDER_ACTIVE_V1 &&
            pin.state->retained != UINT64_MAX) {
        simple_gpu_sessions[slot] = (SimpleGpuOwnedSessionV1){
            .token = token,
            .generation = pin.generation,
            .provider_handle = provider_handle,
            .device = (uint64_t)device,
            .state = pin.state};
        pin.state->retained++;
        result_token = token;
    } else {
        simple_gpu_sessions[slot].token = UINT64_MAX;
    }
    simple_gpu_unlock();
    if (!result_token && provider_handle)
        cleanup_status = api->session_close(provider_handle);
    if (!result_token) {
        int uncertain = status != SIMPLE_GPU_STATUS_REJECTED || provider_handle != 0;
        if (provider_handle && cleanup_status == SIMPLE_GPU_STATUS_OK) uncertain = 0;
        simple_gpu_lock();
        if (uncertain &&
                pin.state->retained != UINT64_MAX) {
            simple_gpu_sessions[slot] = (SimpleGpuOwnedSessionV1){
                .token = token,
                .generation = pin.generation,
                .provider_handle = provider_handle,
                .device = (uint64_t)device,
                .quarantined = 1,
                .state = pin.state};
            pin.state->retained++;
            if (pin.state->phase == SIMPLE_GPU_PROVIDER_RETIRING_V1)
                pin.state->phase = SIMPLE_GPU_PROVIDER_ACTIVE_V1;
        } else memset(&simple_gpu_sessions[slot], 0,
            sizeof(simple_gpu_sessions[slot]));
        simple_gpu_unlock();
    }
    simple_gpu_call_release_v1(&pin);
    return (int64_t)result_token;
}

int64_t rt_gpu_provider_session_close(
        int64_t backend_bit, int64_t session_token) {
    SimpleGpuOwnedSessionV1 snapshot;
    SimpleGpuOwnedSessionV1 *session;
    SimpleGpuCallPinV1 pin;
    const SimpleGpuProviderAbiV1 *api;
    SimpleGpuStatusV1 status;
    if (session_token <= 0 || !simple_gpu_api_acquire_v1(backend_bit, &pin, &api))
        return SIMPLE_GPU_STATUS_UNAVAILABLE;
    simple_gpu_lock();
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    if (!session || session->busy ||
            ((session->resources || session->completions) &&
                !simple_gpu_session_children_quarantined_locked_v1(session))) {
        simple_gpu_unlock(); simple_gpu_call_release_v1(&pin);
        return session ? SIMPLE_GPU_STATUS_BUSY : SIMPLE_GPU_STATUS_INVALID;
    }
    session->busy = 1;
    snapshot = *session;
    simple_gpu_unlock();
    status = api->session_close(snapshot.provider_handle);
    if (status == SIMPLE_GPU_STATUS_OK) {
        simple_gpu_lock();
        session = simple_gpu_session_locked_v1(backend_bit, snapshot.token);
        if (session && ((session->resources == 0 && session->completions == 0) ||
                simple_gpu_session_children_quarantined_locked_v1(session))) {
            simple_gpu_session_children_clear_locked_v1(session);
            memset(session, 0, sizeof(*session));
            if (pin.state->retained) pin.state->retained--;
        } else status = SIMPLE_GPU_STATUS_BUSY;
        simple_gpu_unlock();
    } else {
        simple_gpu_lock();
        session = simple_gpu_session_locked_v1(backend_bit, snapshot.token);
        if (session) session->busy = 0;
        simple_gpu_unlock();
    }
    simple_gpu_call_release_v1(&pin);
    return status;
}

int64_t rt_gpu_provider_quarantine_drain(int64_t backend_bit) {
    size_t attempt;
    for (attempt = 0; attempt < SIMPLE_GPU_OWNER_CAPACITY_V1; attempt++) {
        uint64_t token = 0;
        size_t i;
        SimpleGpuStatusV1 status;
        simple_gpu_lock();
        for (i = 0; i < SIMPLE_GPU_OWNER_CAPACITY_V1; i++) {
            SimpleGpuOwnedSessionV1 *session = &simple_gpu_sessions[i];
            if (session->state && !session->mapping_only && session->state->backend_bit == backend_bit &&
                    (session->quarantined ||
                        ((session->resources || session->completions) &&
                            simple_gpu_session_children_quarantined_locked_v1(
                                session)))) {
                token = session->token;
                break;
            }
        }
        simple_gpu_unlock();
        if (!token) return SIMPLE_GPU_STATUS_OK;
        status = (SimpleGpuStatusV1)rt_gpu_provider_session_close(
            backend_bit, (int64_t)token);
        if (status != SIMPLE_GPU_STATUS_OK) return status;
    }
    return SIMPLE_GPU_STATUS_BUSY;
}

int64_t rt_gpu_provider_session_authority_word(
        int64_t backend_bit, int64_t session_token, int64_t word) {
    SimpleGpuOwnedSessionV1 *session;
    uint64_t value = 0;
    if (session_token <= 0 || word < 0 || word > 6) return 0;
    simple_gpu_lock();
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    if (session && !session->quarantined) {
        if (word == 0) value = session->state->provider_identity;
        else if (word == 1) value = session->generation;
        else if (word == 2) value = session->device;
        else {
            int i;
            for (i = 0; i < 8; i++)
                value = (value << 8) |
                    session->state->artifact_digest[(word - 3) * 8 + i];
        }
    }
    simple_gpu_unlock();
    return (int64_t)value;
}

int64_t rt_gpu_provider_resource_authority_word(int64_t backend_bit,
        int64_t session_token, int64_t resource_token, int64_t word) {
    SimpleGpuOwnedSessionV1 *session;
    SimpleGpuOwnedResourceV1 *resource;
    uint64_t value = 0;
    if (session_token <= 0 || resource_token <= 0 || word < 0 || word > 2) return 0;
    simple_gpu_lock();
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    resource = session ? simple_gpu_resource_locked_v1(
        session, (uint64_t)resource_token) : NULL;
    if (resource && !resource->quarantined) {
        if (word == 0) value = resource->size_bytes;
        else if (word == 1) value = resource->generation;
        else value = resource->session_token;
    }
    simple_gpu_unlock();
    return (int64_t)value;
}

int64_t rt_gpu_provider_completion_authority_word(int64_t backend_bit,
        int64_t session_token, int64_t completion_token, int64_t word) {
    SimpleGpuOwnedSessionV1 *session;
    SimpleGpuOwnedCompletionV1 *completion;
    uint64_t value = 0;
    if (session_token <= 0 || completion_token <= 0 || word < 0 || word > 6)
        return 0;
    simple_gpu_lock();
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    completion = session ? simple_gpu_completion_locked_v1(
        session, (uint64_t)completion_token) : NULL;
    if (completion && !completion->quarantined && completion->terminal &&
            completion->readback_observed) {
        if (word == 0) value = completion->correlation_id;
        else if (word == 1) value = completion->generation;
        else if (word == 2) value = completion->terminal_resource_token;
        else if (word == 3) value = completion->checksum;
        else if (word == 4) value = completion->readback_length;
        else if (word == 5) value = 1;
        else value = session->device;
    }
    simple_gpu_unlock();
    return (int64_t)value;
}

int64_t rt_gpu_provider_device_image_authority_word(int64_t backend_bit,
        int64_t session_token, int64_t image_token, int64_t word) {
    /* Device-program bytes are not owned by the hosted provider registry yet.
     * A provider/session pair cannot manufacture image authority from routing
     * metadata, so every word remains unavailable until that retained owner is
     * implemented and independently verified. */
    (void)backend_bit;
    (void)session_token;
    (void)image_token;
    (void)word;
    return 0;
}

int64_t rt_gpu_provider_resource_alloc(int64_t backend_bit, int64_t session_token,
        int64_t size_bytes, int64_t flags, int64_t usage_bits) {
    SimpleGpuCallPinV1 pin;
    const SimpleGpuProviderAbiV1 *api;
    SimpleGpuOwnedSessionV1 *session;
    SimpleGpuResourceDescV1 desc;
    SimpleGpuHandleV1 provider_handle = 0;
    uint64_t provider_session = 0, token = 0, result_token = 0;
    size_t slot;
    SimpleGpuStatusV1 status, cleanup_status = SIMPLE_GPU_STATUS_OK;
    if (session_token <= 0 || size_bytes <= 0 ||
            size_bytes > SIMPLE_GPU_RESOURCE_MAX_BYTES_V1 || flags < 0 ||
            (uint64_t)flags > UINT32_MAX || usage_bits < 0 ||
            !simple_gpu_api_acquire_v1(backend_bit, &pin, &api)) return 0;
    simple_gpu_lock();
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    for (slot = 0; session && slot < SIMPLE_GPU_OWNER_CAPACITY_V1; slot++)
        if (simple_gpu_resources[slot].token == 0) break;
    if (session && !session->busy && slot < SIMPLE_GPU_OWNER_CAPACITY_V1 &&
            session->resources != UINT32_MAX && pin.state->retained != UINT64_MAX)
        token = simple_gpu_next_token_locked_v1();
    if (token) {
        simple_gpu_resources[slot].token = UINT64_MAX;
        provider_session = session->provider_handle;
        session->busy = 1;
    }
    simple_gpu_unlock();
    if (!token) { simple_gpu_call_release_v1(&pin); return 0; }
    desc = (SimpleGpuResourceDescV1){sizeof(desc), (uint32_t)flags,
        (uint64_t)size_bytes, (uint64_t)usage_bits};
    status = api->resource_alloc(provider_session, &desc, &provider_handle);
    simple_gpu_lock();
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    if (status == SIMPLE_GPU_STATUS_OK && provider_handle && session) {
        simple_gpu_resources[slot] = (SimpleGpuOwnedResourceV1){token,
            (uint64_t)session_token, provider_handle, (uint64_t)size_bytes,
            pin.generation, 0, 0, pin.state};
        session->resources++; session->busy = 0; pin.state->retained++;
        result_token = token;
    } else {
        simple_gpu_resources[slot].token = UINT64_MAX;
    }
    simple_gpu_unlock();
    if (!result_token && provider_handle)
        cleanup_status = api->resource_release(provider_session, provider_handle);
    if (!result_token) {
        int uncertain = status != SIMPLE_GPU_STATUS_REJECTED || provider_handle != 0;
        if (provider_handle && cleanup_status == SIMPLE_GPU_STATUS_OK) uncertain = 0;
        simple_gpu_lock();
        session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
        if (session && uncertain &&
                session->resources != UINT32_MAX && pin.state->retained != UINT64_MAX) {
            simple_gpu_resources[slot] = (SimpleGpuOwnedResourceV1){token,
                (uint64_t)session_token, provider_handle, (uint64_t)size_bytes,
                pin.generation, 1, 0, pin.state};
            session->resources++; pin.state->retained++;
        } else memset(&simple_gpu_resources[slot], 0,
            sizeof(simple_gpu_resources[slot]));
        if (session) session->busy = 0;
        simple_gpu_unlock();
    }
    simple_gpu_call_release_v1(&pin);
    return (int64_t)result_token;
}

int64_t rt_gpu_provider_resource_release(int64_t backend_bit, int64_t session_token,
        int64_t resource_token) {
    SimpleGpuCallPinV1 pin;
    const SimpleGpuProviderAbiV1 *api;
    SimpleGpuOwnedSessionV1 *session;
    SimpleGpuOwnedResourceV1 *resource;
    uint64_t provider_session, provider_resource;
    SimpleGpuStatusV1 status;
    if (session_token <= 0 || resource_token <= 0 ||
            !simple_gpu_api_acquire_v1(backend_bit, &pin, &api))
        return SIMPLE_GPU_STATUS_UNAVAILABLE;
    simple_gpu_lock();
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    resource = session ? simple_gpu_resource_locked_v1(session, (uint64_t)resource_token) : NULL;
    if (!resource || session->busy || resource->busy ||
            simple_gpu_resource_has_completion_locked_v1(session, resource)) {
        simple_gpu_unlock(); simple_gpu_call_release_v1(&pin);
        return resource ? SIMPLE_GPU_STATUS_BUSY : SIMPLE_GPU_STATUS_INVALID; }
    resource->busy = 1;
    provider_session = session->provider_handle;
    provider_resource = resource->provider_handle;
    simple_gpu_unlock();
    status = api->resource_release(provider_session, provider_resource);
    if (status == SIMPLE_GPU_STATUS_OK) {
        simple_gpu_lock();
        session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
        resource = session ? simple_gpu_resource_locked_v1(session, (uint64_t)resource_token) : NULL;
        if (resource) {
            memset(resource, 0, sizeof(*resource));
            if (session->resources) session->resources--;
            if (pin.state->retained) pin.state->retained--;
        }
        simple_gpu_unlock();
    } else {
        simple_gpu_lock();
        session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
        resource = session ? simple_gpu_resource_locked_v1(session, (uint64_t)resource_token) : NULL;
        if (resource) resource->busy = 0;
        simple_gpu_unlock();
    }
    simple_gpu_call_release_v1(&pin);
    return status;
}

int64_t rt_gpu_provider_submit_raw(int64_t backend_bit, int64_t session_token,
        int64_t resource_token, int64_t format, int64_t data, int64_t length,
        int64_t correlation_id) {
    SimpleGpuCallPinV1 pin;
    const SimpleGpuProviderAbiV1 *api;
    SimpleGpuOwnedSessionV1 *session;
    SimpleGpuOwnedResourceV1 *resource;
    SimpleGpuSubmitV1 request;
    SimpleGpuHandleV1 provider_handle = 0;
    uint64_t provider_session = 0, provider_resource = 0;
    uint64_t token = 0, result_token = 0;
    size_t slot;
    SimpleGpuStatusV1 status, cleanup_status = SIMPLE_GPU_STATUS_OK;
    if (session_token <= 0 || resource_token <= 0 ||
            format < 0 || (uint64_t)format > UINT32_MAX ||
            data == 0 || length <= 0 ||
            correlation_id <= 0 || !simple_gpu_api_acquire_v1(backend_bit, &pin, &api))
        return 0;
    simple_gpu_lock();
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    resource = session ? simple_gpu_resource_locked_v1(
        session, (uint64_t)resource_token) : NULL;
    for (slot = 0; resource && slot < SIMPLE_GPU_OWNER_CAPACITY_V1; slot++)
        if (simple_gpu_completions[slot].token == 0) break;
    if (session && resource && !session->busy && !resource->busy &&
            !resource->quarantined && slot < SIMPLE_GPU_OWNER_CAPACITY_V1 &&
            !simple_gpu_resource_has_completion_locked_v1(session, resource) &&
            session->completions != UINT32_MAX && pin.state->retained != UINT64_MAX)
        token = simple_gpu_next_token_locked_v1();
    if (token) {
        simple_gpu_completions[slot].token = UINT64_MAX;
        provider_session = session->provider_handle;
        provider_resource = resource->provider_handle;
        session->busy = 1;
        resource->busy = 1;
    }
    simple_gpu_unlock();
    if (!token) { simple_gpu_call_release_v1(&pin); return 0; }
    request = (SimpleGpuSubmitV1){sizeof(request), (uint32_t)format,
        (const uint8_t *)(uintptr_t)data, (uint64_t)length,
        (uint64_t)correlation_id, provider_resource};
    status = api->submit(provider_session, &request, &provider_handle);
    simple_gpu_lock();
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    resource = session ? simple_gpu_resource_locked_v1(
        session, (uint64_t)resource_token) : NULL;
    if (status == SIMPLE_GPU_STATUS_OK && provider_handle && session && resource) {
        simple_gpu_completions[slot] = (SimpleGpuOwnedCompletionV1){token,
            (uint64_t)session_token, provider_handle, (uint64_t)correlation_id,
            pin.generation, (uint64_t)resource_token, 0, 0, 0, 0, 0, 0,
            pin.state};
        session->completions++; session->busy = 0; resource->busy = 0;
        pin.state->retained++;
        result_token = token;
    } else {
        simple_gpu_completions[slot].token = UINT64_MAX;
    }
    simple_gpu_unlock();
    if (!result_token && provider_handle)
        cleanup_status = api->completion_release(provider_session, provider_handle);
    if (!result_token) {
        int uncertain = (status != SIMPLE_GPU_STATUS_REJECTED) || provider_handle != 0;
        if (provider_handle && cleanup_status == SIMPLE_GPU_STATUS_OK) uncertain = 0;
        simple_gpu_lock();
        session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
        resource = session ? simple_gpu_resource_locked_v1(
            session, (uint64_t)resource_token) : NULL;
        if (session && uncertain && session->completions != UINT32_MAX &&
                pin.state->retained != UINT64_MAX) {
            simple_gpu_completions[slot] = (SimpleGpuOwnedCompletionV1){token,
                (uint64_t)session_token, provider_handle, (uint64_t)correlation_id,
                pin.generation, (uint64_t)resource_token, 0, 0, 0, 0, 1, 0,
                pin.state};
            session->completions++; pin.state->retained++;
            if (resource) resource->quarantined = 1;
        } else memset(&simple_gpu_completions[slot], 0,
            sizeof(simple_gpu_completions[slot]));
        if (session) session->busy = 0;
        if (resource) resource->busy = 0;
        simple_gpu_unlock();
    }
    simple_gpu_call_release_v1(&pin);
    return (int64_t)result_token;
}

int64_t rt_gpu_provider_wait_raw(int64_t backend_bit, int64_t session_token,
        int64_t completion_token, int64_t timeout_ns, int64_t receipt_ptr) {
    SimpleGpuCallPinV1 pin;
    const SimpleGpuProviderAbiV1 *api;
    SimpleGpuOwnedSessionV1 *session;
    SimpleGpuOwnedCompletionV1 *completion;
    SimpleGpuOwnedResourceV1 *resource;
    SimpleGpuReceiptV1 receipt;
    uint64_t provider_session, provider_completion, provider_resource;
    uint64_t correlation, identity, device;
    SimpleGpuStatusV1 status;
    if (session_token <= 0 || completion_token <= 0 || timeout_ns <= 0 ||
            receipt_ptr == 0 || !simple_gpu_api_acquire_v1(backend_bit, &pin, &api))
        return SIMPLE_GPU_STATUS_INVALID;
    simple_gpu_lock();
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    completion = session ? simple_gpu_completion_locked_v1(
        session, (uint64_t)completion_token) : NULL;
    resource = completion ? simple_gpu_resource_locked_v1(
        session, completion->terminal_resource_token) : NULL;
    if (!completion || !resource || completion->terminal || completion->busy) {
        simple_gpu_unlock(); simple_gpu_call_release_v1(&pin);
        return SIMPLE_GPU_STATUS_INVALID;
    }
    completion->busy = 1;
    provider_session = session->provider_handle;
    provider_completion = completion->provider_handle;
    provider_resource = resource->provider_handle;
    correlation = completion->correlation_id;
    identity = pin.state->provider_identity;
    device = session->device;
    simple_gpu_unlock();
    memset(&receipt, 0, sizeof(receipt));
    receipt.struct_size = sizeof(receipt);
    status = api->wait(provider_session, provider_completion,
        (uint64_t)timeout_ns, &receipt);
    if (status == SIMPLE_GPU_STATUS_OK) {
        if (receipt.struct_size < sizeof(receipt) ||
                receipt.status != SIMPLE_GPU_STATUS_OK ||
                receipt.correlation_id != correlation ||
                receipt.provider_identity != identity ||
                receipt.device_identity != device || receipt.resource == 0 ||
                receipt.resource != provider_resource ||
                receipt.device_elapsed_ns == 0)
            status = SIMPLE_GPU_STATUS_INCOMPATIBLE;
        else {
            simple_gpu_lock();
            session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
            completion = session ? simple_gpu_completion_locked_v1(
                session, (uint64_t)completion_token) : NULL;
            resource = completion ? simple_gpu_resource_locked_v1(
                session, completion->terminal_resource_token) : NULL;
            if (!completion || completion->terminal || !resource ||
                    resource->provider_handle != receipt.resource)
                status = SIMPLE_GPU_STATUS_INCOMPATIBLE;
            else {
                completion->terminal = 1;
                completion->checksum = receipt.checksum;
                completion->busy = 0;
                receipt.resource = resource->token;
            }
            simple_gpu_unlock();
        }
    }
    if (status != SIMPLE_GPU_STATUS_OK) {
        simple_gpu_lock();
        session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
        completion = session ? simple_gpu_completion_locked_v1(
            session, (uint64_t)completion_token) : NULL;
        if (completion) completion->busy = 0;
        simple_gpu_unlock();
    }
    if (status == SIMPLE_GPU_STATUS_OK)
        memcpy((void *)(uintptr_t)receipt_ptr, &receipt, sizeof(receipt));
    simple_gpu_call_release_v1(&pin);
    return status;
}

int64_t rt_gpu_provider_readback_raw(int64_t backend_bit, int64_t session_token,
        int64_t resource_token, int64_t bytes_ptr) {
    SimpleGpuCallPinV1 pin;
    const SimpleGpuProviderAbiV1 *api;
    SimpleGpuOwnedSessionV1 *session;
    SimpleGpuOwnedResourceV1 *resource;
    SimpleGpuOwnedCompletionV1 *completion = NULL;
    SimpleGpuBytesV1 request;
    uint8_t *staging = NULL;
    uint8_t *destination;
    uint64_t provider_session, provider_resource, capacity;
    uint64_t owner_completion_token = 0;
    size_t completion_index;
    SimpleGpuStatusV1 status;
    if (session_token <= 0 || resource_token <= 0 || bytes_ptr == 0 ||
            !simple_gpu_api_acquire_v1(backend_bit, &pin, &api))
        return SIMPLE_GPU_STATUS_INVALID;
    memcpy(&request, (const void *)(uintptr_t)bytes_ptr, sizeof(request));
    if (request.struct_size < sizeof(request) || !request.data || request.length == 0) {
        simple_gpu_call_release_v1(&pin); return SIMPLE_GPU_STATUS_INVALID;
    }
    capacity = request.length;
    destination = request.data;
    if (capacity > SIMPLE_GPU_RESOURCE_MAX_BYTES_V1 ||
            !(staging = (uint8_t *)malloc((size_t)capacity))) {
        simple_gpu_call_release_v1(&pin); return SIMPLE_GPU_STATUS_FAILED;
    }
    request.data = staging;
    simple_gpu_lock();
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    resource = session ? simple_gpu_resource_locked_v1(session, (uint64_t)resource_token) : NULL;
    for (completion_index = 0; resource && completion_index < SIMPLE_GPU_OWNER_CAPACITY_V1;
            completion_index++) {
        SimpleGpuOwnedCompletionV1 *candidate = &simple_gpu_completions[completion_index];
        if (candidate->state == session->state &&
                candidate->session_token == session->token && candidate->terminal &&
                !candidate->readback_observed && !candidate->busy &&
                candidate->terminal_resource_token == resource->token) {
            completion = candidate; break;
        }
    }
    if (!resource || !completion || resource->busy || capacity > resource->size_bytes) {
        simple_gpu_unlock(); free(staging); simple_gpu_call_release_v1(&pin);
        return SIMPLE_GPU_STATUS_INVALID;
    }
    resource->busy = 1;
    completion->busy = 1;
    owner_completion_token = completion->token;
    provider_session = session->provider_handle;
    provider_resource = resource->provider_handle;
    simple_gpu_unlock();
    status = api->readback(provider_session, provider_resource, &request);
    if (status == SIMPLE_GPU_STATUS_OK && request.length <= capacity &&
            simple_gpu_readback_checksum_v1(staging, request.length) == completion->checksum) {
        memcpy(destination, staging, (size_t)request.length);
        request.data = destination;
        memcpy((void *)(uintptr_t)bytes_ptr, &request, sizeof(request));
    } else if (status == SIMPLE_GPU_STATUS_OK)
        status = SIMPLE_GPU_STATUS_INCOMPATIBLE;
    simple_gpu_lock();
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    resource = session ? simple_gpu_resource_locked_v1(session, (uint64_t)resource_token) : NULL;
    if (resource) resource->busy = 0;
    completion = session ? simple_gpu_completion_locked_v1(
        session, owner_completion_token) : NULL;
    if (completion) {
        completion->busy = 0;
        if (status == SIMPLE_GPU_STATUS_OK) {
            completion->readback_observed = 1;
            completion->readback_length = request.length;
        }
    }
    simple_gpu_unlock();
    free(staging);
    simple_gpu_call_release_v1(&pin);
    return status;
}

int64_t rt_gpu_provider_device_identity_raw(int64_t backend_bit,
        int64_t session_token, int64_t completion_token, int64_t identity_ptr) {
    SimpleGpuCallPinV1 pin;
    const SimpleGpuProviderAbiV1 *api;
    SimpleGpuProviderDeviceIdentityFnV1 query;
    SimpleGpuOwnedSessionV1 *session;
    SimpleGpuOwnedCompletionV1 *completion;
    SimpleGpuProviderDeviceIdentityV1 identity;
    uint64_t provider_session, provider_completion;
    SimpleGpuStatusV1 status;
    size_t i;
    int device_nonzero = 0, driver_nonzero = 0;
    if (session_token <= 0 || completion_token <= 0 || identity_ptr == 0)
        return SIMPLE_GPU_STATUS_INVALID;
    if (((SimpleGpuProviderDeviceIdentityV1 *)(uintptr_t)identity_ptr)->struct_size <
            sizeof(SimpleGpuProviderDeviceIdentityV1))
        return SIMPLE_GPU_STATUS_INVALID;
    if (!simple_gpu_api_acquire_v1(backend_bit, &pin, &api))
        return SIMPLE_GPU_STATUS_UNAVAILABLE;
    (void)api;
    simple_gpu_lock();
    query = (SimpleGpuProviderDeviceIdentityFnV1)simple_gpu_symbol(
        pin.state->handle, "simple_gpu_provider_device_identity_v1");
    if (!query) {
        simple_gpu_unlock(); simple_gpu_call_release_v1(&pin);
        return SIMPLE_GPU_STATUS_UNAVAILABLE;
    }
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    completion = session ? simple_gpu_completion_locked_v1(
        session, (uint64_t)completion_token) : NULL;
    if (!session || !completion || session->state != pin.state ||
            session->generation != pin.generation || session->quarantined ||
            session->busy || completion->quarantined || completion->busy ||
            !completion->terminal || !completion->readback_observed ||
            completion->readback_length == 0) {
        simple_gpu_unlock(); simple_gpu_call_release_v1(&pin);
        return SIMPLE_GPU_STATUS_INVALID;
    }
    session->busy = 1;
    completion->busy = 1;
    provider_session = session->provider_handle;
    provider_completion = completion->provider_handle;
    simple_gpu_unlock();
    memset(&identity, 0, sizeof(identity));
    identity.struct_size = sizeof(identity);
    status = query(provider_session, provider_completion, &identity);
    if (status == SIMPLE_GPU_STATUS_OK) {
        for (i = 0; i < 16; i++) {
            device_nonzero |= identity.device_uuid[i] != 0;
            driver_nonzero |= identity.driver_uuid[i] != 0;
        }
        if (identity.struct_size != sizeof(identity) ||
                identity.version != SIMPLE_GPU_PROVIDER_DEVICE_IDENTITY_VERSION_V1 ||
                identity.reserved != 0 || !device_nonzero || !driver_nonzero ||
                identity.api_version == 0 || identity.device_type == 0)
            status = SIMPLE_GPU_STATUS_INCOMPATIBLE;
    }
    simple_gpu_lock();
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    completion = session ? simple_gpu_completion_locked_v1(
        session, (uint64_t)completion_token) : NULL;
    if (!session || !completion || session->state != pin.state ||
            session->generation != pin.generation ||
            !completion->terminal || !completion->readback_observed) {
        status = SIMPLE_GPU_STATUS_INCOMPATIBLE;
    }
    if (completion) completion->busy = 0;
    if (session) session->busy = 0;
    simple_gpu_unlock();
    if (status == SIMPLE_GPU_STATUS_OK)
        memcpy((void *)(uintptr_t)identity_ptr, &identity, sizeof(identity));
    simple_gpu_call_release_v1(&pin);
    return status;
}

int64_t rt_gpu_provider_completion_release(int64_t backend_bit,
        int64_t session_token, int64_t completion_token) {
    SimpleGpuCallPinV1 pin;
    const SimpleGpuProviderAbiV1 *api;
    SimpleGpuOwnedSessionV1 *session;
    SimpleGpuOwnedCompletionV1 *completion;
    uint64_t provider_session, provider_completion;
    SimpleGpuStatusV1 status;
    if (session_token <= 0 || completion_token <= 0 ||
            !simple_gpu_api_acquire_v1(backend_bit, &pin, &api))
        return SIMPLE_GPU_STATUS_UNAVAILABLE;
    simple_gpu_lock();
    session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
    completion = session ? simple_gpu_completion_locked_v1(
        session, (uint64_t)completion_token) : NULL;
    if (!completion || completion->busy ||
            (completion->terminal && completion->terminal_resource_token != 0 &&
                !completion->readback_observed)) {
        simple_gpu_unlock(); simple_gpu_call_release_v1(&pin);
        return SIMPLE_GPU_STATUS_INVALID; }
    completion->busy = 1;
    provider_session = session->provider_handle;
    provider_completion = completion->provider_handle;
    simple_gpu_unlock();
    status = api->completion_release(provider_session, provider_completion);
    if (status == SIMPLE_GPU_STATUS_OK) {
        simple_gpu_lock();
        session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
        completion = session ? simple_gpu_completion_locked_v1(
            session, (uint64_t)completion_token) : NULL;
        if (completion) {
            memset(completion, 0, sizeof(*completion));
            if (session->completions) session->completions--;
            if (pin.state->retained) pin.state->retained--;
        }
        simple_gpu_unlock();
    } else {
        simple_gpu_lock();
        session = simple_gpu_session_locked_v1(backend_bit, (uint64_t)session_token);
        completion = session ? simple_gpu_completion_locked_v1(
            session, (uint64_t)completion_token) : NULL;
        if (completion) completion->busy = 0;
        simple_gpu_unlock();
    }
    simple_gpu_call_release_v1(&pin);
    return status;
}

#ifdef SIMPLE_GPU_PROVIDER_TEST_HOOKS
uint64_t simple_gpu_test_generation_v1(int64_t backend_bit) {
    SimpleGpuProviderState *state;
    uint64_t generation = 0;
    simple_gpu_lock();
    state = simple_gpu_state(backend_bit);
    if (state && state->phase == SIMPLE_GPU_PROVIDER_ACTIVE_V1)
        generation = state->generation;
    simple_gpu_unlock();
    return generation;
}
#endif

int64_t rt_gpu_provider_loaded(int64_t backend_bit) {
    return simple_gpu_ensure_active_v1(backend_bit);
}

int64_t rt_gpu_provider_abi_version(int64_t backend_bit) {
    SimpleGpuProviderState *state;
    int64_t value = 0;
    (void)rt_gpu_provider_loaded(backend_bit);
    simple_gpu_lock();
    state = simple_gpu_state(backend_bit);
    if (state && state->phase == SIMPLE_GPU_PROVIDER_ACTIVE_V1)
        value = state->abi_version;
    simple_gpu_unlock();
    return value;
}

int64_t rt_gpu_provider_backend_bits(int64_t backend_bit) {
    SimpleGpuProviderState *state;
    int64_t value = 0;
    (void)rt_gpu_provider_loaded(backend_bit);
    simple_gpu_lock();
    state = simple_gpu_state(backend_bit);
    if (state && state->phase == SIMPLE_GPU_PROVIDER_ACTIVE_V1)
        value = state->backend_bits;
    simple_gpu_unlock();
    return value;
}

int64_t rt_gpu_provider_capability_bits(int64_t backend_bit) {
    SimpleGpuProviderState *state;
    int64_t value = 0;
    (void)rt_gpu_provider_loaded(backend_bit);
    simple_gpu_lock();
    state = simple_gpu_state(backend_bit);
    if (state && state->phase == SIMPLE_GPU_PROVIDER_ACTIVE_V1 &&
            state->authenticated)
        value = (int64_t)state->capability_bits;
    simple_gpu_unlock();
    return value;
}

int64_t rt_gpu_provider_identity(int64_t backend_bit) {
    SimpleGpuProviderState *state;
    int64_t value = 0;
    (void)rt_gpu_provider_loaded(backend_bit);
    simple_gpu_lock();
    state = simple_gpu_state(backend_bit);
    if (state && state->phase == SIMPLE_GPU_PROVIDER_ACTIVE_V1 &&
            state->authenticated && state->provider_identity <= INT64_MAX)
        value = (int64_t)state->provider_identity;
    simple_gpu_unlock();
    return value;
}

int64_t rt_gpu_provider_generation(int64_t backend_bit) {
    SimpleGpuProviderState *state;
    int64_t value = 0;
    (void)rt_gpu_provider_loaded(backend_bit);
    simple_gpu_lock();
    state = simple_gpu_state(backend_bit);
    if (state && state->phase == SIMPLE_GPU_PROVIDER_ACTIVE_V1 &&
            state->authenticated && state->generation <= INT64_MAX)
        value = (int64_t)state->generation;
    simple_gpu_unlock();
    return value;
}

int64_t rt_gpu_provider_artifact_digest_word(int64_t backend_bit, int64_t word) {
    SimpleGpuProviderState *state;
    uint64_t value = 0;
    int i;
    if (word < 0 || word >= 4) return 0;
    (void)rt_gpu_provider_loaded(backend_bit);
    simple_gpu_lock();
    state = simple_gpu_state(backend_bit);
    if (state && state->phase == SIMPLE_GPU_PROVIDER_ACTIVE_V1 &&
            state->authenticated) {
        for (i = 0; i < 8; i++)
            value = (value << 8) | state->artifact_digest[word * 8 + i];
    }
    simple_gpu_unlock();
    return (int64_t)value;
}

const char *rt_gpu_provider_path(int64_t backend_bit) {
    SimpleGpuProviderState *state;
    size_t length;
    simple_gpu_path_copy_v1[0] = '\0';
    (void)rt_gpu_provider_loaded(backend_bit);
    simple_gpu_lock();
    state = simple_gpu_state(backend_bit);
    if (state && state->phase == SIMPLE_GPU_PROVIDER_ACTIVE_V1 && state->path) {
        length = strlen(state->path);
        if (length < sizeof(simple_gpu_path_copy_v1))
            memcpy(simple_gpu_path_copy_v1, state->path, length + 1);
    }
    simple_gpu_unlock();
    return simple_gpu_path_copy_v1;
}

int64_t rt_gpu_provider_unload(int64_t backend_bit) {
    SimpleGpuProviderState *state;
    void *handle;
    char *path;
    uint64_t generation;
    const SimpleGpuProviderAbiV1 *api;
    SimpleGpuStatusV1 shutdown_status = SIMPLE_GPU_STATUS_OK;
    int close_ok;
    int snapshot_fd;
    simple_gpu_lock();
    state = simple_gpu_state(backend_bit);
    if (!state) {
        simple_gpu_unlock();
        return 0;
    }
    if (state->phase == SIMPLE_GPU_PROVIDER_EMPTY_V1) {
        simple_gpu_unlock();
        return 1;
    }
    if (state->phase == SIMPLE_GPU_PROVIDER_LOADING_V1 ||
            state->phase == SIMPLE_GPU_PROVIDER_CLOSING_V1) {
        simple_gpu_unlock();
        return 0;
    }
    /* Retained sessions/resources/completions must remain callable so their
     * owners can drain them. Do not enter retirement until they are gone. */
    if (state->phase == SIMPLE_GPU_PROVIDER_ACTIVE_V1 && state->retained != 0) {
        simple_gpu_unlock();
        return 0;
    }
    if (state->phase == SIMPLE_GPU_PROVIDER_ACTIVE_V1)
        state->phase = SIMPLE_GPU_PROVIDER_RETIRING_V1;
    /* Retirement rejects new calls. A busy result deliberately requires the
     * owner to retry after all synchronous call pins have drained. */
    if (state->phase == SIMPLE_GPU_PROVIDER_RETIRING_V1 &&
            (state->in_flight != 0 || state->retained != 0)) {
        if (state->retained != 0) state->phase = SIMPLE_GPU_PROVIDER_ACTIVE_V1;
        simple_gpu_unlock();
        return 0;
    }
    if (state->phase == SIMPLE_GPU_PROVIDER_FAILED_V1 && !state->handle) {
        snapshot_fd = state->snapshot_fd;
        simple_gpu_clear_state_locked(state);
        simple_gpu_unlock();
        simple_gpu_snapshot_close_v1(snapshot_fd);
        return 1;
    }
    if ((state->phase != SIMPLE_GPU_PROVIDER_RETIRING_V1 &&
            state->phase != SIMPLE_GPU_PROVIDER_FAILED_V1) || !state->handle) {
        simple_gpu_unlock();
        return 0;
    }
    handle = state->handle;
    path = state->path;
    generation = state->generation;
    api = state->authenticated ? state->api : NULL;
    snapshot_fd = state->snapshot_fd;
    state->phase = SIMPLE_GPU_PROVIDER_CLOSING_V1;
    simple_gpu_unlock();
    if (api) shutdown_status = api->shutdown();
    if (shutdown_status != SIMPLE_GPU_STATUS_OK) {
        simple_gpu_lock();
        if (state->phase == SIMPLE_GPU_PROVIDER_CLOSING_V1 &&
                state->generation == generation && state->handle == handle)
            state->phase = SIMPLE_GPU_PROVIDER_ACTIVE_V1;
        simple_gpu_unlock();
        return 0;
    }
    close_ok = simple_gpu_close(handle);
    simple_gpu_lock();
    if (state->phase != SIMPLE_GPU_PROVIDER_CLOSING_V1 ||
            state->generation != generation || state->handle != handle) {
        simple_gpu_unlock();
        return 0;
    }
    if (!close_ok) {
        state->phase = SIMPLE_GPU_PROVIDER_FAILED_V1;
        simple_gpu_unlock();
        return 0;
    }
    simple_gpu_clear_state_locked(state);
    simple_gpu_unlock();
    simple_gpu_snapshot_close_v1(snapshot_fd);
    free(path);
    return 1;
}

/* Hosted Rust native-all uses this complete registry/state owner while keeping
 * its existing legacy GPU and generic dynamic-library ABI implementations. */
#ifndef SIMPLE_GPU_PROVIDER_REGISTRY_ONLY
#define GPU_CALL0(ret, name, bit, provider_name, unavailable) \
    ret name(void) { typedef ret (*Fn)(void); SimpleGpuCallPinV1 pin; ret result; \
        if (!simple_gpu_call_acquire_v1(bit, provider_name, &pin)) return unavailable; \
        result = ((Fn)pin.symbol)(); simple_gpu_call_release_v1(&pin); return result; }
#define GPU_CALL1(ret, name, bit, provider_name, unavailable, t1) \
    ret name(t1 a1) { typedef ret (*Fn)(t1); SimpleGpuCallPinV1 pin; ret result; \
        if (!simple_gpu_call_acquire_v1(bit, provider_name, &pin)) return unavailable; \
        result = ((Fn)pin.symbol)(a1); simple_gpu_call_release_v1(&pin); return result; }
#define GPU_CALL2(ret, name, bit, provider_name, unavailable, t1, t2) \
    ret name(t1 a1, t2 a2) { typedef ret (*Fn)(t1,t2); SimpleGpuCallPinV1 pin; ret result; \
        if (!simple_gpu_call_acquire_v1(bit, provider_name, &pin)) return unavailable; \
        result = ((Fn)pin.symbol)(a1,a2); simple_gpu_call_release_v1(&pin); return result; }
#define GPU_CALL3(ret, name, bit, provider_name, unavailable, t1, t2, t3) \
    ret name(t1 a1, t2 a2, t3 a3) { typedef ret (*Fn)(t1,t2,t3); SimpleGpuCallPinV1 pin; ret result; \
        if (!simple_gpu_call_acquire_v1(bit, provider_name, &pin)) return unavailable; \
        result = ((Fn)pin.symbol)(a1,a2,a3); simple_gpu_call_release_v1(&pin); return result; }
#define GPU_CALL4(ret, name, bit, provider_name, unavailable, t1, t2, t3, t4) \
    ret name(t1 a1, t2 a2, t3 a3, t4 a4) { typedef ret (*Fn)(t1,t2,t3,t4); SimpleGpuCallPinV1 pin; ret result; \
        if (!simple_gpu_call_acquire_v1(bit, provider_name, &pin)) return unavailable; \
        result = ((Fn)pin.symbol)(a1,a2,a3,a4); simple_gpu_call_release_v1(&pin); return result; }
#define GPU_CALL5(ret, name, bit, provider_name, unavailable, t1, t2, t3, t4, t5) \
    ret name(t1 a1, t2 a2, t3 a3, t4 a4, t5 a5) { typedef ret (*Fn)(t1,t2,t3,t4,t5); SimpleGpuCallPinV1 pin; ret result; \
        if (!simple_gpu_call_acquire_v1(bit, provider_name, &pin)) return unavailable; \
        result = ((Fn)pin.symbol)(a1,a2,a3,a4,a5); simple_gpu_call_release_v1(&pin); return result; }
#define GPU_CALL6(ret, name, bit, provider_name, unavailable, t1, t2, t3, t4, t5, t6) \
    ret name(t1 a1, t2 a2, t3 a3, t4 a4, t5 a5, t6 a6) { typedef ret (*Fn)(t1,t2,t3,t4,t5,t6); SimpleGpuCallPinV1 pin; ret result; \
        if (!simple_gpu_call_acquire_v1(bit, provider_name, &pin)) return unavailable; \
        result = ((Fn)pin.symbol)(a1,a2,a3,a4,a5,a6); simple_gpu_call_release_v1(&pin); return result; }
#define GPU_CALL7(ret, name, bit, provider_name, unavailable, t1, t2, t3, t4, t5, t6, t7) \
    ret name(t1 a1, t2 a2, t3 a3, t4 a4, t5 a5, t6 a6, t7 a7) { typedef ret (*Fn)(t1,t2,t3,t4,t5,t6,t7); SimpleGpuCallPinV1 pin; ret result; \
        if (!simple_gpu_call_acquire_v1(bit, provider_name, &pin)) return unavailable; \
        result = ((Fn)pin.symbol)(a1,a2,a3,a4,a5,a6,a7); simple_gpu_call_release_v1(&pin); return result; }
#define GPU_CALL10(ret, name, bit, provider_name, unavailable, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10) \
    ret name(t1 a1, t2 a2, t3 a3, t4 a4, t5 a5, t6 a6, t7 a7, t8 a8, t9 a9, t10 a10) { typedef ret (*Fn)(t1,t2,t3,t4,t5,t6,t7,t8,t9,t10); SimpleGpuCallPinV1 pin; ret result; \
        if (!simple_gpu_call_acquire_v1(bit, provider_name, &pin)) return unavailable; \
        result = ((Fn)pin.symbol)(a1,a2,a3,a4,a5,a6,a7,a8,a9,a10); simple_gpu_call_release_v1(&pin); return result; }

GPU_CALL0(int64_t, rt_cuda_available, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_provider_available", 0)
GPU_CALL0(int64_t, rt_cuda_device_count, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_provider_device_count", 0)
GPU_CALL0(int64_t, rt_cuda_init, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_init", 3)
GPU_CALL1(int64_t, rt_cuda_mem_alloc, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_mem_alloc", -3, int64_t)
GPU_CALL3(int64_t, rt_cuda_memset_d32, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_memset_d32", -3, int64_t, int64_t, int64_t)
GPU_CALL3(int64_t, rt_cuda_memcpy_dtoh, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_memcpy_dtoh", -3, int64_t, int64_t, int64_t)

/* E2 (streams/events/async copies/extended launch): forwarded to the CUDA
 * provider by the exact same symbol names the Simple-facing externs use
 * (`src/lib/nogc_sync_mut/cuda/sffi.spl`) and matching the Rust runtime's
 * ABI 1:1 (`src/compiler_rust/runtime/src/cuda_runtime.rs`). Unavailable
 * sentinels mirror the Rust `#[cfg(not(feature = "cuda"))]` twins exactly
 * (-3 for int64_t returns, -3.0 for the f64 elapsed-time return) so a
 * missing/incompatible provider fails the same way on both lanes instead
 * of lying with a fabricated success value. */
GPU_CALL1(int64_t, rt_cuda_stream_create, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_stream_create", -3, int64_t)
GPU_CALL1(int64_t, rt_cuda_stream_destroy, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_stream_destroy", -3, int64_t)
GPU_CALL1(int64_t, rt_cuda_stream_synchronize, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_stream_synchronize", -3, int64_t)
GPU_CALL1(int64_t, rt_cuda_event_create, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_event_create", -3, int64_t)
GPU_CALL1(int64_t, rt_cuda_event_destroy, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_event_destroy", -3, int64_t)
GPU_CALL2(int64_t, rt_cuda_event_record, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_event_record", -3, int64_t, int64_t)
GPU_CALL1(int64_t, rt_cuda_event_synchronize, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_event_synchronize", -3, int64_t)
GPU_CALL2(double, rt_cuda_event_elapsed_ms, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_event_elapsed_ms", -3.0, int64_t, int64_t)
GPU_CALL4(int64_t, rt_cuda_memcpy_htod_async, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_memcpy_htod_async", -3, int64_t, int64_t, int64_t, int64_t)
GPU_CALL4(int64_t, rt_cuda_memcpy_dtoh_async, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_memcpy_dtoh_async", -3, int64_t, int64_t, int64_t, int64_t)
/* Mapped host memory + device attribute (cuda_resident_session design 5.3).
 * Same -3 unavailable sentinel as the Rust cfg(not cuda) twins. Written out
 * directly (not via GPU_CALL1/GPU_CALL2) so the C lane rt_* extractor sees
 * explicit non-static definitions matching cuda_runtime.rs. */
int64_t rt_cuda_mem_host_alloc(int64_t size, int64_t flags) {
    typedef int64_t (*Fn)(int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(
            SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_mem_host_alloc", &pin))
        return -3;
    result = ((Fn)pin.symbol)(size, flags);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_cuda_mem_host_free(int64_t host_ptr) {
    typedef int64_t (*Fn)(int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(
            SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_mem_host_free", &pin))
        return -3;
    result = ((Fn)pin.symbol)(host_ptr);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_cuda_mem_host_get_device_pointer(int64_t host_ptr, int64_t flags) {
    typedef int64_t (*Fn)(int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(
            SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_mem_host_get_device_pointer", &pin))
        return -3;
    result = ((Fn)pin.symbol)(host_ptr, flags);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_cuda_device_get_attribute(int64_t device, int64_t attribute) {
    typedef int64_t (*Fn)(int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(
            SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_device_get_attribute", &pin))
        return -3;
    result = ((Fn)pin.symbol)(device, attribute);
    simple_gpu_call_release_v1(&pin);
    return result;
}

/* CUDA-Vulkan external memory and semaphore interop forwarders
 * (`src/lib/nogc_sync_mut/gpu/engine2d/sffi_cuda.spl`). Mirrors
 * `cuda_runtime.rs` 1:1 with fail-closed unavailable sentinels (0 for
 * bool/devptr queries, -3 for handles/status) when no CUDA provider
 * library is loaded so Engine2D native builds link cleanly on non-CUDA
 * hosts (e.g. macOS). */
int64_t rt_cuda_vulkan_interop_supported(int64_t cuda_dev) {
    typedef int64_t (*Fn)(int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(
            SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_vulkan_interop_supported", &pin))
        return 0;
    result = ((Fn)pin.symbol)(cuda_dev);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_cuda_import_external_memory_fd(int64_t fd, int64_t size) {
    typedef int64_t (*Fn)(int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(
            SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_import_external_memory_fd", &pin))
        return -3;
    result = ((Fn)pin.symbol)(fd, size);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_cuda_external_memory_devptr(int64_t handle) {
    typedef int64_t (*Fn)(int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(
            SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_external_memory_devptr", &pin))
        return 0;
    result = ((Fn)pin.symbol)(handle);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_cuda_destroy_external_memory(int64_t handle) {
    typedef int64_t (*Fn)(int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(
            SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_destroy_external_memory", &pin))
        return -3;
    result = ((Fn)pin.symbol)(handle);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_cuda_import_external_semaphore_fd(int64_t fd) {
    typedef int64_t (*Fn)(int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(
            SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_import_external_semaphore_fd", &pin))
        return -3;
    result = ((Fn)pin.symbol)(fd);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_cuda_wait_external_semaphore(int64_t sem_handle, int64_t stream) {
    typedef int64_t (*Fn)(int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(
            SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_wait_external_semaphore", &pin))
        return -3;
    result = ((Fn)pin.symbol)(sem_handle, stream);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_cuda_signal_external_semaphore(int64_t sem_handle, int64_t stream) {
    typedef int64_t (*Fn)(int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(
            SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_signal_external_semaphore", &pin))
        return -3;
    result = ((Fn)pin.symbol)(sem_handle, stream);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_cuda_destroy_external_semaphore(int64_t sem_handle) {
    typedef int64_t (*Fn)(int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(
            SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_destroy_external_semaphore", &pin))
        return -3;
    result = ((Fn)pin.symbol)(sem_handle);
    simple_gpu_call_release_v1(&pin);
    return result;
}

/* 11 C-ABI params (module, the Simple `text` func_name as ONE NUL-terminated
 * C string, then grid/block/shared_bytes/stream/args_ptr) matching
 * rt_cuda_launch_kernel_ex's Rust signature exactly. The name has no
 * text_extern_abi.spl row, so native codegen passes the rt_interp_cstr word
 * (cuda_launch_kernel_ex_text_abi_unregistered_2026-11-26). Too wide for the
 * GPU_CALLn macros above, so written out directly. */
int64_t rt_cuda_launch_kernel_ex(int64_t module, const char *func_name,
                                  int64_t grid_x, int64_t grid_y, int64_t grid_z,
                                  int64_t block_x, int64_t block_y, int64_t block_z,
                                  int64_t shared_bytes, int64_t stream, int64_t args_ptr) {
    typedef int64_t (*Fn)(int64_t, const char *, int64_t, int64_t, int64_t,
                           int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(
            SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_launch_kernel_ex", &pin))
        return -3;
    result = ((Fn)pin.symbol)(module, func_name,
        grid_x, grid_y, grid_z, block_x, block_y, block_z,
        shared_bytes, stream, args_ptr);
    simple_gpu_call_release_v1(&pin);
    return result;
}

/* Device query, context, memory, module, launch and f64-kernel surface: the
 * rest of `src/lib/nogc_sync_mut/cuda/sffi.spl`. Same contract as E2 above —
 * symbol names and ABI match cuda_runtime.rs 1:1, and the unavailable values
 * are the Rust `not(feature = "cuda")` twins' (-3, except device_compute_
 * capability/device_identity 0 and device_name "No CUDA"). Without these a
 * native program that queries a device does not link
 * (native_c_runtime_missing_cuda_provider_forwarders_2026-11-22). */
GPU_CALL1(int64_t, rt_cuda_device_get, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_device_get", -3, int64_t)
GPU_CALL1(int64_t, rt_cuda_device_compute_capability, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_device_compute_capability", 0, int64_t)
GPU_CALL1(int64_t, rt_cuda_device_identity, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_device_identity", 0, int64_t)
/* Optional capability query: deliberately absent from mandatory exports. */
int64_t rt_cuda_processing_device_snapshot_v1(int64_t ordinal, int64_t output, int64_t size) {
    typedef int64_t (*Snapshot)(int64_t, int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_CUDA,
            "rt_cuda_processing_device_snapshot_v1", &pin)) return -3;
    int64_t status = ((Snapshot)pin.symbol)(ordinal, output, size);
    simple_gpu_call_release_v1(&pin);
    return status;
}

typedef struct SimpleCudaProcessingBufferLeaseV1 {
    SimpleGpuProviderState *provider;
    uint64_t generation;
    SimpleCudaProcessingBufferProbeFnV1 attempt_fn;
    SimpleCudaProcessingBufferAttemptV1 attempt;
    int64_t ordinal;
    int64_t bytes;
    int64_t status;
    int completed;
    int pending;
#ifdef _WIN32
    DWORD owner;
    HANDLE worker;
    CRITICAL_SECTION mutex;
    CONDITION_VARIABLE changed;
#else
    pthread_t owner;
    pthread_t worker;
    pthread_mutex_t mutex;
    pthread_cond_t changed;
#endif
} SimpleCudaProcessingBufferLeaseV1;

#ifdef _WIN32
#define CUDA_PROBE_LOCK(lease) EnterCriticalSection(&(lease)->mutex)
#define CUDA_PROBE_UNLOCK(lease) LeaveCriticalSection(&(lease)->mutex)
#define CUDA_PROBE_WAIT(lease) SleepConditionVariableCS(&(lease)->changed, &(lease)->mutex, INFINITE)
#define CUDA_PROBE_NOTIFY(lease) WakeConditionVariable(&(lease)->changed)
static DWORD WINAPI simple_cuda_processing_buffer_worker_v1(LPVOID value) {
#else
#define CUDA_PROBE_LOCK(lease) pthread_mutex_lock(&(lease)->mutex)
#define CUDA_PROBE_UNLOCK(lease) pthread_mutex_unlock(&(lease)->mutex)
#define CUDA_PROBE_WAIT(lease) pthread_cond_wait(&(lease)->changed, &(lease)->mutex)
#define CUDA_PROBE_NOTIFY(lease) pthread_cond_signal(&(lease)->changed)
static void *simple_cuda_processing_buffer_worker_v1(void *value) {
#endif
    SimpleCudaProcessingBufferLeaseV1 *lease = value;
    int64_t ordinal = lease->ordinal, bytes = lease->bytes;
    /* The provider creates and destroys its context on this native thread.
     * No probe call can replace or pop the incumbent caller's context. */
    for (;;) {
        int64_t status = lease->attempt_fn(ordinal, bytes, &lease->attempt);
        CUDA_PROBE_LOCK(lease);
        lease->status = status;
        lease->pending = lease->attempt.context != 0 || lease->attempt.allocation != 0 ||
            (bytes == 0 && status != 0);
        lease->completed = 1;
        CUDA_PROBE_NOTIFY(lease);
        if (!lease->pending) {
            CUDA_PROBE_UNLOCK(lease);
            return 0;
        }
        while (lease->completed) CUDA_PROBE_WAIT(lease);
        CUDA_PROBE_UNLOCK(lease);
        ordinal = 0;
        bytes = 0;
    }
}

static int simple_cuda_processing_buffer_start_v1(SimpleCudaProcessingBufferLeaseV1 *lease) {
#ifdef _WIN32
    lease->owner = GetCurrentThreadId();
    if (!InitializeCriticalSectionEx(&lease->mutex, 0, 0)) return 0;
    InitializeConditionVariable(&lease->changed);
    lease->worker = CreateThread(NULL, 0, simple_cuda_processing_buffer_worker_v1, lease, 0, NULL);
    if (!lease->worker) {
        DeleteCriticalSection(&lease->mutex);
        return 0;
    }
#else
    lease->owner = pthread_self();
    if (pthread_mutex_init(&lease->mutex, NULL) != 0) return 0;
    if (pthread_cond_init(&lease->changed, NULL) != 0) {
        pthread_mutex_destroy(&lease->mutex);
        return 0;
    }
    if (pthread_create(&lease->worker, NULL, simple_cuda_processing_buffer_worker_v1, lease) != 0) {
        pthread_cond_destroy(&lease->changed);
        pthread_mutex_destroy(&lease->mutex);
        return 0;
    }
#endif
    return 1;
}

static int64_t simple_cuda_processing_buffer_observe_v1(
        SimpleCudaProcessingBufferLeaseV1 *lease, int retry) {
    int64_t status;
    CUDA_PROBE_LOCK(lease);
    if (retry) {
        lease->completed = 0;
        CUDA_PROBE_NOTIFY(lease);
    }
    while (!lease->completed) CUDA_PROBE_WAIT(lease);
    status = lease->status;
    CUDA_PROBE_UNLOCK(lease);
    return status;
}

static void simple_cuda_processing_buffer_join_v1(SimpleCudaProcessingBufferLeaseV1 *lease) {
#ifdef _WIN32
    WaitForSingleObject(lease->worker, INFINITE);
    CloseHandle(lease->worker);
    DeleteCriticalSection(&lease->mutex);
#else
    pthread_join(lease->worker, NULL);
    pthread_cond_destroy(&lease->changed);
    pthread_mutex_destroy(&lease->mutex);
#endif
}

#undef CUDA_PROBE_LOCK
#undef CUDA_PROBE_UNLOCK
#undef CUDA_PROBE_WAIT
#undef CUDA_PROBE_NOTIFY

static void simple_cuda_processing_buffer_release_v1(SimpleCudaProcessingBufferLeaseV1 *lease) {
    simple_gpu_lock();
    if (lease->provider->generation == lease->generation && lease->provider->retained != 0)
        lease->provider->retained--;
    simple_gpu_unlock();
    free(lease);
}

/* Trusted cold SFFI only. The caller owns the writable 24-byte packet: exact
 * UUID followed by a zero-initialized native 64-bit cleanup token slot. */
int64_t rt_cuda_processing_buffer_probe_begin_v1(
        int64_t ordinal, int64_t bytes, int64_t packet_address, int64_t packet_size) {
    SimpleGpuCallPinV1 pin;
    SimpleCudaProcessingBufferLeaseV1 *lease;
    uint8_t *packet = (uint8_t *)(uintptr_t)packet_address;
    uint64_t token;
    int64_t status;
    if (ordinal < 0 || bytes <= 0 || bytes > SIMPLE_GPU_RESOURCE_MAX_BYTES_V1 ||
            !packet || packet_size != 24) return -1;
    memcpy(&token, packet + 16, sizeof(token));
    if (token != 0) return -1;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_CUDA,
            "simple_cuda_processing_buffer_attempt_v1", &pin)) return -3;
    lease = calloc(1, sizeof(*lease));
    if (!lease) { simple_gpu_call_release_v1(&pin); return -1; }
    simple_gpu_lock();
    if (pin.state->phase != SIMPLE_GPU_PROVIDER_ACTIVE_V1 ||
            pin.state->generation != pin.generation || pin.state->retained == UINT64_MAX) {
        simple_gpu_unlock();
        simple_gpu_call_release_v1(&pin);
        free(lease);
        return -3;
    }
    pin.state->retained++;
    simple_gpu_unlock();
    lease->provider = pin.state;
    lease->generation = pin.generation;
    lease->attempt_fn = (SimpleCudaProcessingBufferProbeFnV1)pin.symbol;
    lease->ordinal = ordinal;
    lease->bytes = bytes;
    memcpy(lease->attempt.uuid, packet, sizeof(lease->attempt.uuid));
    simple_gpu_call_release_v1(&pin);
    if (!simple_cuda_processing_buffer_start_v1(lease)) {
        simple_cuda_processing_buffer_release_v1(lease);
        return -1;
    }
    status = simple_cuda_processing_buffer_observe_v1(lease, 0);
    if (lease->pending) {
        token = (uint64_t)(uintptr_t)lease;
        memcpy(packet + 16, &token, sizeof(token));
        return status == 0 ? -1 : status;
    }
    simple_cuda_processing_buffer_join_v1(lease);
    simple_cuda_processing_buffer_release_v1(lease);
    return status;
}

/* The token slot is linear, caller serialized and retried on its creating
 * thread. A successful retry drains resources only and grants no proof. */
int64_t rt_cuda_processing_buffer_probe_drain_v1(int64_t packet_address, int64_t packet_size) {
    uint8_t *packet = (uint8_t *)(uintptr_t)packet_address;
    uint64_t token;
    SimpleCudaProcessingBufferLeaseV1 *lease;
    int64_t status;
    if (!packet || packet_size != 24) return -1;
    memcpy(&token, packet + 16, sizeof(token));
    if (token == 0) return -1;
    lease = (SimpleCudaProcessingBufferLeaseV1 *)(uintptr_t)token;
#ifdef _WIN32
    if (lease->owner != GetCurrentThreadId()) return -1;
#else
    if (!pthread_equal(lease->owner, pthread_self())) return -1;
#endif
    status = simple_cuda_processing_buffer_observe_v1(lease, 1);
    if (lease->pending)
        return status == 0 ? -1 : status;
    simple_cuda_processing_buffer_join_v1(lease);
    token = 0;
    memcpy(packet + 16, &token, sizeof(token));
    simple_cuda_processing_buffer_release_v1(lease);
    return 0;
}

GPU_CALL1(int64_t, rt_cuda_ctx_create, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_ctx_create", -3, int64_t)
GPU_CALL1(int64_t, rt_cuda_ctx_set_current, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_ctx_set_current", -3, int64_t)
GPU_CALL1(int64_t, rt_cuda_ctx_destroy, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_ctx_destroy", -3, int64_t)
GPU_CALL0(int64_t, rt_cuda_ctx_synchronize, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_ctx_synchronize", -3)
GPU_CALL1(int64_t, rt_cuda_mem_free, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_mem_free", -3, int64_t)
GPU_CALL3(int64_t, rt_cuda_memcpy_htod, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_memcpy_htod", -3, int64_t, int64_t, int64_t)
GPU_CALL3(int64_t, rt_cuda_memcpy_dtod, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_memcpy_dtod", -3, int64_t, int64_t, int64_t)
GPU_CALL3(int64_t, rt_cuda_memset, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_memset", -3, int64_t, int64_t, int64_t)
GPU_CALL5(int64_t, rt_cuda_f64_binary_op, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_f64_binary_op", -3, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL3(int64_t, rt_cuda_f64_sum, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_f64_sum", -3, int64_t, int64_t, int64_t)
GPU_CALL4(int64_t, rt_cuda_f64_minmax, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_f64_minmax", -3, int64_t, int64_t, int64_t, int64_t)
GPU_CALL5(int64_t, rt_cuda_f64_sum_axis, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_f64_sum_axis", -3, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL4(int64_t, rt_cuda_f64_scalar_div, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_f64_scalar_div", -3, int64_t, int64_t, int64_t, int64_t)
GPU_CALL5(int64_t, rt_cuda_f64_slice_1d, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_f64_slice_1d", -3, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL2(int64_t, rt_cuda_module_load_data_bytes, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_module_load_data_bytes", -3, int64_t, int64_t)
GPU_CALL1(int64_t, rt_cuda_module_unload, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_module_unload", -3, int64_t)
GPU_CALL0(int64_t, rt_cuda_sync, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_sync", -3)
/* A Simple `text` argument is (bytes, byte length) here: these names have
 * text_extern_abi.spl rows. */
GPU_CALL2(int64_t, rt_cuda_module_load, SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_module_load", -3, const uint8_t *, uint64_t)
int64_t rt_cuda_module_load_data(const uint8_t *data, uint64_t length) {
    if (length > INT64_MAX) return -1;
    return rt_cuda_module_load_data_bytes((int64_t)(intptr_t)data, (int64_t)length);
}

int64_t rt_cuda_f64_slice_2d(int64_t dst, int64_t src, int64_t source_cols,
                             int64_t row_start, int64_t row_step, int64_t row_count,
                             int64_t col_start, int64_t col_step, int64_t col_count) {
    typedef int64_t (*Fn)(int64_t, int64_t, int64_t, int64_t, int64_t,
                          int64_t, int64_t, int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_f64_slice_2d", &pin))
        return -3;
    result = ((Fn)pin.symbol)(dst, src, source_cols, row_start, row_step, row_count,
        col_start, col_step, col_count);
    simple_gpu_call_release_v1(&pin);
    return result;
}

/* The provider's name pointer is provider-owned and may be unmapped once the
 * pin is released (unload/reload), so copy it while pinned into a per-thread
 * runtime-owned buffer. Valid until this thread's next call; 256 bytes is
 * cuDeviceGetName's buffer in cuda_runtime.rs. */
#if defined(_MSC_VER)
#define SIMPLE_GPU_THREAD_LOCAL __declspec(thread)
#else
#define SIMPLE_GPU_THREAD_LOCAL _Thread_local
#endif
const char *rt_cuda_device_name(int64_t device) {
    typedef const char *(*Fn)(int64_t);
    static SIMPLE_GPU_THREAD_LOCAL char name_copy[256];
    SimpleGpuCallPinV1 pin;
    const char *name;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_device_name", &pin))
        return "No CUDA";
    name = ((Fn)pin.symbol)(device);
    if (name) {
        strncpy(name_copy, name, sizeof(name_copy) - 1);
        name_copy[sizeof(name_copy) - 1] = '\0';
    } else {
        name_copy[0] = '\0';
    }
    simple_gpu_call_release_v1(&pin);
    return name ? name_copy : "No CUDA";
}
#undef SIMPLE_GPU_THREAD_LOCAL

/* `func_name: text` arrives as ONE C string. Scope: the pure-Simple
 * compiler, literal names. Its native codegen splits a text argument into
 * (bytes, len) only for names listed in src/compiler/50.mir/text_extern_abi.spl,
 * and this one is not, so it gets the single-word rt_interp_cstr form.
 * The Rust seed's native codegen passes the tagged value word for unlisted
 * text args. Both pure-Simple lanes, --runtime-path included, link the C
 * runtime's NUL-terminated rt_interp_cstr. The Rust rt_interp_cstr is not
 * terminated (rt_interp_cstr_built_name_unterminated_runtime_path_2026-11-26).
 * The Rust provider reads a C string. */
int64_t rt_cuda_module_get_function(int64_t module, const char *func_name) {
    typedef int64_t (*Fn)(int64_t, const char *);
    SimpleGpuCallPinV1 pin;
    int64_t name_value = (int64_t)(intptr_t)func_name;
    const uint8_t *data = rt_string_data(name_value);
    size_t len;
    char name[4097];
    if (!data) return -1;
    if (data == (const uint8_t *)func_name) {
        for (len = 0; len < sizeof(name) && data[len]; ++len) {}
        if (len == 0 || len == sizeof(name)) return -1;
    } else {
        int64_t tagged_len = rt_string_len(name_value);
        if (tagged_len <= 0 || tagged_len >= (int64_t)sizeof(name) ||
                memchr(data, 0, (size_t)tagged_len)) return -1;
        len = (size_t)tagged_len;
    }
    memcpy(name, data, len);
    name[len] = 0;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_module_get_function", &pin))
        return -3;
    int64_t result = ((Fn)pin.symbol)(module, name);
    simple_gpu_call_release_v1(&pin);
    return result;
}

/* `func_name: text` is (bytes, byte length): rt_cuda_launch_kernel has a
 * text_extern_abi.spl row, so native codegen splits it. */
int64_t rt_cuda_launch_kernel(int64_t module, const uint8_t *func_name_ptr, uint64_t func_name_len,
                              int64_t grid_x, int64_t grid_y, int64_t grid_z,
                              int64_t block_x, int64_t block_y, int64_t block_z,
                              int64_t args_ptr) {
    typedef int64_t (*Fn)(int64_t, int64_t, int64_t, int64_t, int64_t,
                          int64_t, int64_t, int64_t, int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!func_name_ptr || func_name_len == 0 || func_name_len > INT32_MAX ||
            memchr(func_name_ptr, 0, (size_t)func_name_len)) return -1;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_launch_kernel_name", &pin))
        return -3;
    result = ((Fn)pin.symbol)(module, (int64_t)(intptr_t)func_name_ptr, (int64_t)func_name_len,
        grid_x, grid_y, grid_z, block_x, block_y, block_z, args_ptr);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_cuda_launch_kernel_name(int64_t module, int64_t func_name_ptr, int64_t func_name_len,
                                   int64_t grid_x, int64_t grid_y, int64_t grid_z,
                                   int64_t block_x, int64_t block_y, int64_t block_z,
                                   int64_t args_ptr) {
    typedef int64_t (*Fn)(int64_t, int64_t, int64_t, int64_t, int64_t,
                          int64_t, int64_t, int64_t, int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_launch_kernel_name", &pin))
        return -3;
    result = ((Fn)pin.symbol)(module, func_name_ptr, func_name_len,
        grid_x, grid_y, grid_z, block_x, block_y, block_z, args_ptr);
    simple_gpu_call_release_v1(&pin);
    return result;
}

/* Pure code -> name table, identical to cuda_runtime.rs's (it needs no
 * driver), so it answers the same with or without a provider. */
const char *rt_cuda_get_error_string(int64_t error_code) {
    switch (error_code) {
    case 0: return "CUDA_SUCCESS";
    case -1: return "CUDA_ERROR_INVALID_VALUE";
    case -2: return "CUDA_ERROR_OUT_OF_MEMORY";
    case -3: return "CUDA_ERROR_NOT_INITIALIZED";
    case -100: return "CUDA_ERROR_NO_DEVICE";
    case -200: return "CUDA_ERROR_INVALID_IMAGE";
    case -218: return "CUDA_ERROR_INVALID_PTX";
    case -301: return "CUDA_ERROR_FILE_NOT_FOUND";
    case -500: return "CUDA_ERROR_NOT_FOUND";
    case -700: return "CUDA_ERROR_ILLEGAL_ADDRESS";
    case -701: return "CUDA_ERROR_LAUNCH_OUT_OF_RESOURCES";
    default: return "CUDA_ERROR_UNKNOWN";
    }
}

GPU_CALL0(int64_t, rt_vulkan_is_available, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_provider_is_available", 0)
GPU_CALL0(int64_t, rt_vulkan_device_count, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_provider_device_count", 0)
GPU_CALL0(int32_t, rt_vk_available, SIMPLE_GPU_BACKEND_VULKAN, "rt_vk_provider_available", 0)
GPU_CALL0(int64_t, rt_vulkan_init, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_init", 0)

int64_t rt_vulkan_selected_device_index(void) {
    typedef int64_t (*Fn)(void);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_VULKAN,
            "rt_vulkan_selected_device_index", &pin)) return -1;
    result = ((Fn)pin.symbol)();
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_vulkan_selected_device_core_api_versions_v1(int64_t expected_token) {
    typedef int64_t (*Fn)(int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_VULKAN,
            "rt_vulkan_selected_device_core_api_versions_v1", &pin)) return 0;
    result = ((Fn)pin.symbol)(expected_token);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_vulkan_selected_device_compute_queue_v1(int64_t expected_token) {
    typedef int64_t (*Fn)(int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_VULKAN,
            "rt_vulkan_selected_device_compute_queue_v1", &pin)) return 0;
    result = ((Fn)pin.symbol)(expected_token);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_vulkan_selected_device_compute_limits_v1(int64_t expected_token, int64_t selector) {
    typedef int64_t (*Fn)(int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_VULKAN,
            "rt_vulkan_selected_device_compute_limits_v1", &pin)) return 0;
    result = ((Fn)pin.symbol)(expected_token, selector);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_vulkan_selected_device_resource_bounds_v1(int64_t expected_token, int64_t selector) {
    typedef int64_t (*Fn)(int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_VULKAN,
            "rt_vulkan_selected_device_resource_bounds_v1", &pin)) return 0;
    result = ((Fn)pin.symbol)(expected_token, selector);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_vulkan_async_session_static_origin_v1(int64_t session, int64_t expected_device_token) {
    typedef int64_t (*Fn)(int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_VULKAN,
            "rt_vulkan_async_session_static_origin_v1", &pin)) return 0;
    result = ((Fn)pin.symbol)(session, expected_device_token);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_vulkan_selected_device_fp32_controls_v1(int64_t expected_token) {
    typedef int64_t (*Fn)(int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_VULKAN,
            "rt_vulkan_selected_device_fp32_controls_v1", &pin)) return 0;
    result = ((Fn)pin.symbol)(expected_token);
    simple_gpu_call_release_v1(&pin);
    return result;
}
/* Async-session revision 1 is an OPTIONAL extension of provider ABI v1.
 * Older core-v1 providers remain usable; partial async surfaces cannot admit
 * a session. Keep core required symbols unchanged. */
static const char *const simple_vulkan_async_v1[] = {
    "rt_vulkan_async_session_supported", "rt_vulkan_async_session_create",
    "rt_vulkan_async_session_create_with_wait", "rt_vulkan_async_session_acquire",
    "rt_vulkan_async_session_command", "rt_vulkan_async_session_submit",
    "rt_vulkan_async_session_poll", "rt_vulkan_async_session_retire",
    "rt_vulkan_async_session_receipt", "rt_vulkan_async_session_cancel",
    "rt_vulkan_async_session_close", "rt_vulkan_async_session_capacity",
    "rt_vulkan_async_session_in_flight", "rt_vulkan_async_session_published_sequence",
    "rt_vulkan_async_session_recover", "rt_vulkan_async_session_abandon_device",
    "rt_vulkan_async_session_snapshot", "rt_vulkan_async_session_snapshot_word"
};

int64_t rt_vulkan_async_session_supported(void) {
    typedef int64_t (*QueryFn)(void);
    SimpleGpuCallPinV1 pin;
    int64_t supported;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_VULKAN,
            "rt_vulkan_async_session_supported", &pin)) return 0;
    supported = simple_gpu_has_required(pin.state->handle, simple_vulkan_async_v1,
        sizeof(simple_vulkan_async_v1) / sizeof(simple_vulkan_async_v1[0])) &&
        ((QueryFn)pin.symbol)() == 1;
    simple_gpu_call_release_v1(&pin);
    return supported;
}

static int64_t simple_gpu_vulkan_async_call1_v1(
        const char *name, int64_t value, int64_t unavailable) {
    typedef int64_t (*Fn)(int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_VULKAN, name, &pin))
        return unavailable;
    result = ((Fn)pin.symbol)(value);
    simple_gpu_call_release_v1(&pin);
    return result;
}

static int64_t simple_gpu_vulkan_async_call2_v1(
        const char *name, int64_t first, int64_t second, int64_t unavailable) {
    typedef int64_t (*Fn)(int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_VULKAN, name, &pin))
        return unavailable;
    result = ((Fn)pin.symbol)(first, second);
    simple_gpu_call_release_v1(&pin);
    return result;
}

static int64_t simple_gpu_vulkan_async_call3_v1(
        const char *name, int64_t first, int64_t second, int64_t third,
        int64_t unavailable) {
    typedef int64_t (*Fn)(int64_t, int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_VULKAN, name, &pin))
        return unavailable;
    result = ((Fn)pin.symbol)(first, second, third);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_vulkan_async_session_create_with_wait(int64_t capacity, int64_t timeout_ns) {
    if (!rt_vulkan_async_session_supported()) return 0;
    return simple_gpu_vulkan_async_call2_v1(
        "rt_vulkan_async_session_create_with_wait", capacity, timeout_ns, 0);
}

int64_t rt_vulkan_async_session_create(int64_t capacity) {
    return rt_vulkan_async_session_create_with_wait(capacity, 1000000);
}
/* Keep the async extension forwards explicit.  The ordinary GPU_CALLn macros
 * are ABI-correct, but their generated function names are invisible to the
 * source-level C/Rust dual-lane ratchet.  These wrappers preserve the same
 * provider lookup and fail-closed sentinels while making the C lane
 * mechanically auditable. */
int64_t rt_vulkan_async_session_acquire(int64_t session) {
    return simple_gpu_vulkan_async_call1_v1(
        "rt_vulkan_async_session_acquire", session, -1);
}
int64_t rt_vulkan_async_session_command(int64_t session, int64_t token) {
    return simple_gpu_vulkan_async_call2_v1(
        "rt_vulkan_async_session_command", session, token, -1);
}
int64_t rt_vulkan_async_session_submit(int64_t session, int64_t token) {
    return simple_gpu_vulkan_async_call2_v1(
        "rt_vulkan_async_session_submit", session, token, -1);
}
int64_t rt_vulkan_async_session_poll(int64_t session, int64_t token) {
    return simple_gpu_vulkan_async_call2_v1(
        "rt_vulkan_async_session_poll", session, token, -1);
}
int64_t rt_vulkan_async_session_retire(int64_t session, int64_t token) {
    return simple_gpu_vulkan_async_call2_v1(
        "rt_vulkan_async_session_retire", session, token, -1);
}
int64_t rt_vulkan_async_session_receipt(int64_t session, int64_t sequence) {
    return simple_gpu_vulkan_async_call2_v1(
        "rt_vulkan_async_session_receipt", session, sequence, 0);
}
int64_t rt_vulkan_async_session_cancel(int64_t session) {
    return simple_gpu_vulkan_async_call1_v1(
        "rt_vulkan_async_session_cancel", session, -1);
}
int64_t rt_vulkan_async_session_close(int64_t session) {
    return simple_gpu_vulkan_async_call1_v1(
        "rt_vulkan_async_session_close", session, 0);
}
int64_t rt_vulkan_async_session_capacity(int64_t session) {
    return simple_gpu_vulkan_async_call1_v1(
        "rt_vulkan_async_session_capacity", session, 0);
}
int64_t rt_vulkan_async_session_in_flight(int64_t session) {
    return simple_gpu_vulkan_async_call1_v1(
        "rt_vulkan_async_session_in_flight", session, -1);
}
int64_t rt_vulkan_async_session_published_sequence(int64_t session) {
    return simple_gpu_vulkan_async_call1_v1(
        "rt_vulkan_async_session_published_sequence", session, -1);
}
int64_t rt_vulkan_async_session_recover(int64_t session) {
    return simple_gpu_vulkan_async_call1_v1(
        "rt_vulkan_async_session_recover", session, -1);
}
int64_t rt_vulkan_async_session_abandon_device(int64_t session) {
    return simple_gpu_vulkan_async_call1_v1(
        "rt_vulkan_async_session_abandon_device", session, -1);
}
int64_t rt_vulkan_async_session_snapshot(int64_t session) {
    return simple_gpu_vulkan_async_call1_v1(
        "rt_vulkan_async_session_snapshot", session, -1);
}
int64_t rt_vulkan_async_session_snapshot_word(int64_t session, int64_t snapshot, int64_t index) {
    return simple_gpu_vulkan_async_call3_v1(
        "rt_vulkan_async_session_snapshot_word", session, snapshot, index, -1);
}
GPU_CALL2(int64_t, rt_vulkan_alloc_buffer, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_alloc_buffer", 0, int64_t, int64_t)

int64_t rt_vulkan_api_version(int64_t id) {
    typedef int64_t (*Fn)(int64_t);
    SimpleGpuCallPinV1 pin;
    int64_t result;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_api_version", &pin)) {
        int64_t tuple = rt_tuple_new(3);
        if (tuple == rt_value_nil()) return tuple;
        rt_tuple_set(tuple, 0, rt_value_int(0));
        rt_tuple_set(tuple, 1, rt_value_int(0));
        rt_tuple_set(tuple, 2, rt_value_int(0));
        return tuple;
    }
    result = ((Fn)pin.symbol)(id);
    simple_gpu_call_release_v1(&pin);
    return result;
}

GPU_CALL0(int64_t, rt_vulkan_accepted_compute_submit_count, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_accepted_compute_submit_count", 0)
GPU_CALL2(int64_t, rt_vulkan_alloc_external_buffer, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_alloc_external_buffer", 0, int64_t, int64_t)
GPU_CALL0(int64_t, rt_vulkan_begin_compute, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_begin_compute", 0)
GPU_CALL0(int64_t, rt_vulkan_begin_graphics, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_begin_graphics", 0)
GPU_CALL7(int8_t, rt_vulkan_begin_render_pass_gfx, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_begin_render_pass_gfx", 0, int64_t, int64_t, int64_t, double, double, double, double)
GPU_CALL3(int64_t, rt_vulkan_bind_buffer, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_bind_buffer", 0, int64_t, int64_t, int64_t)
GPU_CALL2(int64_t, rt_vulkan_bind_descriptors, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_bind_descriptors", 0, int64_t, int64_t)
GPU_CALL4(int8_t, rt_vulkan_bind_font_texture, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_bind_font_texture", 0, int64_t, int64_t, int64_t, int64_t)
GPU_CALL2(int8_t, rt_vulkan_bind_graphics_pipeline, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_bind_graphics_pipeline", 0, int64_t, int64_t)
GPU_CALL2(int8_t, rt_vulkan_bind_index_buffer, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_bind_index_buffer", 0, int64_t, int64_t)
GPU_CALL2(int64_t, rt_vulkan_bind_pipeline, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_bind_pipeline", 0, int64_t, int64_t)
GPU_CALL2(int8_t, rt_vulkan_bind_vertex_buffer, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_bind_vertex_buffer", 0, int64_t, int64_t)
GPU_CALL1(int8_t, rt_vulkan_cmd_compute_barrier, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_cmd_compute_barrier", 0, int64_t)
GPU_CALL1(int64_t, rt_vulkan_compile_glsl, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_compile_glsl", 0, int64_t)
GPU_CALL2(int64_t, rt_vulkan_compile_spirv_raw, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_compile_spirv_raw", 0, int64_t, int64_t)

/* Providers receive owned bytes for the duration of the pinned raw call. */
static int simple_gpu_checked_array_to_bytes(int64_t array_value, uint8_t **bytes, int64_t *length) {
    int64_t len = rt_array_bytes_validate(array_value);
    if (len < 0 || len > INT32_MAX) return 0;
    uint8_t *out = len == 0 ? NULL : (uint8_t *)malloc((size_t)len);
    if (len != 0 && !out) return 0;
    if (rt_array_bytes_copy_checked(array_value, out, len) != len) {
        free(out);
        return 0;
    }
    *bytes = out;
    *length = len;
    return 1;
}

int64_t rt_vulkan_compile_spirv_array(int64_t array_value) {
    uint8_t *bytes;
    int64_t len;
    if (!simple_gpu_checked_array_to_bytes(array_value, &bytes, &len)) return 0;
    int64_t result = rt_vulkan_compile_spirv_raw((int64_t)(intptr_t)bytes, len);
    free(bytes);
    return result;
}

int64_t rt_vulkan_compile_spirv(int64_t array_value) {
    return rt_vulkan_compile_spirv_array(array_value);
}
GPU_CALL3(int64_t, rt_vulkan_copy_buffer, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_copy_buffer", 0, int64_t, int64_t, int64_t)
GPU_CALL3(int8_t, rt_vulkan_copy_from_buffer, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_copy_from_buffer", 0, int64_t, int64_t, int64_t)
GPU_CALL4(int8_t, rt_vulkan_copy_from_buffer_array, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_copy_from_buffer_array", 0, int64_t, int64_t, int64_t, int64_t)
GPU_CALL4(int64_t, rt_vulkan_copy_from_buffer_raw, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_copy_from_buffer_raw", 0, int64_t, int64_t, int64_t, int64_t)
GPU_CALL3(int8_t, rt_vulkan_copy_from_buffer_regions, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_copy_from_buffer_regions", 0, int64_t, int64_t, int64_t)
GPU_CALL5(int64_t, rt_vulkan_copy_from_buffer_regions_raw, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_copy_from_buffer_regions_raw", 0, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL6(int8_t, rt_vulkan_copy_from_buffer_strided, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_copy_from_buffer_strided", 0, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL7(int64_t, rt_vulkan_copy_from_buffer_strided_raw, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_copy_from_buffer_strided_raw", 0, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL2(int8_t, rt_vulkan_copy_from_image, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_copy_from_image", 0, int64_t, int64_t)
GPU_CALL4(int64_t, rt_vulkan_copy_to_buffer_raw, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_copy_to_buffer_raw", 0, int64_t, int64_t, int64_t, int64_t)

static int64_t simple_vulkan_copy_owned_bytes(int64_t handle, uint8_t *bytes,
        int64_t count, int64_t offset) {
    int64_t result = 0;
    if (offset >= 0 && count <= INT64_MAX - offset) {
        result = rt_vulkan_copy_to_buffer_raw(handle, (int64_t)(intptr_t)bytes, count, offset);
    }
    free(bytes);
    return result;
}

int64_t rt_vulkan_copy_to_buffer_array(int64_t handle, int64_t array_value,
        int64_t count, int64_t offset) {
    uint8_t *bytes;
    int64_t len;
    if (count < 0 || offset < 0 || count > INT64_MAX - offset ||
            !simple_gpu_checked_array_to_bytes(array_value, &bytes, &len)) return 0;
    if (count > len) {
        free(bytes);
        return 0;
    }
    return simple_vulkan_copy_owned_bytes(handle, bytes, count, offset);
}

int8_t rt_vulkan_copy_to_buffer(int64_t handle, int64_t array_value, int64_t offset) {
    uint8_t *bytes;
    int64_t len;
    if (offset < 0 || !simple_gpu_checked_array_to_bytes(array_value, &bytes, &len)) return 0;
    return simple_vulkan_copy_owned_bytes(handle, bytes, len, offset) != 0;
}
GPU_CALL3(int8_t, rt_vulkan_copy_to_buffer_u32, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_copy_to_buffer_u32", 0, int64_t, int64_t, int64_t)
GPU_CALL4(int8_t, rt_vulkan_copy_to_buffer_u32_array, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_copy_to_buffer_u32_array", 0, int64_t, int64_t, int64_t, int64_t)
GPU_CALL2(int8_t, rt_vulkan_copy_to_image, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_copy_to_image", 0, int64_t, int64_t)
GPU_CALL3(int64_t, rt_vulkan_create_compute_pipeline, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_create_compute_pipeline", 0, int64_t, int64_t, int64_t)
GPU_CALL4(int64_t, rt_vulkan_create_compute_pipeline_raw, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_create_compute_pipeline_raw", 0, int64_t, int64_t, int64_t, int64_t)
GPU_CALL1(int64_t, rt_vulkan_create_descriptor_set, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_create_descriptor_set", 0, int64_t)
GPU_CALL0(int64_t, rt_vulkan_create_external_semaphore, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_create_external_semaphore", 0)
GPU_CALL4(int64_t, rt_vulkan_create_font_graphics_pipeline, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_create_font_graphics_pipeline", 0, int64_t, int64_t, int64_t, int64_t)
GPU_CALL1(int64_t, rt_vulkan_create_font_sampler, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_create_font_sampler", 0, int64_t)
GPU_CALL4(int64_t, rt_vulkan_create_font_world_graphics_pipeline, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_create_font_world_graphics_pipeline", 0, int64_t, int64_t, int64_t, int64_t)
GPU_CALL6(int64_t, rt_vulkan_create_framebuffer, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_create_framebuffer", 0, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL10(int64_t, rt_vulkan_create_graphics_pipeline, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_create_graphics_pipeline", 0, int64_t, int64_t, int64_t, int64_t, int64_t, int8_t, int8_t, int8_t, int64_t, int64_t)
GPU_CALL5(int64_t, rt_vulkan_create_image, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_create_image", 0, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL3(int64_t, rt_vulkan_create_offscreen_render_pass, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_create_offscreen_render_pass", 0, int64_t, int64_t, int64_t)
GPU_CALL5(int64_t, rt_vulkan_create_render_pass, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_create_render_pass", 0, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL1(int64_t, rt_vulkan_create_sampler, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_create_sampler", 0, int64_t)
GPU_CALL6(int64_t, rt_vulkan_create_swapchain, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_create_swapchain", 0, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL1(int64_t, rt_vulkan_destroy_descriptor_set, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_destroy_descriptor_set", 0, int64_t)
GPU_CALL1(int8_t, rt_vulkan_destroy_fence, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_destroy_fence", 0, int64_t)
GPU_CALL1(int8_t, rt_vulkan_destroy_framebuffer, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_destroy_framebuffer", 0, int64_t)
GPU_CALL1(int8_t, rt_vulkan_destroy_graphics_pipeline, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_destroy_graphics_pipeline", 0, int64_t)
GPU_CALL1(int8_t, rt_vulkan_destroy_image, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_destroy_image", 0, int64_t)
GPU_CALL1(int64_t, rt_vulkan_destroy_pipeline, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_destroy_pipeline", 0, int64_t)
GPU_CALL1(int8_t, rt_vulkan_destroy_render_pass, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_destroy_render_pass", 0, int64_t)
GPU_CALL1(int8_t, rt_vulkan_destroy_sampler, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_destroy_sampler", 0, int64_t)
GPU_CALL1(int8_t, rt_vulkan_destroy_semaphore, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_destroy_semaphore", 0, int64_t)
GPU_CALL1(int8_t, rt_vulkan_destroy_shader, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_destroy_shader", 0, int64_t)
GPU_CALL1(int64_t, rt_vulkan_destroy_swapchain, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_destroy_swapchain", 0, int64_t)
GPU_CALL1(int64_t, rt_vulkan_device_driver_identity, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_device_driver_identity", rt_string_new(NULL, 0), int64_t)
GPU_CALL1(int64_t, rt_vulkan_device_memory, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_device_memory", 0, int64_t)
GPU_CALL1(int64_t, rt_vulkan_device_name, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_device_name", rt_string_new(NULL, 0), int64_t)
GPU_CALL1(int64_t, rt_vulkan_device_type, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_device_type", rt_string_new(NULL, 0), int64_t)
GPU_CALL0(int64_t, rt_vulkan_device_uuid_identity, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_device_uuid_identity", 0)
GPU_CALL1(int8_t, rt_vulkan_discard_command, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_discard_command", 0, int64_t)
GPU_CALL1(int8_t, rt_vulkan_discard_graphics_command, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_discard_graphics_command", 0, int64_t)
GPU_CALL4(int64_t, rt_vulkan_dispatch, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_dispatch", 0, int64_t, int64_t, int64_t, int64_t)
GPU_CALL4(int8_t, rt_vulkan_dispatch_nobarrier, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_dispatch_nobarrier", 0, int64_t, int64_t, int64_t, int64_t)
GPU_CALL2(int8_t, rt_vulkan_draw, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_draw", 0, int64_t, int64_t)
GPU_CALL2(int8_t, rt_vulkan_draw_indexed, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_draw_indexed", 0, int64_t, int64_t)
GPU_CALL1(int8_t, rt_vulkan_end_compute, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_end_compute", 0, int64_t)
GPU_CALL1(int8_t, rt_vulkan_end_graphics, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_end_graphics", 0, int64_t)
GPU_CALL1(int8_t, rt_vulkan_end_render_pass_gfx, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_end_render_pass_gfx", 0, int64_t)
GPU_CALL1(int64_t, rt_vulkan_export_buffer_fd, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_export_buffer_fd", -1, int64_t)
GPU_CALL1(int64_t, rt_vulkan_export_semaphore_fd, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_export_semaphore_fd", -1, int64_t)
GPU_CALL0(int64_t, rt_vulkan_fence_submission_supported, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_fence_submission_supported", 0)
GPU_CALL1(int8_t, rt_vulkan_free_buffer, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_free_buffer", 0, int64_t)
GPU_CALL0(int64_t, rt_vulkan_get_device, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_get_device", -1)
GPU_CALL0(int64_t, rt_vulkan_get_last_error, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_get_last_error", rt_string_new(NULL, 0))
GPU_CALL6(int64_t, rt_vulkan_init_external_window_present, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_init_external_window_present", 0, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL3(int64_t, rt_vulkan_init_headless_present, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_init_headless_present", 0, int64_t, int64_t, int64_t)
GPU_CALL3(int64_t, rt_vulkan_init_window_present, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_init_window_present", 0, int64_t, int64_t, int64_t)
GPU_CALL1(int64_t, rt_vulkan_last_present_copy_bytes, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_last_present_copy_bytes", 0, int64_t)
GPU_CALL1(int64_t, rt_vulkan_last_present_copy_rects, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_last_present_copy_rects", 0, int64_t)
GPU_CALL5(int64_t, rt_vulkan_present_buffer, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_present_buffer", 0, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL6(int64_t, rt_vulkan_present_buffer_regions, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_present_buffer_regions", 0, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL7(int64_t, rt_vulkan_present_buffer_regions_raw, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_present_buffer_regions_raw", 0, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL3(int8_t, rt_vulkan_push_constants, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_push_constants", 0, int64_t, int64_t, int64_t)
GPU_CALL4(int8_t, rt_vulkan_push_constants_array, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_push_constants_array", 0, int64_t, int64_t, int64_t, int64_t)
GPU_CALL4(int64_t, rt_vulkan_push_constants_raw, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_push_constants_raw", 0, int64_t, int64_t, int64_t, int64_t)
GPU_CALL3(int64_t, rt_vulkan_read_buffer_bytes, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_read_buffer_bytes", (int64_t)(intptr_t)rt_array_new(0), int64_t, int64_t, int64_t)
GPU_CALL3(int64_t, rt_vulkan_readback_u32_array, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_readback_u32_array", (int64_t)(intptr_t)rt_array_new(0), int64_t, int64_t, int64_t)
GPU_CALL3(int64_t, rt_vulkan_readback_u32_array_checksum, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_readback_u32_array_checksum", 0, int64_t, int64_t, int64_t)
GPU_CALL4(int64_t, rt_vulkan_readback_u32_checksum, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_readback_u32_checksum", -1, int64_t, int64_t, int64_t, int64_t)
GPU_CALL1(int8_t, rt_vulkan_select_device, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_select_device", 0, int64_t)
GPU_CALL0(int64_t, rt_vulkan_selected_device_driver_identity, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_selected_device_driver_identity", rt_string_new(NULL, 0))
GPU_CALL0(int64_t, rt_vulkan_selected_device_driver_identity_hash, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_selected_device_driver_identity_hash", 0)
/* Provider returns a C string pointer whose backing memory could vanish once the
 * pin is released (unload/reload), so copy it while pinned into a per-thread
 * runtime-owned buffer. Valid until this thread's next call; 256 bytes fits
 * "v1:<hex>:<hex>" with ample room. Matches runtime_native.c's const char* ABI. */
#if defined(_MSC_VER) && !defined(__clang__)
#define SIMPLE_GPU_THREAD_LOCAL __declspec(thread)
#else
#define SIMPLE_GPU_THREAD_LOCAL _Thread_local
#endif
const char *rt_vulkan_selected_device_identity_v1(int64_t expected_token) {
    typedef const char *(*Fn)(int64_t);
    static SIMPLE_GPU_THREAD_LOCAL char identity_copy[256];
    SimpleGpuCallPinV1 pin;
    const char *identity;
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_selected_device_identity_v1", &pin))
        return "";
    identity = ((Fn)pin.symbol)(expected_token);
    if (identity) {
        strncpy(identity_copy, identity, sizeof(identity_copy) - 1);
        identity_copy[sizeof(identity_copy) - 1] = '\0';
    } else {
        identity_copy[0] = '\0';
    }
    simple_gpu_call_release_v1(&pin);
    return identity ? identity_copy : "";
}
#undef SIMPLE_GPU_THREAD_LOCAL
GPU_CALL0(int64_t, rt_vulkan_selected_device_name, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_selected_device_name", rt_string_new(NULL, 0))
GPU_CALL0(int64_t, rt_vulkan_selected_device_type, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_selected_device_type", rt_string_new(NULL, 0))
GPU_CALL5(int8_t, rt_vulkan_set_scissor, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_set_scissor", 0, int64_t, int64_t, int64_t, int64_t, int64_t)
GPU_CALL5(int8_t, rt_vulkan_set_viewport, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_set_viewport", 0, int64_t, double, double, double, double)
GPU_CALL0(int8_t, rt_vulkan_shutdown, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_shutdown", 0)
GPU_CALL1(int64_t, rt_vulkan_submit_and_wait, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_submit_and_wait", 0, int64_t)
GPU_CALL1(int64_t, rt_vulkan_submit_and_wait_fence, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_submit_and_wait_fence", 0, int64_t)
GPU_CALL1(int64_t, rt_vulkan_submit_graphics_and_wait_fence, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_submit_graphics_and_wait_fence", 0, int64_t)
GPU_CALL1(int64_t, rt_vulkan_submit_no_wait, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_submit_no_wait", 0, int64_t)
GPU_CALL3(int64_t, rt_vulkan_submit_with_semaphores, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_submit_with_semaphores", 0, int64_t, int64_t, int64_t)
GPU_CALL0(int64_t, rt_vulkan_supports_external_interop, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_supports_external_interop", 0)
GPU_CALL2(int8_t, rt_vulkan_wait_fence, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_wait_fence", 0, int64_t, int64_t)
GPU_CALL0(int64_t, rt_vulkan_wait_idle, SIMPLE_GPU_BACKEND_VULKAN, "rt_vulkan_wait_idle", 0)

int64_t rt_cuda_module_load_data_array(int64_t array_value) {
    typedef int64_t (*Fn)(int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    uint8_t *bytes = NULL;
    int64_t len = 0;
    if (!simple_gpu_checked_array_to_bytes(array_value, &bytes, &len) || len == 0) {
        free(bytes);
        return -1;
    }
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_CUDA,
            "rt_cuda_module_load_data_bytes", &pin)) {
        free(bytes);
        return -3;
    }
    int64_t result = ((Fn)pin.symbol)((int64_t)(intptr_t)bytes, len);
    simple_gpu_call_release_v1(&pin);
    free(bytes);
    return result;
}

int64_t rt_cuda_memcpy_htod_array(int64_t dst, int64_t array_value, int64_t count) {
    typedef int64_t (*Fn)(int64_t, int64_t, int64_t);
    SimpleGpuCallPinV1 pin;
    uint8_t *bytes = NULL;
    int64_t len = 0;
    if (!simple_gpu_checked_array_to_bytes(array_value, &bytes, &len) || count < 0 || count > len) {
        free(bytes);
        return -1;
    }
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_CUDA, "rt_cuda_memcpy_htod", &pin)) {
        free(bytes);
        return -3;
    }
    int64_t result = ((Fn)pin.symbol)(dst, (int64_t)(intptr_t)bytes, count);
    simple_gpu_call_release_v1(&pin);
    free(bytes);
    return result;
}

int64_t rt_cuda_launch_kernel_name_array(int64_t module, int64_t array_value,
        int64_t gx, int64_t gy, int64_t gz, int64_t bx, int64_t by, int64_t bz,
        int64_t args) {
    uint8_t *bytes = NULL;
    int64_t len = 0;
    if (!simple_gpu_checked_array_to_bytes(array_value, &bytes, &len)) return -1;
    int64_t result = rt_cuda_launch_kernel(module, bytes, (uint64_t)len, gx, gy, gz, bx, by, bz, args);
    free(bytes);
    return result;
}

static int simple_gpu_array_to_bytes(int64_t array_value, uint8_t **bytes, int64_t *length) {
    SplArray *array = (SplArray *)(intptr_t)array_value;
    int64_t len = rt_array_len(array);
    int64_t i;
    uint8_t *out;
    if (!array || len < 0 || len > INT32_MAX) return 0;
    out = len == 0 ? NULL : (uint8_t *)malloc((size_t)len);
    if (len != 0 && !out) return 0;
    for (i = 0; i < len; i++) {
        int64_t value = rt_value_as_int(rt_array_get(array, i));
        if (value < 0 || value > 255) { free(out); return 0; }
        out[i] = (uint8_t)value;
    }
    *bytes = out;
    *length = len;
    return 1;
}

/* Pin a Metal provider symbol together with a Simple string's bytes. */
static int simple_gpu_metal_acquire_string(int64_t str, const char *name,
        SimpleGpuCallPinV1 *pin, const uint8_t **data, int64_t *len) {
    *data = rt_string_data(str);
    *len = rt_string_len(str);
    return *data && *len >= 0 &&
        simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_METAL, name, pin);
}

/* Copy a Simple byte array and pin a Metal provider symbol.  check_len=0
 * skips the requested_len check.  On failure nothing is left allocated. */
static int simple_gpu_metal_acquire_bytes(int64_t array_value, int check_len, int64_t requested_len,
        const char *name, SimpleGpuCallPinV1 *pin, uint8_t **bytes, int64_t *len) {
    *bytes = NULL;
    *len = 0;
    if (!simple_gpu_array_to_bytes(array_value, bytes, len) ||
            (check_len && requested_len != *len)) {
        free(*bytes);
        return 0;
    }
    if (!simple_gpu_call_acquire_v1(SIMPLE_GPU_BACKEND_METAL, name, pin)) {
        free(*bytes);
        return 0;
    }
    return 1;
}

int64_t rt_metal_compile_shader(int64_t device, int64_t source) {
    typedef int64_t (*Fn)(int64_t,int64_t,int64_t);
    SimpleGpuCallPinV1 pin;
    const uint8_t *data;
    int64_t len;
    int64_t result;
    if (!simple_gpu_metal_acquire_string(source, "rt_metal_compile_shader_raw",
            &pin, &data, &len))
        return 0;
    result = ((Fn)pin.symbol)(device, (int64_t)(intptr_t)data, len);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_metal_create_compute_pipeline(int64_t device, int64_t shader, int64_t entry) {
    typedef int64_t (*Fn)(int64_t,int64_t,int64_t,int64_t);
    SimpleGpuCallPinV1 pin;
    const uint8_t *data;
    int64_t len;
    int64_t result;
    if (!simple_gpu_metal_acquire_string(entry, "rt_metal_create_compute_pipeline_raw",
            &pin, &data, &len))
        return 0;
    result = ((Fn)pin.symbol)(device, shader, (int64_t)(intptr_t)data, len);
    simple_gpu_call_release_v1(&pin);
    return result;
}

int64_t rt_metal_load_library_array(int64_t device, int64_t array_value) {
    typedef int64_t (*Fn)(int64_t,int64_t,int64_t);
    SimpleGpuCallPinV1 pin;
    uint8_t *bytes = NULL; int64_t len = 0; int64_t result;
    if (!simple_gpu_metal_acquire_bytes(array_value, 0, 0,
            "rt_metal_load_library_raw", &pin, &bytes, &len))
        return 0;
    result = ((Fn)pin.symbol)(device, (int64_t)(intptr_t)bytes, len);
    simple_gpu_call_release_v1(&pin);
    free(bytes);
    return result;
}

int64_t rt_metal_buffer_upload(int64_t buffer, int64_t array_value, int64_t requested_len) {
    typedef int64_t (*Fn)(int64_t,int64_t,int64_t);
    SimpleGpuCallPinV1 pin;
    uint8_t *bytes = NULL; int64_t len = 0; int64_t result;
    if (!simple_gpu_metal_acquire_bytes(array_value, 1, requested_len,
            "rt_metal_buffer_upload_raw", &pin, &bytes, &len))
        return 0;
    result = ((Fn)pin.symbol)(buffer, (int64_t)(intptr_t)bytes, len);
    simple_gpu_call_release_v1(&pin);
    free(bytes);
    return result;
}

int64_t rt_metal_buffer_download(int64_t array_value, int64_t buffer, int64_t requested_len) {
    typedef int64_t (*Fn)(int64_t,int64_t,int64_t);
    SimpleGpuCallPinV1 pin;
    SplArray *array = (SplArray *)(intptr_t)array_value;
    int64_t len = rt_array_len(array); int64_t i; int64_t result;
    uint8_t *bytes;
    if (!array || len < 0 || requested_len != len) return 0;
    bytes = len == 0 ? NULL : (uint8_t *)malloc((size_t)len);
    if (len != 0 && !bytes) return 0;
    if (!simple_gpu_call_acquire_v1(
            SIMPLE_GPU_BACKEND_METAL, "rt_metal_buffer_download_raw", &pin)) {
        free(bytes);
        return 0;
    }
    result = ((Fn)pin.symbol)((int64_t)(intptr_t)bytes, buffer, len);
    simple_gpu_call_release_v1(&pin);
    if (result) for (i = 0; i < len; i++) rt_array_set(array, i, rt_value_int(bytes[i]));
    free(bytes); return result;
}

int64_t rt_metal_set_bytes(int64_t encoder, int64_t array_value, int64_t requested_len, int64_t index) {
    typedef int64_t (*Fn)(int64_t,int64_t,int64_t,int64_t);
    SimpleGpuCallPinV1 pin;
    uint8_t *bytes = NULL; int64_t len = 0; int64_t result;
    if (!simple_gpu_metal_acquire_bytes(array_value, 1, requested_len,
            "rt_metal_set_bytes_raw", &pin, &bytes, &len))
        return 0;
    result = ((Fn)pin.symbol)(encoder, (int64_t)(intptr_t)bytes, len, index);
    simple_gpu_call_release_v1(&pin);
    free(bytes);
    return result;
}



int64_t spl_dynlib_snapshot_linux(int64_t path_value) {
#if defined(__linux__)
    const char* path = rt_interp_cstr(path_value);
    if (!path) return -1;
    int snapshot = simple_dynload_snapshot_memfd_linux_v1(path, "simple-sffi-provider");
    if (snapshot < 0) return -1;
    return (int64_t)simple_dynload_unique_snapshot_linux_v1(snapshot);
#else
    (void)path_value;
    return -1;
#endif
}

int64_t spl_dlopen(int64_t path_value) {
    int64_t handle = 0;
    return spl_dlopen_checked(path_value, &handle) == 0 ? handle : 0;
}

int64_t spl_dlopen_checked(int64_t path_value, int64_t* out_handle) {
    return simple_dynload_open_checked_v1(rt_interp_cstr(path_value), out_handle);
}

int64_t spl_dlsym(int64_t handle, int64_t name_value) {
    int64_t symbol = 0;
    return spl_dlsym_checked(handle, name_value, &symbol) == 0 ? symbol : 0;
}

int64_t spl_dlsym_checked(int64_t handle, int64_t name_value, int64_t* out_symbol) {
    return simple_dynload_sym_checked_v1(handle, rt_interp_cstr(name_value), out_symbol);
}

int64_t spl_dlsym_process_checked(int64_t name_value, int64_t* out_symbol) {
    return simple_dynload_process_sym_checked_v1(rt_interp_cstr(name_value), out_symbol);
}

int64_t spl_dlclose(int64_t handle) {
    return simple_dynload_close_v1(handle);
}

/* ============================================================================
 * 4-OS Exact TOCTOU-Safe DSO Admission (CBS-W3 L3-ADMIT-C)
 * ============================================================================
 * Status codes:
 *   0 = OK
 *   1 = PlatformUnavailable
 *   2 = ArtifactAbsent
 *   3 = DigestUnreadable (symlink / non-regular / oversized / read error)
 *   4 = DigestMismatch
 *   5 = LoadFailed
 *   6 = SwappedDuringLoad
 */

typedef struct SimpleDynloadSha256CtxV1 {
    uint32_t state[8];
    uint64_t total_bits;
    uint8_t buffer[64];
    size_t buffer_len;
} SimpleDynloadSha256CtxV1;

static uint32_t simple_dynload_rotr32(uint32_t v, unsigned bits) {
    return (v >> bits) | (v << (32u - bits));
}

static void simple_dynload_sha256_transform(uint32_t state[8], const uint8_t block[64]) {
    static const uint32_t k[64] = {
        0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
        0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
        0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
        0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
        0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
        0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
        0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
        0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
        0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
        0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
        0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
        0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
        0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
        0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
        0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
        0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
    };
    uint32_t w[64];
    uint32_t a, b, c, d, e, f, g, h;
    size_t i;
    for (i = 0; i < 16; ++i) {
        w[i] = ((uint32_t)block[i * 4] << 24) |
               ((uint32_t)block[i * 4 + 1] << 16) |
               ((uint32_t)block[i * 4 + 2] << 8) |
               ((uint32_t)block[i * 4 + 3]);
    }
    for (i = 16; i < 64; ++i) {
        uint32_t s0 = simple_dynload_rotr32(w[i - 15], 7) ^
                      simple_dynload_rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = simple_dynload_rotr32(w[i - 2], 17) ^
                      simple_dynload_rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    a = state[0]; b = state[1]; c = state[2]; d = state[3];
    e = state[4]; f = state[5]; g = state[6]; h = state[7];
    for (i = 0; i < 64; ++i) {
        uint32_t S1 = simple_dynload_rotr32(e, 6) ^ simple_dynload_rotr32(e, 11) ^
                      simple_dynload_rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + k[i] + w[i];
        uint32_t S0 = simple_dynload_rotr32(a, 2) ^ simple_dynload_rotr32(a, 13) ^
                      simple_dynload_rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        h = g; g = f; f = e; e = d + temp1;
        d = c; c = b; b = a; a = temp1 + temp2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

static void simple_dynload_sha256_init(SimpleDynloadSha256CtxV1 *ctx) {
    ctx->state[0] = 0x6a09e667u; ctx->state[1] = 0xbb67ae85u;
    ctx->state[2] = 0x3c6ef372u; ctx->state[3] = 0xa54ff53au;
    ctx->state[4] = 0x510e527fu; ctx->state[5] = 0x9b05688cu;
    ctx->state[6] = 0x1f83d9abu; ctx->state[7] = 0x5be0cd19u;
    ctx->total_bits = 0;
    ctx->buffer_len = 0;
}

static void simple_dynload_sha256_update(SimpleDynloadSha256CtxV1 *ctx,
                                         const uint8_t *data, size_t len) {
    size_t offset = 0;
    ctx->total_bits += (uint64_t)len * 8u;
    if (ctx->buffer_len > 0) {
        size_t take = 64u - ctx->buffer_len;
        if (take > len) take = len;
        memcpy(ctx->buffer + ctx->buffer_len, data, take);
        ctx->buffer_len += take;
        offset += take;
        if (ctx->buffer_len == 64u) {
            simple_dynload_sha256_transform(ctx->state, ctx->buffer);
            ctx->buffer_len = 0;
        }
    }
    while (offset + 64u <= len) {
        simple_dynload_sha256_transform(ctx->state, data + offset);
        offset += 64u;
    }
    if (offset < len) {
        size_t rem = len - offset;
        memcpy(ctx->buffer, data + offset, rem);
        ctx->buffer_len = rem;
    }
}

static void simple_dynload_sha256_final(SimpleDynloadSha256CtxV1 *ctx, uint8_t out[32]) {
    size_t i;
    ctx->buffer[ctx->buffer_len++] = 0x80u;
    if (ctx->buffer_len > 56u) {
        while (ctx->buffer_len < 64u) ctx->buffer[ctx->buffer_len++] = 0;
        simple_dynload_sha256_transform(ctx->state, ctx->buffer);
        ctx->buffer_len = 0;
    }
    while (ctx->buffer_len < 56u) ctx->buffer[ctx->buffer_len++] = 0;
    for (i = 0; i < 8; ++i) {
        ctx->buffer[56u + i] = (uint8_t)((ctx->total_bits >> ((7u - i) * 8u)) & 0xffu);
    }
    simple_dynload_sha256_transform(ctx->state, ctx->buffer);
    for (i = 0; i < 8; ++i) {
        out[i * 4] = (uint8_t)((ctx->state[i] >> 24) & 0xffu);
        out[i * 4 + 1] = (uint8_t)((ctx->state[i] >> 16) & 0xffu);
        out[i * 4 + 2] = (uint8_t)((ctx->state[i] >> 8) & 0xffu);
        out[i * 4 + 3] = (uint8_t)(ctx->state[i] & 0xffu);
    }
}

static int simple_dynload_valid_hex64(const char *hex) {
    size_t i;
    if (!hex || strlen(hex) != 64) return 0;
    for (i = 0; i < 64; ++i) {
        if (simple_gpu_hex_nibble(hex[i]) < 0) return 0;
    }
    return 1;
}

#ifndef _WIN32
static int simple_dynload_sha256_fd(int fd, uint64_t max_bytes, uint8_t out[32]) {
    SimpleDynloadSha256CtxV1 ctx;
    uint8_t buf[65536];
    uint64_t total = 0;
    if (lseek(fd, 0, SEEK_SET) < 0) return 0;
    simple_dynload_sha256_init(&ctx);
    for (;;) {
        ssize_t got = read(fd, buf, sizeof(buf));
        if (got == 0) break;
        if (got < 0) {
            if (errno == EINTR) continue;
            return 0;
        }
        if ((uint64_t)got > max_bytes - total) return 0;
        total += (uint64_t)got;
        simple_dynload_sha256_update(&ctx, buf, (size_t)got);
    }
    simple_dynload_sha256_final(&ctx, out);
    return 1;
}

#if defined(__FreeBSD__) || defined(__APPLE__)
static int simple_dynload_stat_match(const struct stat *a, const struct stat *b) {
    if (a->st_dev != b->st_dev || a->st_ino != b->st_ino ||
            a->st_size != b->st_size)
        return 0;
#if defined(__APPLE__)
    if (a->st_mtimespec.tv_sec != b->st_mtimespec.tv_sec ||
            a->st_mtimespec.tv_nsec != b->st_mtimespec.tv_nsec)
        return 0;
#else
    if (a->st_mtim.tv_sec != b->st_mtim.tv_sec ||
            a->st_mtim.tv_nsec != b->st_mtim.tv_nsec)
        return 0;
#endif
    return 1;
}
#endif
#endif

#if defined(__APPLE__)
static int simple_dynload_macos_codesign_ok(const char *path) {
    const char *verify_env = getenv("SIMPLE_DARWIN_CODESIGN_VERIFY");
    if (verify_env && strcmp(verify_env, "0") == 0) return 1;
    pid_t pid = 0;
    int status = 0;
    char *const argv[] = {
        "/usr/bin/codesign", "--verify", "--strict", (char *)(uintptr_t)path, NULL
    };
    char **envp = *_NSGetEnviron();
    if (posix_spawn(&pid, "/usr/bin/codesign", NULL, NULL, argv, envp) != 0)
        return 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) return 0;
    }
    return WIFEXITED(status) && WEXITSTATUS(status) == 0;
}
#endif

int64_t spl_dynlib_admit_exact_v1(const char *path,
                                  const char *expected_sha256_hex,
                                  int64_t *out_handle) {
    uint8_t digest[32] = {0};
    if (!out_handle) return 5;
    *out_handle = 0;
    if (!path || !path[0]) return 2;
    if (!simple_dynload_valid_hex64(expected_sha256_hex)) return 4;

#if defined(__linux__)
    {
        struct stat st;
        int snapshot;
        char descriptor_path[64];
        void *handle;
        if (lstat(path, &st) != 0)
            return (errno == ENOENT || errno == ENOTDIR) ? 2 : 3;
        if (!S_ISREG(st.st_mode)) return 3;
        snapshot = simple_dynload_snapshot_memfd_linux_v1(path, "simple-exact-admit-v1");
        if (snapshot < 0) return 3;
        snapshot = simple_dynload_unique_snapshot_linux_v1(snapshot);
        if (snapshot < 0) return 3;
        if (!simple_dynload_sha256_fd(snapshot, SIMPLE_DYNLOAD_SNAPSHOT_MAX_BYTES, digest)) {
            close(snapshot);
            return 3;
        }
        if (!simple_gpu_digest_matches_expected(expected_sha256_hex, digest)) {
            close(snapshot);
            return 4;
        }
        if (snprintf(descriptor_path, sizeof(descriptor_path),
                     "/proc/self/fd/%d", snapshot) <= 0) {
            close(snapshot);
            return 5;
        }
        handle = dlopen(descriptor_path, RTLD_NOW | RTLD_LOCAL);
        if (!handle) {
            close(snapshot);
            return 5;
        }
        /* Keep `snapshot` pinned for the process lifetime so /proc/self/fd/<N>
         * cannot be recycled onto a different artifact while mapped. */
        *out_handle = (int64_t)(intptr_t)handle;
        return 0;
    }
#elif defined(__FreeBSD__)
    {
        struct stat st_pre, st_link, st_post;
        void *handle;
        int fd = open(path, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
        if (fd < 0) {
            if (errno == ELOOP || errno == EMLINK) return 3;
            return (errno == ENOENT || errno == ENOTDIR) ? 2 : 3;
        }
        if (fstat(fd, &st_pre) != 0 || !S_ISREG(st_pre.st_mode) ||
                st_pre.st_size < 0 ||
                (uint64_t)st_pre.st_size > UINT64_C(1073741824)) {
            close(fd);
            return 3;
        }
        if (!simple_dynload_sha256_fd(fd, UINT64_C(1073741824), digest)) {
            close(fd);
            return 3;
        }
        if (!simple_gpu_digest_matches_expected(expected_sha256_hex, digest)) {
            close(fd);
            return 4;
        }
        if (lstat(path, &st_link) != 0 || !S_ISREG(st_link.st_mode) ||
                !simple_dynload_stat_match(&st_pre, &st_link)) {
            close(fd);
            return 6;
        }
        if (lseek(fd, 0, SEEK_SET) < 0) {
            close(fd);
            return 3;
        }
        handle = fdlopen(fd, RTLD_NOW | RTLD_LOCAL);
        if (!handle) {
            close(fd);
            return 5;
        }
        if (fstat(fd, &st_post) != 0 || !simple_dynload_stat_match(&st_pre, &st_post)) {
            dlclose(handle);
            close(fd);
            return 6;
        }
        close(fd);
        *out_handle = (int64_t)(intptr_t)handle;
        return 0;
    }
#elif defined(__APPLE__)
    {
        struct stat st_pre, st_link, st_post;
        void *handle;
        int fd = open(path, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
        if (fd < 0) {
            if (errno == ELOOP) return 3;
            return (errno == ENOENT || errno == ENOTDIR) ? 2 : 3;
        }
        if (fstat(fd, &st_pre) != 0 || !S_ISREG(st_pre.st_mode) ||
                st_pre.st_size < 0 ||
                (uint64_t)st_pre.st_size > UINT64_C(1073741824)) {
            close(fd);
            return 3;
        }
        if (!simple_dynload_sha256_fd(fd, UINT64_C(1073741824), digest)) {
            close(fd);
            return 3;
        }
        if (!simple_gpu_digest_matches_expected(expected_sha256_hex, digest)) {
            close(fd);
            return 4;
        }
        if (!simple_dynload_macos_codesign_ok(path)) {
            close(fd);
            return 5;
        }
        if (lstat(path, &st_link) != 0 || !S_ISREG(st_link.st_mode) ||
                !simple_dynload_stat_match(&st_pre, &st_link)) {
            close(fd);
            return 6;
        }
        handle = dlopen(path, RTLD_NOW | RTLD_LOCAL | RTLD_FIRST);
        if (!handle) {
            close(fd);
            return 5;
        }
        if (lstat(path, &st_post) != 0 || !S_ISREG(st_post.st_mode) ||
                !simple_dynload_stat_match(&st_pre, &st_post)) {
            dlclose(handle);
            close(fd);
            return 6;
        }
        close(fd);
        *out_handle = (int64_t)(intptr_t)handle;
        return 0;
    }
#elif defined(_WIN32)
    {
        wchar_t *wide_path = spl_win_utf8_to_wide(path, -1, MB_ERR_INVALID_CHARS,
            malloc, free, NULL);
        HANDLE file_handle;
        BY_HANDLE_FILE_INFORMATION info_pre, info_post;
        SimpleDynloadSha256CtxV1 ctx;
        uint8_t buf[65536];
        DWORD got = 0;
        HMODULE mod = NULL;
        uint64_t file_size_bytes = 0;
        uint64_t total_read = 0;
        if (!wide_path) return 2;
        file_handle = CreateFileW(
            wide_path, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING,
            FILE_ATTRIBUTE_NORMAL | FILE_FLAG_OPEN_REPARSE_POINT, NULL);
        if (file_handle == INVALID_HANDLE_VALUE) {
            DWORD err = GetLastError();
            free(wide_path);
            return (err == ERROR_FILE_NOT_FOUND || err == ERROR_PATH_NOT_FOUND) ? 2 : 3;
        }
        if (GetFileType(file_handle) != FILE_TYPE_DISK ||
                !GetFileInformationByHandle(file_handle, &info_pre) ||
                (info_pre.dwFileAttributes & (FILE_ATTRIBUTE_DIRECTORY | FILE_ATTRIBUTE_REPARSE_POINT)) != 0) {
            CloseHandle(file_handle);
            free(wide_path);
            return 3;
        }
        file_size_bytes = ((uint64_t)info_pre.nFileSizeHigh << 32) | (uint64_t)info_pre.nFileSizeLow;
        if (file_size_bytes > UINT64_C(1073741824)) {
            CloseHandle(file_handle);
            free(wide_path);
            return 3;
        }
        simple_dynload_sha256_init(&ctx);
        for (;;) {
            if (!ReadFile(file_handle, buf, (DWORD)sizeof(buf), &got, NULL)) {
                CloseHandle(file_handle);
                free(wide_path);
                return 3;
            }
            if (got == 0) break;
            if ((uint64_t)got > UINT64_C(1073741824) - total_read) {
                CloseHandle(file_handle);
                free(wide_path);
                return 3;
            }
            total_read += (uint64_t)got;
            simple_dynload_sha256_update(&ctx, buf, (size_t)got);
        }
        simple_dynload_sha256_final(&ctx, digest);
        if (!simple_gpu_digest_matches_expected(expected_sha256_hex, digest)) {
            CloseHandle(file_handle);
            free(wide_path);
            return 4;
        }
        wchar_t *full_path = simple_dynload_full_path_w(wide_path);
        free(wide_path);
        if (!full_path) {
            CloseHandle(file_handle);
            return 5;
        }
        simple_dynload_register_parent_dll_dir_w(full_path);
        mod = LoadLibraryExW(
            full_path, NULL,
            LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR |
            LOAD_LIBRARY_SEARCH_DEFAULT_DIRS);
        free(full_path);
        if (!mod) {
            CloseHandle(file_handle);
            return 5;
        }
        if (!GetFileInformationByHandle(file_handle, &info_post) ||
                info_pre.dwVolumeSerialNumber != info_post.dwVolumeSerialNumber ||
                info_pre.nFileIndexHigh != info_post.nFileIndexHigh ||
                info_pre.nFileIndexLow != info_post.nFileIndexLow ||
                info_pre.nFileSizeHigh != info_post.nFileSizeHigh ||
                info_pre.nFileSizeLow != info_post.nFileSizeLow) {
            FreeLibrary(mod);
            CloseHandle(file_handle);
            return 6;
        }
        CloseHandle(file_handle);
        *out_handle = (int64_t)(intptr_t)mod;
        return 0;
    }
#else
    (void)digest;
    return 1;
#endif
}

int64_t spl_dynlib_admit_exact_checked_v1(int64_t path_value,
                                          int64_t expected_hex_value,
                                          int64_t *out_handle) {
    const char *path = rt_interp_cstr(path_value);
    const char *expected = rt_interp_cstr(expected_hex_value);
    return spl_dynlib_admit_exact_v1(path, expected, out_handle);
}

#if defined(_WIN32) && defined(SIMPLE_DYNLOAD_DEFINE_EMPTY_DLLMAIN)
BOOL WINAPI DllMain(HINSTANCE hinstDLL, DWORD fdwReason, LPVOID lpvReserved) {
    (void)hinstDLL;
    (void)fdwReason;
    (void)lpvReserved;
    return TRUE;
}
#endif
#endif /* !SIMPLE_GPU_PROVIDER_REGISTRY_ONLY */
