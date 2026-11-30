// spl_metal.m — macOS Metal SFFI & GPU Provider dynamic library (libspl_metal.dylib).
//
// Provides:
//   1. The dynamic GPU provider contract required by runtime_dynload.c
//      (`rt_simple_gpu_provider_abi_version`, `rt_simple_gpu_provider_backend_bits`,
//      and all 46 `simple_metal_required[]` symbols).
//   2. WFFI-safe `spl_metal_*` entrypoints (<= 8 i64 args / out-byte buffers)
//      consumed directly via `spl_dlopen` + `spl_wffi_call_i64*` from Simple
//      without link-time `rt_metal_*` dependencies in native-build.

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#import <QuartzCore/CAMetalLayer.h>

#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef enum SplMetalKind {
    SPL_METAL_NONE = 0,
    SPL_METAL_DEVICE = 1,
    SPL_METAL_BUFFER = 2,
    SPL_METAL_SHADER = 3,
    SPL_METAL_COMPUTE_PIPELINE = 4,
    SPL_METAL_COMMAND_QUEUE = 5,
    SPL_METAL_COMMAND_BUFFER = 6,
    SPL_METAL_COMPUTE_ENCODER = 7,
    SPL_METAL_TEXTURE = 8,
    SPL_METAL_SAMPLER = 9,
    SPL_METAL_RENDER_PIPELINE = 10,
    SPL_METAL_RENDER_ENCODER = 11,
    SPL_METAL_SWAPCHAIN = 12
} SplMetalKind;

typedef struct SplMetalSlot {
    SplMetalKind kind;
    uint32_t flags;
    CFTypeRef obj;
} SplMetalSlot;

#define SPL_METAL_HANDLE_BASE 0x10000LL
#define SPL_METAL_INITIAL_CAP 256
#define SPL_METAL_FLAG_ENDED 1U

static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
static SplMetalSlot *g_slots = NULL;
static size_t g_slots_cap = 0;
static NSArray<id<MTLDevice>> *g_devices = nil;
static int g_initialized = 0;

static char g_last_error[4096] = "";
static char g_dev_name_buf[512] = "";
static char g_dev_id_buf[64] = "";

static void set_last_error_str(const char *msg) {
    if (!msg) {
        g_last_error[0] = '\0';
        return;
    }
    snprintf(g_last_error, sizeof(g_last_error), "%s", msg);
}

static void set_last_error_ns(const char *prefix, NSError *err) {
    const char *desc = err ? [[err localizedDescription] UTF8String] : "unknown error";
    if (!desc) desc = "unknown error";
    if (prefix && prefix[0]) {
        snprintf(g_last_error, sizeof(g_last_error), "%s: %s", prefix, desc);
    } else {
        snprintf(g_last_error, sizeof(g_last_error), "%s", desc);
    }
}

static int64_t ensure_devices_locked(void) {
    if (!g_initialized || g_devices == nil) {
        @autoreleasepool {
            NSMutableArray<id<MTLDevice>> *list = [NSMutableArray array];
            NSArray<id<MTLDevice>> *all = MTLCopyAllDevices();
            if (all != nil && all.count > 0) {
                [list addObjectsFromArray:all];
            } else {
                id<MTLDevice> def = MTLCreateSystemDefaultDevice();
                if (def != nil) {
                    [list addObject:def];
                }
            }
            g_devices = [list copy];
            g_initialized = 1;
        }
    }
    return (g_devices != nil && g_devices.count > 0) ? 1 : 0;
}

static int64_t alloc_slot_locked(SplMetalKind kind, id obj) {
    if (obj == nil) return 0;
    if (g_slots == NULL) {
        g_slots = (SplMetalSlot *)calloc(SPL_METAL_INITIAL_CAP, sizeof(SplMetalSlot));
        if (!g_slots) return 0;
        g_slots_cap = SPL_METAL_INITIAL_CAP;
    }
    for (size_t i = 1; i < g_slots_cap; i++) {
        if (g_slots[i].kind == SPL_METAL_NONE) {
            g_slots[i].kind = kind;
            g_slots[i].flags = 0;
            g_slots[i].obj = CFBridgingRetain(obj);
            return SPL_METAL_HANDLE_BASE + (int64_t)i;
        }
    }
    size_t old_cap = g_slots_cap;
    size_t new_cap = old_cap * 2;
    SplMetalSlot *grown = (SplMetalSlot *)realloc(g_slots, new_cap * sizeof(SplMetalSlot));
    if (!grown) return 0;
    memset(grown + old_cap, 0, (new_cap - old_cap) * sizeof(SplMetalSlot));
    g_slots = grown;
    g_slots_cap = new_cap;
    g_slots[old_cap].kind = kind;
    g_slots[old_cap].flags = 0;
    g_slots[old_cap].obj = CFBridgingRetain(obj);
    return SPL_METAL_HANDLE_BASE + (int64_t)old_cap;
}

static id lookup_slot_locked(int64_t handle, SplMetalKind expected, uint32_t *out_flags) {
    if (handle < SPL_METAL_HANDLE_BASE || g_slots == NULL) return nil;
    size_t idx = (size_t)(handle - SPL_METAL_HANDLE_BASE);
    if (idx == 0 || idx >= g_slots_cap) return nil;
    if (g_slots[idx].kind != expected || g_slots[idx].obj == NULL) return nil;
    if (out_flags) *out_flags = g_slots[idx].flags;
    return (__bridge id)g_slots[idx].obj;
}

static int64_t free_slot_locked(int64_t handle, SplMetalKind expected) {
    if (handle < SPL_METAL_HANDLE_BASE || g_slots == NULL) return 0;
    size_t idx = (size_t)(handle - SPL_METAL_HANDLE_BASE);
    if (idx == 0 || idx >= g_slots_cap) return 0;
    if (g_slots[idx].kind != expected) return 0;
    CFTypeRef ref = g_slots[idx].obj;
    g_slots[idx].kind = SPL_METAL_NONE;
    g_slots[idx].flags = 0;
    g_slots[idx].obj = NULL;
    if (ref != NULL) {
        CFRelease(ref);
    }
    return 1;
}

static id<MTLDevice> resolve_device_locked(int64_t device_or_id) {
    ensure_devices_locked();
    if (device_or_id >= SPL_METAL_HANDLE_BASE) {
        return (id<MTLDevice>)lookup_slot_locked(device_or_id, SPL_METAL_DEVICE, NULL);
    }
    if (g_devices != nil && device_or_id >= 0 && (NSUInteger)device_or_id < g_devices.count) {
        return g_devices[(NSUInteger)device_or_id];
    }
    return nil;
}

static int64_t copy_str_into_buf(const char *src, uint8_t *buf, int64_t cap, int64_t *out_len) {
    size_t len = src ? strlen(src) : 0;
    if (out_len) *out_len = (int64_t)len;
    if (cap <= 0 || buf == NULL) {
        return 0;
    }
    size_t to_copy = len;
    if ((int64_t)to_copy > cap) {
        to_copy = (size_t)cap;
    }
    if (to_copy > 0 && src != NULL) {
        memcpy(buf, src, to_copy);
    }
    return 1;
}

// ============================================================================
// Provider Metadata (runtime_dynload.c)
// ============================================================================

int64_t rt_simple_gpu_provider_abi_version(void) { return 1; }
int64_t rt_simple_gpu_provider_backend_bits(void) { return 4; }

// ============================================================================
// Lifecycle & Device Discovery
// ============================================================================

int64_t rt_metal_init(void) {
    pthread_mutex_lock(&g_lock);
    set_last_error_str("");
    int64_t ok = ensure_devices_locked();
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t rt_metal_is_available(void) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = ensure_devices_locked();
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t rt_metal_device_count(void) {
    pthread_mutex_lock(&g_lock);
    ensure_devices_locked();
    int64_t count = g_devices ? (int64_t)g_devices.count : 0;
    pthread_mutex_unlock(&g_lock);
    return count;
}

int64_t rt_metal_device_name(int64_t device) {
    pthread_mutex_lock(&g_lock);
    @autoreleasepool {
        id<MTLDevice> dev = resolve_device_locked(device);
        const char *utf8 = dev ? [[dev name] UTF8String] : "unavailable";
        if (!utf8) utf8 = "Metal Device";
        snprintf(g_dev_name_buf, sizeof(g_dev_name_buf), "%s", utf8);
    }
    pthread_mutex_unlock(&g_lock);
    return (int64_t)(uintptr_t)g_dev_name_buf;
}

int64_t spl_metal_device_name_into(int64_t device, uint8_t *buf, int64_t cap, int64_t *out_len) {
    char local[512];
    local[0] = '\0';
    pthread_mutex_lock(&g_lock);
    @autoreleasepool {
        id<MTLDevice> dev = resolve_device_locked(device);
        const char *utf8 = dev ? [[dev name] UTF8String] : "";
        if (utf8) snprintf(local, sizeof(local), "%s", utf8);
    }
    pthread_mutex_unlock(&g_lock);
    return copy_str_into_buf(local, buf, cap, out_len);
}

int64_t rt_metal_device_memory(int64_t device) {
    pthread_mutex_lock(&g_lock);
    int64_t mem = 0;
    @autoreleasepool {
        id<MTLDevice> dev = resolve_device_locked(device);
        if (dev != nil) {
            uint64_t wset = [dev recommendedMaxWorkingSetSize];
            mem = (wset > (uint64_t)INT64_MAX) ? INT64_MAX : (int64_t)wset;
        }
    }
    pthread_mutex_unlock(&g_lock);
    return mem;
}

int64_t rt_metal_create_device(int64_t device_id) {
    pthread_mutex_lock(&g_lock);
    int64_t handle = 0;
    @autoreleasepool {
        ensure_devices_locked();
        if (g_devices != nil && device_id >= 0 && (NSUInteger)device_id < g_devices.count) {
            id<MTLDevice> dev = g_devices[(NSUInteger)device_id];
            handle = alloc_slot_locked(SPL_METAL_DEVICE, dev);
        } else {
            set_last_error_str("rt_metal_create_device: invalid device index");
        }
    }
    pthread_mutex_unlock(&g_lock);
    return handle;
}

int64_t rt_metal_destroy_device(int64_t device_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(device_handle, SPL_METAL_DEVICE);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t rt_metal_device_identity(int64_t device) {
    pthread_mutex_lock(&g_lock);
    @autoreleasepool {
        id<MTLDevice> dev = resolve_device_locked(device);
        if (dev != nil) {
            uint64_t reg = [dev registryID];
            snprintf(g_dev_id_buf, sizeof(g_dev_id_buf), "%llu", (unsigned long long)reg);
        } else {
            snprintf(g_dev_id_buf, sizeof(g_dev_id_buf), "0");
        }
    }
    pthread_mutex_unlock(&g_lock);
    return (int64_t)(uintptr_t)g_dev_id_buf;
}

int64_t spl_metal_device_identity_into(int64_t device, uint8_t *buf, int64_t cap, int64_t *out_len) {
    char local[64];
    local[0] = '\0';
    pthread_mutex_lock(&g_lock);
    @autoreleasepool {
        id<MTLDevice> dev = resolve_device_locked(device);
        if (dev != nil) {
            uint64_t reg = [dev registryID];
            snprintf(local, sizeof(local), "%llu", (unsigned long long)reg);
        }
    }
    pthread_mutex_unlock(&g_lock);
    return copy_str_into_buf(local, buf, cap, out_len);
}

int64_t rt_metal_device_supports_metal3(int64_t device) {
    pthread_mutex_lock(&g_lock);
    int64_t supported = 0;
    @autoreleasepool {
        id<MTLDevice> dev = resolve_device_locked(device);
        if (dev != nil) {
            if (@available(macOS 13.0, *)) {
                supported = [dev supportsFamily:MTLGPUFamilyMetal3] ? 1 : 0;
            }
        }
    }
    pthread_mutex_unlock(&g_lock);
    return supported;
}

// ============================================================================
// Buffer Management
// ============================================================================

int64_t rt_metal_alloc_buffer(int64_t device_handle, int64_t size) {
    if (size <= 0) {
        pthread_mutex_lock(&g_lock);
        set_last_error_str("rt_metal_alloc_buffer: size must be positive");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil) {
        pthread_mutex_lock(&g_lock);
        set_last_error_str("rt_metal_alloc_buffer: invalid device handle");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    int64_t handle = 0;
    @autoreleasepool {
        id<MTLBuffer> buf = [dev newBufferWithLength:(NSUInteger)size options:MTLResourceStorageModeShared];
        if (buf == nil) {
            pthread_mutex_lock(&g_lock);
            set_last_error_str("rt_metal_alloc_buffer: Metal allocation returned nil");
            pthread_mutex_unlock(&g_lock);
            return 0;
        }
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_BUFFER, buf);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t rt_metal_free_buffer(int64_t buf_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(buf_handle, SPL_METAL_BUFFER);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t rt_metal_buffer_upload_raw(int64_t buf_handle, int64_t data_ptr, int64_t size) {
    if (size < 0 || (size > 0 && data_ptr == 0)) return 0;
    if (size == 0) return 1;
    pthread_mutex_lock(&g_lock);
    id<MTLBuffer> buf = (id<MTLBuffer>)lookup_slot_locked(buf_handle, SPL_METAL_BUFFER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (buf == nil || (NSUInteger)size > [buf length]) {
        pthread_mutex_lock(&g_lock);
        set_last_error_str("rt_metal_buffer_upload_raw: invalid buffer or size");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    void *contents = [buf contents];
    if (!contents) return 0;
    memcpy(contents, (const void *)(uintptr_t)data_ptr, (size_t)size);
    return 1;
}

int64_t rt_metal_buffer_download_raw(int64_t data_ptr, int64_t buf_handle, int64_t size) {
    if (size < 0 || (size > 0 && data_ptr == 0)) return 0;
    if (size == 0) return 1;
    pthread_mutex_lock(&g_lock);
    id<MTLBuffer> buf = (id<MTLBuffer>)lookup_slot_locked(buf_handle, SPL_METAL_BUFFER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (buf == nil || (NSUInteger)size > [buf length]) {
        pthread_mutex_lock(&g_lock);
        set_last_error_str("rt_metal_buffer_download_raw: invalid buffer or size");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    const void *contents = [buf contents];
    if (!contents) return 0;
    memcpy((void *)(uintptr_t)data_ptr, contents, (size_t)size);
    return 1;
}

// Into-bytes variant for Simple [u8] buffer download via spl_wffi_call_i64_into_bytes
int64_t spl_metal_buffer_download_into(int64_t buf_handle, uint8_t *buf, int64_t cap, int64_t *out_len) {
    if (out_len) *out_len = 0;
    if (cap <= 0 || buf == NULL) return 0;
    int64_t ok = rt_metal_buffer_download_raw((int64_t)(uintptr_t)buf, buf_handle, cap);
    if (ok && out_len) *out_len = cap;
    return ok;
}

// ============================================================================
// Shaders & Pipelines
// ============================================================================

int64_t rt_metal_compile_shader_raw(int64_t device_handle, int64_t src_ptr, int64_t src_len) {
    if (src_ptr == 0 || src_len <= 0) {
        pthread_mutex_lock(&g_lock);
        set_last_error_str("rt_metal_compile_shader_raw: empty shader source");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil) {
        pthread_mutex_lock(&g_lock);
        set_last_error_str("rt_metal_compile_shader_raw: invalid device handle");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    int64_t handle = 0;
    @autoreleasepool {
        NSString *src = [[NSString alloc] initWithBytes:(const void *)(uintptr_t)src_ptr
                                                 length:(NSUInteger)src_len
                                               encoding:NSUTF8StringEncoding];
        if (src == nil) {
            pthread_mutex_lock(&g_lock);
            set_last_error_str("rt_metal_compile_shader_raw: invalid UTF-8 source");
            pthread_mutex_unlock(&g_lock);
            return 0;
        }
        MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
        NSError *err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:opts error:&err];
        if (lib == nil) {
            pthread_mutex_lock(&g_lock);
            set_last_error_ns("rt_metal_compile_shader_raw", err);
            pthread_mutex_unlock(&g_lock);
            return 0;
        }
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_SHADER, lib);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t rt_metal_load_library_raw(int64_t device_handle, int64_t data_ptr, int64_t data_len) {
    if (data_ptr == 0 || data_len <= 0) {
        pthread_mutex_lock(&g_lock);
        set_last_error_str("rt_metal_load_library_raw: empty library bytes");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil) return 0;
    int64_t handle = 0;
    @autoreleasepool {
        dispatch_data_t dd = dispatch_data_create((const void *)(uintptr_t)data_ptr,
                                                  (size_t)data_len,
                                                  dispatch_get_global_queue(QOS_CLASS_DEFAULT, 0),
                                                  DISPATCH_DATA_DESTRUCTOR_DEFAULT);
        NSError *err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithData:dd error:&err];
        if (lib == nil) {
            pthread_mutex_lock(&g_lock);
            set_last_error_ns("rt_metal_load_library_raw", err);
            pthread_mutex_unlock(&g_lock);
            return 0;
        }
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_SHADER, lib);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t spl_metal_load_library_file_raw(int64_t device_handle, int64_t path_ptr, int64_t path_len) {
    if (path_ptr == 0 || path_len <= 0) return 0;
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil) return 0;
    int64_t handle = 0;
    @autoreleasepool {
        NSString *path = [[NSString alloc] initWithBytes:(const void *)(uintptr_t)path_ptr
                                                  length:(NSUInteger)path_len
                                                encoding:NSUTF8StringEncoding];
        if (path == nil) return 0;
        NSURL *url = [NSURL fileURLWithPath:path];
        NSError *err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithURL:url error:&err];
        if (lib == nil) {
            pthread_mutex_lock(&g_lock);
            set_last_error_ns("spl_metal_load_library_file_raw", err);
            pthread_mutex_unlock(&g_lock);
            return 0;
        }
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_SHADER, lib);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t rt_metal_destroy_shader(int64_t shader_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(shader_handle, SPL_METAL_SHADER);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t rt_metal_create_compute_pipeline_raw(int64_t device_handle, int64_t shader_handle,
                                             int64_t entry_ptr, int64_t entry_len) {
    if (entry_ptr == 0 || entry_len <= 0) {
        pthread_mutex_lock(&g_lock);
        set_last_error_str("rt_metal_create_compute_pipeline_raw: empty entry name");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    id<MTLLibrary> lib = (id<MTLLibrary>)lookup_slot_locked(shader_handle, SPL_METAL_SHADER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil || lib == nil) {
        pthread_mutex_lock(&g_lock);
        set_last_error_str("rt_metal_create_compute_pipeline_raw: invalid device or shader handle");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    int64_t handle = 0;
    @autoreleasepool {
        NSString *entry = [[NSString alloc] initWithBytes:(const void *)(uintptr_t)entry_ptr
                                                   length:(NSUInteger)entry_len
                                                 encoding:NSUTF8StringEncoding];
        if (entry == nil) return 0;
        id<MTLFunction> fn = [lib newFunctionWithName:entry];
        if (fn == nil) {
            pthread_mutex_lock(&g_lock);
            snprintf(g_last_error, sizeof(g_last_error),
                     "rt_metal_create_compute_pipeline_raw: function '%s' not found",
                     [entry UTF8String] ? [entry UTF8String] : "");
            pthread_mutex_unlock(&g_lock);
            return 0;
        }
        NSError *err = nil;
        id<MTLComputePipelineState> pipe = [dev newComputePipelineStateWithFunction:fn error:&err];
        if (pipe == nil) {
            pthread_mutex_lock(&g_lock);
            set_last_error_ns("rt_metal_create_compute_pipeline_raw", err);
            pthread_mutex_unlock(&g_lock);
            return 0;
        }
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_COMPUTE_PIPELINE, pipe);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t rt_metal_destroy_pipeline(int64_t pipe_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(pipe_handle, SPL_METAL_COMPUTE_PIPELINE);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

// ============================================================================
// Command Queue, Command Buffers, Compute Encoders & Dispatch
// ============================================================================

int64_t rt_metal_create_command_queue(int64_t device_handle) {
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil) return 0;
    int64_t handle = 0;
    @autoreleasepool {
        id<MTLCommandQueue> q = [dev newCommandQueue];
        if (q == nil) return 0;
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_COMMAND_QUEUE, q);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t rt_metal_destroy_command_queue(int64_t q_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(q_handle, SPL_METAL_COMMAND_QUEUE);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t rt_metal_create_command_buffer(int64_t q_handle) {
    pthread_mutex_lock(&g_lock);
    id<MTLCommandQueue> q = (id<MTLCommandQueue>)lookup_slot_locked(q_handle, SPL_METAL_COMMAND_QUEUE, NULL);
    pthread_mutex_unlock(&g_lock);
    if (q == nil) return 0;
    int64_t handle = 0;
    @autoreleasepool {
        id<MTLCommandBuffer> cmd = [q commandBuffer];
        if (cmd == nil) return 0;
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_COMMAND_BUFFER, cmd);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t rt_metal_destroy_command_buffer(int64_t cmd_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(cmd_handle, SPL_METAL_COMMAND_BUFFER);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t rt_metal_commit_command_buffer(int64_t cmd_handle) {
    pthread_mutex_lock(&g_lock);
    id<MTLCommandBuffer> cmd = (id<MTLCommandBuffer>)lookup_slot_locked(cmd_handle, SPL_METAL_COMMAND_BUFFER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (cmd == nil) return 0;
    @autoreleasepool {
        [cmd commit];
    }
    return 1;
}

int64_t rt_metal_wait_completed(int64_t cmd_handle) {
    pthread_mutex_lock(&g_lock);
    id<MTLCommandBuffer> cmd = (id<MTLCommandBuffer>)lookup_slot_locked(cmd_handle, SPL_METAL_COMMAND_BUFFER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (cmd == nil) return 0;
    int64_t ok = 0;
    @autoreleasepool {
        [cmd waitUntilCompleted];
        if ([cmd status] == MTLCommandBufferStatusCompleted) {
            ok = 1;
        } else {
            NSError *err = [cmd error];
            pthread_mutex_lock(&g_lock);
            set_last_error_ns("rt_metal_wait_completed", err);
            pthread_mutex_unlock(&g_lock);
        }
    }
    return ok;
}

int64_t rt_metal_create_compute_encoder(int64_t cmd_handle) {
    pthread_mutex_lock(&g_lock);
    id<MTLCommandBuffer> cmd = (id<MTLCommandBuffer>)lookup_slot_locked(cmd_handle, SPL_METAL_COMMAND_BUFFER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (cmd == nil) return 0;
    int64_t handle = 0;
    @autoreleasepool {
        id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
        if (enc == nil) return 0;
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_COMPUTE_ENCODER, enc);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t rt_metal_end_compute_encoder(int64_t enc_handle) {
    pthread_mutex_lock(&g_lock);
    uint32_t flags = 0;
    id<MTLComputeCommandEncoder> enc = (id<MTLComputeCommandEncoder>)lookup_slot_locked(enc_handle, SPL_METAL_COMPUTE_ENCODER, &flags);
    if (enc == nil || (flags & SPL_METAL_FLAG_ENDED)) {
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    size_t idx = (size_t)(enc_handle - SPL_METAL_HANDLE_BASE);
    g_slots[idx].flags |= SPL_METAL_FLAG_ENDED;
    pthread_mutex_unlock(&g_lock);
    @autoreleasepool {
        [enc endEncoding];
    }
    return 1;
}

int64_t rt_metal_destroy_compute_encoder(int64_t enc_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(enc_handle, SPL_METAL_COMPUTE_ENCODER);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t rt_metal_set_buffer(int64_t enc_handle, int64_t buf_handle, int64_t offset, int64_t index) {
    if (offset < 0 || index < 0) return 0;
    pthread_mutex_lock(&g_lock);
    uint32_t flags = 0;
    id<MTLComputeCommandEncoder> enc = (id<MTLComputeCommandEncoder>)lookup_slot_locked(enc_handle, SPL_METAL_COMPUTE_ENCODER, &flags);
    id<MTLBuffer> buf = (id<MTLBuffer>)lookup_slot_locked(buf_handle, SPL_METAL_BUFFER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (enc == nil || (flags & SPL_METAL_FLAG_ENDED) || buf == nil) return 0;
    @autoreleasepool {
        [enc setBuffer:buf offset:(NSUInteger)offset atIndex:(NSUInteger)index];
    }
    return 1;
}

int64_t rt_metal_set_bytes_raw(int64_t enc_handle, int64_t data_ptr, int64_t length, int64_t index) {
    if (length < 0 || length > 4096 || index < 0 || (length > 0 && data_ptr == 0)) return 0;
    if (length == 0) return 1;
    pthread_mutex_lock(&g_lock);
    uint32_t flags = 0;
    id<MTLComputeCommandEncoder> enc = (id<MTLComputeCommandEncoder>)lookup_slot_locked(enc_handle, SPL_METAL_COMPUTE_ENCODER, &flags);
    pthread_mutex_unlock(&g_lock);
    if (enc == nil || (flags & SPL_METAL_FLAG_ENDED)) return 0;
    @autoreleasepool {
        [enc setBytes:(const void *)(uintptr_t)data_ptr length:(NSUInteger)length atIndex:(NSUInteger)index];
    }
    return 1;
}

static bool validate_threadgroup_size(const char *fn_name,
                                      id<MTLComputePipelineState> pipe,
                                      int64_t bx, int64_t by, int64_t bz) {
    NSUInteger max_tg = [pipe maxTotalThreadsPerThreadgroup];
    NSUInteger ubx = (NSUInteger)bx;
    NSUInteger uby = (NSUInteger)by;
    NSUInteger ubz = (NSUInteger)bz;
    if (bx <= 0 || by <= 0 || bz <= 0 ||
        ubx > max_tg || uby > max_tg || ubz > max_tg ||
        (ubx * uby) > max_tg || (ubx * uby * ubz) > max_tg) {
        pthread_mutex_lock(&g_lock);
        snprintf(g_last_error, sizeof(g_last_error),
                 "%s: threadsPerThreadgroup (%lldx%lldx%lld) invalid or exceeds pipeline max (%lu)",
                 fn_name, (long long)bx, (long long)by, (long long)bz,
                 (unsigned long)max_tg);
        pthread_mutex_unlock(&g_lock);
        return false;
    }
    return true;
}

int64_t rt_metal_dispatch_compute(int64_t enc_handle, int64_t pipe_handle,
                                  int64_t gx, int64_t gy, int64_t gz,
                                  int64_t bx, int64_t by, int64_t bz) {
    if (gx <= 0 || gy <= 0 || gz <= 0 || bx <= 0 || by <= 0 || bz <= 0) {
        pthread_mutex_lock(&g_lock);
        set_last_error_str("rt_metal_dispatch_compute: grid/block dimensions must be positive");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    pthread_mutex_lock(&g_lock);
    uint32_t flags = 0;
    id<MTLComputeCommandEncoder> enc = (id<MTLComputeCommandEncoder>)lookup_slot_locked(enc_handle, SPL_METAL_COMPUTE_ENCODER, &flags);
    id<MTLComputePipelineState> pipe = (id<MTLComputePipelineState>)lookup_slot_locked(pipe_handle, SPL_METAL_COMPUTE_PIPELINE, NULL);
    pthread_mutex_unlock(&g_lock);
    if (enc == nil || (flags & SPL_METAL_FLAG_ENDED) || pipe == nil) {
        pthread_mutex_lock(&g_lock);
        set_last_error_str("rt_metal_dispatch_compute: invalid encoder or pipeline");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    if (!validate_threadgroup_size("rt_metal_dispatch_compute", pipe, bx, by, bz)) {
        return 0;
    }
    @autoreleasepool {
        [enc setComputePipelineState:pipe];
        [enc dispatchThreadgroups:MTLSizeMake((NSUInteger)gx, (NSUInteger)gy, (NSUInteger)gz)
            threadsPerThreadgroup:MTLSizeMake((NSUInteger)bx, (NSUInteger)by, (NSUInteger)bz)];
    }
    return 1;
}

int64_t rt_metal_get_last_error(void) {
    pthread_mutex_lock(&g_lock);
    int64_t ptr = (int64_t)(uintptr_t)g_last_error;
    pthread_mutex_unlock(&g_lock);
    return ptr;
}

int64_t spl_metal_get_last_error_into(uint8_t *buf, int64_t cap, int64_t *out_len) {
    char local[4096];
    pthread_mutex_lock(&g_lock);
    snprintf(local, sizeof(local), "%s", g_last_error);
    pthread_mutex_unlock(&g_lock);
    return copy_str_into_buf(local, buf, cap, out_len);
}

// ============================================================================
// One-Shot Blit & Compute Frame Entrypoints
// ============================================================================

int64_t rt_metal_run_blit_frame(int64_t queue_handle, int64_t pipe_handle,
                                  int64_t buf0, int64_t buf1, int64_t buf2,
                                  int64_t params_ptr, int64_t params_size,
                                  int64_t gx, int64_t gy, int64_t gz,
                                  int64_t bx, int64_t by, int64_t bz) {
    if (gx <= 0 || gy <= 0 || gz <= 0 || bx <= 0 || by <= 0 || bz <= 0) return 0;
    pthread_mutex_lock(&g_lock);
    id<MTLCommandQueue> q = (id<MTLCommandQueue>)lookup_slot_locked(queue_handle, SPL_METAL_COMMAND_QUEUE, NULL);
    id<MTLComputePipelineState> pipe = (id<MTLComputePipelineState>)lookup_slot_locked(pipe_handle, SPL_METAL_COMPUTE_PIPELINE, NULL);
    id<MTLBuffer> b0 = (id<MTLBuffer>)lookup_slot_locked(buf0, SPL_METAL_BUFFER, NULL);
    id<MTLBuffer> b1 = (id<MTLBuffer>)lookup_slot_locked(buf1, SPL_METAL_BUFFER, NULL);
    id<MTLBuffer> b2 = (id<MTLBuffer>)lookup_slot_locked(buf2, SPL_METAL_BUFFER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (q == nil || pipe == nil || b0 == nil || b1 == nil || b2 == nil) return 0;
    if (params_size < 0 || params_size > 4096 || (params_size > 0 && params_ptr == 0)) {
        pthread_mutex_lock(&g_lock);
        set_last_error_str("rt_metal_run_blit_frame: invalid params buffer or size");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    if (!validate_threadgroup_size("rt_metal_run_blit_frame", pipe, bx, by, bz)) {
        return 0;
    }
    int64_t ok = 0;
    @autoreleasepool {
        id<MTLCommandBuffer> cmd = [q commandBuffer];
        id<MTLComputeCommandEncoder> enc = cmd ? [cmd computeCommandEncoder] : nil;
        if (enc != nil) {
            [enc setComputePipelineState:pipe];
            [enc setBuffer:b0 offset:0 atIndex:0];
            [enc setBuffer:b1 offset:0 atIndex:1];
            [enc setBuffer:b2 offset:0 atIndex:2];
            if (params_size > 0) {
                [enc setBytes:(const void *)(uintptr_t)params_ptr length:(NSUInteger)params_size atIndex:3];
            }
            [enc dispatchThreadgroups:MTLSizeMake((NSUInteger)gx, (NSUInteger)gy, (NSUInteger)gz)
                threadsPerThreadgroup:MTLSizeMake((NSUInteger)bx, (NSUInteger)by, (NSUInteger)bz)];
            [enc endEncoding];
            [cmd commit];
            [cmd waitUntilCompleted];
            if ([cmd status] == MTLCommandBufferStatusCompleted) {
                ok = 1;
            } else {
                pthread_mutex_lock(&g_lock);
                set_last_error_ns("rt_metal_run_blit_frame", [cmd error]);
                pthread_mutex_unlock(&g_lock);
            }
        }
    }
    return ok;
}

int64_t rt_metal_run_compute_frame(int64_t queue_handle, int64_t pipe_handle,
                                     int64_t buf0, int64_t buf1,
                                     int64_t params_ptr, int64_t params_size,
                                     int64_t gx, int64_t gy, int64_t gz,
                                     int64_t bx, int64_t by, int64_t bz) {
    if (gx <= 0 || gy <= 0 || gz <= 0 || bx <= 0 || by <= 0 || bz <= 0) return 0;
    pthread_mutex_lock(&g_lock);
    id<MTLCommandQueue> q = (id<MTLCommandQueue>)lookup_slot_locked(queue_handle, SPL_METAL_COMMAND_QUEUE, NULL);
    id<MTLComputePipelineState> pipe = (id<MTLComputePipelineState>)lookup_slot_locked(pipe_handle, SPL_METAL_COMPUTE_PIPELINE, NULL);
    id<MTLBuffer> b0 = (id<MTLBuffer>)lookup_slot_locked(buf0, SPL_METAL_BUFFER, NULL);
    id<MTLBuffer> b1 = (id<MTLBuffer>)lookup_slot_locked(buf1, SPL_METAL_BUFFER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (q == nil || pipe == nil || b0 == nil || b1 == nil) return 0;
    if (params_size < 0 || params_size > 4096 || (params_size > 0 && params_ptr == 0)) {
        pthread_mutex_lock(&g_lock);
        set_last_error_str("rt_metal_run_compute_frame: invalid params buffer or size");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    if (!validate_threadgroup_size("rt_metal_run_compute_frame", pipe, bx, by, bz)) {
        return 0;
    }
    int64_t ok = 0;
    @autoreleasepool {
        id<MTLCommandBuffer> cmd = [q commandBuffer];
        id<MTLComputeCommandEncoder> enc = cmd ? [cmd computeCommandEncoder] : nil;
        if (enc != nil) {
            [enc setComputePipelineState:pipe];
            [enc setBuffer:b0 offset:0 atIndex:0];
            [enc setBuffer:b1 offset:0 atIndex:1];
            if (params_size > 0) {
                [enc setBytes:(const void *)(uintptr_t)params_ptr length:(NSUInteger)params_size atIndex:2];
            }
            [enc dispatchThreadgroups:MTLSizeMake((NSUInteger)gx, (NSUInteger)gy, (NSUInteger)gz)
                threadsPerThreadgroup:MTLSizeMake((NSUInteger)bx, (NSUInteger)by, (NSUInteger)bz)];
            [enc endEncoding];
            [cmd commit];
            [cmd waitUntilCompleted];
            if ([cmd status] == MTLCommandBufferStatusCompleted) {
                ok = 1;
            } else {
                pthread_mutex_lock(&g_lock);
                set_last_error_ns("rt_metal_run_compute_frame", [cmd error]);
                pthread_mutex_unlock(&g_lock);
            }
        }
    }
    return ok;
}

int64_t spl_metal_run_compute_frame_packed(int64_t queue_handle, int64_t pipe_handle,
                                           int64_t buf0, int64_t buf1,
                                           int64_t params_ptr, int64_t params_size,
                                           int64_t dims_ptr) {
    if (dims_ptr == 0) return 0;
    const int64_t *dims = (const int64_t *)(uintptr_t)dims_ptr;
    return rt_metal_run_compute_frame(queue_handle, pipe_handle, buf0, buf1,
                                      params_ptr, params_size,
                                      dims[0], dims[1], dims[2],
                                      dims[3], dims[4], dims[5]);
}

// ============================================================================
// Textures, Samplers & Render Pass ABI (provider completeness)
// ============================================================================

static MTLPixelFormat map_pixel_format(int64_t fmt) {
    switch (fmt) {
        case 1: return MTLPixelFormatRGBA8Unorm;
        case 2: return MTLPixelFormatBGRA8Unorm;
        case 3: return MTLPixelFormatR32Float;
        case 4: return MTLPixelFormatRGBA32Float;
        default: return MTLPixelFormatRGBA8Unorm;
    }
}

int64_t rt_metal_create_texture(int64_t device_handle, int64_t width, int64_t height, int64_t format) {
    if (width <= 0 || height <= 0) return 0;
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil) return 0;
    int64_t handle = 0;
    @autoreleasepool {
        MTLTextureDescriptor *desc = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:map_pixel_format(format)
                                                                                        width:(NSUInteger)width
                                                                                       height:(NSUInteger)height
                                                                                    mipmapped:NO];
        desc.usage = MTLTextureUsageShaderRead | MTLTextureUsageShaderWrite | MTLTextureUsageRenderTarget;
        desc.storageMode = MTLStorageModeShared;
        id<MTLTexture> tex = [dev newTextureWithDescriptor:desc];
        if (tex == nil) return 0;
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_TEXTURE, tex);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t rt_metal_free_texture(int64_t tex_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(tex_handle, SPL_METAL_TEXTURE);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t rt_metal_create_sampler(int64_t device_handle) {
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil) return 0;
    int64_t handle = 0;
    @autoreleasepool {
        MTLSamplerDescriptor *desc = [[MTLSamplerDescriptor alloc] init];
        desc.minFilter = MTLSamplerMinMagFilterLinear;
        desc.magFilter = MTLSamplerMinMagFilterLinear;
        id<MTLSamplerState> smp = [dev newSamplerStateWithDescriptor:desc];
        if (smp == nil) return 0;
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_SAMPLER, smp);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t rt_metal_destroy_sampler(int64_t sampler_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(sampler_handle, SPL_METAL_SAMPLER);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t rt_metal_create_render_pipeline(int64_t device_handle, int64_t vs_fn, int64_t fs_fn, int64_t pixel_fmt) {
    (void)device_handle; (void)vs_fn; (void)fs_fn; (void)pixel_fmt;
    pthread_mutex_lock(&g_lock);
    set_last_error_str("rt_metal_create_render_pipeline: render function handles not supported in compute-offscreen provider");
    pthread_mutex_unlock(&g_lock);
    return 0;
}

int64_t rt_metal_destroy_render_pipeline(int64_t pipe_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(pipe_handle, SPL_METAL_RENDER_PIPELINE);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t rt_metal_begin_render_pass(int64_t cmd_handle, int64_t tex_handle, int64_t clear_rgba) {
    (void)clear_rgba;
    pthread_mutex_lock(&g_lock);
    id<MTLCommandBuffer> cmd = (id<MTLCommandBuffer>)lookup_slot_locked(cmd_handle, SPL_METAL_COMMAND_BUFFER, NULL);
    id<MTLTexture> tex = (id<MTLTexture>)lookup_slot_locked(tex_handle, SPL_METAL_TEXTURE, NULL);
    pthread_mutex_unlock(&g_lock);
    if (cmd == nil || tex == nil) return 0;
    int64_t handle = 0;
    @autoreleasepool {
        MTLRenderPassDescriptor *rp = [MTLRenderPassDescriptor renderPassDescriptor];
        rp.colorAttachments[0].texture = tex;
        rp.colorAttachments[0].loadAction = MTLLoadActionClear;
        rp.colorAttachments[0].storeAction = MTLStoreActionStore;
        id<MTLRenderCommandEncoder> enc = [cmd renderCommandEncoderWithDescriptor:rp];
        if (enc == nil) return 0;
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_RENDER_ENCODER, enc);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t rt_metal_end_render_pass(int64_t enc_handle) {
    pthread_mutex_lock(&g_lock);
    id<MTLRenderCommandEncoder> enc = (id<MTLRenderCommandEncoder>)lookup_slot_locked(enc_handle, SPL_METAL_RENDER_ENCODER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (enc == nil) return 0;
    @autoreleasepool {
        [enc endEncoding];
    }
    pthread_mutex_lock(&g_lock);
    free_slot_locked(enc_handle, SPL_METAL_RENDER_ENCODER);
    pthread_mutex_unlock(&g_lock);
    return 1;
}

int64_t rt_metal_draw_indexed(int64_t enc_handle, int64_t idx_buf, int64_t idx_count) {
    pthread_mutex_lock(&g_lock);
    id<MTLRenderCommandEncoder> enc = (id<MTLRenderCommandEncoder>)lookup_slot_locked(enc_handle, SPL_METAL_RENDER_ENCODER, NULL);
    id<MTLBuffer> buf = (id<MTLBuffer>)lookup_slot_locked(idx_buf, SPL_METAL_BUFFER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (enc == nil || buf == nil || idx_count <= 0) return 0;
    @autoreleasepool {
        [enc drawIndexedPrimitives:MTLPrimitiveTypeTriangle
                        indexCount:(NSUInteger)idx_count
                         indexType:MTLIndexTypeUInt32
                       indexBuffer:buf
                 indexBufferOffset:0];
    }
    return 1;
}

int64_t rt_metal_draw_primitives(int64_t enc_handle, int64_t vert_count, int64_t first_vert) {
    pthread_mutex_lock(&g_lock);
    id<MTLRenderCommandEncoder> enc = (id<MTLRenderCommandEncoder>)lookup_slot_locked(enc_handle, SPL_METAL_RENDER_ENCODER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (enc == nil || vert_count <= 0 || first_vert < 0) return 0;
    @autoreleasepool {
        [enc drawPrimitives:MTLPrimitiveTypeTriangle
                vertexStart:(NSUInteger)first_vert
                vertexCount:(NSUInteger)vert_count];
    }
    return 1;
}

int64_t rt_metal_set_viewport(int64_t enc_handle, double x, double y, double w, double h) {
    pthread_mutex_lock(&g_lock);
    id<MTLRenderCommandEncoder> enc = (id<MTLRenderCommandEncoder>)lookup_slot_locked(enc_handle, SPL_METAL_RENDER_ENCODER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (enc == nil || w <= 0.0 || h <= 0.0) return 0;
    @autoreleasepool {
        MTLViewport vp = { x, y, w, h, 0.0, 1.0 };
        [enc setViewport:vp];
    }
    return 1;
}

int64_t rt_metal_set_scissor(int64_t enc_handle, int64_t x, int64_t y, int64_t w, int64_t h) {
    pthread_mutex_lock(&g_lock);
    id<MTLRenderCommandEncoder> enc = (id<MTLRenderCommandEncoder>)lookup_slot_locked(enc_handle, SPL_METAL_RENDER_ENCODER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (enc == nil || x < 0 || y < 0 || w <= 0 || h <= 0) return 0;
    @autoreleasepool {
        MTLScissorRect sc = { (NSUInteger)x, (NSUInteger)y, (NSUInteger)w, (NSUInteger)h };
        [enc setScissorRect:sc];
    }
    return 1;
}

int64_t rt_metal_create_swapchain(int64_t device_handle, int64_t window, int64_t w, int64_t h) {
    (void)device_handle; (void)window; (void)w; (void)h;
    return 0;
}

int64_t rt_metal_destroy_swapchain(int64_t sc_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(sc_handle, SPL_METAL_SWAPCHAIN);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t rt_metal_present(int64_t sc_handle) {
    (void)sc_handle;
    return 0;
}
