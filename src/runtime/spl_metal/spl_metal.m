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
#include <TargetConditionals.h>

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
    SPL_METAL_SWAPCHAIN = 12,
    SPL_METAL_SHARED_EVENT = 13,
    SPL_METAL_COUNTER_BUFFER = 14,
    SPL_METAL_ARG_LAYOUT = 15,
    SPL_METAL_ARG_BUFFER = 16
} SplMetalKind;

typedef struct SplMetalSlot {
    SplMetalKind kind;
    uint32_t flags;
    CFTypeRef obj;
    uint64_t aux0;
    uint64_t aux1;
} SplMetalSlot;

#define SPL_METAL_HANDLE_BASE 0x10000LL
#define SPL_METAL_INITIAL_CAP 256
#define SPL_METAL_FLAG_ENDED 1U
#define SPL_METAL_PHASE_SUBMITTED    (1U << 1)
#define SPL_METAL_PHASE_GPU_FINISHED (1U << 2)
#define SPL_METAL_PHASE_COMPLETE     (1U << 3)
#define SPL_METAL_PHASE_RETIRED      (1U << 4)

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
#if !TARGET_OS_IPHONE
            NSArray<id<MTLDevice>> *all = MTLCopyAllDevices();
            if (all != nil && all.count > 0) {
                [list addObjectsFromArray:all];
            } else {
                id<MTLDevice> def = MTLCreateSystemDefaultDevice();
                if (def != nil) {
                    [list addObject:def];
                }
            }
#else
            id<MTLDevice> def = MTLCreateSystemDefaultDevice();
            if (def != nil) {
                [list addObject:def];
            }
#endif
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
            g_slots[i].aux0 = 0;
            g_slots[i].aux1 = 0;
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
    g_slots[old_cap].aux0 = 0;
    g_slots[old_cap].aux1 = 0;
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
    g_slots[idx].aux0 = 0;
    g_slots[idx].aux1 = 0;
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
            if (@available(macOS 10.12, iOS 16.0, *)) {
                uint64_t wset = [dev recommendedMaxWorkingSetSize];
                mem = (wset > (uint64_t)INT64_MAX) ? INT64_MAX : (int64_t)wset;
            }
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
            if (@available(macOS 13.0, iOS 16.0, *)) {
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
    // -contents returns an inner pointer, so ARC autoreleases the buffer here.
    // Without this pool it outlives rt_metal_free_buffer in an event loop.
    @autoreleasepool {
        void *contents = [buf contents];
        if (!contents) return 0;
        memcpy(contents, (const void *)(uintptr_t)data_ptr, (size_t)size);
    }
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
    // -contents returns an inner pointer, so ARC autoreleases the buffer here.
    // Without this pool it outlives rt_metal_free_buffer in an event loop.
    @autoreleasepool {
        const void *contents = [buf contents];
        if (!contents) return 0;
        memcpy((void *)(uintptr_t)data_ptr, contents, (size_t)size);
    }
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

/* Programmatic Xcode GPU frame capture to a .gputrace document (TODO 292).
 * Needs MTL_CAPTURE_ENABLED=1 in the process environment. Returns 1 on start. */
int64_t spl_metal_capture_begin_raw(int64_t device_handle, int64_t path_ptr, int64_t path_len) {
    if (path_ptr == 0 || path_len <= 0) return 0;
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil) return 0;
    @autoreleasepool {
        MTLCaptureManager *mgr = [MTLCaptureManager sharedCaptureManager];
        if (![mgr supportsDestination:MTLCaptureDestinationGPUTraceDocument]) {
            pthread_mutex_lock(&g_lock);
            set_last_error_str("spl_metal_capture_begin_raw: GPUTraceDocument unsupported (set MTL_CAPTURE_ENABLED=1)");
            pthread_mutex_unlock(&g_lock);
            return 0;
        }
        NSString *path = [[NSString alloc] initWithBytes:(const void *)(uintptr_t)path_ptr
                                                  length:(NSUInteger)path_len
                                                encoding:NSUTF8StringEncoding];
        if (path == nil) return 0;
        MTLCaptureDescriptor *desc = [[MTLCaptureDescriptor alloc] init];
        desc.captureObject = dev;
        desc.destination = MTLCaptureDestinationGPUTraceDocument;
        desc.outputURL = [NSURL fileURLWithPath:path];
        NSError *err = nil;
        if (![mgr startCaptureWithDescriptor:desc error:&err]) {
            pthread_mutex_lock(&g_lock);
            set_last_error_ns("spl_metal_capture_begin_raw", err);
            pthread_mutex_unlock(&g_lock);
            return 0;
        }
    }
    return 1;
}

int64_t spl_metal_capture_end(void) {
    @autoreleasepool {
        MTLCaptureManager *mgr = [MTLCaptureManager sharedCaptureManager];
        if (!mgr.isCapturing) return 0;
        [mgr stopCapture];
    }
    return 1;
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

// ============================================================================
// Phase Tracking (addCompletedHandler), MTLSharedEvent & Device Timestamps
// ============================================================================

int64_t spl_metal_supports_completed_handler(int64_t device_handle) {
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil) return 0;
    int64_t ok = 0;
    @autoreleasepool {
        id<MTLCommandQueue> q = [dev newCommandQueue];
        id<MTLCommandBuffer> cb = q ? [q commandBuffer] : nil;
        if (cb != nil && [cb respondsToSelector:@selector(addCompletedHandler:)]) {
            ok = 1;
        }
    }
    return ok;
}

int64_t spl_metal_submit_with_phases(int64_t cmd_handle) {
    if (cmd_handle < SPL_METAL_HANDLE_BASE) return 0;
    size_t idx = (size_t)(cmd_handle - SPL_METAL_HANDLE_BASE);
    pthread_mutex_lock(&g_lock);
    id<MTLCommandBuffer> cmd = (id<MTLCommandBuffer>)lookup_slot_locked(cmd_handle, SPL_METAL_COMMAND_BUFFER, NULL);
    if (cmd == nil) {
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    g_slots[idx].flags &= ~(SPL_METAL_PHASE_SUBMITTED | SPL_METAL_PHASE_GPU_FINISHED | SPL_METAL_PHASE_COMPLETE | SPL_METAL_PHASE_RETIRED);
    g_slots[idx].flags |= SPL_METAL_PHASE_SUBMITTED;
    g_slots[idx].aux0 = 0;
    g_slots[idx].aux1 = 0;
    CFTypeRef expected_ref = g_slots[idx].obj;
    pthread_mutex_unlock(&g_lock);
    @autoreleasepool {
        [cmd addCompletedHandler:^(id<MTLCommandBuffer> cb) {
            uint64_t gpu_start_ns = ([cb GPUStartTime] > 0.0) ? (uint64_t)([cb GPUStartTime] * 1e9) : 0ULL;
            uint64_t gpu_end_ns = ([cb GPUEndTime] > 0.0) ? (uint64_t)([cb GPUEndTime] * 1e9) : 0ULL;
            pthread_mutex_lock(&g_lock);
            if (g_slots != NULL && idx < g_slots_cap &&
                g_slots[idx].kind == SPL_METAL_COMMAND_BUFFER &&
                g_slots[idx].obj == expected_ref) {
                g_slots[idx].flags |= (SPL_METAL_PHASE_GPU_FINISHED | SPL_METAL_PHASE_COMPLETE);
                g_slots[idx].aux0 = gpu_start_ns;
                g_slots[idx].aux1 = gpu_end_ns;
            }
            pthread_mutex_unlock(&g_lock);
        }];
        [cmd commit];
    }
    return 1;
}

int64_t spl_metal_command_buffer_phases(int64_t cmd_handle) {
    pthread_mutex_lock(&g_lock);
    uint32_t flags = 0;
    id<MTLCommandBuffer> cmd = (id<MTLCommandBuffer>)lookup_slot_locked(cmd_handle, SPL_METAL_COMMAND_BUFFER, &flags);
    pthread_mutex_unlock(&g_lock);
    if (cmd == nil) return 0;
    int64_t phases = 0;
    if (flags & SPL_METAL_PHASE_SUBMITTED) phases |= 1;
    if (flags & SPL_METAL_PHASE_GPU_FINISHED) phases |= 2;
    if (flags & SPL_METAL_PHASE_COMPLETE) phases |= 4;
    if (flags & SPL_METAL_PHASE_RETIRED) phases |= 8;
    MTLCommandBufferStatus st = [cmd status];
    if (st >= MTLCommandBufferStatusCommitted) phases |= 1;
    if (st == MTLCommandBufferStatusCompleted) phases |= (2 | 4);
    return phases;
}

int64_t spl_metal_retire_command_buffer(int64_t cmd_handle) {
    if (cmd_handle < SPL_METAL_HANDLE_BASE) return 0;
    size_t idx = (size_t)(cmd_handle - SPL_METAL_HANDLE_BASE);
    pthread_mutex_lock(&g_lock);
    uint32_t flags = 0;
    id<MTLCommandBuffer> cmd = (id<MTLCommandBuffer>)lookup_slot_locked(cmd_handle, SPL_METAL_COMMAND_BUFFER, &flags);
    if (cmd == nil) {
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    BOOL done = ((flags & SPL_METAL_PHASE_COMPLETE) != 0) || ([cmd status] == MTLCommandBufferStatusCompleted);
    if (!done) {
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    g_slots[idx].flags |= (SPL_METAL_PHASE_GPU_FINISHED | SPL_METAL_PHASE_COMPLETE | SPL_METAL_PHASE_RETIRED);
    pthread_mutex_unlock(&g_lock);
    return 1;
}

int64_t spl_metal_supports_shared_event(int64_t device_handle) {
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil) return 0;
    return [dev respondsToSelector:@selector(newSharedEvent)] ? 1 : 0;
}

int64_t rt_metal_create_shared_event(int64_t device_handle) {
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil || ![dev respondsToSelector:@selector(newSharedEvent)]) return 0;
    int64_t handle = 0;
    @autoreleasepool {
        id<MTLSharedEvent> ev = [dev newSharedEvent];
        if (ev == nil) return 0;
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_SHARED_EVENT, ev);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t rt_metal_destroy_shared_event(int64_t event_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(event_handle, SPL_METAL_SHARED_EVENT);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t rt_metal_command_buffer_signal_event(int64_t cmd_handle, int64_t event_handle, int64_t value) {
    if (value < 0) return 0;
    pthread_mutex_lock(&g_lock);
    id<MTLCommandBuffer> cmd = (id<MTLCommandBuffer>)lookup_slot_locked(cmd_handle, SPL_METAL_COMMAND_BUFFER, NULL);
    id<MTLSharedEvent> ev = (id<MTLSharedEvent>)lookup_slot_locked(event_handle, SPL_METAL_SHARED_EVENT, NULL);
    pthread_mutex_unlock(&g_lock);
    if (cmd == nil || ev == nil) return 0;
    if ([cmd status] >= MTLCommandBufferStatusCommitted) {
        pthread_mutex_lock(&g_lock);
        set_last_error_str("rt_metal_command_buffer_signal_event: command buffer already committed");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    @autoreleasepool {
        [cmd encodeSignalEvent:ev value:(uint64_t)value];
    }
    return 1;
}

int64_t rt_metal_shared_event_signaled_value(int64_t event_handle) {
    pthread_mutex_lock(&g_lock);
    id<MTLSharedEvent> ev = (id<MTLSharedEvent>)lookup_slot_locked(event_handle, SPL_METAL_SHARED_EVENT, NULL);
    pthread_mutex_unlock(&g_lock);
    if (ev == nil) return -1;
    return (int64_t)[ev signaledValue];
}

int64_t rt_metal_wait_shared_event(int64_t event_handle, int64_t target_value, int64_t timeout_ms) {
    if (target_value < 0) return 0;
    pthread_mutex_lock(&g_lock);
    id<MTLSharedEvent> ev = (id<MTLSharedEvent>)lookup_slot_locked(event_handle, SPL_METAL_SHARED_EVENT, NULL);
    pthread_mutex_unlock(&g_lock);
    if (ev == nil) return 0;
    if ([ev signaledValue] >= (uint64_t)target_value) return 1;
    @autoreleasepool {
        dispatch_queue_t q = dispatch_queue_create("org.simple.metal.shared_event_wait", DISPATCH_QUEUE_SERIAL);
        MTLSharedEventListener *listener = [[MTLSharedEventListener alloc] initWithDispatchQueue:q];
        dispatch_semaphore_t sem = dispatch_semaphore_create(0);
        [ev notifyListener:listener
                   atValue:(uint64_t)target_value
                     block:^(__unused id<MTLSharedEvent> sharedEvent, __unused uint64_t value) {
                         dispatch_semaphore_signal(sem);
                     }];
        dispatch_time_t deadline = (timeout_ms < 0)
            ? DISPATCH_TIME_FOREVER
            : dispatch_time(DISPATCH_TIME_NOW, timeout_ms * 1000000LL);
        long wait_rc = dispatch_semaphore_wait(sem, deadline);
        if (wait_rc == 0 || [ev signaledValue] >= (uint64_t)target_value) {
            return 1;
        }
    }
    return 0;
}

static id<MTLCounterSet> find_timestamp_counter_set(id<MTLDevice> dev) {
    if (dev == nil || ![dev respondsToSelector:@selector(counterSets)]) return nil;
    for (id<MTLCounterSet> cs in [dev counterSets]) {
        if ([cs.name isEqualToString:MTLCommonCounterSetTimestamp]) {
            return cs;
        }
    }
    return nil;
}

int64_t spl_metal_probe_device_timestamps(int64_t device_handle) {
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil) return 0;
    int64_t mask = 0;
    @autoreleasepool {
        id<MTLCounterSet> ts = find_timestamp_counter_set(dev);
        if (ts == nil) return 0;
        if ([dev supportsCounterSampling:MTLCounterSamplingPointAtStageBoundary]) {
            mask |= 1;
        }
        if ([dev supportsCounterSampling:MTLCounterSamplingPointAtDispatchBoundary]) {
            mask |= 2;
        }
        if ([dev supportsCounterSampling:MTLCounterSamplingPointAtBlitBoundary]) {
            mask |= 4;
        }
        if (mask == 0) return 0;
        // Verify real MTLCounterSampleBuffer creation succeeds before reporting supported.
        MTLCounterSampleBufferDescriptor *desc = [[MTLCounterSampleBufferDescriptor alloc] init];
        desc.counterSet = ts;
        desc.sampleCount = 2;
        desc.storageMode = MTLStorageModeShared;
        NSError *err = nil;
        id<MTLCounterSampleBuffer> csb = [dev newCounterSampleBufferWithDescriptor:desc error:&err];
        if (csb == nil) {
            pthread_mutex_lock(&g_lock);
            set_last_error_ns("spl_metal_probe_device_timestamps", err);
            pthread_mutex_unlock(&g_lock);
            return 0;
        }
    }
    return mask;
}

int64_t rt_metal_create_timestamp_sample_buffer(int64_t device_handle, int64_t sample_count) {
    if (sample_count < 2 || sample_count > 4096) return 0;
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil) return 0;
    int64_t handle = 0;
    @autoreleasepool {
        id<MTLCounterSet> ts = find_timestamp_counter_set(dev);
        if (ts == nil) {
            pthread_mutex_lock(&g_lock);
            set_last_error_str("rt_metal_create_timestamp_sample_buffer: timestamp counter set unavailable");
            pthread_mutex_unlock(&g_lock);
            return 0;
        }
        MTLCounterSampleBufferDescriptor *desc = [[MTLCounterSampleBufferDescriptor alloc] init];
        desc.counterSet = ts;
        desc.sampleCount = (NSUInteger)sample_count;
        desc.storageMode = MTLStorageModeShared;
        NSError *err = nil;
        id<MTLCounterSampleBuffer> csb = [dev newCounterSampleBufferWithDescriptor:desc error:&err];
        if (csb == nil) {
            pthread_mutex_lock(&g_lock);
            set_last_error_ns("rt_metal_create_timestamp_sample_buffer", err);
            pthread_mutex_unlock(&g_lock);
            return 0;
        }
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_COUNTER_BUFFER, csb);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t rt_metal_destroy_timestamp_sample_buffer(int64_t csb_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(csb_handle, SPL_METAL_COUNTER_BUFFER);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t spl_metal_resolve_timestamps_into(int64_t csb_handle, int64_t start_index, int64_t count, int64_t out_u64_ptr) {
    if (start_index < 0 || count <= 0 || out_u64_ptr == 0) return 0;
    pthread_mutex_lock(&g_lock);
    id<MTLCounterSampleBuffer> csb = (id<MTLCounterSampleBuffer>)lookup_slot_locked(csb_handle, SPL_METAL_COUNTER_BUFFER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (csb == nil) return 0;
    if ((NSUInteger)(start_index + count) > [csb sampleCount]) return 0;
    int64_t copied = 0;
    @autoreleasepool {
        NSData *data = [csb resolveCounterRange:NSMakeRange((NSUInteger)start_index, (NSUInteger)count)];
        if (data != nil && data.length >= (NSUInteger)count * sizeof(MTLCounterResultTimestamp)) {
            const MTLCounterResultTimestamp *rows = (const MTLCounterResultTimestamp *)data.bytes;
            uint64_t *out = (uint64_t *)(uintptr_t)out_u64_ptr;
            for (int64_t i = 0; i < count; i++) {
                out[i] = rows[i].timestamp;
            }
            copied = count;
        }
    }
    return copied;
}

// io_ptr layout (12 x int64_t = 96 bytes):
// in:  [0..5]  = gx, gy, gz, bx, by, bz
// out: [6]     = phases bitmask (1=submitted, 2=gpu_finished, 4=complete, 8=retired)
//      [7..8]  = hardware timestamp t0, t1 (0 if unsupported; never fabricated)
//      [9]     = t1 - t0 (0 if unsupported or error value)
//      [10..11]= gpu_start_ns, gpu_end_ns (from addCompletedHandler GPUStartTime/GPUEndTime)
int64_t spl_metal_run_compute_frame_timed(int64_t queue_handle, int64_t pipe_handle,
                                          int64_t buf0, int64_t buf1,
                                          int64_t params_ptr, int64_t params_size,
                                          int64_t io_ptr) {
    if (io_ptr == 0) return 0;
    int64_t *io = (int64_t *)(uintptr_t)io_ptr;
    int64_t gx = io[0], gy = io[1], gz = io[2];
    int64_t bx = io[3], by = io[4], bz = io[5];
    io[6] = 0; io[7] = 0; io[8] = 0; io[9] = 0; io[10] = 0; io[11] = 0;
    if (gx <= 0 || gy <= 0 || gz <= 0 || bx <= 0 || by <= 0 || bz <= 0) return 0;
    pthread_mutex_lock(&g_lock);
    id<MTLCommandQueue> q = (id<MTLCommandQueue>)lookup_slot_locked(queue_handle, SPL_METAL_COMMAND_QUEUE, NULL);
    id<MTLComputePipelineState> pipe = (id<MTLComputePipelineState>)lookup_slot_locked(pipe_handle, SPL_METAL_COMPUTE_PIPELINE, NULL);
    id<MTLBuffer> b0 = (id<MTLBuffer>)lookup_slot_locked(buf0, SPL_METAL_BUFFER, NULL);
    id<MTLBuffer> b1 = (id<MTLBuffer>)lookup_slot_locked(buf1, SPL_METAL_BUFFER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (q == nil || pipe == nil || b0 == nil || b1 == nil) return 0;
    if (params_size < 0 || params_size > 4096 || (params_size > 0 && params_ptr == 0)) return 0;
    if (!validate_threadgroup_size("spl_metal_run_compute_frame_timed", pipe, bx, by, bz)) return 0;

    int64_t ok = 0;
    @autoreleasepool {
        id<MTLDevice> dev = [q device];
        id<MTLCounterSet> ts = find_timestamp_counter_set(dev);
        id<MTLCounterSampleBuffer> csb = nil;
        BOOL use_stage_ts = (ts != nil && [dev supportsCounterSampling:MTLCounterSamplingPointAtStageBoundary]);
        if (use_stage_ts) {
            MTLCounterSampleBufferDescriptor *desc = [[MTLCounterSampleBufferDescriptor alloc] init];
            desc.counterSet = ts;
            desc.sampleCount = 2;
            desc.storageMode = MTLStorageModeShared;
            csb = [dev newCounterSampleBufferWithDescriptor:desc error:nil];
        }
        id<MTLCommandBuffer> cmd = [q commandBuffer];
        if (cmd == nil) return 0;
        __block uint64_t cb_flags = 1; // submitted
        __block uint64_t gpu_start_ns = 0;
        __block uint64_t gpu_end_ns = 0;
        [cmd addCompletedHandler:^(id<MTLCommandBuffer> cb) {
            cb_flags |= (2ULL | 4ULL);
            if ([cb GPUStartTime] > 0.0) gpu_start_ns = (uint64_t)([cb GPUStartTime] * 1e9);
            if ([cb GPUEndTime] > 0.0) gpu_end_ns = (uint64_t)([cb GPUEndTime] * 1e9);
        }];
        id<MTLComputeCommandEncoder> enc = nil;
        if (csb != nil) {
            MTLComputePassDescriptor *cpd = [MTLComputePassDescriptor computePassDescriptor];
            cpd.sampleBufferAttachments[0].sampleBuffer = csb;
            cpd.sampleBufferAttachments[0].startOfEncoderSampleIndex = 0;
            cpd.sampleBufferAttachments[0].endOfEncoderSampleIndex = 1;
            enc = [cmd computeCommandEncoderWithDescriptor:cpd];
        } else {
            enc = [cmd computeCommandEncoder];
        }
        if (enc == nil) return 0;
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
            cb_flags |= (2ULL | 4ULL | 8ULL); // retired
            ok = 1;
        } else {
            pthread_mutex_lock(&g_lock);
            set_last_error_ns("spl_metal_run_compute_frame_timed", [cmd error]);
            pthread_mutex_unlock(&g_lock);
        }
        io[6] = (int64_t)cb_flags;
        io[10] = (int64_t)gpu_start_ns;
        io[11] = (int64_t)gpu_end_ns;
        if (ok == 1 && csb != nil) {
            NSData *data = [csb resolveCounterRange:NSMakeRange(0, 2)];
            if (data != nil && data.length >= 2 * sizeof(MTLCounterResultTimestamp)) {
                const MTLCounterResultTimestamp *rows = (const MTLCounterResultTimestamp *)data.bytes;
                uint64_t t0 = rows[0].timestamp;
                uint64_t t1 = rows[1].timestamp;
                if (t0 != UINT64_MAX && t1 != UINT64_MAX && t0 != 0 && t1 >= t0) {
                    io[7] = (int64_t)t0;
                    io[8] = (int64_t)t1;
                    io[9] = (int64_t)(t1 - t0);
                }
            }
        }
    }
    return ok;
}

// ============================================================================
// Metal Argument Buffers (MTLArgumentEncoder + MTLBuffer)
// ============================================================================

@interface SplMetalArgLayoutObj : NSObject
@property (nonatomic, strong) id<MTLDevice> device;
@property (nonatomic, strong) id<MTLArgumentEncoder> encoder;
@property (nonatomic, assign) NSUInteger encodedLength;
@property (nonatomic, assign) NSUInteger entryCount;
@property (nonatomic, copy) NSData *typesData;
@property (nonatomic, copy) NSData *indicesData;
@end

@implementation SplMetalArgLayoutObj
@end

@interface SplMetalArgBufferObj : NSObject
@property (nonatomic, strong) SplMetalArgLayoutObj *layout;
@property (nonatomic, strong) id<MTLBuffer> buffer;
@property (nonatomic, strong) NSMutableArray *slotResources;
@property (nonatomic, strong) NSMutableArray<NSNumber *> *slotUsage;
@end

@implementation SplMetalArgBufferObj
@end

int64_t spl_metal_create_arg_layout(int64_t device_handle, int64_t count, int64_t types_ptr, int64_t indices_ptr) {
    if (count <= 0 || count > 128 || types_ptr == 0 || indices_ptr == 0) return 0;
    pthread_mutex_lock(&g_lock);
    id<MTLDevice> dev = resolve_device_locked(device_handle);
    pthread_mutex_unlock(&g_lock);
    if (dev == nil) return 0;
    const int32_t *types = (const int32_t *)(uintptr_t)types_ptr;
    const int32_t *indices = (const int32_t *)(uintptr_t)indices_ptr;
    int64_t handle = 0;
    @autoreleasepool {
        NSMutableArray<MTLArgumentDescriptor *> *descs = [NSMutableArray arrayWithCapacity:(NSUInteger)count];
        for (int64_t i = 0; i < count; i++) {
            int32_t bt = types[i];
            int32_t idx = indices[i];
            if (idx < 0 || idx > 128) {
                pthread_mutex_lock(&g_lock);
                set_last_error_str("spl_metal_create_arg_layout: binding index out of range");
                pthread_mutex_unlock(&g_lock);
                return 0;
            }
            MTLArgumentDescriptor *d = [MTLArgumentDescriptor argumentDescriptor];
            d.index = (NSUInteger)idx;
            if (bt == 0 || bt == 2) {
                d.dataType = MTLDataTypePointer;
                d.access = MTLBindingAccessReadOnly;
            } else if (bt == 1) {
                d.dataType = MTLDataTypePointer;
                d.access = MTLBindingAccessReadWrite;
            } else if (bt == 3) {
                d.dataType = MTLDataTypeTexture;
                d.textureType = MTLTextureType2D;
                d.access = MTLBindingAccessReadOnly;
            } else if (bt == 4) {
                d.dataType = MTLDataTypeTexture;
                d.textureType = MTLTextureType2D;
                d.access = MTLBindingAccessReadWrite;
            } else if (bt == 5 || bt == 6) {
                d.dataType = MTLDataTypeSampler;
                d.access = MTLBindingAccessReadOnly;
            } else {
                pthread_mutex_lock(&g_lock);
                set_last_error_str("spl_metal_create_arg_layout: invalid binding_type");
                pthread_mutex_unlock(&g_lock);
                return 0;
            }
            [descs addObject:d];
        }
        id<MTLArgumentEncoder> enc = [dev newArgumentEncoderWithArguments:descs];
        if (enc == nil) {
            pthread_mutex_lock(&g_lock);
            set_last_error_str("spl_metal_create_arg_layout: newArgumentEncoderWithArguments returned nil");
            pthread_mutex_unlock(&g_lock);
            return 0;
        }
        SplMetalArgLayoutObj *obj = [[SplMetalArgLayoutObj alloc] init];
        obj.device = dev;
        obj.encoder = enc;
        obj.encodedLength = [enc encodedLength];
        obj.entryCount = (NSUInteger)count;
        obj.typesData = [NSData dataWithBytes:types length:(NSUInteger)count * sizeof(int32_t)];
        obj.indicesData = [NSData dataWithBytes:indices length:(NSUInteger)count * sizeof(int32_t)];
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_ARG_LAYOUT, obj);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t spl_metal_arg_layout_encoded_length(int64_t layout_handle) {
    pthread_mutex_lock(&g_lock);
    SplMetalArgLayoutObj *obj = (SplMetalArgLayoutObj *)lookup_slot_locked(layout_handle, SPL_METAL_ARG_LAYOUT, NULL);
    pthread_mutex_unlock(&g_lock);
    if (obj == nil) return 0;
    return (int64_t)obj.encodedLength;
}

int64_t spl_metal_destroy_arg_layout(int64_t layout_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(layout_handle, SPL_METAL_ARG_LAYOUT);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t spl_metal_create_arg_buffer(int64_t layout_handle) {
    pthread_mutex_lock(&g_lock);
    SplMetalArgLayoutObj *layout = (SplMetalArgLayoutObj *)lookup_slot_locked(layout_handle, SPL_METAL_ARG_LAYOUT, NULL);
    pthread_mutex_unlock(&g_lock);
    if (layout == nil) return 0;
    int64_t handle = 0;
    @autoreleasepool {
        NSUInteger len = layout.encodedLength > 0 ? layout.encodedLength : 16;
        id<MTLBuffer> buf = [layout.device newBufferWithLength:len options:MTLResourceStorageModeShared];
        if (buf == nil) return 0;
        SplMetalArgBufferObj *ab = [[SplMetalArgBufferObj alloc] init];
        ab.layout = layout;
        ab.buffer = buf;
        ab.slotResources = [NSMutableArray arrayWithCapacity:layout.entryCount];
        ab.slotUsage = [NSMutableArray arrayWithCapacity:layout.entryCount];
        for (NSUInteger i = 0; i < layout.entryCount; i++) {
            [ab.slotResources addObject:[NSNull null]];
            [ab.slotUsage addObject:@(0)];
        }
        pthread_mutex_lock(&g_lock);
        handle = alloc_slot_locked(SPL_METAL_ARG_BUFFER, ab);
        pthread_mutex_unlock(&g_lock);
    }
    return handle;
}

int64_t spl_metal_arg_buffer_encoded_length(int64_t arg_buf_handle) {
    pthread_mutex_lock(&g_lock);
    SplMetalArgBufferObj *ab = (SplMetalArgBufferObj *)lookup_slot_locked(arg_buf_handle, SPL_METAL_ARG_BUFFER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (ab == nil) return 0;
    return (int64_t)[ab.buffer length];
}

int64_t spl_metal_update_arg_buffer_slot(int64_t arg_buf_handle, int64_t entry_idx,
                                         int64_t binding_type, int64_t res_handle, int64_t offset) {
    if (entry_idx < 0 || offset < 0) return 0;
    pthread_mutex_lock(&g_lock);
    SplMetalArgBufferObj *ab = (SplMetalArgBufferObj *)lookup_slot_locked(arg_buf_handle, SPL_METAL_ARG_BUFFER, NULL);
    if (ab == nil || (NSUInteger)entry_idx >= ab.layout.entryCount) {
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    const int32_t *indices = (const int32_t *)ab.layout.indicesData.bytes;
    int32_t metal_idx = indices[entry_idx];
    id res = nil;
    MTLResourceUsage usage = MTLResourceUsageRead;
    if (binding_type >= 0 && binding_type <= 2) {
        res = lookup_slot_locked(res_handle, SPL_METAL_BUFFER, NULL);
        usage = (binding_type == 1) ? (MTLResourceUsageRead | MTLResourceUsageWrite) : MTLResourceUsageRead;
    } else if (binding_type == 3 || binding_type == 4) {
        res = lookup_slot_locked(res_handle, SPL_METAL_TEXTURE, NULL);
        usage = (binding_type == 4) ? (MTLResourceUsageRead | MTLResourceUsageWrite) : MTLResourceUsageRead;
    } else if (binding_type == 5 || binding_type == 6) {
        res = lookup_slot_locked(res_handle, SPL_METAL_SAMPLER, NULL);
        usage = 0;
    }
    if (res == nil) {
        set_last_error_str("spl_metal_update_arg_buffer_slot: invalid resource handle for binding_type");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    @autoreleasepool {
        id<MTLArgumentEncoder> enc = ab.layout.encoder;
        [enc setArgumentBuffer:ab.buffer offset:0];
        if (binding_type >= 0 && binding_type <= 2) {
            [enc setBuffer:(id<MTLBuffer>)res offset:(NSUInteger)offset atIndex:(NSUInteger)metal_idx];
            ab.slotResources[(NSUInteger)entry_idx] = res;
            ab.slotUsage[(NSUInteger)entry_idx] = @((NSUInteger)usage);
        } else if (binding_type == 3 || binding_type == 4) {
            [enc setTexture:(id<MTLTexture>)res atIndex:(NSUInteger)metal_idx];
            ab.slotResources[(NSUInteger)entry_idx] = res;
            ab.slotUsage[(NSUInteger)entry_idx] = @((NSUInteger)usage);
        } else {
            [enc setSamplerState:(id<MTLSamplerState>)res atIndex:(NSUInteger)metal_idx];
            ab.slotResources[(NSUInteger)entry_idx] = [NSNull null];
            ab.slotUsage[(NSUInteger)entry_idx] = @(0);
        }
    }
    pthread_mutex_unlock(&g_lock);
    return 1;
}

int64_t spl_metal_bind_arg_buffer_compute(int64_t enc_handle, int64_t arg_buf_handle, int64_t buffer_index) {
    if (buffer_index < 0) return 0;
    pthread_mutex_lock(&g_lock);
    uint32_t flags = 0;
    id<MTLComputeCommandEncoder> enc = (id<MTLComputeCommandEncoder>)lookup_slot_locked(enc_handle, SPL_METAL_COMPUTE_ENCODER, &flags);
    SplMetalArgBufferObj *ab = (SplMetalArgBufferObj *)lookup_slot_locked(arg_buf_handle, SPL_METAL_ARG_BUFFER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (enc == nil || (flags & SPL_METAL_FLAG_ENDED) || ab == nil) return 0;
    @autoreleasepool {
        for (NSUInteger i = 0; i < ab.slotResources.count; i++) {
            id res = ab.slotResources[i];
            NSUInteger u = [ab.slotUsage[i] unsignedIntegerValue];
            if (res != nil && res != [NSNull null] && u != 0 && [res conformsToProtocol:@protocol(MTLResource)]) {
                [enc useResource:(id<MTLResource>)res usage:(MTLResourceUsage)u];
            }
        }
        [enc setBuffer:ab.buffer offset:0 atIndex:(NSUInteger)buffer_index];
    }
    return 1;
}

int64_t spl_metal_bind_arg_buffer_render(int64_t enc_handle, int64_t arg_buf_handle, int64_t stage, int64_t buffer_index) {
    if (buffer_index < 0) return 0;
    pthread_mutex_lock(&g_lock);
    id<MTLRenderCommandEncoder> enc = (id<MTLRenderCommandEncoder>)lookup_slot_locked(enc_handle, SPL_METAL_RENDER_ENCODER, NULL);
    SplMetalArgBufferObj *ab = (SplMetalArgBufferObj *)lookup_slot_locked(arg_buf_handle, SPL_METAL_ARG_BUFFER, NULL);
    pthread_mutex_unlock(&g_lock);
    if (enc == nil || ab == nil) return 0;
    @autoreleasepool {
        MTLRenderStages rstage = (stage == 0) ? MTLRenderStageVertex : MTLRenderStageFragment;
        for (NSUInteger i = 0; i < ab.slotResources.count; i++) {
            id res = ab.slotResources[i];
            NSUInteger u = [ab.slotUsage[i] unsignedIntegerValue];
            if (res != nil && res != [NSNull null] && u != 0 && [res conformsToProtocol:@protocol(MTLResource)]) {
                [enc useResource:(id<MTLResource>)res usage:(MTLResourceUsage)u stages:rstage];
            }
        }
        if (stage == 0) {
            [enc setVertexBuffer:ab.buffer offset:0 atIndex:(NSUInteger)buffer_index];
        } else {
            [enc setFragmentBuffer:ab.buffer offset:0 atIndex:(NSUInteger)buffer_index];
        }
    }
    return 1;
}

int64_t spl_metal_destroy_arg_buffer(int64_t arg_buf_handle) {
    pthread_mutex_lock(&g_lock);
    int64_t ok = free_slot_locked(arg_buf_handle, SPL_METAL_ARG_BUFFER);
    pthread_mutex_unlock(&g_lock);
    return ok;
}

int64_t spl_metal_u32_checksum_raw(int64_t data_ptr, int64_t count) {
    if (data_ptr == 0 || count < 0 || count > 67108864) return -1;
    const uint32_t *px = (const uint32_t *)(uintptr_t)data_ptr;
    uint64_t sum = 0;
    for (int64_t i = 0; i < count; i++) {
        sum += (uint64_t)px[i];
    }
    return (int64_t)(sum % 2147483647ULL);
}
