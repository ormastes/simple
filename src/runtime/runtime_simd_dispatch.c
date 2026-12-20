/*
 * SIMD Dispatch — compilation unit for dispatch table support.
 * The text dispatch table (g_simd_text) and init are in runtime_simd_utf8.c.
 * The crypto dispatch table (g_simd_crypto) is defined here with scalar stubs.
 */
#include "runtime_simd_dispatch.h"
#if !defined(SIMPLE_SIMD_ENGINE2D_FREESTANDING)
#include "xray/xray_startup_owned_threads_v1.h"
#include "runtime.h"
#include "runtime_value.h"
#include "runtime_nonnull.h"

#include <stdatomic.h>
#include <stdlib.h>

int64_t rt_parser_mask_call_u8x32(int64_t function_address,
                                  int64_t source_address,
                                  int64_t first, int64_t second) {
    if (function_address <= 0 || source_address <= 0 ||
        first < 0 || first > 255 || second < 0 || second > 255) return -1;
    typedef uint32_t (*parser_mask_fn)(const uint8_t *, uint8_t, uint8_t);
    parser_mask_fn function = (parser_mask_fn)(uintptr_t)function_address;
    return (int64_t)function((const uint8_t *)(uintptr_t)source_address,
                             (uint8_t)first, (uint8_t)second);
}

int64_t rt_parser_lexical_mask_call_u8x32(int64_t function_address,
                                          int64_t source_address,
                                          int64_t needle) {
    if (function_address <= 0 || source_address <= 0 || needle < 0 || needle > 255) return -1;
    typedef uint32_t (*parser_lexical_mask_fn)(const uint8_t *, uint8_t);
    parser_lexical_mask_fn function = (parser_lexical_mask_fn)(uintptr_t)function_address;
    return (int64_t)function((const uint8_t *)(uintptr_t)source_address, (uint8_t)needle);
}

#if defined(_WIN32) || defined(_WIN64)
#  include <windows.h>
#  if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
#    include <intrin.h>
#  endif
#else
#  include <pthread.h>
#endif

#if defined(__linux__) && defined(__riscv)
#  include <sys/auxv.h>
#  if defined(__has_include)
#    if __has_include(<sys/prctl.h>)
#      include <sys/prctl.h>
#      define SIMPLE_HAVE_SYS_PRCTL 1
#    endif
#  endif
#endif

#if !defined(_WIN32)
#  include <dlfcn.h>
#endif
#else
#include <stdatomic.h>
extern void *memmove(void *dest, const void *src, size_t n);
#if defined(__linux__) && defined(__riscv)
extern unsigned long getauxval(unsigned long type);
#endif
#endif

#if !defined(SIMPLE_RUNTIME_OPENCL_ONLY)

#if SIMD_HAS_SSE2
#  include <emmintrin.h>
#endif
#if SIMD_CAN_AVX2 || SIMD_CAN_AVX512
#  include <immintrin.h>
#endif

/* GCC/Clang can isolate AVX2/AVX-512 instructions in runtime-dispatched functions.
 * MSVC has no GNU target attribute; its x64 build keeps the same CPUID+XCR0
 * guard and emits these intrinsic bodies according to the translation-unit flags. */
#if (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
#  define SIMPLE_RUNTIME_TARGET_AVX2 __attribute__((target("avx2")))
#  define SIMPLE_RUNTIME_TARGET_AVX512F __attribute__((target("avx512f")))
#  define SIMPLE_RUNTIME_TARGET_AVX512BW __attribute__((target("avx512f,avx512bw")))
#else
#  define SIMPLE_RUNTIME_TARGET_AVX2
#  define SIMPLE_RUNTIME_TARGET_AVX512F
#  define SIMPLE_RUNTIME_TARGET_AVX512BW
#endif

#if defined(__riscv) && (defined(__GNUC__) || defined(__clang__))
#  define SIMPLE_RUNTIME_TARGET_RVV __attribute__((target("arch=+v")))
#else
#  define SIMPLE_RUNTIME_TARGET_RVV
#endif


#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
static bool rt_msvc_x86_os_avx_enabled(void) {
    int regs[4];
    __cpuid(regs, 1);
    if ((regs[2] & (1 << 27)) == 0 || (regs[2] & (1 << 28)) == 0) return false;
    return (_xgetbv(0) & 0x6) == 0x6;
}
#endif

#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
/* One atomic word contains both validity and all usable features. No constructor,
 * lock or in-progress state: racing first callers may probe, but only the first
 * publication wins. Relaxed ordering suffices because there is no other payload.
 * Keep the raw header detector stateless for kernel policy and synthetic tests. */
static atomic_uint g_gnu_cpu_features = ATOMIC_VAR_INIT(0);
static unsigned gnu_cpu_features_cached(void) {
    unsigned cached = atomic_load_explicit(&g_gnu_cpu_features, memory_order_relaxed);
    if (cached) return cached & 7U;
    const unsigned detected = simd_gnu_x86_usable_features() | 8U;
    if (atomic_compare_exchange_strong_explicit(&g_gnu_cpu_features, &cached,
            detected, memory_order_relaxed, memory_order_relaxed))
        return detected & 7U;
    return cached & 7U;
}
#endif

/* Public CPU support is independent of compiled kernel/force-off policy.
 * Keep _MSC_VER exclusion: clang-cl must retain its existing intrinsics path.
 * GNU queries lazily cache CPUID/XGETBV without rooting libgcc constructors. */
bool rt_simd_has_sse(void) {
#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
    return (gnu_cpu_features_cached() & 1U) != 0;
#elif defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
    int regs[4];
    __cpuid(regs, 1);
    return (regs[3] & (1 << 25)) != 0;
#else
    return false;
#endif
}

bool rt_simd_has_avx(void) {
#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
    return (gnu_cpu_features_cached() & 2U) != 0;
#elif defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
    return rt_msvc_x86_os_avx_enabled();
#else
    return false;
#endif
}

bool rt_simd_has_avx2(void) {
#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
    return (gnu_cpu_features_cached() & 4U) != 0;
#elif defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
    int regs[4];
    if (!rt_msvc_x86_os_avx_enabled()) return false;
    __cpuidex(regs, 7, 0);
    return (regs[1] & (1 << 5)) != 0;
#else
    return false;
#endif
}

bool rt_x86_avx512_os_state_usable(void) {
#if defined(SIMPLE_RUNTIME_FORCE_NO_X86_XSTATE)
    return false;
#elif SIMD_HAS_X86 && defined(_MSC_VER)
    int regs[4];
    __cpuid(regs, 1);
    const uint32_t ecx = (uint32_t)regs[2];
    const uint32_t xsave_osxsave = (1U << 26) | (1U << 27);
    if ((ecx & xsave_osxsave) != xsave_osxsave) return false;
    return simd_x86_avx512_os_state_usable_from_raw(
        ecx, (uint64_t)_xgetbv(0));
#elif SIMD_HAS_X86 && (defined(__GNUC__) || defined(__clang__))
    unsigned int eax = 0;
    unsigned int ebx = 0;
    unsigned int ecx = 0;
    unsigned int edx = 0;
    const unsigned int xsave_osxsave = (1U << 26) | (1U << 27);
    if (!__get_cpuid(1, &eax, &ebx, &ecx, &edx)) return false;
    if ((ecx & xsave_osxsave) != xsave_osxsave) return false;
    unsigned int xcr0_eax = 0;
    unsigned int xcr0_edx = 0;
    __asm__ volatile("xgetbv" : "=a"(xcr0_eax), "=d"(xcr0_edx) : "c"(0));
    const uint64_t xcr0 = ((uint64_t)xcr0_edx << 32) | xcr0_eax;
    return simd_x86_avx512_os_state_usable_from_raw(ecx, xcr0);
#else
    return false;
#endif
}

bool rt_simd_has_avx512(void) {
#if defined(SIMPLE_RUNTIME_FORCE_NO_AVX512) || defined(SIMPLE_RUNTIME_FORCE_NO_X86_XSTATE)
    return false;
#elif SIMD_CAN_AVX512
    return simd_detect_avx512bw() != 0;
#else
    return false;
#endif
}

bool rt_simd_has_neon(void) {
#if defined(__aarch64__) || defined(_M_ARM64) || defined(__ARM_NEON)
    return true;
#else
    return false;
#endif
}

bool rt_simd_has_rvv(void) {
#if defined(__linux__) && defined(__riscv)
    if ((getauxval(16) & (1UL << ('V' - 'A'))) == 0) return false;
#  if defined(SIMPLE_HAVE_SYS_PRCTL)
    const int control = prctl(70, 0, 0, 0, 0);
    if (control >= 0 && (control & 3) == 1) return false;
#  endif
    return true;
#else
    return false;
#endif
}

#endif

#if !defined(SIMPLE_SIMD_ENGINE2D_FREESTANDING)
typedef intptr_t rt_opencl_context_property;
typedef uint64_t rt_opencl_device_type;

#define RT_OPENCL_SUCCESS 0
#define RT_OPENCL_DEVICE_TYPE_GPU (1ULL << 2)
#define RT_OPENCL_DEVICE_TYPE_ACCELERATOR (1ULL << 3)
#define RT_OPENCL_CONTEXT_PLATFORM 0x1084
#define RT_OPENCL_CONTEXT_MAGIC 0x534f4343U
#define RT_OPENCL_QUEUE_MAGIC 0x534f4349U
#define RT_OPENCL_PROGRAM_MAGIC 0x534f4350U
#define RT_OPENCL_KERNEL_MAGIC 0x534f434bU
#define RT_OPENCL_BUFFER_MAGIC 0x534f4342U
#define RT_OPENCL_TRUE 1
#define RT_OPENCL_MEM_READ_WRITE (1ULL << 0)

typedef int (*rt_opencl_get_platform_ids_fn)(uint32_t, void*, uint32_t*);
typedef int (*rt_opencl_get_device_ids_fn)(void*, rt_opencl_device_type, uint32_t, void**, uint32_t*);
typedef void* (*rt_opencl_create_context_fn)(const rt_opencl_context_property*, uint32_t, void* const*, void*, void*, int*);
typedef void* (*rt_opencl_create_command_queue_fn)(void*, void*, uint64_t, int*);
typedef void* (*rt_opencl_create_command_queue_with_properties_fn)(void*, void*, const rt_opencl_context_property*, int*);
typedef void* (*rt_opencl_create_program_with_source_fn)(void*, uint32_t, const char**, const size_t*, int*);
typedef int (*rt_opencl_build_program_fn)(void*, uint32_t, void* const*, const char*, void*, void*);
typedef void* (*rt_opencl_create_kernel_fn)(void*, const char*, int*);
typedef int (*rt_opencl_set_kernel_arg_fn)(void*, uint32_t, size_t, const void*);
typedef void* (*rt_opencl_create_buffer_fn)(void*, uint64_t, size_t, void*, int*);
typedef int (*rt_opencl_enqueue_write_buffer_fn)(void*, void*, uint32_t, size_t, size_t, const void*, uint32_t, const void**, void*);
typedef int (*rt_opencl_enqueue_read_buffer_fn)(void*, void*, uint32_t, size_t, size_t, void*, uint32_t, const void**, void*);
typedef int (*rt_opencl_enqueue_ndrange_kernel_fn)(void*, void*, uint32_t, const size_t*, const size_t*, const size_t*, uint32_t, const void**, void*);
typedef int (*rt_opencl_finish_fn)(void*);
typedef int (*rt_opencl_release_context_fn)(void*);
typedef int (*rt_opencl_release_command_queue_fn)(void*);
typedef int (*rt_opencl_release_program_fn)(void*);
typedef int (*rt_opencl_release_kernel_fn)(void*);
typedef int (*rt_opencl_release_mem_object_fn)(void*);

typedef struct RtOpenClFns {
    rt_opencl_get_platform_ids_fn get_platform_ids;
    rt_opencl_get_device_ids_fn get_device_ids;
    rt_opencl_create_context_fn create_context;
    rt_opencl_create_command_queue_fn create_command_queue;
    rt_opencl_create_command_queue_with_properties_fn create_command_queue_with_properties;
    rt_opencl_create_program_with_source_fn create_program_with_source;
    rt_opencl_build_program_fn build_program;
    rt_opencl_create_kernel_fn create_kernel;
    rt_opencl_set_kernel_arg_fn set_kernel_arg;
    rt_opencl_create_buffer_fn create_buffer;
    rt_opencl_enqueue_write_buffer_fn enqueue_write_buffer;
    rt_opencl_enqueue_read_buffer_fn enqueue_read_buffer;
    rt_opencl_enqueue_ndrange_kernel_fn enqueue_ndrange_kernel;
    rt_opencl_finish_fn finish;
    rt_opencl_release_context_fn release_context;
    rt_opencl_release_command_queue_fn release_command_queue;
    rt_opencl_release_program_fn release_program;
    rt_opencl_release_kernel_fn release_kernel;
    rt_opencl_release_mem_object_fn release_mem_object;
} RtOpenClFns;

typedef struct RtOpenClContext {
    uint32_t magic;
    void* platform;
    void* device;
    void* context;
} RtOpenClContext;

typedef struct RtOpenClQueue {
    uint32_t magic;
    RtOpenClContext* owner;
    void* queue;
} RtOpenClQueue;

typedef struct RtOpenClProgram {
    uint32_t magic;
    RtOpenClContext* owner;
    void* program;
} RtOpenClProgram;

typedef struct RtOpenClKernel {
    uint32_t magic;
    RtOpenClProgram* owner;
    void* kernel;
} RtOpenClKernel;

typedef struct RtOpenClBuffer {
    uint32_t magic;
    RtOpenClContext* owner;
    void* mem;
    size_t size;
} RtOpenClBuffer;

static RtOpenClFns* rt_opencl_load_symbols(void) {
#if defined(_WIN32)
    return NULL;
#else
    static void* opencl_handle = NULL;
    static RtOpenClFns fns;
    static int attempted = 0;
    if (attempted) return fns.get_platform_ids ? &fns : NULL;
    attempted = 1;
    opencl_handle = dlopen("libOpenCL.so.1", RTLD_LAZY | RTLD_LOCAL);
    if (!opencl_handle) {
        opencl_handle = dlopen("libOpenCL.so", RTLD_LAZY | RTLD_LOCAL);
    }
    if (!opencl_handle) return NULL;
    fns.get_platform_ids = (rt_opencl_get_platform_ids_fn)dlsym(opencl_handle, "clGetPlatformIDs");
    fns.get_device_ids = (rt_opencl_get_device_ids_fn)dlsym(opencl_handle, "clGetDeviceIDs");
    fns.create_context = (rt_opencl_create_context_fn)dlsym(opencl_handle, "clCreateContext");
    fns.create_command_queue = (rt_opencl_create_command_queue_fn)dlsym(opencl_handle, "clCreateCommandQueue");
    fns.create_command_queue_with_properties = (rt_opencl_create_command_queue_with_properties_fn)dlsym(opencl_handle, "clCreateCommandQueueWithProperties");
    fns.create_program_with_source = (rt_opencl_create_program_with_source_fn)dlsym(opencl_handle, "clCreateProgramWithSource");
    fns.build_program = (rt_opencl_build_program_fn)dlsym(opencl_handle, "clBuildProgram");
    fns.create_kernel = (rt_opencl_create_kernel_fn)dlsym(opencl_handle, "clCreateKernel");
    fns.set_kernel_arg = (rt_opencl_set_kernel_arg_fn)dlsym(opencl_handle, "clSetKernelArg");
    fns.create_buffer = (rt_opencl_create_buffer_fn)dlsym(opencl_handle, "clCreateBuffer");
    fns.enqueue_write_buffer = (rt_opencl_enqueue_write_buffer_fn)dlsym(opencl_handle, "clEnqueueWriteBuffer");
    fns.enqueue_read_buffer = (rt_opencl_enqueue_read_buffer_fn)dlsym(opencl_handle, "clEnqueueReadBuffer");
    fns.enqueue_ndrange_kernel = (rt_opencl_enqueue_ndrange_kernel_fn)dlsym(opencl_handle, "clEnqueueNDRangeKernel");
    fns.finish = (rt_opencl_finish_fn)dlsym(opencl_handle, "clFinish");
    fns.release_context = (rt_opencl_release_context_fn)dlsym(opencl_handle, "clReleaseContext");
    fns.release_command_queue = (rt_opencl_release_command_queue_fn)dlsym(opencl_handle, "clReleaseCommandQueue");
    fns.release_program = (rt_opencl_release_program_fn)dlsym(opencl_handle, "clReleaseProgram");
    fns.release_kernel = (rt_opencl_release_kernel_fn)dlsym(opencl_handle, "clReleaseKernel");
    fns.release_mem_object = (rt_opencl_release_mem_object_fn)dlsym(opencl_handle, "clReleaseMemObject");
    if (!fns.get_platform_ids || !fns.get_device_ids || !fns.create_context ||
        (!fns.create_command_queue && !fns.create_command_queue_with_properties) ||
        !fns.create_program_with_source || !fns.build_program || !fns.create_kernel ||
        !fns.set_kernel_arg || !fns.create_buffer || !fns.enqueue_write_buffer ||
        !fns.enqueue_read_buffer || !fns.enqueue_ndrange_kernel || !fns.finish ||
        !fns.release_mem_object) {
        return NULL;
    }
    return &fns;
#endif
}

static bool rt_opencl_handle_is_plausible(int64_t handle) {
    return handle >= 4096;
}

static int rt_opencl_platform_at(RtOpenClFns* fns, int64_t platform_index, void** out_platform) {
    if (!fns || !out_platform) return 0;
    uint32_t count = 0;
    if (fns->get_platform_ids(0, NULL, &count) != RT_OPENCL_SUCCESS || count == 0) return 0;
    void** platforms = (void**)calloc(count, sizeof(void*));
    if (!platforms) return 0;
    int ok = fns->get_platform_ids(count, platforms, NULL) == RT_OPENCL_SUCCESS;
    uint32_t index = platform_index <= 1 ? 0 : (uint32_t)(platform_index - 1);
    if (!ok || index >= count || !platforms[index]) {
        free(platforms);
        return 0;
    }
    *out_platform = platforms[index];
    free(platforms);
    return 1;
}

static int rt_opencl_first_non_cpu_device(RtOpenClFns* fns, void* platform, void** out_device) {
    if (!fns || !platform || !out_device) return 0;
    rt_opencl_device_type types[2] = {
        RT_OPENCL_DEVICE_TYPE_GPU,
        RT_OPENCL_DEVICE_TYPE_ACCELERATOR
    };
    for (size_t i = 0; i < 2; i++) {
        uint32_t count = 0;
        if (fns->get_device_ids(platform, types[i], 0, NULL, &count) != RT_OPENCL_SUCCESS || count == 0) {
            continue;
        }
        void* device = NULL;
        if (fns->get_device_ids(platform, types[i], 1, &device, NULL) == RT_OPENCL_SUCCESS && device) {
            *out_device = device;
            return 1;
        }
    }
    return 0;
}

int64_t rt_opencl_platform_count(void) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    if (!fns) return 0;
    uint32_t count = 0;
    int status = fns->get_platform_ids(0, NULL, &count);
    if (status != 0) return 0;
    return (int64_t)count;
}

bool rt_opencl_is_available(void) {
    return rt_opencl_platform_count() > 0;
}

/* Honesty probe (lane N3, doc/03_plan/runtime/native_binding/dlopen_conversion_lanes.md):
 * walks the same dlopen -> platform -> device -> context sequence as
 * rt_opencl_create_context, but returns a DISTINCT stage code at each honest
 * outcome instead of collapsing every failure to 0. Passing
 * RT_OPENCL_PROBE_FORCE_CONTEXT_FAIL deliberately calls clCreateContext with
 * an empty device list, so the CONTEXT_FAILED branch (with a real CL status
 * code retrievable via rt_opencl_probe_last_status) is exercisable on any
 * host, not only one whose ICD happens to reject context creation. */
#define RT_OPENCL_PROBE_LIB_ABSENT 0
#define RT_OPENCL_PROBE_NO_PLATFORM 1
#define RT_OPENCL_PROBE_NO_DEVICE 2
#define RT_OPENCL_PROBE_CONTEXT_FAILED 3
#define RT_OPENCL_PROBE_CONTEXT_OK 4
#define RT_OPENCL_PROBE_FORCE_CONTEXT_FAIL (-999)

static int rt_opencl_probe_last_status_g = 0;

int64_t rt_opencl_probe_stage(int64_t platform_index) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    if (!fns) return RT_OPENCL_PROBE_LIB_ABSENT;

    if (platform_index == RT_OPENCL_PROBE_FORCE_CONTEXT_FAIL) {
        rt_opencl_context_property properties[] = { 0 };
        int status = 0;
        void* context = fns->create_context(properties, 0, NULL, NULL, NULL, &status);
        if (context && fns->release_context) fns->release_context(context);
        rt_opencl_probe_last_status_g = status;
        return RT_OPENCL_PROBE_CONTEXT_FAILED;
    }

    void* platform_handle = NULL;
    if (!rt_opencl_platform_at(fns, platform_index, &platform_handle)) return RT_OPENCL_PROBE_NO_PLATFORM;
    void* device = NULL;
    if (!rt_opencl_first_non_cpu_device(fns, platform_handle, &device)) return RT_OPENCL_PROBE_NO_DEVICE;

    rt_opencl_context_property properties[] = {
        RT_OPENCL_CONTEXT_PLATFORM, (rt_opencl_context_property)platform_handle, 0
    };
    int status = 0;
    void* context = fns->create_context(properties, 1, &device, NULL, NULL, &status);
    rt_opencl_probe_last_status_g = status;
    if (status != RT_OPENCL_SUCCESS || !context) return RT_OPENCL_PROBE_CONTEXT_FAILED;
    if (fns->release_context) fns->release_context(context);
    return RT_OPENCL_PROBE_CONTEXT_OK;
}

int64_t rt_opencl_probe_last_status(void) {
    return (int64_t)rt_opencl_probe_last_status_g;
}

int64_t rt_opencl_create_context(int64_t platform) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    void* platform_handle = NULL;
    void* device = NULL;
    if (!rt_opencl_platform_at(fns, platform, &platform_handle)) return 0;
    if (!rt_opencl_first_non_cpu_device(fns, platform_handle, &device)) return 0;
    rt_opencl_context_property properties[] = {
        RT_OPENCL_CONTEXT_PLATFORM, (rt_opencl_context_property)platform_handle, 0
    };
    int status = 0;
    void* context = fns->create_context(properties, 1, &device, NULL, NULL, &status);
    if (status != RT_OPENCL_SUCCESS || !context) return 0;
    RtOpenClContext* wrapped = (RtOpenClContext*)calloc(1, sizeof(RtOpenClContext));
    if (!wrapped) {
        if (fns->release_context) fns->release_context(context);
        return 0;
    }
    wrapped->magic = RT_OPENCL_CONTEXT_MAGIC;
    wrapped->platform = platform_handle;
    wrapped->device = device;
    wrapped->context = context;
    return (int64_t)(intptr_t)wrapped;
}

int64_t rt_opencl_create_queue(int64_t context) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClContext* wrapped_context = (RtOpenClContext*)(intptr_t)context;
    if (!fns || !rt_opencl_handle_is_plausible(context) || !wrapped_context || wrapped_context->magic != RT_OPENCL_CONTEXT_MAGIC) return 0;
    int status = 0;
    void* queue = NULL;
    if (fns->create_command_queue_with_properties) {
        queue = fns->create_command_queue_with_properties(wrapped_context->context, wrapped_context->device, NULL, &status);
    } else {
        queue = fns->create_command_queue(wrapped_context->context, wrapped_context->device, 0, &status);
    }
    if (status != RT_OPENCL_SUCCESS || !queue) return 0;
    RtOpenClQueue* wrapped = (RtOpenClQueue*)calloc(1, sizeof(RtOpenClQueue));
    if (!wrapped) {
        if (fns->release_command_queue) fns->release_command_queue(queue);
        return 0;
    }
    wrapped->magic = RT_OPENCL_QUEUE_MAGIC;
    wrapped->owner = wrapped_context;
    wrapped->queue = queue;
    return (int64_t)(intptr_t)wrapped;
}

int64_t rt_opencl_create_program(int64_t context, const uint8_t* source_ptr, uint64_t source_len) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClContext* wrapped_context = (RtOpenClContext*)(intptr_t)context;
    if (!fns || !rt_opencl_handle_is_plausible(context) || !wrapped_context || wrapped_context->magic != RT_OPENCL_CONTEXT_MAGIC ||
        !source_ptr || source_len == 0 || (size_t)source_len != source_len || memchr(source_ptr, '\0', (size_t)source_len) != NULL) {
        return 0;
    }
    const char* sources[] = { (const char*)source_ptr };
    size_t lengths[] = { (size_t)source_len };
    int status = 0;
    void* program = fns->create_program_with_source(wrapped_context->context, 1, sources, lengths, &status);
    if (status != RT_OPENCL_SUCCESS || !program) return 0;
    RtOpenClProgram* wrapped = (RtOpenClProgram*)calloc(1, sizeof(RtOpenClProgram));
    if (!wrapped) {
        if (fns->release_program) fns->release_program(program);
        return 0;
    }
    wrapped->magic = RT_OPENCL_PROGRAM_MAGIC;
    wrapped->owner = wrapped_context;
    wrapped->program = program;
    return (int64_t)(intptr_t)wrapped;
}

bool rt_opencl_build_program(int64_t program) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClProgram* wrapped_program = (RtOpenClProgram*)(intptr_t)program;
    if (!fns || !rt_opencl_handle_is_plausible(program) || !wrapped_program || wrapped_program->magic != RT_OPENCL_PROGRAM_MAGIC || !wrapped_program->owner) {
        return false;
    }
    return fns->build_program(
        wrapped_program->program,
        1,
        &wrapped_program->owner->device,
        NULL,
        NULL,
        NULL
    ) == RT_OPENCL_SUCCESS;
}

int64_t rt_opencl_create_kernel(int64_t program, const uint8_t* name_ptr, uint64_t name_len) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClProgram* wrapped_program = (RtOpenClProgram*)(intptr_t)program;
    if (!fns || !rt_opencl_handle_is_plausible(program) || !wrapped_program || wrapped_program->magic != RT_OPENCL_PROGRAM_MAGIC ||
        !name_ptr || name_len == 0 || name_len >= 4096 || memchr(name_ptr, '\0', (size_t)name_len) != NULL) {
        return 0;
    }
    char name_buf[4096];
    memcpy(name_buf, name_ptr, (size_t)name_len);
    name_buf[(size_t)name_len] = '\0';
    int status = 0;
    void* kernel = fns->create_kernel(wrapped_program->program, name_buf, &status);
    if (status != RT_OPENCL_SUCCESS || !kernel) return 0;
    RtOpenClKernel* wrapped = (RtOpenClKernel*)calloc(1, sizeof(RtOpenClKernel));
    if (!wrapped) {
        if (fns->release_kernel) fns->release_kernel(kernel);
        return 0;
    }
    wrapped->magic = RT_OPENCL_KERNEL_MAGIC;
    wrapped->owner = wrapped_program;
    wrapped->kernel = kernel;
    return (int64_t)(intptr_t)wrapped;
}

int64_t rt_opencl_mem_alloc(int64_t context, int64_t size) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClContext* wrapped_context = (RtOpenClContext*)(intptr_t)context;
    if (!fns || !rt_opencl_handle_is_plausible(context) || !wrapped_context ||
        wrapped_context->magic != RT_OPENCL_CONTEXT_MAGIC || size <= 0) {
        return 0;
    }
    int status = 0;
    void* mem = fns->create_buffer(wrapped_context->context, RT_OPENCL_MEM_READ_WRITE, (size_t)size, NULL, &status);
    if (status != RT_OPENCL_SUCCESS || !mem) return 0;
    RtOpenClBuffer* wrapped = (RtOpenClBuffer*)calloc(1, sizeof(RtOpenClBuffer));
    if (!wrapped) {
        fns->release_mem_object(mem);
        return 0;
    }
    wrapped->magic = RT_OPENCL_BUFFER_MAGIC;
    wrapped->owner = wrapped_context;
    wrapped->mem = mem;
    wrapped->size = (size_t)size;
    return (int64_t)(intptr_t)wrapped;
}

bool rt_opencl_mem_free(int64_t buffer) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClBuffer* wrapped_buffer = (RtOpenClBuffer*)(intptr_t)buffer;
    if (!fns || !rt_opencl_handle_is_plausible(buffer) || !wrapped_buffer ||
        wrapped_buffer->magic != RT_OPENCL_BUFFER_MAGIC) {
        return false;
    }
    int status = fns->release_mem_object(wrapped_buffer->mem);
    wrapped_buffer->magic = 0;
    free(wrapped_buffer);
    return status == RT_OPENCL_SUCCESS;
}

bool rt_opencl_write_buffer_at(int64_t queue, int64_t buffer, int64_t host_ptr, int64_t size, int64_t offset) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClQueue* wrapped_queue = (RtOpenClQueue*)(intptr_t)queue;
    RtOpenClBuffer* wrapped_buffer = (RtOpenClBuffer*)(intptr_t)buffer;
    if (!fns || !rt_opencl_handle_is_plausible(queue) || !rt_opencl_handle_is_plausible(buffer) ||
        !wrapped_queue || !wrapped_buffer || host_ptr == 0 || size <= 0 || offset < 0 ||
        wrapped_queue->magic != RT_OPENCL_QUEUE_MAGIC ||
        wrapped_buffer->magic != RT_OPENCL_BUFFER_MAGIC ||
        (uint64_t)offset > wrapped_buffer->size ||
        (uint64_t)size > wrapped_buffer->size - (size_t)offset) {
        return false;
    }
    return fns->enqueue_write_buffer(
        wrapped_queue->queue,
        wrapped_buffer->mem,
        RT_OPENCL_TRUE,
        (size_t)offset,
        (size_t)size,
        (const void*)(intptr_t)host_ptr,
        0,
        NULL,
        NULL
    ) == RT_OPENCL_SUCCESS;
}

bool rt_opencl_write_buffer(int64_t queue, int64_t buffer, int64_t host_ptr, int64_t size) {
    return rt_opencl_write_buffer_at(queue, buffer, host_ptr, size, 0);
}

bool rt_opencl_read_buffer(int64_t queue, int64_t buffer, int64_t host_ptr, int64_t size) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClQueue* wrapped_queue = (RtOpenClQueue*)(intptr_t)queue;
    RtOpenClBuffer* wrapped_buffer = (RtOpenClBuffer*)(intptr_t)buffer;
    if (!fns || !rt_opencl_handle_is_plausible(queue) || !rt_opencl_handle_is_plausible(buffer) ||
        !wrapped_queue || !wrapped_buffer || host_ptr == 0 || size <= 0 ||
        wrapped_queue->magic != RT_OPENCL_QUEUE_MAGIC ||
        wrapped_buffer->magic != RT_OPENCL_BUFFER_MAGIC ||
        (size_t)size > wrapped_buffer->size) {
        return false;
    }
    return fns->enqueue_read_buffer(
        wrapped_queue->queue,
        wrapped_buffer->mem,
        RT_OPENCL_TRUE,
        0,
        (size_t)size,
        (void*)(intptr_t)host_ptr,
        0,
        NULL,
        NULL
    ) == RT_OPENCL_SUCCESS;
}

bool rt_opencl_set_kernel_arg_i64(int64_t kernel, int64_t index, int64_t value) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClKernel* wrapped_kernel = (RtOpenClKernel*)(intptr_t)kernel;
    if (!fns || !rt_opencl_handle_is_plausible(kernel) || !wrapped_kernel ||
        wrapped_kernel->magic != RT_OPENCL_KERNEL_MAGIC || index < 0) {
        return false;
    }
    int64_t arg = value;
    return fns->set_kernel_arg(wrapped_kernel->kernel, (uint32_t)index, sizeof(arg), &arg) == RT_OPENCL_SUCCESS;
}

bool rt_opencl_set_kernel_arg_buffer(int64_t kernel, int64_t index, int64_t buffer) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClKernel* wrapped_kernel = (RtOpenClKernel*)(intptr_t)kernel;
    RtOpenClBuffer* wrapped_buffer = (RtOpenClBuffer*)(intptr_t)buffer;
    if (!fns || !rt_opencl_handle_is_plausible(kernel) || !rt_opencl_handle_is_plausible(buffer) ||
        !wrapped_kernel || !wrapped_buffer || index < 0 ||
        wrapped_kernel->magic != RT_OPENCL_KERNEL_MAGIC ||
        wrapped_buffer->magic != RT_OPENCL_BUFFER_MAGIC) {
        return false;
    }
    void* mem = wrapped_buffer->mem;
    return fns->set_kernel_arg(wrapped_kernel->kernel, (uint32_t)index, sizeof(mem), &mem) == RT_OPENCL_SUCCESS;
}

bool rt_opencl_enqueue_ndrange(int64_t queue, int64_t kernel, int64_t gx, int64_t gy, int64_t gz, int64_t lx, int64_t ly, int64_t lz) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClQueue* wrapped_queue = (RtOpenClQueue*)(intptr_t)queue;
    RtOpenClKernel* wrapped_kernel = (RtOpenClKernel*)(intptr_t)kernel;
    if (!fns || !rt_opencl_handle_is_plausible(queue) || !rt_opencl_handle_is_plausible(kernel) ||
        !wrapped_queue || !wrapped_kernel ||
        wrapped_queue->magic != RT_OPENCL_QUEUE_MAGIC ||
        wrapped_kernel->magic != RT_OPENCL_KERNEL_MAGIC ||
        gx <= 0 || gy <= 0 || gz <= 0) {
        return false;
    }
    size_t global[3] = { (size_t)gx, (size_t)gy, (size_t)gz };
    size_t local[3] = { (size_t)lx, (size_t)ly, (size_t)lz };
    const size_t* local_ptr = (lx > 0 && ly > 0 && lz > 0) ? local : NULL;
    return fns->enqueue_ndrange_kernel(
        wrapped_queue->queue,
        wrapped_kernel->kernel,
        3,
        NULL,
        global,
        local_ptr,
        0,
        NULL,
        NULL
    ) == RT_OPENCL_SUCCESS;
}

bool rt_opencl_finish(int64_t queue) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClQueue* wrapped_queue = (RtOpenClQueue*)(intptr_t)queue;
    if (!fns || !rt_opencl_handle_is_plausible(queue) || !wrapped_queue || wrapped_queue->magic != RT_OPENCL_QUEUE_MAGIC) return false;
    return fns->finish(wrapped_queue->queue) == RT_OPENCL_SUCCESS;
}

bool rt_opencl_release_kernel(int64_t kernel) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClKernel* wrapped_kernel = (RtOpenClKernel*)(intptr_t)kernel;
    if (!fns || !fns->release_kernel || !rt_opencl_handle_is_plausible(kernel) || !wrapped_kernel || wrapped_kernel->magic != RT_OPENCL_KERNEL_MAGIC) return false;
    int status = fns->release_kernel(wrapped_kernel->kernel);
    wrapped_kernel->magic = 0;
    free(wrapped_kernel);
    return status == RT_OPENCL_SUCCESS;
}

bool rt_opencl_release_program(int64_t program) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClProgram* wrapped_program = (RtOpenClProgram*)(intptr_t)program;
    if (!fns || !fns->release_program || !rt_opencl_handle_is_plausible(program) || !wrapped_program || wrapped_program->magic != RT_OPENCL_PROGRAM_MAGIC) return false;
    int status = fns->release_program(wrapped_program->program);
    wrapped_program->magic = 0;
    free(wrapped_program);
    return status == RT_OPENCL_SUCCESS;
}

bool rt_opencl_release_queue(int64_t queue) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClQueue* wrapped_queue = (RtOpenClQueue*)(intptr_t)queue;
    if (!fns || !fns->release_command_queue || !rt_opencl_handle_is_plausible(queue) || !wrapped_queue || wrapped_queue->magic != RT_OPENCL_QUEUE_MAGIC) return false;
    int status = fns->release_command_queue(wrapped_queue->queue);
    wrapped_queue->magic = 0;
    free(wrapped_queue);
    return status == RT_OPENCL_SUCCESS;
}

bool rt_opencl_release_context(int64_t context) {
    RtOpenClFns* fns = rt_opencl_load_symbols();
    RtOpenClContext* wrapped_context = (RtOpenClContext*)(intptr_t)context;
    if (!fns || !fns->release_context || !rt_opencl_handle_is_plausible(context) || !wrapped_context || wrapped_context->magic != RT_OPENCL_CONTEXT_MAGIC) return false;
    int status = fns->release_context(wrapped_context->context);
    wrapped_context->magic = 0;
    free(wrapped_context);
    return status == RT_OPENCL_SUCCESS;
}
#endif /* !SIMPLE_SIMD_ENGINE2D_FREESTANDING */

#if !defined(SIMPLE_RUNTIME_OPENCL_ONLY)

#if !defined(SIMPLE_SIMD_ENGINE2D_FREESTANDING)
static int engine2d_span_bounds(SplArray* array, int64_t offset, int64_t count,
                                int64_t* out_offset, int64_t* out_count) {
    if (!array || !out_offset || !out_count) return 0;
    int64_t len = rt_array_len(array);
    if (offset < 0 || count <= 0 || offset >= len) return 0;
    if (count > len - offset) count = len - offset;
    *out_offset = offset;
    *out_count = count;
    return count > 0;
}
#endif /* !SIMPLE_SIMD_ENGINE2D_FREESTANDING */

#if defined(__aarch64__) || defined(_M_ARM64)
#  include <arm_neon.h>
#endif

#if defined(__riscv) && defined(__riscv_vector)
#  include <riscv_vector.h>
#endif

static atomic_uint_fast64_t g_engine2d_simd_row_hits;

static inline int64_t engine2d_box_pixel(uint32_t pixel) {
    return (int64_t)((uint64_t)pixel << 3);
}

static inline uint32_t engine2d_unbox_pixel(int64_t value) {
    return (uint32_t)((uint64_t)value >> 3);
}

static inline void engine2d_record_simd_row_hit(void) {
    atomic_fetch_add_explicit(&g_engine2d_simd_row_hits, 1, memory_order_relaxed);
}

int64_t rt_simd_engine2d_neon_hits(void) {
    return (int64_t)atomic_load_explicit(&g_engine2d_simd_row_hits, memory_order_relaxed);
}

int64_t rt_simd_engine2d_neon_reset(void) {
    atomic_store_explicit(&g_engine2d_simd_row_hits, 0, memory_order_relaxed);
    return 0;
}

/* MLKEM_SIMD_BEGIN
 * ML-KEM native SIMD NTT/INTT.
 *
 * The Simple boundary is a flat [i64] containing one or more 256-coefficient
 * polynomials. Values are unboxed once, transformed in an int32 work buffer,
 * and boxed into a fresh array. AVX2, NEON, and RVV vectorize butterfly
 * arithmetic plus exact canonical reciprocal reduction; scalar code handles
 * only sub-vector stage tails and unsupported backends.
 * ---------------------------------------------------------------------- */
#if !defined(SIMPLE_SIMD_ENGINE2D_FREESTANDING)

#if defined(_MSC_VER)
#define MLKEM_THREAD_LOCAL __declspec(thread)
#else
#define MLKEM_THREAD_LOCAL _Thread_local
#endif

/* Synchronous operation receipt. ML-KEM candidate entry points reset, execute,
 * and read this value without yielding. Thread-local ownership prevents one
 * native request from resetting or claiming another request's SIMD work. */
static MLKEM_THREAD_LOCAL uint64_t g_mlkem_ntt_simd_hits;
static MLKEM_THREAD_LOCAL uint64_t g_mlkem_ntt_simd_observed_rvv_vlen_bits;

static SplArray* mlkem_new_i64_array(int64_t count) {
    if (count < 0) count = 0;
    SplArray* result = rt_array_new_uninit(count);
    if (!result) return NULL;
    rt_array_set_len_known(rt_array_header_ptr(result), count);
    return result;
}

static const int32_t g_mlkem_ntt_zetas[128] = {
       1, 1729, 2580, 3289, 2642,  630, 1897,  848,
    1062, 1919,  193,  797, 2786, 3260,  569, 1746,
     296, 2447, 1339, 1476, 3046,   56, 2240, 1333,
    1426, 2094,  535, 2882, 2393, 2879, 1974,  821,
     289,  331, 3253, 1756, 1197, 2304, 2277, 2055,
     650, 1977, 2513,  632, 2865,   33, 1320, 1915,
    2319, 1435,  807,  452, 1438, 2868, 1534, 2402,
    2647, 2617, 1481,  648, 2474, 3110, 1227,  910,
      17, 2761,  583, 2649, 1637,  723, 2288, 1100,
    1409, 2662, 3281,  233,  756, 2156, 3015, 3050,
    1703, 1651, 2789, 1789, 1847,  952, 1461, 2687,
     939, 2308, 2437, 2388,  733, 2337,  268,  641,
    1584, 2298, 2037, 3220,  375, 2549, 2090, 1645,
    1063,  319, 2773,  757, 2099,  561, 2466, 2594,
    2804, 1092,  403, 1026, 1143, 2150, 2775,  886,
    1722, 1212, 1874, 1029, 2110, 2935,  885, 2154
};

static inline int32_t mlkem_modq_i64(int64_t value) {
    int64_t reduced = value % 3329;
    return (int32_t)(reduced < 0 ? reduced + 3329 : reduced);
}

/* SIMD_CAN_AVX2 rather than raw arch macros: it carries the clang-cl exclusion
 * (see runtime_simd_dispatch.h). clang-cl does not honour
 * __attribute__((target("avx2"))) under -fms-compatibility, so these AVX2
 * bodies do not compile there -- `unknown type name '__m256i'` -- and the whole
 * core-C archive fails with them. The callers below already fall back to the
 * portable path when the AVX2 helpers are absent. */
#if SIMD_CAN_AVX2
/* Exact q=3329 reduction for the reachable NTT butterfly interval.
 *
 * Butterfly inputs are canonical [0,q), so every pre-reduction value lies in
 * [-11,078,912, 11,078,912]. Adding 4096*q makes it positive without changing
 * its residue.  floor(2^32/q) underestimates the quotient by at most one in
 * this interval; the final conditional subtract therefore canonicalizes the
 * exact residue without division or floating point.
 */
SIMPLE_RUNTIME_TARGET_AVX2
static inline __m256i mlkem_reduce8_avx2(__m256i value) {
    const __m256i bias = _mm256_set1_epi32(13635584); /* 4096 * 3329 */
    const __m256i reciprocal = _mm256_set1_epi32(1290167); /* floor(2^32/q) */
    const __m256i modulus = _mm256_set1_epi32(3329);
    __m256i positive = _mm256_add_epi32(value, bias);
    __m256i even_product = _mm256_mul_epu32(positive, reciprocal);
    __m256i odd_values = _mm256_srli_epi64(positive, 32);
    __m256i odd_product = _mm256_mul_epu32(odd_values, reciprocal);
    __m256i even_quotient = _mm256_srli_epi64(even_product, 32);
    __m256i odd_quotient = _mm256_slli_epi64(
        _mm256_srli_epi64(odd_product, 32), 32);
    __m256i quotient = _mm256_or_si256(even_quotient, odd_quotient);
    __m256i residue = _mm256_sub_epi32(
        positive, _mm256_mullo_epi32(quotient, modulus));
    __m256i subtract_mask = _mm256_cmpgt_epi32(
        residue, _mm256_set1_epi32(3328));
    return _mm256_sub_epi32(
        residue, _mm256_and_si256(subtract_mask, modulus));
}

SIMPLE_RUNTIME_TARGET_AVX2
static void mlkem_butterfly8_avx2(int32_t* lower, int32_t* upper,
                                  int32_t zeta, bool inverse) {
    __m256i lo = _mm256_loadu_si256((const __m256i*)(const void*)lower);
    __m256i hi = _mm256_loadu_si256((const __m256i*)(const void*)upper);
    __m256i zv = _mm256_set1_epi32(zeta);
    __m256i sum;
    __m256i product;
    if (inverse) {
        sum = _mm256_add_epi32(lo, hi);
        product = _mm256_mullo_epi32(_mm256_sub_epi32(hi, lo), zv);
    } else {
        product = _mm256_mullo_epi32(hi, zv);
        sum = _mm256_add_epi32(lo, product);
        product = _mm256_sub_epi32(lo, product);
    }
    _mm256_storeu_si256((__m256i*)(void*)lower, mlkem_reduce8_avx2(sum));
    _mm256_storeu_si256((__m256i*)(void*)upper, mlkem_reduce8_avx2(product));
}

SIMPLE_RUNTIME_TARGET_AVX2
static void mlkem_inverse_scale_avx2(int32_t* coefficients) {
    const __m256i scale = _mm256_set1_epi32(3303);
    for (int i = 0; i < 256; i += 8) {
        __m256i values = _mm256_loadu_si256(
            (const __m256i*)(const void*)(coefficients + i));
        __m256i products = _mm256_mullo_epi32(values, scale);
        _mm256_storeu_si256(
            (__m256i*)(void*)(coefficients + i),
            mlkem_reduce8_avx2(products));
    }
}

SIMPLE_RUNTIME_TARGET_AVX2
int64_t rt_mlkem_modq_avx2_selfcheck(void) {
    if (!simd_detect_avx2()) return -1;
    const int32_t limit = 11078912;
    int32_t input[8];
    int32_t output[8];
    int64_t mismatches = 0;
    for (int32_t base = -limit; base <= limit; base += 8) {
        for (int lane = 0; lane < 8; lane++) input[lane] = base + lane;
        __m256i values = _mm256_loadu_si256((const __m256i*)(const void*)input);
        _mm256_storeu_si256((__m256i*)(void*)output, mlkem_reduce8_avx2(values));
        for (int lane = 0; lane < 8 && input[lane] <= limit; lane++) {
            if (output[lane] != mlkem_modq_i64(input[lane])) mismatches++;
        }
    }
    return mismatches;
}
#else
int64_t rt_mlkem_modq_avx2_selfcheck(void) { return -1; }
#endif

#if defined(__aarch64__) || defined(_M_ARM64)
static inline int32x4_t mlkem_reduce4_neon(int32x4_t value) {
    const uint32x4_t positive = vreinterpretq_u32_s32(
        vaddq_s32(value, vdupq_n_s32(13635584)));
    const uint32x2_t reciprocal = vdup_n_u32(1290167);
    const uint64x2_t low_product = vmull_u32(
        vget_low_u32(positive), reciprocal);
    const uint64x2_t high_product = vmull_u32(
        vget_high_u32(positive), reciprocal);
    const uint32x4_t quotient = vcombine_u32(
        vmovn_u64(vshrq_n_u64(low_product, 32)),
        vmovn_u64(vshrq_n_u64(high_product, 32)));
    const uint32x4_t modulus = vdupq_n_u32(3329);
    uint32x4_t residue = vsubq_u32(
        positive, vmulq_u32(quotient, modulus));
    const uint32x4_t subtract_mask = vcgeq_u32(residue, modulus);
    residue = vsubq_u32(residue, vandq_u32(subtract_mask, modulus));
    return vreinterpretq_s32_u32(residue);
}

static void mlkem_butterfly4_neon(int32_t* lower, int32_t* upper,
                                  int32_t zeta, bool inverse) {
    int32x4_t lo = vld1q_s32(lower);
    int32x4_t hi = vld1q_s32(upper);
    int32x4_t zv = vdupq_n_s32(zeta);
    int32x4_t sum;
    int32x4_t product;
    if (inverse) {
        sum = vaddq_s32(lo, hi);
        product = vmulq_s32(vsubq_s32(hi, lo), zv);
    } else {
        product = vmulq_s32(hi, zv);
        sum = vaddq_s32(lo, product);
        product = vsubq_s32(lo, product);
    }
    vst1q_s32(lower, mlkem_reduce4_neon(sum));
    vst1q_s32(upper, mlkem_reduce4_neon(product));
}

static void mlkem_inverse_scale_neon(int32_t* coefficients) {
    const int32x4_t scale = vdupq_n_s32(3303);
    for (int i = 0; i < 256; i += 4) {
        const int32x4_t values = vld1q_s32(coefficients + i);
        vst1q_s32(coefficients + i,
            mlkem_reduce4_neon(vmulq_s32(values, scale)));
    }
}
#endif

#if defined(__riscv) && defined(__riscv_vector)
static vint32m1_t mlkem_reduce_rvv(vint32m1_t value, size_t vl) {
    const vint32m1_t positive = __riscv_vadd_vx_i32m1(
        value, 13635584, vl);
    const vint64m2_t product = __riscv_vwmul_vx_i64m2(
        positive, 1290167, vl);
    const vint32m1_t quotient = __riscv_vnsra_wx_i32m1(
        product, 32, vl);
    vint32m1_t residue = __riscv_vsub_vv_i32m1(
        positive, __riscv_vmul_vx_i32m1(quotient, 3329, vl), vl);
    const vint32m1_t reduced = __riscv_vsub_vx_i32m1(
        residue, 3329, vl);
    const vbool32_t subtract = __riscv_vmsge_vx_i32m1_b32(
        residue, 3329, vl);
    return __riscv_vmerge_vvm_i32m1(residue, reduced, subtract, vl);
}

static size_t mlkem_butterfly_rvv(int32_t* lower, int32_t* upper,
                                  size_t count, int32_t zeta, bool inverse,
                                  uint64_t* chunk_count) {
    size_t done = 0;
    uint64_t chunks = 0;
    while (done < count) {
        size_t vl = __riscv_vsetvl_e32m1(count - done);
        vint32m1_t lo = __riscv_vle32_v_i32m1(lower + done, vl);
        vint32m1_t hi = __riscv_vle32_v_i32m1(upper + done, vl);
        vint32m1_t sum;
        vint32m1_t product;
        if (inverse) {
            sum = __riscv_vadd_vv_i32m1(lo, hi, vl);
            product = __riscv_vmul_vx_i32m1(
                __riscv_vsub_vv_i32m1(hi, lo, vl), zeta, vl);
        } else {
            product = __riscv_vmul_vx_i32m1(hi, zeta, vl);
            sum = __riscv_vadd_vv_i32m1(lo, product, vl);
            product = __riscv_vsub_vv_i32m1(lo, product, vl);
        }
        __riscv_vse32_v_i32m1(
            lower + done, mlkem_reduce_rvv(sum, vl), vl);
        __riscv_vse32_v_i32m1(
            upper + done, mlkem_reduce_rvv(product, vl), vl);
        done += vl;
        chunks++;
    }
    if (chunk_count) *chunk_count = chunks;
    return done;
}

static void mlkem_inverse_scale_rvv(int32_t* coefficients) {
    size_t done = 0;
    while (done < 256) {
        const size_t vl = __riscv_vsetvl_e32m1(256 - done);
        const vint32m1_t values = __riscv_vle32_v_i32m1(
            coefficients + done, vl);
        const vint32m1_t products = __riscv_vmul_vx_i32m1(
            values, 3303, vl);
        __riscv_vse32_v_i32m1(
            coefficients + done, mlkem_reduce_rvv(products, vl), vl);
        done += vl;
    }
}
#endif

int64_t rt_mlkem_ntt_simd_backend(void) {
#if SIMD_CAN_AVX2
    return simd_detect_avx2() ? 1 : 0;
#elif defined(__aarch64__) || defined(_M_ARM64)
    return 2;
#elif defined(__riscv) && defined(__riscv_vector)
    return rt_simd_has_rvv() ? 3 : 0;
#else
    return 0;
#endif
}

int64_t rt_mlkem_ntt_simd_hits(void) {
    return g_mlkem_ntt_simd_hits > (uint64_t)INT64_MAX
        ? INT64_MAX : (int64_t)g_mlkem_ntt_simd_hits;
}

int64_t rt_mlkem_ntt_simd_observed_rvv_vlen_bits(void) {
    return g_mlkem_ntt_simd_observed_rvv_vlen_bits > (uint64_t)INT64_MAX
        ? INT64_MAX : (int64_t)g_mlkem_ntt_simd_observed_rvv_vlen_bits;
}

int64_t rt_mlkem_ntt_simd_reset(void) {
    g_mlkem_ntt_simd_hits = 0;
    g_mlkem_ntt_simd_observed_rvv_vlen_bits = 0;
    return 0;
}

static uint64_t mlkem_ntt_one(int32_t* f, bool inverse, int64_t backend) {
    uint64_t hits = 0;
    int k = inverse ? 127 : 1;
    int len = inverse ? 2 : 128;
    while (inverse ? len <= 128 : len >= 2) {
        for (int start = 0; start < 256; start += 2 * len) {
            int32_t zeta = g_mlkem_ntt_zetas[k];
            k += inverse ? -1 : 1;
            int j = start;
            const int end = start + len;
            while (j < end) {
                uint64_t executed_chunks = 0;
#if SIMD_CAN_AVX2
                if (backend == 1) {
                while (j + 8 <= end) {
                    mlkem_butterfly8_avx2(
                        f + j, f + j + len, zeta, inverse);
                    j += 8;
                    hits += 1;
                }
                }
#elif defined(__aarch64__) || defined(_M_ARM64)
                if (backend == 2) {
                while (j + 4 <= end) {
                    mlkem_butterfly4_neon(
                        f + j, f + j + len, zeta, inverse);
                    j += 4;
                    hits += 1;
                }
                }
#elif defined(__riscv) && defined(__riscv_vector)
                if (backend == 3 && j < end) {
                    j += (int)mlkem_butterfly_rvv(
                        f + j, f + j + len, (size_t)(end - j), zeta, inverse,
                        &executed_chunks);
                    hits += executed_chunks;
                    continue;
                }
#endif
                /* AVX2/NEON may consume the whole butterfly group above.
                 * Do not execute a scalar butterfly at j == end: that would
                 * overwrite the first lane of the next group. */
                if (j >= end) continue;
                int32_t lo = f[j];
                int32_t hi = f[j + len];
                if (inverse) {
                    f[j] = mlkem_modq_i64((int64_t)lo + hi);
                    f[j + len] = mlkem_modq_i64(
                        (int64_t)zeta * mlkem_modq_i64((int64_t)hi - lo));
                } else {
                    int32_t product = mlkem_modq_i64((int64_t)zeta * hi);
                    f[j] = mlkem_modq_i64((int64_t)lo + product);
                    f[j + len] = mlkem_modq_i64((int64_t)lo - product);
                }
                j++;
            }
        }
        len = inverse ? len * 2 : len / 2;
    }
    if (inverse) {
#if SIMD_CAN_AVX2
        if (backend == 1) {
            mlkem_inverse_scale_avx2(f);
        } else
#elif defined(__aarch64__) || defined(_M_ARM64)
        if (backend == 2) {
            mlkem_inverse_scale_neon(f);
        } else
#elif defined(__riscv) && defined(__riscv_vector)
        if (backend == 3) {
            mlkem_inverse_scale_rvv(f);
        } else
#endif
        {
            for (int i = 0; i < 256; i++)
                f[i] = mlkem_modq_i64((int64_t)f[i] * 3303);
        }
    }
    return hits;
}

SplArray* rt_mlkem_ntt_simd_batch(SplArray* coefficients, bool inverse) {
    if (!coefficients) return mlkem_new_i64_array(0);
    int64_t count = rt_array_len(coefficients);
    if (count < 0 || count % 256 != 0)
        return mlkem_new_i64_array(0);
    if (count == 0) return mlkem_new_i64_array(0);
    const int64_t* input = (const int64_t*)(uintptr_t)
        rt_array_data_ptr(coefficients);
    if (!input) return mlkem_new_i64_array(0);
    SplArray* result = mlkem_new_i64_array(count);
    if (!result) return NULL;
    int64_t* output = (int64_t*)(uintptr_t)rt_array_data_ptr(result);
    if (!output) return result;
    int64_t backend = rt_mlkem_ntt_simd_backend();
    uint64_t hits = 0;
    for (int64_t offset = 0; offset < count; offset += 256) {
        int32_t work[256];
        for (int64_t i = 0; i < 256; i++)
            work[i] = mlkem_modq_i64(
                rv_to_int((RuntimeValue)input[offset + i]));
        hits += mlkem_ntt_one(work, inverse, backend);
        for (int64_t i = 0; i < 256; i++)
            output[offset + i] = (int64_t)rv_from_int(work[i]);
        /* Coefficients can contain secret material. A volatile wipe prevents
         * the compiler from deleting cleanup of this bounded stack scratch. */
        volatile int32_t* wipe = work;
        for (int64_t i = 0; i < 256; i++) wipe[i] = 0;
    }
    if (hits > 0) {
#if defined(__riscv) && defined(__riscv_vector)
        if (backend == 3) {
            g_mlkem_ntt_simd_observed_rvv_vlen_bits =
                (uint64_t)__riscv_vsetvlmax_e32m1() * 32u;
        }
#endif
        if (UINT64_MAX - g_mlkem_ntt_simd_hits < hits)
            g_mlkem_ntt_simd_hits = UINT64_MAX;
        else
            g_mlkem_ntt_simd_hits += hits;
    }
    return result;
}

#endif /* !SIMPLE_SIMD_ENGINE2D_FREESTANDING */

/* MLKEM_SIMD_END */

#if SIMD_HAS_SSE2
static void engine2d_fill_u32_sse2(int64_t* data, int64_t count, int64_t color);
#endif

#if SIMD_CAN_AVX2
SIMPLE_RUNTIME_TARGET_AVX2
static void engine2d_fill_u32_avx2(int64_t* data, int64_t count, int64_t color);
#endif

#if SIMD_CAN_AVX512
SIMPLE_RUNTIME_TARGET_AVX512F
static void engine2d_fill_u32_avx512(int64_t* data, int64_t count, int64_t color);
#endif

#if defined(__riscv) && (__riscv_xlen == 64)
SIMPLE_RUNTIME_TARGET_RVV
static void engine2d_fill_u32_rvv(int64_t* data, int64_t count, int64_t color);
SIMPLE_RUNTIME_TARGET_RVV
static void engine2d_copy_u32_rvv(int64_t* dst, const int64_t* src, int64_t count);
#endif

/* ----------------------------------------------------------------------
 * engine2d row kernels (RETURN-style) — build and return a NEW array.
 *
 * The pure math uses raw packed int64_t lanes whose low 32 bits are ARGB
 * 0xAARRGGBB. SplArray entry points box those values for Simple's tagged-int
 * element storage. The static raw-buffer helpers
 * operate on int64_t* so they can be NEON-vectorized and unit-tested
 * directly; the SplArray entry points just allocate and delegate.
 * -------------------------------------------------------------------- */

static void engine2d_fill_into(int64_t* out, int64_t n, int64_t color) {
    int64_t color_word = color;
    int64_t i = 0;
#if defined(__aarch64__) || defined(_M_ARM64)
    uint64x2_t v = vdupq_n_u64((uint64_t)color_word);
    if (n >= 2) engine2d_record_simd_row_hit();
    for (; i + 2 <= n; i += 2) {
        vst1q_u64((uint64_t*)(void*)(out + i), v);
    }
#elif SIMD_CAN_AVX512 || SIMD_CAN_AVX2
#  if SIMD_CAN_AVX512
    if (n >= 8 && simd_detect_avx512f()) {
        engine2d_fill_u32_avx512(out, n, color_word);
        return;
    }
#  endif
#  if SIMD_CAN_AVX2
    if (simd_detect_avx2()) {
        engine2d_fill_u32_avx2(out, n, color_word);
        return;
    }
#  endif
    engine2d_fill_u32_sse2(out, n, color_word);
    return;
#elif SIMD_HAS_SSE2
    engine2d_fill_u32_sse2(out, n, color_word);
    return;
#elif defined(__riscv) && (__riscv_xlen == 64)
    if (rt_simd_has_rvv()) {
        engine2d_fill_u32_rvv(out, n, color_word);
        return;
    }
#endif
    for (; i < n; i++) {
        out[i] = color_word;
    }
}

static void engine2d_copy_into(int64_t* out, const int64_t* src, int64_t n) {
    int64_t i = 0;
#if defined(__aarch64__) || defined(_M_ARM64)
    if (n >= 2) engine2d_record_simd_row_hit();
    for (; i + 2 <= n; i += 2) {
        uint64x2_t v = vld1q_u64((const uint64_t*)(const void*)(src + i));
        vst1q_u64((uint64_t*)(void*)(out + i), v);
    }
#elif SIMD_CAN_AVX2
    memmove(out, src, (size_t)n * sizeof(int64_t));
    return;
#elif defined(__riscv) && (__riscv_xlen == 64)
    if (rt_simd_has_rvv()) {
        engine2d_copy_u32_rvv(out, src, n);
        return;
    }
#endif
    for (; i < n; i++) {
        out[i] = src[i];
    }
}

/* Chrome 159 (Skia) source-over of one straight-alpha 0xAARRGGBB pixel.
 * Opaque destination (the case a Chrome screenshot observes, fitted exactly):
 *   solid fill   : round(s*a/255) + ((d*(256-a)) >> 8)        (SkPMSrcOver)
 *   image/shader : round(s*a/255) + div255r(d*(255-a))          (lowp pipeline)
 * Translucent destination (no Chrome equivalent observed): straight-alpha
 * src-over, rounded. Twins: engine2d_simd_ops.rs / interpreter_extern/simd.rs
 * (`engine2d_blend_u32`) and color.spl (`blend` / `blend_solid`). */
static inline uint32_t engine2d_div255r(uint32_t v) {
    v += 128u;
    return (v + (v >> 8)) >> 8;
}

static inline uint32_t engine2d_blend_u32(uint32_t s, uint32_t d, int solid) {
    uint32_t sa = (s >> 24) & 0xFFu;
    if (sa == 255u) return s;
    if (sa == 0u) return d;
    uint32_t da = (d >> 24) & 0xFFu;
    uint32_t inv = 255u - sa;
    if (da == 0u) return s;
    if (da != 255u) {
        /* Skia's premultiplied 8-bit layer value, stored straight; it
         * round-trips exactly, so a group composite sees Chrome's value. */
        uint32_t dw = (da * inv + 127u) / 255u;
        uint32_t oa = sa + dw;
        uint32_t out = oa << 24;
        for (int shift = 16; shift >= 0; shift -= 8) {
            uint32_t p = (((s >> shift) & 0xFFu) * sa + 127u) / 255u
                + (((((d >> shift) & 0xFFu) * da + 127u) / 255u) * inv + 127u) / 255u;
            uint32_t v = (p * 255u + (oa >> 1)) / oa;
            out |= (v > 255u ? 255u : v) << shift;
        }
        return out;
    }
    uint32_t out = 0xFF000000u;
    for (int shift = 16; shift >= 0; shift -= 8) {
        uint32_t sc = (s >> shift) & 0xFFu;
        uint32_t dc = (d >> shift) & 0xFFu;
        uint32_t dterm = solid ? (dc * (inv + 1u)) >> 8 : engine2d_div255r(dc * inv);
        out |= ((sc * sa + 127u) / 255u + dterm) << shift;
    }
    return out;
}

/* Translucent-destination lanes of the vector bodies (engine2d_blend_u32's
 * `da != 255` branch, same rounding). Every intermediate is a round-to-nearest
 * /255 of a product <= 65025, i.e. div255r; the final straight value
 * (p*255 + oa/2) / oa divides by a per-pixel oa in 1..255, done as
 * (x * m) >> 24 with m = floor(2^24/oa) + 1. That is exact while
 * x * (m*oa - 2^24) < 2^24; m*oa - 2^24 <= oa <= 255 and x <= 256*255 + 127
 * (p <= oa + 1), so x * 255 <= 16,678,785 < 2^24. Index 0 is never used by a
 * translucent lane (oa >= sa >= 1). */
#if SIMD_CAN_AVX2
#define ENGINE2D_RECIP24(d) ((d) ? (uint32_t)(16777216u / (uint32_t)(d) + 1u) : 0u)
#define ENGINE2D_RECIP24_X8(b) \
    ENGINE2D_RECIP24(b), ENGINE2D_RECIP24(b + 1), ENGINE2D_RECIP24(b + 2), ENGINE2D_RECIP24(b + 3), \
    ENGINE2D_RECIP24(b + 4), ENGINE2D_RECIP24(b + 5), ENGINE2D_RECIP24(b + 6), ENGINE2D_RECIP24(b + 7)
#define ENGINE2D_RECIP24_X32(b) \
    ENGINE2D_RECIP24_X8(b), ENGINE2D_RECIP24_X8(b + 8), ENGINE2D_RECIP24_X8(b + 16), ENGINE2D_RECIP24_X8(b + 24)
static const uint32_t engine2d_recip24[256] = {
    ENGINE2D_RECIP24_X32(0), ENGINE2D_RECIP24_X32(32), ENGINE2D_RECIP24_X32(64), ENGINE2D_RECIP24_X32(96),
    ENGINE2D_RECIP24_X32(128), ENGINE2D_RECIP24_X32(160), ENGINE2D_RECIP24_X32(192), ENGINE2D_RECIP24_X32(224),
};
#endif

/* Image-rule src-over (blend_row / blend_span composite source images). */
static inline int64_t engine2d_blend_pixel(int64_t s, int64_t d) {
    return (int64_t)(uint64_t)engine2d_blend_u32(
        (uint32_t)(uint64_t)s, (uint32_t)(uint64_t)d, 0);
}

/* ----------------------------------------------------------------------
 * Vector src-over. Every ISA body computes the OPAQUE-destination rule of
 * engine2d_blend_u32 on 16-bit lanes:
 *   src term   round(s*a/255) = div255r(s*a)
 *   image dst  div255r(d*(255-a))          div255r(v) = (v+128 + ((v+128)>>8)) >> 8
 *   solid dst  (d*(256-a)) >> 8
 * (each product <= 65280 and each sum <= 255, so u16 lanes are exact), then
 * patches sa==255 -> s and sa==0 -> d with lane selects, and hands the rare
 * translucent-destination lanes to the scalar engine2d_blend_u32. Bit
 * equality with the scalar rule is pinned by the per-ISA check in
 * test/09_baselines/engine2d_simd/engine2d_simd_span_test.c.
 *
 * Lanes are int64 words: `shift` 0 = raw packed pixel, 3 = boxed Simple
 * pixel (engine2d_box_pixel). `dst_or` is ORed into every destination pixel
 * first (0xFF000000 for the percent kernel, which treats dst as opaque).
 * -------------------------------------------------------------------- */
static inline int engine2d_blend_lane_needs_scalar(uint32_t s, uint32_t d) {
    uint32_t sa = s >> 24;
    return sa != 0u && sa != 255u && (d >> 24) != 255u;
}

#if defined(__aarch64__) || defined(_M_ARM64)
static inline uint8x8_t engine2d_div255r_n_neon(uint16x8_t v) {
    uint16x8_t t = vaddq_u16(v, vdupq_n_u16(128));
    return vshrn_n_u16(vsraq_n_u16(t, t, 8), 8);
}

static inline uint32x4_t engine2d_blend4_neon(uint32x4_t s, uint32x4_t d, int solid) {
    static const uint8_t alpha_idx[16] = {3, 3, 3, 3, 7, 7, 7, 7,
                                          11, 11, 11, 11, 15, 15, 15, 15};
    uint8x16_t sb = vreinterpretq_u8_u32(s);
    uint8x16_t db = vreinterpretq_u8_u32(d);
    uint8x16_t ab = vqtbl1q_u8(sb, vld1q_u8(alpha_idx));
    uint8x16_t ib = vmvnq_u8(ab);
    uint8x8_t src_lo = engine2d_div255r_n_neon(vmull_u8(vget_low_u8(sb), vget_low_u8(ab)));
    uint8x8_t src_hi = engine2d_div255r_n_neon(vmull_high_u8(sb, ab));
    uint16x8_t dp_lo = vmull_u8(vget_low_u8(db), vget_low_u8(ib));
    uint16x8_t dp_hi = vmull_high_u8(db, ib);
    uint8x8_t dst_lo, dst_hi;
    if (solid) {
        dst_lo = vshrn_n_u16(vaddw_u8(dp_lo, vget_low_u8(db)), 8);
        dst_hi = vshrn_n_u16(vaddw_high_u8(dp_hi, db), 8);
    } else {
        dst_lo = engine2d_div255r_n_neon(dp_lo);
        dst_hi = engine2d_div255r_n_neon(dp_hi);
    }
    uint32x4_t r = vorrq_u32(
        vreinterpretq_u32_u8(vaddq_u8(vcombine_u8(src_lo, src_hi), vcombine_u8(dst_lo, dst_hi))),
        vdupq_n_u32(0xFF000000u));
    uint32x4_t sa = vshrq_n_u32(s, 24);
    r = vbslq_u32(vceqq_u32(sa, vdupq_n_u32(255u)), s, r);
    return vbslq_u32(vceqq_u32(sa, vdupq_n_u32(0u)), d, r);
}

static inline uint32x4_t engine2d_load4_neon(const int64_t* p, int shift) {
    uint64x2_t a = vld1q_u64((const uint64_t*)(const void*)p);
    uint64x2_t b = vld1q_u64((const uint64_t*)(const void*)(p + 2));
    if (shift) return vcombine_u32(vshrn_n_u64(a, 3), vshrn_n_u64(b, 3));
    return vcombine_u32(vmovn_u64(a), vmovn_u64(b));
}

static inline void engine2d_store4_neon(int64_t* p, uint32x4_t v, int shift) {
    uint64x2_t a = shift ? vshll_n_u32(vget_low_u32(v), 3) : vmovl_u32(vget_low_u32(v));
    uint64x2_t b = shift ? vshll_high_n_u32(v, 3) : vmovl_high_u32(v);
    vst1q_u64((uint64_t*)(void*)p, a);
    vst1q_u64((uint64_t*)(void*)(p + 2), b);
}

static int64_t engine2d_blend_lanes_neon(int64_t* out, const int64_t* dst,
                                         const int64_t* src, int64_t n,
                                         uint32_t const_src, int use_const,
                                         int solid, int shift, uint32_t dst_or) {
    int64_t i = 0;
    uint32x4_t cs = vdupq_n_u32(const_src);
    uint32x4_t dor = vdupq_n_u32(dst_or);
    for (; i + 4 <= n; i += 4) {
        uint32x4_t s = use_const ? cs : engine2d_load4_neon(src + i, shift);
        uint32x4_t d = vorrq_u32(engine2d_load4_neon(dst + i, shift), dor);
        uint32x4_t r = engine2d_blend4_neon(s, d, solid);
        uint32x4_t sa = vshrq_n_u32(s, 24);
        uint32x4_t odd = vandq_u32(
            vmvnq_u32(vceqq_u32(vshrq_n_u32(d, 24), vdupq_n_u32(255u))),
            vandq_u32(vmvnq_u32(vceqq_u32(sa, vdupq_n_u32(0u))),
                      vmvnq_u32(vceqq_u32(sa, vdupq_n_u32(255u)))));
        if (vmaxvq_u32(odd)) {
            uint32_t sw[4], dw[4], rw[4];
            vst1q_u32(sw, s);
            vst1q_u32(dw, d);
            vst1q_u32(rw, r);
            for (int k = 0; k < 4; k++)
                if (engine2d_blend_lane_needs_scalar(sw[k], dw[k]))
                    rw[k] = engine2d_blend_u32(sw[k], dw[k], solid);
            r = vld1q_u32(rw);
        }
        engine2d_store4_neon(out + i, r, shift);
    }
    return i;
}
#endif

#if SIMD_HAS_SSE2
static inline __m128i engine2d_div255r_epu16_sse2(__m128i v) {
    __m128i t = _mm_add_epi16(v, _mm_set1_epi16(128));
    return _mm_srli_epi16(_mm_add_epi16(t, _mm_srli_epi16(t, 8)), 8);
}

static inline __m128i engine2d_blend_half_sse2(__m128i s16, __m128i d16, int solid) {
    __m128i a16 = _mm_shufflehi_epi16(_mm_shufflelo_epi16(s16, 0xFF), 0xFF);
    __m128i inv = _mm_sub_epi16(_mm_set1_epi16(255), a16);
    __m128i src = engine2d_div255r_epu16_sse2(_mm_mullo_epi16(s16, a16));
    __m128i dst = solid
        ? _mm_srli_epi16(_mm_mullo_epi16(d16, _mm_add_epi16(inv, _mm_set1_epi16(1))), 8)
        : engine2d_div255r_epu16_sse2(_mm_mullo_epi16(d16, inv));
    return _mm_add_epi16(src, dst);
}

/* 4 pixels; *odd gets the movemask of translucent-destination lanes. */
static inline __m128i engine2d_blend4_sse2(__m128i s, __m128i d, int solid, int* odd) {
    __m128i z = _mm_setzero_si128();
    __m128i lo = engine2d_blend_half_sse2(_mm_unpacklo_epi8(s, z), _mm_unpacklo_epi8(d, z), solid);
    __m128i hi = engine2d_blend_half_sse2(_mm_unpackhi_epi8(s, z), _mm_unpackhi_epi8(d, z), solid);
    __m128i r = _mm_or_si128(_mm_packus_epi16(lo, hi), _mm_set1_epi32((int)0xFF000000u));
    __m128i sa = _mm_srli_epi32(s, 24);
    __m128i m255 = _mm_cmpeq_epi32(sa, _mm_set1_epi32(255));
    __m128i m0 = _mm_cmpeq_epi32(sa, z);
    __m128i dop = _mm_cmpeq_epi32(_mm_srli_epi32(d, 24), _mm_set1_epi32(255));
    r = _mm_or_si128(_mm_and_si128(m255, s), _mm_andnot_si128(m255, r));
    r = _mm_or_si128(_mm_and_si128(m0, d), _mm_andnot_si128(m0, r));
    *odd = 0xF & ~_mm_movemask_ps(_mm_castsi128_ps(_mm_or_si128(_mm_or_si128(m255, m0), dop)));
    return r;
}

static inline __m128i engine2d_load4_sse2(const int64_t* p, int shift) {
    __m128i a = _mm_loadu_si128((const __m128i*)(const void*)p);
    __m128i b = _mm_loadu_si128((const __m128i*)(const void*)(p + 2));
    if (shift) {
        a = _mm_srli_epi64(a, 3);
        b = _mm_srli_epi64(b, 3);
    }
    return _mm_unpacklo_epi64(_mm_shuffle_epi32(a, _MM_SHUFFLE(2, 0, 2, 0)),
                              _mm_shuffle_epi32(b, _MM_SHUFFLE(2, 0, 2, 0)));
}

static inline void engine2d_store4_sse2(int64_t* p, __m128i v, int shift) {
    __m128i z = _mm_setzero_si128();
    __m128i a = _mm_unpacklo_epi32(v, z);
    __m128i b = _mm_unpackhi_epi32(v, z);
    if (shift) {
        a = _mm_slli_epi64(a, 3);
        b = _mm_slli_epi64(b, 3);
    }
    _mm_storeu_si128((__m128i*)(void*)p, a);
    _mm_storeu_si128((__m128i*)(void*)(p + 2), b);
}

static int64_t engine2d_blend_lanes_sse2(int64_t* out, const int64_t* dst,
                                         const int64_t* src, int64_t n,
                                         uint32_t const_src, int use_const,
                                         int solid, int shift, uint32_t dst_or) {
    int64_t i = 0;
    __m128i cs = _mm_set1_epi32((int)const_src);
    __m128i dor = _mm_set1_epi32((int)dst_or);
    for (; i + 4 <= n; i += 4) {
        __m128i s = use_const ? cs : engine2d_load4_sse2(src + i, shift);
        __m128i d = _mm_or_si128(engine2d_load4_sse2(dst + i, shift), dor);
        int odd = 0;
        __m128i r = engine2d_blend4_sse2(s, d, solid, &odd);
        if (odd) {
            uint32_t sw[4], dw[4], rw[4];
            _mm_storeu_si128((__m128i*)(void*)sw, s);
            _mm_storeu_si128((__m128i*)(void*)dw, d);
            _mm_storeu_si128((__m128i*)(void*)rw, r);
            for (int k = 0; k < 4; k++)
                if (odd & (1 << k)) rw[k] = engine2d_blend_u32(sw[k], dw[k], solid);
            r = _mm_loadu_si128((const __m128i*)(const void*)rw);
        }
        engine2d_store4_sse2(out + i, r, shift);
    }
    return i;
}
#endif

#if SIMD_CAN_AVX2
SIMPLE_RUNTIME_TARGET_AVX2
static inline __m256i engine2d_div255r_epu16_avx2(__m256i v) {
    __m256i t = _mm256_add_epi16(v, _mm256_set1_epi16(128));
    return _mm256_srli_epi16(_mm256_add_epi16(t, _mm256_srli_epi16(t, 8)), 8);
}

SIMPLE_RUNTIME_TARGET_AVX2
static inline __m256i engine2d_blend_half_avx2(__m256i s16, __m256i d16, int solid) {
    __m256i a16 = _mm256_shufflehi_epi16(_mm256_shufflelo_epi16(s16, 0xFF), 0xFF);
    __m256i inv = _mm256_sub_epi16(_mm256_set1_epi16(255), a16);
    __m256i src = engine2d_div255r_epu16_avx2(_mm256_mullo_epi16(s16, a16));
    __m256i dst = solid
        ? _mm256_srli_epi16(_mm256_mullo_epi16(d16, _mm256_add_epi16(inv, _mm256_set1_epi16(1))), 8)
        : engine2d_div255r_epu16_avx2(_mm256_mullo_epi16(d16, inv));
    return _mm256_add_epi16(src, dst);
}

SIMPLE_RUNTIME_TARGET_AVX2
static inline __m256i engine2d_load8_avx2(const int64_t* p, int shift) {
    const __m256i even = _mm256_setr_epi32(0, 2, 4, 6, 0, 2, 4, 6);
    __m256i a = _mm256_loadu_si256((const __m256i*)(const void*)p);
    __m256i b = _mm256_loadu_si256((const __m256i*)(const void*)(p + 4));
    if (shift) {
        a = _mm256_srli_epi64(a, 3);
        b = _mm256_srli_epi64(b, 3);
    }
    __m128i lo = _mm256_castsi256_si128(_mm256_permutevar8x32_epi32(a, even));
    __m128i hi = _mm256_castsi256_si128(_mm256_permutevar8x32_epi32(b, even));
    return _mm256_inserti128_si256(_mm256_castsi128_si256(lo), hi, 1);
}

SIMPLE_RUNTIME_TARGET_AVX2
static inline void engine2d_store8_avx2(int64_t* p, __m256i v, int shift) {
    __m256i a = _mm256_cvtepu32_epi64(_mm256_castsi256_si128(v));
    __m256i b = _mm256_cvtepu32_epi64(_mm256_extracti128_si256(v, 1));
    if (shift) {
        a = _mm256_slli_epi64(a, 3);
        b = _mm256_slli_epi64(b, 3);
    }
    _mm256_storeu_si256((__m256i*)(void*)p, a);
    _mm256_storeu_si256((__m256i*)(void*)(p + 4), b);
}

SIMPLE_RUNTIME_TARGET_AVX2
static inline __m256i engine2d_div255r_epu32_avx2(__m256i v) {
    __m256i t = _mm256_add_epi32(v, _mm256_set1_epi32(128));
    return _mm256_srli_epi32(_mm256_add_epi32(t, _mm256_srli_epi32(t, 8)), 8);
}

/* engine2d_blend_u32's translucent-destination branch on 8 lanes (valid for
 * sa in 1..254, da in 1..254; the caller selects the other cases). */
SIMPLE_RUNTIME_TARGET_AVX2
static inline __m256i engine2d_blend_translucent8_avx2(__m256i s, __m256i d) {
    const __m256i c255 = _mm256_set1_epi32(255);
    const __m256i sa = _mm256_srli_epi32(s, 24);
    const __m256i da = _mm256_srli_epi32(d, 24);
    const __m256i inv = _mm256_sub_epi32(c255, sa);
    const __m256i oa = _mm256_add_epi32(sa, engine2d_div255r_epu32_avx2(_mm256_mullo_epi32(da, inv)));
    const __m256i half = _mm256_srli_epi32(oa, 1);
    const __m256i m = _mm256_i32gather_epi32((const int*)(const void*)engine2d_recip24,
                                             _mm256_and_si256(oa, c255), 4);
    const __m256i m_odd = _mm256_srli_epi64(m, 32);
    __m256i out = _mm256_slli_epi32(oa, 24);
    for (int shift = 16; shift >= 0; shift -= 8) {
        const __m256i sc = _mm256_and_si256(_mm256_srli_epi32(s, shift), c255);
        const __m256i dc = _mm256_and_si256(_mm256_srli_epi32(d, shift), c255);
        const __m256i dpre = engine2d_div255r_epu32_avx2(_mm256_mullo_epi32(dc, da));
        const __m256i p = _mm256_add_epi32(
            engine2d_div255r_epu32_avx2(_mm256_mullo_epi32(sc, sa)),
            engine2d_div255r_epu32_avx2(_mm256_mullo_epi32(dpre, inv)));
        const __m256i x = _mm256_add_epi32(_mm256_mullo_epi32(p, c255), half);
        /* (x * m) >> 24 on even and odd 32-bit lanes through 64-bit products. */
        const __m256i q_even = _mm256_srli_epi64(_mm256_mul_epu32(x, m), 24);
        const __m256i q_odd = _mm256_slli_epi64(
            _mm256_srli_epi64(_mm256_mul_epu32(_mm256_srli_epi64(x, 32), m_odd), 24), 32);
        const __m256i q = _mm256_blend_epi32(q_even, q_odd, 0xAA);
        out = _mm256_or_si256(out, _mm256_slli_epi32(_mm256_min_epu32(q, c255), shift));
    }
    return out;
}

SIMPLE_RUNTIME_TARGET_AVX2
static int64_t engine2d_blend_lanes_avx2(int64_t* out, const int64_t* dst,
                                         const int64_t* src, int64_t n,
                                         uint32_t const_src, int use_const,
                                         int solid, int shift, uint32_t dst_or) {
    int64_t i = 0;
    const __m256i z = _mm256_setzero_si256();
    const __m256i ff = _mm256_set1_epi32(255);
    __m256i cs = _mm256_set1_epi32((int)const_src);
    __m256i dor = _mm256_set1_epi32((int)dst_or);
    for (; i + 8 <= n; i += 8) {
        __m256i s = use_const ? cs : engine2d_load8_avx2(src + i, shift);
        __m256i d = _mm256_or_si256(engine2d_load8_avx2(dst + i, shift), dor);
        __m256i lo = engine2d_blend_half_avx2(_mm256_unpacklo_epi8(s, z), _mm256_unpacklo_epi8(d, z), solid);
        __m256i hi = engine2d_blend_half_avx2(_mm256_unpackhi_epi8(s, z), _mm256_unpackhi_epi8(d, z), solid);
        __m256i r = _mm256_or_si256(_mm256_packus_epi16(lo, hi), _mm256_set1_epi32((int)0xFF000000u));
        __m256i sa = _mm256_srli_epi32(s, 24);
        __m256i m255 = _mm256_cmpeq_epi32(sa, ff);
        __m256i m0 = _mm256_cmpeq_epi32(sa, z);
        __m256i dop = _mm256_cmpeq_epi32(_mm256_srli_epi32(d, 24), ff);
        r = _mm256_blendv_epi8(r, s, m255);
        r = _mm256_blendv_epi8(r, d, m0);
        int odd = 0xFF & ~_mm256_movemask_ps(_mm256_castsi256_ps(
            _mm256_or_si256(_mm256_or_si256(m255, m0), dop)));
        if (odd) {
            /* Translucent destination: da == 0 keeps s, else the layer rule. */
            __m256i t = _mm256_blendv_epi8(engine2d_blend_translucent8_avx2(s, d), s,
                                           _mm256_cmpeq_epi32(_mm256_srli_epi32(d, 24), z));
            __m256i keep = _mm256_or_si256(_mm256_or_si256(m255, m0), dop);
            r = _mm256_blendv_epi8(t, r, keep);
        }
        engine2d_store8_avx2(out + i, r, shift);
    }
    return i;
}
#endif

#if SIMD_CAN_AVX512
SIMPLE_RUNTIME_TARGET_AVX512BW
static inline __m512i engine2d_div255r_epu16_avx512(__m512i v) {
    __m512i t = _mm512_add_epi16(v, _mm512_set1_epi16(128));
    return _mm512_srli_epi16(_mm512_add_epi16(t, _mm512_srli_epi16(t, 8)), 8);
}

SIMPLE_RUNTIME_TARGET_AVX512BW
static inline __m512i engine2d_blend_half_avx512(__m512i s16, __m512i d16, int solid) {
    __m512i a16 = _mm512_shufflehi_epi16(_mm512_shufflelo_epi16(s16, 0xFF), 0xFF);
    __m512i inv = _mm512_sub_epi16(_mm512_set1_epi16(255), a16);
    __m512i src = engine2d_div255r_epu16_avx512(_mm512_mullo_epi16(s16, a16));
    __m512i dst = solid
        ? _mm512_srli_epi16(_mm512_mullo_epi16(d16, _mm512_add_epi16(inv, _mm512_set1_epi16(1))), 8)
        : engine2d_div255r_epu16_avx512(_mm512_mullo_epi16(d16, inv));
    return _mm512_add_epi16(src, dst);
}

SIMPLE_RUNTIME_TARGET_AVX512BW
static inline __m512i engine2d_load16_avx512(const int64_t* p, int shift) {
    __m512i a = _mm512_loadu_si512((const void*)p);
    __m512i b = _mm512_loadu_si512((const void*)(p + 8));
    if (shift) {
        a = _mm512_srli_epi64(a, 3);
        b = _mm512_srli_epi64(b, 3);
    }
    __m256i lo = _mm512_cvtepi64_epi32(a);
    __m256i hi = _mm512_cvtepi64_epi32(b);
    return _mm512_inserti64x4(_mm512_castsi256_si512(lo), hi, 1);
}

SIMPLE_RUNTIME_TARGET_AVX512BW
static inline void engine2d_store16_avx512(int64_t* p, __m512i v, int shift) {
    __m512i a = _mm512_cvtepu32_epi64(_mm512_castsi512_si256(v));
    __m512i b = _mm512_cvtepu32_epi64(_mm512_extracti64x4_epi64(v, 1));
    if (shift) {
        a = _mm512_slli_epi64(a, 3);
        b = _mm512_slli_epi64(b, 3);
    }
    _mm512_storeu_si512((void*)p, a);
    _mm512_storeu_si512((void*)(p + 8), b);
}

SIMPLE_RUNTIME_TARGET_AVX512BW
static int64_t engine2d_blend_span_avx512(int64_t* out, const int64_t* dst,
                                         const int64_t* src, int64_t n,
                                         uint32_t const_src, int use_const,
                                         int solid, int shift, uint32_t dst_or) {
    int64_t i = 0;
    const __m512i z = _mm512_setzero_si512();
    const __m512i ff = _mm512_set1_epi32(255);
    const __m512i cs = _mm512_set1_epi32((int)const_src);
    const __m512i dor = _mm512_set1_epi32((int)dst_or);
    for (; i + 16 <= n; i += 16) {
        __m512i s = use_const ? cs : engine2d_load16_avx512(src + i, shift);
        __m512i d = _mm512_or_si512(engine2d_load16_avx512(dst + i, shift), dor);
        __m512i lo = engine2d_blend_half_avx512(_mm512_unpacklo_epi8(s, z), _mm512_unpacklo_epi8(d, z), solid);
        __m512i hi = engine2d_blend_half_avx512(_mm512_unpackhi_epi8(s, z), _mm512_unpackhi_epi8(d, z), solid);
        __m512i r = _mm512_or_si512(_mm512_packus_epi16(lo, hi), _mm512_set1_epi32((int)0xFF000000u));
        __m512i sa = _mm512_srli_epi32(s, 24);
        __mmask16 m255 = _mm512_cmpeq_epi32_mask(sa, ff);
        __mmask16 m0 = _mm512_cmpeq_epi32_mask(sa, z);
        __mmask16 dop = _mm512_cmpeq_epi32_mask(_mm512_srli_epi32(d, 24), ff);
        r = _mm512_mask_mov_epi32(r, m255, s);
        r = _mm512_mask_mov_epi32(r, m0, d);
        uint16_t odd = (uint16_t)(~(m255 | m0 | dop) & 0xFFFFu);
        if (odd) {
            /* Translucent destination: the AVX2 layer rule on each half;
               da == 0 keeps s. */
            __m512i t = _mm512_inserti64x4(
                _mm512_castsi256_si512(engine2d_blend_translucent8_avx2(
                    _mm512_castsi512_si256(s), _mm512_castsi512_si256(d))),
                engine2d_blend_translucent8_avx2(_mm512_extracti64x4_epi64(s, 1),
                                                 _mm512_extracti64x4_epi64(d, 1)), 1);
            t = _mm512_mask_mov_epi32(t, _mm512_cmpeq_epi32_mask(_mm512_srli_epi32(d, 24), z), s);
            r = _mm512_mask_mov_epi32(r, (__mmask16)odd, t);
        }
        engine2d_store16_avx512(out + i, r, shift);
    }
    return i;
}
#endif

#if defined(__riscv) && defined(__riscv_vector)
static inline vuint32m1_t engine2d_div255r_rvv(vuint32m1_t v, size_t vl) {
    vuint32m1_t t = __riscv_vadd_vx_u32m1(v, 128u, vl);
    return __riscv_vsrl_vx_u32m1(
        __riscv_vadd_vv_u32m1(t, __riscv_vsrl_vx_u32m1(t, 8, vl), vl), 8, vl);
}

static int64_t engine2d_blend_lanes_rvv(int64_t* out, const int64_t* dst,
                                        const int64_t* src, int64_t n,
                                        uint32_t const_src, int use_const,
                                        int solid, int shift, uint32_t dst_or) {
    int64_t i = 0;
    while (i < n) {
        size_t vl = __riscv_vsetvl_e32m1((size_t)(n - i));
        vuint32m1_t s = use_const
            ? __riscv_vmv_v_x_u32m1(const_src, vl)
            : __riscv_vnsrl_wx_u32m1(
                  __riscv_vle64_v_u64m2((const uint64_t*)(const void*)(src + i), vl),
                  (size_t)shift, vl);
        vuint32m1_t d = __riscv_vor_vx_u32m1(
            __riscv_vnsrl_wx_u32m1(
                __riscv_vle64_v_u64m2((const uint64_t*)(const void*)(dst + i), vl),
                (size_t)shift, vl),
            dst_or, vl);
        vuint32m1_t sa = __riscv_vsrl_vx_u32m1(s, 24, vl);
        vuint32m1_t inv = __riscv_vrsub_vx_u32m1(sa, 255u, vl);
        vuint32m1_t r = __riscv_vmv_v_x_u32m1(0xFF000000u, vl);
        for (int sh = 0; sh <= 16; sh += 8) {
            vuint32m1_t sc = __riscv_vand_vx_u32m1(__riscv_vsrl_vx_u32m1(s, (size_t)sh, vl), 255u, vl);
            vuint32m1_t dc = __riscv_vand_vx_u32m1(__riscv_vsrl_vx_u32m1(d, (size_t)sh, vl), 255u, vl);
            vuint32m1_t st = engine2d_div255r_rvv(__riscv_vmul_vv_u32m1(sc, sa, vl), vl);
            vuint32m1_t dt = solid
                ? __riscv_vsrl_vx_u32m1(__riscv_vmul_vv_u32m1(
                      dc, __riscv_vadd_vx_u32m1(inv, 1u, vl), vl), 8, vl)
                : engine2d_div255r_rvv(__riscv_vmul_vv_u32m1(dc, inv, vl), vl);
            r = __riscv_vor_vv_u32m1(r, __riscv_vsll_vx_u32m1(
                __riscv_vadd_vv_u32m1(st, dt, vl), (size_t)sh, vl), vl);
        }
        r = __riscv_vmerge_vvm_u32m1(r, s, __riscv_vmseq_vx_u32m1_b32(sa, 255u, vl), vl);
        r = __riscv_vmerge_vvm_u32m1(r, d, __riscv_vmseq_vx_u32m1_b32(sa, 0u, vl), vl);
        vbool32_t odd = __riscv_vmand_mm_b32(
            __riscv_vmsne_vx_u32m1_b32(__riscv_vsrl_vx_u32m1(d, 24, vl), 255u, vl),
            __riscv_vmand_mm_b32(__riscv_vmsne_vx_u32m1_b32(sa, 0u, vl),
                                 __riscv_vmsne_vx_u32m1_b32(sa, 255u, vl), vl), vl);
        vuint64m2_t wide = __riscv_vsll_vx_u64m2(
            __riscv_vwaddu_vx_u64m2(r, 0u, vl), (size_t)shift, vl);
        __riscv_vse64_v_u64m2((uint64_t*)(void*)(out + i), wide, vl);
        if (__riscv_vcpop_m_b32(odd, vl) != 0) {
            for (size_t k = 0; k < vl; k++) {
                int64_t j = i + (int64_t)k;
                uint32_t sw = use_const ? const_src
                    : (uint32_t)((uint64_t)src[j] >> shift);
                uint32_t dw = (uint32_t)((uint64_t)dst[j] >> shift) | dst_or;
                if (engine2d_blend_lane_needs_scalar(sw, dw))
                    out[j] = (int64_t)((uint64_t)engine2d_blend_u32(sw, dw, solid) << shift);
            }
        }
        i += (int64_t)vl;
    }
    return i;
}
#elif defined(__riscv) && (__riscv_xlen == 64)
SIMPLE_RUNTIME_TARGET_RVV
static int64_t engine2d_blend_lanes_rvv(int64_t* out, const int64_t* dst,
                                        const int64_t* src, int64_t n,
                                        uint32_t const_src, int use_const,
                                        int solid, int shift, uint32_t dst_or) {
    /* Generic rv64gc builds without <riscv_vector.h> keep opaque-fill fast paths
     * vectorized via engine2d_fill_u32_rvv / engine2d_copy_u32_rvv while
     * falling back cleanly to the exact scalar blend loop here. */
    (void)out; (void)dst; (void)src; (void)n;
    (void)const_src; (void)use_const; (void)solid; (void)shift; (void)dst_or;
    return 0;
}
#endif

/* Blend n lanes: vector body for the widest compiled/detected ISA, then a
 * scalar tail with the same rule. Records a SIMD row hit when n >= 2. */
static void engine2d_blend_lanes(int64_t* out, const int64_t* dst,
                                 const int64_t* src, int64_t n,
                                 uint32_t const_src, int use_const, int solid,
                                 int shift, uint32_t dst_or) {
    int64_t i = 0;
#if defined(__riscv) && (__riscv_xlen == 64) && !defined(__riscv_vector)
    if (n >= 2 && rt_simd_has_rvv()) engine2d_record_simd_row_hit();
#else
    if (n >= 2) engine2d_record_simd_row_hit();
#endif
#if defined(__aarch64__) || defined(_M_ARM64)
    i = shift ? engine2d_blend_lanes_neon(out, dst, src, n, const_src, use_const, solid, 3, dst_or)
              : engine2d_blend_lanes_neon(out, dst, src, n, const_src, use_const, solid, 0, dst_or);
#elif SIMD_CAN_AVX512 || SIMD_CAN_AVX2
#  if SIMD_CAN_AVX512
    if (n >= 16 && simd_detect_avx512bw()) {
        i = engine2d_blend_span_avx512(out, dst, src, n, const_src, use_const, solid, shift, dst_or);
        if (i < n && (n - i) >= 8 && simd_detect_avx2())
            i += engine2d_blend_lanes_avx2(out + i, dst + i, src ? src + i : NULL, n - i, const_src, use_const, solid, shift, dst_or);
    } else
#  endif
#  if SIMD_CAN_AVX2
    if (simd_detect_avx2())
        i = engine2d_blend_lanes_avx2(out, dst, src, n, const_src, use_const, solid, shift, dst_or);
    else
#  endif
        i = engine2d_blend_lanes_sse2(out, dst, src, n, const_src, use_const, solid, shift, dst_or);
#elif SIMD_HAS_SSE2
    i = engine2d_blend_lanes_sse2(out, dst, src, n, const_src, use_const, solid, shift, dst_or);
#elif defined(__riscv) && (__riscv_xlen == 64)
    if (rt_simd_has_rvv())
        i = engine2d_blend_lanes_rvv(out, dst, src, n, const_src, use_const, solid, shift, dst_or);
#endif
    for (; i < n; i++) {
        uint32_t s = use_const ? const_src : (uint32_t)((uint64_t)src[i] >> shift);
        uint32_t d = (uint32_t)((uint64_t)dst[i] >> shift) | dst_or;
        out[i] = (int64_t)((uint64_t)engine2d_blend_u32(s, d, solid) << shift);
    }
}

static void engine2d_blend_into(int64_t* out, const int64_t* dst,
                                const int64_t* src, int64_t n) {
    engine2d_blend_lanes(out, dst, src, n, 0u, 0, 0, 0, 0u);
}

#if !defined(SIMPLE_SIMD_ENGINE2D_FREESTANDING)
static SplArray* engine2d_new_pixel_array(int64_t n) {
    if (n < 0) n = 0;
    SplArray* a = rt_array_new_uninit(n);
    if (!a) return NULL;
    rt_array_set_len_known(rt_array_header_ptr(a), n);
    return a;
}

typedef struct Engine2dFillChunk {
    int64_t* out;
    int64_t width;
    int64_t begin_row;
    int64_t end_row;
    int64_t color;
} Engine2dFillChunk;

static void engine2d_partition_rows(int64_t rows, int64_t workers, int64_t index,
                                    int64_t* begin, int64_t* end) {
    int64_t quotient = rows / workers;
    int64_t remainder = rows % workers;
    *begin = index * quotient + (index < remainder ? index : remainder);
    *end = *begin + quotient + (index < remainder ? 1 : 0);
}

static void engine2d_fill_chunk(const Engine2dFillChunk* chunk) {
    int64_t offset = chunk->begin_row * chunk->width;
    int64_t count = (chunk->end_row - chunk->begin_row) * chunk->width;
    engine2d_fill_into(chunk->out + offset, count, chunk->color);
}

#if defined(_WIN32) || defined(_WIN64)
static DWORD WINAPI engine2d_fill_worker(LPVOID arg) {
    engine2d_fill_chunk((const Engine2dFillChunk*)arg);
    return 0;
}
#else
static void* engine2d_fill_worker(void* arg) {
    engine2d_fill_chunk((const Engine2dFillChunk*)arg);
    return NULL;
}
#endif

SplArray* rt_engine2d_simd_fill_row_u32(int64_t count, int64_t color) {
    int64_t n = count;
    int64_t color_word = engine2d_box_pixel((uint32_t)color);
    SplArray* a = engine2d_new_pixel_array(n);
    /* NULL here means a caller-visible refusal (invalid or oversized count),
     * not an allocation bug: keep it NULL, the .spl extern is declared [u32]?. */
    if (!a) return NULL;
    if (n <= 0) return SIMPLE_RT_NONNULL("rt_engine2d_simd_fill_row_u32", a);
    int64_t* out = (int64_t*)(uintptr_t)rt_array_data_ptr(a);
    if (!out) return SIMPLE_RT_NONNULL("rt_engine2d_simd_fill_row_u32", a);
    engine2d_fill_into(out, n, color_word);
    return SIMPLE_RT_NONNULL("rt_engine2d_simd_fill_row_u32", a);
}

SplArray* rt_simd_fill_row_u32(int64_t count, int64_t color) {
    return rt_engine2d_simd_fill_row_u32(count, color);
}

SplArray* rt_engine2d_simd_fill_rows_u32(int64_t width, int64_t height,
                                         int64_t color, int64_t worker_limit) {
    if (width <= 0 || height <= 0) return engine2d_new_pixel_array(0);
    if (width > INT64_MAX / height) return NULL;

    int64_t total = width * height;
    SplArray* a = engine2d_new_pixel_array(total);
    if (!a) return NULL;

    int64_t* out = (int64_t*)(uintptr_t)rt_array_data_ptr(a);
    if (!out) return a;

    int64_t workers = worker_limit < 1 ? 1 : worker_limit;
    if (workers > height) workers = height;
    if (workers > 8) workers = 8;

    Engine2dFillChunk chunks[8];
    for (int64_t i = 0; i < workers; i++) {
        chunks[i].out = out;
        chunks[i].width = width;
        chunks[i].color = engine2d_box_pixel((uint32_t)color);
        engine2d_partition_rows(height, workers, i,
                                &chunks[i].begin_row, &chunks[i].end_row);
    }

    int64_t thread_count = workers - 1;
    unsigned char created[7] = {0};
#if defined(_WIN32) || defined(_WIN64)
    HANDLE threads[7];
#else
    pthread_t threads[7];
#endif
    for (int64_t i = 1; i < workers; i++) {
#if defined(_WIN32) || defined(_WIN64)
        threads[i - 1] = CreateThread(NULL, 0, engine2d_fill_worker,
                                      &chunks[i], 0, NULL);
        if (threads[i - 1]) {
            created[i - 1] = 1;
        } else {
            engine2d_fill_chunk(&chunks[i]);
        }
#else
        if (SIMPLE_XRAY_STARTUP_PTHREAD_CREATE_V1(&threads[i - 1], NULL, engine2d_fill_worker,
                           &chunks[i]) == 0) {
            created[i - 1] = 1;
        } else {
            engine2d_fill_chunk(&chunks[i]);
        }
#endif
    }

    engine2d_fill_chunk(&chunks[0]);

    for (int64_t i = 0; i < thread_count; i++) {
        if (!created[i]) continue;
#if defined(_WIN32) || defined(_WIN64)
        if (WaitForSingleObject(threads[i], INFINITE) != WAIT_OBJECT_0) abort();
        CloseHandle(threads[i]);
#else
        if (pthread_join(threads[i], NULL) != 0) abort();
#endif
    }
    return a;
}

SplArray* rt_engine2d_simd_copy_row_u32(SplArray* src) {
    int64_t n = rt_array_len(src);
    SplArray* a = engine2d_new_pixel_array(n);
    if (!a) return SIMPLE_RT_NONNULL("rt_engine2d_simd_copy_row_u32", NULL);
    if (n <= 0) return SIMPLE_RT_NONNULL("rt_engine2d_simd_copy_row_u32", a);
    const int64_t* src_data = (const int64_t*)(uintptr_t)rt_array_data_ptr(src);
    int64_t* out = (int64_t*)(uintptr_t)rt_array_data_ptr(a);
    if (!out || !src_data) return SIMPLE_RT_NONNULL("rt_engine2d_simd_copy_row_u32", a);
    engine2d_copy_into(out, src_data, n);
    return SIMPLE_RT_NONNULL("rt_engine2d_simd_copy_row_u32", a);
}

SplArray* rt_simd_copy_row_u32(SplArray* src) {
    return rt_engine2d_simd_copy_row_u32(src);
}

SplArray* rt_engine2d_simd_blend_row_u32(SplArray* dst, SplArray* src) {
    int64_t dn = rt_array_len(dst);
    int64_t sn = rt_array_len(src);
    int64_t n = dn < sn ? dn : sn;
    SplArray* a = engine2d_new_pixel_array(n);
    if (!a) return SIMPLE_RT_NONNULL("rt_engine2d_simd_blend_row_u32", NULL);
    if (n <= 0) return SIMPLE_RT_NONNULL("rt_engine2d_simd_blend_row_u32", a);
    const int64_t* dst_data = (const int64_t*)(uintptr_t)rt_array_data_ptr(dst);
    const int64_t* src_data = (const int64_t*)(uintptr_t)rt_array_data_ptr(src);
    int64_t* out = (int64_t*)(uintptr_t)rt_array_data_ptr(a);
    if (!out || !dst_data || !src_data) return SIMPLE_RT_NONNULL("rt_engine2d_simd_blend_row_u32", a);
    if ((uint64_t)n <= SIZE_MAX / sizeof(int64_t)) {
        int64_t* raw_dst = (int64_t*)malloc((size_t)n * sizeof(int64_t));
        int64_t* raw_src = (int64_t*)malloc((size_t)n * sizeof(int64_t));
        if (raw_dst && raw_src) {
            for (int64_t i = 0; i < n; i++) {
                raw_dst[i] = engine2d_unbox_pixel(dst_data[i]);
                raw_src[i] = engine2d_unbox_pixel(src_data[i]);
            }
            engine2d_blend_into(raw_dst, raw_dst, raw_src, n);
            for (int64_t i = 0; i < n; i++) {
                out[i] = engine2d_box_pixel((uint32_t)raw_dst[i]);
            }
            free(raw_src);
            free(raw_dst);
            return SIMPLE_RT_NONNULL("rt_engine2d_simd_blend_row_u32", a);
        }
        free(raw_src);
        free(raw_dst);
    }
    for (int64_t i = 0; i < n; i++) {
        uint32_t dst_pixel = engine2d_unbox_pixel(dst_data[i]);
        uint32_t src_pixel = engine2d_unbox_pixel(src_data[i]);
        out[i] = engine2d_box_pixel((uint32_t)engine2d_blend_pixel(src_pixel, dst_pixel));
    }
    return SIMPLE_RT_NONNULL("rt_engine2d_simd_blend_row_u32", a);
}
#endif /* !SIMPLE_SIMD_ENGINE2D_FREESTANDING */

#if SIMD_HAS_SSE2
static void engine2d_fill_u32_sse2(int64_t* data, int64_t count, int64_t color) {
    __m128i v = _mm_set_epi64x(color, color);
    int64_t i = 0;
    if (count >= 2) engine2d_record_simd_row_hit();
    for (; i + 2 <= count; i += 2) {
        _mm_storeu_si128((__m128i*)(void*)(data + i), v);
    }
    for (; i < count; i++) {
        data[i] = color;
    }
}
#endif

#if SIMD_CAN_AVX2
SIMPLE_RUNTIME_TARGET_AVX2
static void engine2d_fill_u32_avx2(int64_t* data, int64_t count, int64_t color) {
    __m256i v = _mm256_set1_epi64x(color);
    int64_t i = 0;
    if (count >= 4) engine2d_record_simd_row_hit();
    for (; i + 4 <= count; i += 4) {
        _mm256_storeu_si256((__m256i*)(void*)(data + i), v);
    }
    for (; i < count; i++) {
        data[i] = color;
    }
}

#endif

#if SIMD_CAN_AVX512
SIMPLE_RUNTIME_TARGET_AVX512F
static void engine2d_fill_u32_avx512(int64_t* data, int64_t count, int64_t color) {
    __m512i v = _mm512_set1_epi64(color);
    int64_t i = 0;
    if (count >= 8) engine2d_record_simd_row_hit();
    for (; i + 8 <= count; i += 8) {
        _mm512_storeu_si512((void*)(data + i), v);
    }
    if (i + 4 <= count) {
        _mm256_storeu_si256((__m256i*)(void*)(data + i), _mm512_castsi512_si256(v));
        i += 4;
    }
    if (i + 2 <= count) {
        _mm_storeu_si128((__m128i*)(void*)(data + i), _mm512_castsi512_si128(v));
        i += 2;
    }
    for (; i < count; i++) {
        data[i] = color;
    }
}
#endif

#if defined(__riscv) && defined(__riscv_vector)
SIMPLE_RUNTIME_TARGET_RVV
static void engine2d_fill_u32_rvv(int64_t* data, int64_t count, int64_t color) {
    engine2d_record_simd_row_hit();
    int64_t i = 0;
    while (i < count) {
        size_t vl = __riscv_vsetvl_e64m8((size_t)(count - i));
        vint64m8_t v = __riscv_vmv_v_x_i64m8(color, vl);
        __riscv_vse64_v_i64m8(data + i, v, vl);
        i += (int64_t)vl;
    }
}

SIMPLE_RUNTIME_TARGET_RVV
static void engine2d_copy_u32_rvv(int64_t* dst, const int64_t* src, int64_t count) {
    engine2d_record_simd_row_hit();
    int64_t i = 0;
    while (i < count) {
        size_t vl = __riscv_vsetvl_e64m8((size_t)(count - i));
        vint64m8_t v = __riscv_vle64_v_i64m8(src + i, vl);
        __riscv_vse64_v_i64m8(dst + i, v, vl);
        i += (int64_t)vl;
    }
}
#elif defined(__riscv) && (__riscv_xlen == 64)
SIMPLE_RUNTIME_TARGET_RVV
static void engine2d_fill_u32_rvv(int64_t* data, int64_t count, int64_t color) {
    if (count >= 2) engine2d_record_simd_row_hit();
    int64_t i = 0;
    while (i < count) {
        size_t vl;
        __asm__ volatile(
            ".option push\n"
            ".option arch, +v\n"
            "vsetvli %0, %1, e64, m8, ta, ma\n"
            "vmv.v.x v8, %2\n"
            "vse64.v v8, (%3)\n"
            ".option pop\n"
            : "=&r"(vl)
            : "r"((size_t)(count - i)), "r"(color), "r"(data + i)
            : "memory"
        );
        i += (int64_t)vl;
    }
}

SIMPLE_RUNTIME_TARGET_RVV
static void engine2d_copy_u32_rvv(int64_t* dst, const int64_t* src, int64_t count) {
    if (count >= 2) engine2d_record_simd_row_hit();
    int64_t i = 0;
    while (i < count) {
        size_t vl;
        __asm__ volatile(
            ".option push\n"
            ".option arch, +v\n"
            "vsetvli %0, %1, e64, m8, ta, ma\n"
            "vle64.v v8, (%2)\n"
            "vse64.v v8, (%3)\n"
            ".option pop\n"
            : "=&r"(vl)
            : "r"((size_t)(count - i)), "r"(src + i), "r"(dst + i)
            : "memory"
        );
        i += (int64_t)vl;
    }
}
#endif

#if !defined(SIMPLE_SIMD_ENGINE2D_FREESTANDING)
int64_t rt_engine2d_simd_fill_u32(SplArray* dst, int64_t offset, int64_t count, int64_t color) {
    int64_t off = 0;
    int64_t n = 0;
    if (!engine2d_span_bounds(dst, offset, count, &off, &n)) return 0;

    int64_t* data = (int64_t*)(uintptr_t)rt_array_data_ptr(dst);
    if (!data) return 0;
    int64_t color_word = engine2d_box_pixel((uint32_t)color);

#if SIMD_CAN_AVX512 || SIMD_CAN_AVX2
#  if SIMD_CAN_AVX512
    if (n >= 8 && simd_detect_avx512f()) {
        engine2d_fill_u32_avx512(data + off, n, color_word);
        return n;
    }
#  endif
#  if SIMD_CAN_AVX2
    if (simd_detect_avx2()) {
        engine2d_fill_u32_avx2(data + off, n, color_word);
        return n;
    }
#  endif
    engine2d_fill_u32_sse2(data + off, n, color_word);
    return n;
#elif SIMD_HAS_SSE2
    engine2d_fill_u32_sse2(data + off, n, color_word);
    return n;
#elif defined(__riscv) && (__riscv_xlen == 64)
    if (rt_simd_has_rvv()) {
        engine2d_fill_u32_rvv(data + off, n, color_word);
        return n;
    }
#elif defined(__aarch64__) || defined(_M_ARM64)
    engine2d_fill_into(data + off, n, color_word);
    return n;
#endif

    for (int64_t i = 0; i < n; i++) {
        data[off + i] = color_word;
    }
    return n;
}

SplArray* rt_engine2d_simd_fill_span_u32(SplArray* dst, int64_t offset,
                                         int64_t count, int64_t color) {
    rt_engine2d_simd_fill_u32(dst, offset, count, color);
    return dst;
}

int64_t rt_engine2d_simd_copy_u32(SplArray* dst, int64_t dst_off, SplArray* src,
                                  int64_t src_off, int64_t count) {
    int64_t d_off = 0;
    int64_t n = 0;
    if (!engine2d_span_bounds(dst, dst_off, count, &d_off, &n)) return 0;

    int64_t s_off = 0;
    int64_t src_n = 0;
    if (!engine2d_span_bounds(src, src_off, n, &s_off, &src_n)) return 0;
    if (src_n < n) n = src_n;

    int64_t* dst_data = (int64_t*)(uintptr_t)rt_array_data_ptr(dst);
    const int64_t* src_data = (const int64_t*)(uintptr_t)rt_array_data_ptr(src);
    if (!dst_data || !src_data || n <= 0) return 0;

    const int64_t* src_start = src_data + s_off;
    int64_t* dst_start = dst_data + d_off;
    if (dst_data == src_data && dst_start < src_start + n && src_start < dst_start + n) {
        memmove(dst_start, src_start, (size_t)n * sizeof(int64_t));
        return n;
    }

#if SIMD_CAN_AVX2
    memmove(dst_start, src_start, (size_t)n * sizeof(int64_t));
    return n;
#elif defined(__riscv) && (__riscv_xlen == 64)
    if (rt_simd_has_rvv()) {
        engine2d_copy_u32_rvv(dst_start, src_start, n);
        return n;
    }
#elif defined(__aarch64__) || defined(_M_ARM64)
    engine2d_copy_into(dst_start, src_start, n);
    return n;
#endif

    memmove(dst_start, src_start, (size_t)n * sizeof(int64_t));
    return n;
}

SplArray* rt_engine2d_simd_copy_span_u32(SplArray* dst, int64_t dst_off,
                                         SplArray* src, int64_t src_off,
                                         int64_t count) {
    rt_engine2d_simd_copy_u32(dst, dst_off, src, src_off, count);
    return dst;
}

/* Blend boxed Simple pixels in place: a source span, or one constant colour
 * (use_const). `solid` selects the solid-fill rule (constant colour) over the
 * image rule; see engine2d_blend_u32. */
static void engine2d_blend_boxed(int64_t* dst, const int64_t* src, int64_t n,
                                 uint32_t const_src, int use_const, int solid) {
    engine2d_blend_lanes(dst, dst, src, n, const_src, use_const, solid, 3, 0u);
}

/* Blend src[src_off..src_off+n) over dst[dst_off..dst_off+n) in place,
 * image-rule src-over (engine2d_blend_u32). No malloc — matches
 * fill_span/copy_span's in-place convention, not blend_row's
 * malloc-two-scratch-buffers convention. */
SplArray* rt_engine2d_simd_blend_span_u32(SplArray* dst, int64_t dst_off,
                                          SplArray* src, int64_t src_off,
                                          int64_t count) {
    int64_t d_off = 0, n = 0;
    if (!engine2d_span_bounds(dst, dst_off, count, &d_off, &n)) return dst;
    int64_t s_off = 0, sn = 0;
    if (!engine2d_span_bounds(src, src_off, n, &s_off, &sn)) return dst;
    if (sn < n) n = sn;
    int64_t* dst_data = (int64_t*)(uintptr_t)rt_array_data_ptr(dst);
    const int64_t* src_data = (const int64_t*)(uintptr_t)rt_array_data_ptr(src);
    if (!dst_data || !src_data) return dst;
    int backwards = (dst_data == src_data && d_off > s_off &&
                     d_off - s_off < n);
    if (!backwards) {
        engine2d_blend_boxed(dst_data + d_off, src_data + s_off, n, 0u, 0, 0);
        return dst;
    }
    for (int64_t step = 0; step < n; step++) {
        int64_t i = n - 1 - step;
        uint32_t s = engine2d_unbox_pixel(src_data[s_off + i]);
        uint32_t d = engine2d_unbox_pixel(dst_data[d_off + i]);
        dst_data[d_off + i] = engine2d_box_pixel(engine2d_blend_u32(s, d, 0));
    }
    return dst;
}

/* Blend one constant colour over dst[offset..offset+count) in place,
 * solid-fill-rule src-over (engine2d_blend_u32). No src array, no malloc. */
SplArray* rt_engine2d_simd_blend_const_span_u32(SplArray* dst, int64_t offset,
                                                int64_t count, int64_t const_color) {
    int64_t off = 0, n = 0;
    if (!engine2d_span_bounds(dst, offset, count, &off, &n)) return dst;
    int64_t* dst_data = (int64_t*)(uintptr_t)rt_array_data_ptr(dst);
    if (!dst_data) return dst;
    uint32_t s = (uint32_t)(uint64_t)const_color;
    uint32_t sa = (s >> 24) & 0xFFu;
    if (sa == 0u) return dst;
    if (sa == 255u) {
        engine2d_fill_into(dst_data + off, n, engine2d_box_pixel(s));
        return dst;
    }
    engine2d_blend_boxed(dst_data + off, NULL, n, s, 1, 1);
    return dst;
}

/* ---------------------------------------------------------------------------
 * Percent-opacity constant-colour span blend (web renderer row kernel).
 *
 * Native twin of the interpreter bridge
 * `rt_engine2d_blend_const_span_pct_u32` in
 * src/compiler_rust/compiler/src/interpreter_extern/simd.rs. Both must stay
 * bit-identical to `blend_opacity` in
 * src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_primitives.spl.
 *
 * The colour is opaque; the percent becomes Chrome's 8-bit paint alpha
 * round(pct*255/100), then the solid-fill rule of engine2d_blend_u32 over an
 * opaque destination (output alpha 255, as before).
 * ------------------------------------------------------------------------- */
SplArray* rt_engine2d_blend_const_span_pct_u32(SplArray* dst, int64_t offset,
                                               int64_t count, int64_t color,
                                               int64_t opacity_pct) {
    int64_t off = 0, n = 0;
    if (!engine2d_span_bounds(dst, offset, count, &off, &n)) return dst;
    int64_t* dst_data = (int64_t*)(uintptr_t)rt_array_data_ptr(dst);
    if (!dst_data) return dst;

    uint32_t s = (uint32_t)(uint64_t)color;
    if (opacity_pct >= 100) {
        engine2d_fill_into(dst_data + off, n, engine2d_box_pixel(s));
        return dst;
    }
    if (opacity_pct <= 0) return dst;

    uint32_t a = ((uint32_t)opacity_pct * 255u + 50u) / 100u;
    uint32_t src = (a << 24) | (s & 0x00FFFFFFu);
    engine2d_blend_lanes(dst_data + off, dst_data + off, NULL, n, src, 1, 1, 3,
                         0xFF000000u);
    return dst;
}

/* ---------------------------------------------------------------------------
 * DB row-bitmap word kernels and byte-span scans — native twins.
 *
 * These MUST exist here, not only in the interpreter registry. The seed's
 * linker (`check_no_fake_rt_stubs`) refuses to fabricate a stub for an `rt_*`
 * name, so an extern with no native twin makes every native build that reaches
 * it fail to link — and `simd_scan.spl` is pulled in by http_core.spl and
 * db/accel.spl, i.e. by every HTTP and DB consumer.
 *
 * Semantics mirror the Rust bridges in interpreter_extern/simd.rs exactly,
 * including the zero-extend rule for indices past the end of an operand.
 * ------------------------------------------------------------------------- */

static int db_bitmap_span(SplArray* array, int64_t limit, int64_t* out_n) {
    if (!array || limit <= 0) return 0;
    int64_t len = rt_array_len(array);
    if (limit > len) return 0;
    *out_n = limit;
    return 1;
}

/* Default C authority keeps scalar/AVX2; optional AVX512 lives in providers. */
#define DB_BITMAP_AND_BODY                                       for (int64_t i = 0; i < n; i++) {                                uint32_t a = engine2d_unbox_pixel(l[i]);                     uint32_t b = engine2d_unbox_pixel(r[i]);                     o[i] = engine2d_box_pixel(a & b);                        }

#if SIMD_CAN_AVX2
SIMPLE_RUNTIME_TARGET_AVX2
static void db_bitmap_and_avx2(const int64_t* l, const int64_t* r, int64_t* o, int64_t n) {
    int64_t i = 0;
    const __m256i mask32 = _mm256_set1_epi64x((long long)0xFFFFFFFFLL);
    for (; i + 4 <= n; i += 4) {
        __m256i a = _mm256_loadu_si256((const __m256i*)(l + i));
        __m256i b = _mm256_loadu_si256((const __m256i*)(r + i));
        __m256i t = _mm256_and_si256(a, b);
        t = _mm256_srli_epi64(t, 3);
        t = _mm256_and_si256(t, mask32);
        t = _mm256_slli_epi64(t, 3);
        _mm256_storeu_si256((__m256i*)(o + i), t);
    }
    for (; i < n; i++) {
        uint32_t a = engine2d_unbox_pixel(l[i]);
        uint32_t b = engine2d_unbox_pixel(r[i]);
        o[i] = engine2d_box_pixel(a & b);
    }
}
#endif

static void db_bitmap_and_scalar(const int64_t* l, const int64_t* r, int64_t* o, int64_t n) {
    DB_BITMAP_AND_BODY
}

static void db_bitmap_and_dispatch(const int64_t* l, const int64_t* r, int64_t* o, int64_t n) {
#if SIMD_CAN_AVX2
    if (rt_simd_has_avx2()) {
        db_bitmap_and_avx2(l, r, o, n);
        return;
    }
#endif
    db_bitmap_and_scalar(l, r, o, n);
}

SplArray* rt_db_bitmap_and_u32(SplArray* lhs, SplArray* rhs, int64_t limit) {
    int64_t n = 0;
    if (!db_bitmap_span(lhs, limit, &n)) return NULL;
    if (!db_bitmap_span(rhs, limit, &n)) return NULL;
    SplArray* out = rt_array_new_uninit(n);
    if (!out) return NULL;
    const int64_t* l = (const int64_t*)(uintptr_t)rt_array_data_ptr(lhs);
    const int64_t* r = (const int64_t*)(uintptr_t)rt_array_data_ptr(rhs);
    int64_t* o = (int64_t*)(uintptr_t)rt_array_data_ptr(out);
    if (!l || !r || !o) return NULL;
    db_bitmap_and_dispatch(l, r, o, n);
    return out;
}

SplArray* rt_db_bitmap_or_u32(SplArray* lhs, SplArray* rhs, int64_t limit,
                              int64_t lhs_words, int64_t rhs_words) {
    if (limit <= 0) return NULL;
    int64_t ll = lhs ? rt_array_len(lhs) : 0;
    int64_t rl = rhs ? rt_array_len(rhs) : 0;
    int64_t lw = lhs_words < ll ? lhs_words : ll;
    int64_t rw = rhs_words < rl ? rhs_words : rl;
    if (lw < 0) lw = 0;
    if (rw < 0) rw = 0;
    SplArray* out = rt_array_new_uninit(limit);
    if (!out) return NULL;
    const int64_t* l = lhs ? (const int64_t*)(uintptr_t)rt_array_data_ptr(lhs) : NULL;
    const int64_t* r = rhs ? (const int64_t*)(uintptr_t)rt_array_data_ptr(rhs) : NULL;
    int64_t* o = (int64_t*)(uintptr_t)rt_array_data_ptr(out);
    if (!o) return NULL;
    for (int64_t i = 0; i < limit; i++) {
        uint32_t a = (l && i < lw) ? engine2d_unbox_pixel(l[i]) : 0u;
        uint32_t b = (r && i < rw) ? engine2d_unbox_pixel(r[i]) : 0u;
        o[i] = engine2d_box_pixel(a | b);
    }
    return out;
}

SplArray* rt_db_bitmap_andnot_u32(SplArray* lhs, SplArray* rhs, int64_t limit,
                                  int64_t rhs_words) {
    int64_t n = 0;
    if (!db_bitmap_span(lhs, limit, &n)) return NULL;
    int64_t rl = rhs ? rt_array_len(rhs) : 0;
    int64_t rw = rhs_words < rl ? rhs_words : rl;
    if (rw < 0) rw = 0;
    SplArray* out = rt_array_new_uninit(n);
    if (!out) return NULL;
    const int64_t* l = (const int64_t*)(uintptr_t)rt_array_data_ptr(lhs);
    const int64_t* r = rhs ? (const int64_t*)(uintptr_t)rt_array_data_ptr(rhs) : NULL;
    int64_t* o = (int64_t*)(uintptr_t)rt_array_data_ptr(out);
    if (!l || !o) return NULL;
    for (int64_t i = 0; i < n; i++) {
        uint32_t a = engine2d_unbox_pixel(l[i]);
        uint32_t b = (r && i < rw) ? engine2d_unbox_pixel(r[i]) : 0u;
        o[i] = engine2d_box_pixel(a & (0xFFFFFFFFu ^ b));
    }
    return out;
}

int64_t rt_simd_find_byte_span(SplArray* bytes, int64_t start, int64_t needle) {
    if (!bytes || start < 0) return -1;
    int64_t len = rt_array_len(bytes);
    if (start >= len) return -1;
    /* A [u8] has TWO representations and this kernel serves both: packed bytes
       (RT_CORE_ARRAY_FLAG_BYTES) in the native runtime, one tagged int64 slot
       per element when boxed. The comment that used to sit here asserted the
       tagged form unconditionally, so in a NATIVE binary this read byte values
       out of slot-sized strides and never matched anything — measured,
       `simd_find_byte` returned -1 for every input while the interpreter's
       Rust twin returned the correct offsets.
       That is not a slow path or a fallback: `_crlf_from` (http_core.spl:234)
       is how an HTTP server finds header boundaries, so a natively built
       server could not locate a single CRLF. Resolve the representation from
       the array instead of assuming it. */
    const int packed = rt_array_is_byte_packed(bytes);
    const uint8_t* bp = (const uint8_t*)(uintptr_t)rt_array_data_ptr(bytes);
    const int64_t* p = (const int64_t*)(uintptr_t)rt_array_data_ptr(bytes);
    if (!bp || !p) return -1;
    uint32_t target = (uint32_t)(needle & 0xFF);
    for (int64_t i = start; i < len; i++) {
        uint32_t v = packed ? (uint32_t)bp[i]
                            : (engine2d_unbox_pixel(p[i]) & 0xFFu);
        if (v == target) return i;
    }
    return -1;
}

int64_t rt_simd_bytes_equal_span(SplArray* lhs, int64_t lhs_start,
                                 SplArray* rhs, int64_t rhs_start, int64_t len) {
    if (!lhs || !rhs || lhs_start < 0 || rhs_start < 0 || len < 0) return 0;
    if (lhs_start + len > rt_array_len(lhs)) return 0;
    if (rhs_start + len > rt_array_len(rhs)) return 0;
    /* Same two representations as rt_simd_find_byte_span, and each side is
       resolved independently: nothing requires both arguments to be stored the
       same way. */
    const int lhs_packed = rt_array_is_byte_packed(lhs);
    const int rhs_packed = rt_array_is_byte_packed(rhs);
    const uint8_t* abp = (const uint8_t*)(uintptr_t)rt_array_data_ptr(lhs);
    const uint8_t* bbp = (const uint8_t*)(uintptr_t)rt_array_data_ptr(rhs);
    const int64_t* a = (const int64_t*)(uintptr_t)rt_array_data_ptr(lhs);
    const int64_t* b = (const int64_t*)(uintptr_t)rt_array_data_ptr(rhs);
    if (!a || !b || !abp || !bbp) return 0;
    for (int64_t i = 0; i < len; i++) {
        uint32_t av = lhs_packed ? (uint32_t)abp[lhs_start + i]
                                 : (engine2d_unbox_pixel(a[lhs_start + i]) & 0xFFu);
        uint32_t bv = rhs_packed ? (uint32_t)bbp[rhs_start + i]
                                 : (engine2d_unbox_pixel(b[rhs_start + i]) & 0xFFu);
        if (av != bv) return 0;
    }
    return 1;
}

/* ---------------------------------------------------------------------------
 * Glyph mask-blend span — native twin of rt_engine2d_blend_mask_span_u32.
 *
 * Mirrors blit_glyph (font_rasterizer.spl): straight-alpha src-over with
 * FLOOR /255, always writing opaque alpha and ignoring the destination's.
 * That is neither the percent blend (/100 +50) nor the general Porter-Duff
 * path; confusing them shifts every glyph pixel.
 *
 * Returns ONLY the blended span, matching the Rust bridge's ABI — returning
 * the whole destination would make the cost O(rows x buffer).
 * ------------------------------------------------------------------------- */

SplArray* rt_engine2d_blend_mask_span_u32(SplArray* dst, int64_t offset,
                                          SplArray* mask, int64_t mask_offset,
                                          int64_t count, int64_t color) {
    if (!dst || !mask || offset < 0 || mask_offset < 0 || count <= 0) return NULL;
    if (offset + count > rt_array_len(dst)) return NULL;
    if (mask_offset + count > rt_array_len(mask)) return NULL;

    const int64_t* dst_data = (const int64_t*)(uintptr_t)rt_array_data_ptr(dst);
    const int64_t* mask_data = (const int64_t*)(uintptr_t)rt_array_data_ptr(mask);
    if (!dst_data || !mask_data) return NULL;

    SplArray* out = rt_array_new_uninit(count);
    if (!out) return NULL;
    int64_t* o = (int64_t*)(uintptr_t)rt_array_data_ptr(out);
    if (!o) return NULL;

    uint32_t s = (uint32_t)(uint64_t)color;
    uint32_t fg_r = (s >> 16) & 255u;
    uint32_t fg_g = (s >> 8) & 255u;
    uint32_t fg_b = s & 255u;

    /* A [u8] is PACKED BYTES in the native runtime and tagged int64 slots in
       the boxed one, and this kernel serves both. Reading the wrong one blends
       every glyph pixel against garbage — measured 819 mismatches out of 1640
       in a native binary, while the interpreter path stayed green because it
       uses the Rust twin. Resolve it from the array itself rather than
       assuming. */
    const int mask_packed = rt_array_is_byte_packed(mask);
    const uint8_t* mask_bytes = (const uint8_t*)(uintptr_t)rt_array_data_ptr(mask);
    for (int64_t i = 0; i < count; i++) {
        uint32_t a = mask_packed
            ? (uint32_t)mask_bytes[mask_offset + i]
            : (engine2d_unbox_pixel(mask_data[mask_offset + i]) & 255u);
        /* Zero coverage preserves the entire original pixel, including alpha. */
        if (a == 0) { o[i] = dst_data[offset + i]; continue; }
        uint32_t inv = 255u - a;
        uint32_t d = engine2d_unbox_pixel(dst_data[offset + i]);
        uint32_t r = (fg_r * a + ((d >> 16) & 255u) * inv) / 255u;
        uint32_t g = (fg_g * a + ((d >> 8) & 255u) * inv) / 255u;
        uint32_t b = (fg_b * a + (d & 255u) * inv) / 255u;
        o[i] = engine2d_box_pixel(0xff000000u | (r << 16) | (g << 8) | b);
    }
    return out;
}

/* ---------------------------------------------------------------------------
 * Soft box-shadow coverage span — native twin of
 * rt_engine2d_blend_cov_span_u32.
 *
 * Mirrors fb_soft_box_shadow's inner blend exactly: `/256` FLOOR with alpha in
 * 0..=256 inclusive, and `cov == 0` skips the pixel entirely rather than
 * blending with a == 0. This is NOT the mask twin above (/255, inv = 255 - a)
 * nor the percent blend (/100 + 50); at a == 128 this computes
 * (s*128 + d*128)/256 where the mask path computes (s*128 + d*127)/255, so
 * substituting either shifts every partially covered shadow pixel.
 *
 * cov_y and alpha arrive packed as cov_y * 1024 + alpha, keeping the ABI at
 * six arguments; both are bounded well below 1024 by construction.
 *
 * Returns ONLY the blended span, matching the Rust bridge's ABI — returning
 * the whole destination would make the cost O(rows x buffer).
 * ------------------------------------------------------------------------- */

SplArray* rt_engine2d_blend_cov_span_u32(SplArray* dst, int64_t offset,
                                         SplArray* colcov, int64_t count,
                                         int64_t cov_y_and_alpha, int64_t color) {
    if (!dst || !colcov || offset < 0 || count <= 0 || cov_y_and_alpha < 0) return NULL;
    if (offset + count > rt_array_len(dst)) return NULL;
    if (count > rt_array_len(colcov)) return NULL;

    const int64_t* dst_data = (const int64_t*)(uintptr_t)rt_array_data_ptr(dst);
    const int64_t* cov_data = (const int64_t*)(uintptr_t)rt_array_data_ptr(colcov);
    if (!dst_data || !cov_data) return NULL;

    SplArray* out = rt_array_new_uninit(count);
    if (!out) return NULL;
    int64_t* o = (int64_t*)(uintptr_t)rt_array_data_ptr(out);
    if (!o) return NULL;

    int64_t cov_y = cov_y_and_alpha / 1024;
    int64_t alpha = cov_y_and_alpha % 1024;
    uint32_t s = (uint32_t)(uint64_t)color;
    int64_t sr = (int64_t)((s >> 16) & 255u);
    int64_t sg = (int64_t)((s >> 8) & 255u);
    int64_t sb = (int64_t)(s & 255u);

    for (int64_t i = 0; i < count; i++) {
        /* SplArray stores one tagged int64_t slot per element, so an [i32]
           must be read slot-wise and unboxed rather than as packed words. */
        /* Coverage slots contain signed i32 values; restore their sign. */
        int64_t cc = (int64_t)(int32_t)engine2d_unbox_pixel(cov_data[i]);
        uint32_t d = engine2d_unbox_pixel(dst_data[offset + i]);
        int64_t cov = (cc * cov_y) / 256;
        if (cov <= 0) {
            o[i] = engine2d_box_pixel(d);
            continue;
        }
        int64_t a = (cov * alpha) / 255;
        if (a > 256) a = 256;
        int64_t inv = 256 - a;
        int64_t r = (sr * a + (int64_t)((d >> 16) & 255u) * inv) / 256;
        int64_t g = (sg * a + (int64_t)((d >> 8) & 255u) * inv) / 256;
        int64_t b = (sb * a + (int64_t)(d & 255u) * inv) / 256;
        o[i] = engine2d_box_pixel(0xff000000u | ((uint32_t)r << 16)
                                  | ((uint32_t)g << 8) | (uint32_t)b);
    }
    return out;
}

/* ---------------------------------------------------------------------------
 * Separable box blur of one rect — native twin of oracle_box_blur_rect
 * (src/lib/common/gpu/engine2d/scalar_oracle.spl), the rule of the glass
 * material: the window is clipped to the source, the divisor is the number of
 * samples inside it, and every channel (alpha included) is a truncating
 * integer mean. The vertical pass averages the truncated horizontal pixels.
 *
 * Both passes reduce to one byte primitive: out[i] = (sum of n rows)[i] / n,
 * with n <= 9. The horizontal pass feeds it 2r+1 views of the same row, each
 * one pixel further right. The vector bodies widen bytes to u16 (9 * 255 fits)
 * and divide by multiplying with m = 65536/n + 1 and keeping the high half,
 * which is exact while x * (m*n - 65536) < 65536, i.e. for every x <= 255*n
 * with n <= 16. Integer only.
 *
 * The work is done on packed u32 rows; the boxed source is narrowed one row at
 * a time and the result widened one row at a time.
 * ------------------------------------------------------------------------- */

#define ENGINE2D_BOX_BLUR_MAX_RADIUS 4
#define ENGINE2D_BOX_BLUR_MAX_TAPS (2 * ENGINE2D_BOX_BLUR_MAX_RADIUS + 1)

/* Returns the number of bytes the vector body produced (0 = scalar only). */
typedef int64_t (*engine2d_mean_rows_fn)(uint8_t* out, const uint8_t* const* rows,
                                      int nrows, int64_t nbytes);

static void engine2d_mean_rows_tail(uint8_t* out, const uint8_t* const* rows,
                                    int nrows, int64_t from, int64_t nbytes) {
    for (int64_t i = from; i < nbytes; i++) {
        uint32_t sum = 0;
        for (int k = 0; k < nrows; k++) sum += rows[k][i];
        out[i] = (uint8_t)(sum / (uint32_t)nrows);
    }
}

static int64_t engine2d_mean_rows_scalar(uint8_t* out, const uint8_t* const* rows,
                                      int nrows, int64_t nbytes) {
    engine2d_mean_rows_tail(out, rows, nrows, 0, nbytes);
    return 0;
}

#if SIMD_HAS_SSE2
static int64_t engine2d_mean_rows_sse2(uint8_t* out, const uint8_t* const* rows,
                                    int nrows, int64_t nbytes) {
    int64_t i = 0;
    if (nrows >= 2) {
        const __m128i zero = _mm_setzero_si128();
        const __m128i recip = _mm_set1_epi16((short)(65536 / nrows + 1));
        for (; i + 16 <= nbytes; i += 16) {
            __m128i lo = zero;
            __m128i hi = zero;
            for (int k = 0; k < nrows; k++) {
                __m128i v = _mm_loadu_si128((const __m128i*)(const void*)(rows[k] + i));
                lo = _mm_add_epi16(lo, _mm_unpacklo_epi8(v, zero));
                hi = _mm_add_epi16(hi, _mm_unpackhi_epi8(v, zero));
            }
            _mm_storeu_si128((__m128i*)(void*)(out + i),
                             _mm_packus_epi16(_mm_mulhi_epu16(lo, recip),
                                              _mm_mulhi_epu16(hi, recip)));
        }
    }
    engine2d_mean_rows_tail(out, rows, nrows, i, nbytes);
    return i;
}
#endif

#if SIMD_CAN_AVX2
SIMPLE_RUNTIME_TARGET_AVX2
static int64_t engine2d_mean_rows_avx2(uint8_t* out, const uint8_t* const* rows,
                                    int nrows, int64_t nbytes) {
    int64_t i = 0;
    if (nrows >= 2) {
        /* unpack and pack both work within each 128-bit half, so the byte
           order is restored without a cross-lane permute. */
        const __m256i zero = _mm256_setzero_si256();
        const __m256i recip = _mm256_set1_epi16((short)(65536 / nrows + 1));
        for (; i + 32 <= nbytes; i += 32) {
            __m256i lo = zero;
            __m256i hi = zero;
            for (int k = 0; k < nrows; k++) {
                __m256i v = _mm256_loadu_si256((const __m256i*)(const void*)(rows[k] + i));
                lo = _mm256_add_epi16(lo, _mm256_unpacklo_epi8(v, zero));
                hi = _mm256_add_epi16(hi, _mm256_unpackhi_epi8(v, zero));
            }
            _mm256_storeu_si256((__m256i*)(void*)(out + i),
                                _mm256_packus_epi16(_mm256_mulhi_epu16(lo, recip),
                                                    _mm256_mulhi_epu16(hi, recip)));
        }
    }
    engine2d_mean_rows_tail(out, rows, nrows, i, nbytes);
    return i;
}
#endif

#if defined(__aarch64__) || defined(_M_ARM64)
static int64_t engine2d_mean_rows_neon(uint8_t* out, const uint8_t* const* rows,
                                    int nrows, int64_t nbytes) {
    int64_t i = 0;
    if (nrows >= 2) {
        const uint16x8_t recip = vdupq_n_u16((uint16_t)(65536 / nrows + 1));
        for (; i + 16 <= nbytes; i += 16) {
            uint16x8_t lo = vdupq_n_u16(0);
            uint16x8_t hi = vdupq_n_u16(0);
            for (int k = 0; k < nrows; k++) {
                uint8x16_t v = vld1q_u8(rows[k] + i);
                lo = vaddw_u8(lo, vget_low_u8(v));
                hi = vaddw_u8(hi, vget_high_u8(v));
            }
            uint16x8_t qlo = vcombine_u16(
                vshrn_n_u32(vmull_u16(vget_low_u16(lo), vget_low_u16(recip)), 16),
                vshrn_n_u32(vmull_u16(vget_high_u16(lo), vget_high_u16(recip)), 16));
            uint16x8_t qhi = vcombine_u16(
                vshrn_n_u32(vmull_u16(vget_low_u16(hi), vget_low_u16(recip)), 16),
                vshrn_n_u32(vmull_u16(vget_high_u16(hi), vget_high_u16(recip)), 16));
            vst1q_u8(out + i, vcombine_u8(vmovn_u16(qlo), vmovn_u16(qhi)));
        }
    }
    engine2d_mean_rows_tail(out, rows, nrows, i, nbytes);
    return i;
}
#endif

#if defined(__riscv) && defined(__riscv_vector)
static int64_t engine2d_mean_rows_rvv(uint8_t* out, const uint8_t* const* rows,
                                   int nrows, int64_t nbytes) {
    if (nrows < 2) {
        engine2d_mean_rows_tail(out, rows, nrows, 0, nbytes);
        return 0;
    }
    const uint16_t recip = (uint16_t)(65536 / nrows + 1);
    for (int64_t i = 0; i < nbytes;) {
        size_t vl = __riscv_vsetvl_e8m1((size_t)(nbytes - i));
        vuint16m2_t sum = __riscv_vmv_v_x_u16m2(0, vl);
        for (int k = 0; k < nrows; k++) {
            sum = __riscv_vwaddu_wv_u16m2(sum, __riscv_vle8_v_u8m1(rows[k] + i, vl), vl);
        }
        sum = __riscv_vmulhu_vx_u16m2(sum, recip, vl);
        __riscv_vse8_v_u8m1(out + i, __riscv_vnsrl_wx_u8m1(sum, 0, vl), vl);
        i += (int64_t)vl;
    }
    return nbytes;
}
#endif

/* NULL when this build has no vector body for the host. */
static engine2d_mean_rows_fn engine2d_mean_rows_vector(void) {
#if SIMD_CAN_AVX2
    if (rt_simd_has_avx2()) return engine2d_mean_rows_avx2;
#endif
#if SIMD_HAS_SSE2
    return engine2d_mean_rows_sse2;
#elif defined(__aarch64__) || defined(_M_ARM64)
    return engine2d_mean_rows_neon;
#elif defined(__riscv) && defined(__riscv_vector)
    return engine2d_mean_rows_rvv;
#else
    return NULL;
#endif
}

/* Blur the rect (x, y, w, h) of the boxed src_w x src_h image into the boxed
 * `out` (w * h slots). The caller has validated the geometry and the radius.
 * Returns the bytes the vector body produced, or -1 when the scratch rows
 * cannot be allocated (then `out` is untouched). */
static int64_t engine2d_box_blur_rect_boxed(int64_t* out, const int64_t* src,
                                        int64_t src_w, int64_t src_h,
                                        int64_t x, int64_t y, int64_t w, int64_t h,
                                        int64_t r, engine2d_mean_rows_fn mean) {
    const int64_t taps = 2 * r + 1;
    int64_t vector_bytes = 0;
    const int64_t rows = h + 2 * r;
    const int64_t tw = w + 2 * r;
    uint32_t* horizontal = (uint32_t*)malloc((size_t)(w * rows) * sizeof(uint32_t));
    uint32_t* line = (uint32_t*)malloc((size_t)tw * sizeof(uint32_t));
    if (!horizontal || !line) {
        free(horizontal);
        free(line);
        return -1;
    }
    /* `line` column c is source column x - r + c; [c0, c1) lies inside it. */
    const int64_t c0 = r > x ? r - x : 0;
    const int64_t c1 = src_w - x + r < tw ? src_w - x + r : tw;
    /* Output pixels [full0, full1) have their whole window inside the source. */
    const int64_t full0 = c0;
    const int64_t full1 = c1 - 2 * r > full0 ? c1 - 2 * r : full0;
    const uint8_t* views[ENGINE2D_BOX_BLUR_MAX_TAPS];
    for (int64_t j = 0; j < rows; j++) {
        const int64_t fy = y - r + j;
        if (fy < 0 || fy >= src_h) continue;
        const int64_t* srow = src + fy * src_w;
        uint32_t* hrow = horizontal + j * w;
        for (int64_t c = c0; c < c1; c++) line[c] = engine2d_unbox_pixel(srow[x - r + c]);
        for (int64_t px = 0; px < w; px++) {
            if (px == full0 && full1 > full0) {
                for (int64_t k = 0; k < taps; k++) {
                    views[k] = (const uint8_t*)(const void*)(line + full0 + k);
                }
                vector_bytes += mean((uint8_t*)(void*)(hrow + full0), views, (int)taps,
                     (full1 - full0) * 4);
                px = full1 - 1;
                continue;
            }
            const int64_t lo = px > c0 ? px : c0;
            const int64_t hi = px + taps < c1 ? px + taps : c1;
            uint32_t sa = 0, sr = 0, sg = 0, sb = 0;
            for (int64_t c = lo; c < hi; c++) {
                const uint32_t p = line[c];
                sa += p >> 24;
                sr += (p >> 16) & 255u;
                sg += (p >> 8) & 255u;
                sb += p & 255u;
            }
            const uint32_t n = (uint32_t)(hi - lo);
            hrow[px] = ((sa / n) << 24) | ((sr / n) << 16) | ((sg / n) << 8) | (sb / n);
        }
    }
    for (int64_t py = 0; py < h; py++) {
        int n = 0;
        for (int64_t j = py; j < py + taps; j++) {
            const int64_t fy = y - r + j;
            if (fy < 0 || fy >= src_h) continue;
            views[n++] = (const uint8_t*)(const void*)(horizontal + j * w);
        }
        vector_bytes += mean((uint8_t*)(void*)line, views, n, w * 4);
        int64_t* orow = out + py * w;
        for (int64_t px = 0; px < w; px++) orow[px] = engine2d_box_pixel(line[px]);
    }
    free(horizontal);
    free(line);
    return vector_bytes;
}

/* Scratch-free scalar twin of engine2d_box_blur_rect_boxed: each output pixel
 * re-reads its horizontal means directly (2r+1 rows of 2r+1 samples, both
 * windows clipped to the source, truncating means). Used only when the
 * scratch rows cannot be allocated. */
static uint32_t engine2d_box_blur_hmean(const int64_t* src, int64_t src_w,
                                        int64_t fy, int64_t cx, int64_t r) {
    const int64_t lo = cx - r > 0 ? cx - r : 0;
    const int64_t hi = cx + r < src_w - 1 ? cx + r : src_w - 1;
    uint32_t sa = 0, sr = 0, sg = 0, sb = 0;
    for (int64_t fx = lo; fx <= hi; fx++) {
        const uint32_t p = engine2d_unbox_pixel(src[fy * src_w + fx]);
        sa += p >> 24;
        sr += (p >> 16) & 255u;
        sg += (p >> 8) & 255u;
        sb += p & 255u;
    }
    const uint32_t n = (uint32_t)(hi - lo + 1);
    return ((sa / n) << 24) | ((sr / n) << 16) | ((sg / n) << 8) | (sb / n);
}

static void engine2d_box_blur_rect_direct(int64_t* out, const int64_t* src,
                                          int64_t src_w, int64_t src_h,
                                          int64_t x, int64_t y, int64_t w, int64_t h,
                                          int64_t r) {
    for (int64_t py = 0; py < h; py++) {
        const int64_t lo = y + py - r > 0 ? y + py - r : 0;
        const int64_t hi = y + py + r < src_h - 1 ? y + py + r : src_h - 1;
        const uint32_t n = (uint32_t)(hi - lo + 1);
        for (int64_t px = 0; px < w; px++) {
            uint32_t sa = 0, sr = 0, sg = 0, sb = 0;
            for (int64_t fy = lo; fy <= hi; fy++) {
                const uint32_t p = engine2d_box_blur_hmean(src, src_w, fy, x + px, r);
                sa += p >> 24;
                sr += (p >> 16) & 255u;
                sg += (p >> 8) & 255u;
                sb += p & 255u;
            }
            out[py * w + px] = engine2d_box_pixel(
                ((sa / n) << 24) | ((sr / n) << 16) | ((sg / n) << 8) | (sb / n));
        }
    }
}

/* rect_xy = x << 32 | y and rect_wh = w << 32 | h keep the ABI at five
 * arguments. Returns the w * h blurred pixels, or NULL when the rect is empty,
 * not inside the source, or the radius is outside 1..4. */
SplArray* rt_engine2d_box_blur_rect_u32(SplArray* src, int64_t src_w,
                                        int64_t rect_xy, int64_t rect_wh,
                                        int64_t radius) {
    if (!src || src_w <= 0 || rect_xy < 0 || rect_wh < 0) return NULL;
    if (radius < 1 || radius > ENGINE2D_BOX_BLUR_MAX_RADIUS) return NULL;
    const int64_t len = rt_array_len(src);
    const int64_t src_h = len / src_w;
    if (src_h <= 0 || src_h * src_w != len) return NULL;
    const int64_t x = rect_xy >> 32, y = rect_xy & 0xFFFFFFFFLL;
    const int64_t w = rect_wh >> 32, h = rect_wh & 0xFFFFFFFFLL;
    if (w <= 0 || h <= 0 || x + w > src_w || y + h > src_h) return NULL;
    const int64_t* src_data = (const int64_t*)(uintptr_t)rt_array_data_ptr(src);
    if (!src_data) return NULL;
    SplArray* out = rt_array_new_uninit(w * h);
    if (!out) return NULL;
    int64_t* o = (int64_t*)(uintptr_t)rt_array_data_ptr(out);
    if (!o) return NULL;
    engine2d_mean_rows_fn mean = engine2d_mean_rows_vector();
    const int64_t vector_bytes = engine2d_box_blur_rect_boxed(
        o, src_data, src_w, src_h, x, y, w, h, radius,
        mean ? mean : engine2d_mean_rows_scalar);
    if (vector_bytes < 0) {
        /* No scratch rows: same rule, direct per-pixel windows, no allocation. */
        engine2d_box_blur_rect_direct(o, src_data, src_w, src_h, x, y, w, h, radius);
    } else if (vector_bytes > 0) {
        engine2d_record_simd_row_hit();
    }
    return out;
}

/* ---------------------------------------------------------------------------
 * Image scale rows and the gradient ramp (plan 03 §4.2), native twins of
 * oracle_scale_nearest_row, oracle_scale_bilinear_row and
 * oracle_gradient_ramp_span (src/lib/common/gpu/engine2d/scalar_oracle.spl).
 *
 * Every per-pixel quotient floor(k * num / den) of the oracles is kept in the
 * vector bodies as a lane quotient plus remainder, stepped by 8 columns at a
 * time with one compare-and-correct, so no lane divides and the result is the
 * oracle's integer division exactly. Integer only. The boxed source slots are
 * gathered with 32-bit indices; geometry is bounded (ENGINE2D_ROW_MAX_DIM) so
 * every index, quotient and remainder fits in a signed 32-bit lane.
 * ------------------------------------------------------------------------- */

#define ENGINE2D_ROW_MAX_DIM (1 << 20)

/* Nearest row: out[dx] = row[dx * src_w / dst_w], the column map of
 * _emu_scale_image_pixels (backend_emu_adv.spl). Boxed slots are copied as is. */
static void engine2d_scale_nearest_tail(int64_t* out, const int64_t* row,
                                        int64_t src_w, int64_t dst_w, int64_t from) {
    for (int64_t dx = from; dx < dst_w; dx++) out[dx] = row[dx * src_w / dst_w];
}

/* Bilinear row, 8.8 fixed point (oracle_scale_bilinear_row):
 *   fx = dx * (src_w - 1) * 256 / max(dst_w - 1, 1), x0 = fx >> 8,
 *   wx = fx & 255, x1 = min(x0 + 1, src_w - 1); per channel (alpha too)
 *   top = c00*(256-wx) + c01*wx, bot = c10*(256-wx) + c11*wx,
 *   v = (top*(256-wy) + bot*wy + 32768) >> 16. */
static inline uint32_t engine2d_bilinear_pixel(uint32_t p00, uint32_t p01, uint32_t p10,
                                               uint32_t p11, uint32_t wx, uint32_t wy) {
    uint32_t out = 0;
    for (int shift = 24; shift >= 0; shift -= 8) {
        const uint32_t top = ((p00 >> shift) & 255u) * (256u - wx) + ((p01 >> shift) & 255u) * wx;
        const uint32_t bot = ((p10 >> shift) & 255u) * (256u - wx) + ((p11 >> shift) & 255u) * wx;
        out |= ((top * (256u - wy) + bot * wy + 32768u) >> 16) << shift;
    }
    return out;
}

static void engine2d_scale_bilinear_tail(int64_t* out, const int64_t* row0, const int64_t* row1,
                                         int64_t src_w, int64_t dst_w, uint32_t wy, int64_t from) {
    const int64_t den = dst_w > 1 ? dst_w - 1 : 1;
    for (int64_t dx = from; dx < dst_w; dx++) {
        const int64_t fx = dx * (src_w - 1) * 256 / den;
        const int64_t x0 = fx >> 8;
        const int64_t x1 = x0 + 1 < src_w ? x0 + 1 : src_w - 1;
        out[dx] = engine2d_box_pixel(engine2d_bilinear_pixel(
            engine2d_unbox_pixel(row0[x0]), engine2d_unbox_pixel(row0[x1]),
            engine2d_unbox_pixel(row1[x0]), engine2d_unbox_pixel(row1[x1]),
            (uint32_t)(fx & 255), wy));
    }
}

/* Gradient ramp: channel c of column col is l_c + (r_c - l_c) * col / div,
 * C (and Simple) division truncating toward zero, div = max(count - 1, 1);
 * the loop of draw_gradient_rect_h (backend_software.spl). */
static void engine2d_gradient_ramp_tail(int64_t* out, uint32_t left, uint32_t right,
                                        int64_t count, int64_t from) {
    const int64_t div = count > 1 ? count - 1 : 1;
    for (int64_t col = from; col < count; col++) {
        uint32_t px = 0;
        for (int shift = 24; shift >= 0; shift -= 8) {
            const int64_t l = (int64_t)((left >> shift) & 255u);
            const int64_t r = (int64_t)((right >> shift) & 255u);
            px |= (uint32_t)(l + (r - l) * col / div) << shift;
        }
        out[col] = engine2d_box_pixel(px);
    }
}

#if SIMD_CAN_AVX2
/* Lanes k..k+7 of floor(k * num / den): quotient and remainder vectors. */
typedef struct {
    __m256i q, r, step_q, step_r, den, den_minus_1;
} Engine2dQuotLanes;

SIMPLE_RUNTIME_TARGET_AVX2
static inline Engine2dQuotLanes engine2d_quot_lanes_init(int64_t num, int64_t den) {
    int32_t q[8], r[8];
    for (int k = 0; k < 8; k++) {
        q[k] = (int32_t)((int64_t)k * num / den);
        r[k] = (int32_t)((int64_t)k * num % den);
    }
    Engine2dQuotLanes lanes;
    lanes.q = _mm256_loadu_si256((const __m256i*)(const void*)q);
    lanes.r = _mm256_loadu_si256((const __m256i*)(const void*)r);
    lanes.step_q = _mm256_set1_epi32((int)(8 * num / den));
    lanes.step_r = _mm256_set1_epi32((int)(8 * num % den));
    lanes.den = _mm256_set1_epi32((int)den);
    lanes.den_minus_1 = _mm256_set1_epi32((int)(den - 1));
    return lanes;
}

SIMPLE_RUNTIME_TARGET_AVX2
static inline void engine2d_quot_lanes_step(Engine2dQuotLanes* lanes) {
    lanes->q = _mm256_add_epi32(lanes->q, lanes->step_q);
    lanes->r = _mm256_add_epi32(lanes->r, lanes->step_r);
    const __m256i carry = _mm256_cmpgt_epi32(lanes->r, lanes->den_minus_1);
    lanes->q = _mm256_sub_epi32(lanes->q, carry);
    lanes->r = _mm256_sub_epi32(lanes->r, _mm256_and_si256(carry, lanes->den));
}

/* 8 boxed slots row[idx[k]], returned as 8 packed u32 pixels. */
SIMPLE_RUNTIME_TARGET_AVX2
static inline __m256i engine2d_gather8_pixels_avx2(const int64_t* row, __m256i idx) {
    const __m256i even = _mm256_setr_epi32(0, 2, 4, 6, 0, 2, 4, 6);
    __m256i a = _mm256_i32gather_epi64((const long long*)(const void*)row,
                                       _mm256_castsi256_si128(idx), 8);
    __m256i b = _mm256_i32gather_epi64((const long long*)(const void*)row,
                                       _mm256_extracti128_si256(idx, 1), 8);
    a = _mm256_srli_epi64(a, 3);
    b = _mm256_srli_epi64(b, 3);
    __m128i lo = _mm256_castsi256_si128(_mm256_permutevar8x32_epi32(a, even));
    __m128i hi = _mm256_castsi256_si128(_mm256_permutevar8x32_epi32(b, even));
    return _mm256_inserti128_si256(_mm256_castsi128_si256(lo), hi, 1);
}

SIMPLE_RUNTIME_TARGET_AVX2
static int64_t engine2d_scale_nearest_avx2(int64_t* out, const int64_t* row,
                                           int64_t src_w, int64_t dst_w) {
    if (dst_w < 8) return 0;
    Engine2dQuotLanes lanes = engine2d_quot_lanes_init(src_w, dst_w);
    int64_t dx = 0;
    for (; dx + 8 <= dst_w; dx += 8) {
        _mm256_storeu_si256((__m256i*)(void*)(out + dx),
                            _mm256_i32gather_epi64((const long long*)(const void*)row,
                                                   _mm256_castsi256_si128(lanes.q), 8));
        _mm256_storeu_si256((__m256i*)(void*)(out + dx + 4),
                            _mm256_i32gather_epi64((const long long*)(const void*)row,
                                                   _mm256_extracti128_si256(lanes.q, 1), 8));
        engine2d_quot_lanes_step(&lanes);
    }
    return dx;
}

SIMPLE_RUNTIME_TARGET_AVX2
static int64_t engine2d_scale_bilinear_avx2(int64_t* out, const int64_t* row0, const int64_t* row1,
                                            int64_t src_w, int64_t dst_w, uint32_t wy) {
    if (dst_w < 8) return 0;
    const int64_t den = dst_w > 1 ? dst_w - 1 : 1;
    Engine2dQuotLanes lanes = engine2d_quot_lanes_init((src_w - 1) * 256, den);
    const __m256i c255 = _mm256_set1_epi32(255);
    const __m256i c256 = _mm256_set1_epi32(256);
    const __m256i last = _mm256_set1_epi32((int)(src_w - 1));
    const __m256i vwy = _mm256_set1_epi32((int)wy);
    const __m256i vwy_inv = _mm256_set1_epi32((int)(256u - wy));
    const __m256i round = _mm256_set1_epi32(32768);
    int64_t dx = 0;
    for (; dx + 8 <= dst_w; dx += 8) {
        const __m256i x0 = _mm256_srli_epi32(lanes.q, 8);
        const __m256i x1 = _mm256_min_epi32(_mm256_add_epi32(x0, _mm256_set1_epi32(1)), last);
        const __m256i wx = _mm256_and_si256(lanes.q, c255);
        const __m256i wx_inv = _mm256_sub_epi32(c256, wx);
        const __m256i p00 = engine2d_gather8_pixels_avx2(row0, x0);
        const __m256i p01 = engine2d_gather8_pixels_avx2(row0, x1);
        const __m256i p10 = engine2d_gather8_pixels_avx2(row1, x0);
        const __m256i p11 = engine2d_gather8_pixels_avx2(row1, x1);
        __m256i px = _mm256_setzero_si256();
        for (int shift = 24; shift >= 0; shift -= 8) {
            const __m256i top = _mm256_add_epi32(
                _mm256_mullo_epi32(_mm256_and_si256(_mm256_srli_epi32(p00, shift), c255), wx_inv),
                _mm256_mullo_epi32(_mm256_and_si256(_mm256_srli_epi32(p01, shift), c255), wx));
            const __m256i bot = _mm256_add_epi32(
                _mm256_mullo_epi32(_mm256_and_si256(_mm256_srli_epi32(p10, shift), c255), wx_inv),
                _mm256_mullo_epi32(_mm256_and_si256(_mm256_srli_epi32(p11, shift), c255), wx));
            const __m256i v = _mm256_srli_epi32(
                _mm256_add_epi32(_mm256_add_epi32(_mm256_mullo_epi32(top, vwy_inv),
                                                  _mm256_mullo_epi32(bot, vwy)), round), 16);
            px = _mm256_or_si256(px, _mm256_slli_epi32(v, shift));
        }
        engine2d_store8_avx2(out + dx, px, 3);
        engine2d_quot_lanes_step(&lanes);
    }
    return dx;
}

SIMPLE_RUNTIME_TARGET_AVX2
static int64_t engine2d_gradient_ramp_avx2(int64_t* out, uint32_t left, uint32_t right,
                                           int64_t count) {
    if (count < 8) return 0;
    const int64_t div = count > 1 ? count - 1 : 1;
    Engine2dQuotLanes lanes[4];
    __m256i base[4], negative[4];
    for (int c = 0; c < 4; c++) {
        const int shift = 24 - 8 * c;
        const int64_t l = (int64_t)((left >> shift) & 255u);
        const int64_t r = (int64_t)((right >> shift) & 255u);
        /* trunc((r-l)*col/div) == sign * floor(|r-l|*col/div). */
        lanes[c] = engine2d_quot_lanes_init(r >= l ? r - l : l - r, div);
        base[c] = _mm256_set1_epi32((int)l);
        negative[c] = _mm256_set1_epi32(r < l ? -1 : 0);
    }
    int64_t col = 0;
    for (; col + 8 <= count; col += 8) {
        __m256i px = _mm256_setzero_si256();
        for (int c = 0; c < 4; c++) {
            /* x ^ m - m negates where m == -1. */
            const __m256i q = _mm256_sub_epi32(_mm256_xor_si256(lanes[c].q, negative[c]), negative[c]);
            px = _mm256_or_si256(px, _mm256_slli_epi32(_mm256_add_epi32(base[c], q), 24 - 8 * c));
            engine2d_quot_lanes_step(&lanes[c]);
        }
        engine2d_store8_avx2(out + col, px, 3);
    }
    return col;
}
#endif /* SIMD_CAN_AVX2 */

static int64_t engine2d_scale_nearest_vector(int64_t* out, const int64_t* row,
                                             int64_t src_w, int64_t dst_w) {
#if SIMD_CAN_AVX2
    if (rt_simd_has_avx2()) return engine2d_scale_nearest_avx2(out, row, src_w, dst_w);
#endif
    (void)out; (void)row; (void)src_w; (void)dst_w;
    return 0;
}

static int64_t engine2d_scale_bilinear_vector(int64_t* out, const int64_t* row0, const int64_t* row1,
                                              int64_t src_w, int64_t dst_w, uint32_t wy) {
#if SIMD_CAN_AVX2
    if (rt_simd_has_avx2()) return engine2d_scale_bilinear_avx2(out, row0, row1, src_w, dst_w, wy);
#endif
    (void)out; (void)row0; (void)row1; (void)src_w; (void)dst_w; (void)wy;
    return 0;
}

static int64_t engine2d_gradient_ramp_vector(int64_t* out, uint32_t left, uint32_t right,
                                             int64_t count) {
#if SIMD_CAN_AVX2
    if (rt_simd_has_avx2()) return engine2d_gradient_ramp_avx2(out, left, right, count);
#endif
    (void)out; (void)left; (void)right; (void)count;
    return 0;
}

/* The source rows of a src_w-wide image, or NULL when the geometry is out of
 * range. */
static const int64_t* engine2d_scale_source(SplArray* src, int64_t src_w, int64_t dst_w,
                                            int64_t* src_h) {
    if (!src || src_w <= 0 || src_w > ENGINE2D_ROW_MAX_DIM) return NULL;
    if (dst_w <= 0 || dst_w > ENGINE2D_ROW_MAX_DIM) return NULL;
    const int64_t len = rt_array_len(src);
    *src_h = len / src_w;
    if (*src_h <= 0 || *src_h * src_w != len) return NULL;
    return (const int64_t*)(uintptr_t)rt_array_data_ptr(src);
}

static SplArray* engine2d_row_out(int64_t n, int64_t** data) {
    SplArray* out = rt_array_new_uninit(n);
    if (!out) return NULL;
    *data = (int64_t*)(uintptr_t)rt_array_data_ptr(out);
    return *data ? out : NULL;
}

/* Destination row of a nearest-neighbour scale from source row `sy`.
 * Returns dst_w pixels, or NULL when the geometry is out of range. */
SplArray* rt_engine2d_scale_nearest_row_u32(SplArray* src, int64_t src_w, int64_t sy,
                                            int64_t dst_w) {
    int64_t src_h = 0;
    const int64_t* data = engine2d_scale_source(src, src_w, dst_w, &src_h);
    if (!data || sy < 0 || sy >= src_h) return NULL;
    int64_t* o = NULL;
    SplArray* out = engine2d_row_out(dst_w, &o);
    if (!out) return NULL;
    const int64_t* row = data + sy * src_w;
    const int64_t done = engine2d_scale_nearest_vector(o, row, src_w, dst_w);
    if (done > 0) engine2d_record_simd_row_hit();
    engine2d_scale_nearest_tail(o, row, src_w, dst_w, done);
    return out;
}

/* Destination row of a bilinear scale between source rows y0 and y1
 * (rows_y01 = y0 << 32 | y1) at vertical weight wy in 0..255. Returns dst_w
 * pixels, or NULL when the geometry or the weight is out of range. */
SplArray* rt_engine2d_scale_bilinear_row_u32(SplArray* src, int64_t src_w, int64_t rows_y01,
                                             int64_t wy, int64_t dst_w) {
    int64_t src_h = 0;
    const int64_t* data = engine2d_scale_source(src, src_w, dst_w, &src_h);
    const int64_t y0 = rows_y01 >> 32, y1 = rows_y01 & 0xFFFFFFFFLL;
    if (!data || rows_y01 < 0 || y0 >= src_h || y1 >= src_h || wy < 0 || wy > 255) return NULL;
    int64_t* o = NULL;
    SplArray* out = engine2d_row_out(dst_w, &o);
    if (!out) return NULL;
    const int64_t* row0 = data + y0 * src_w;
    const int64_t* row1 = data + y1 * src_w;
    const int64_t done = engine2d_scale_bilinear_vector(o, row0, row1, src_w, dst_w, (uint32_t)wy);
    if (done > 0) engine2d_record_simd_row_hit();
    engine2d_scale_bilinear_tail(o, row0, row1, src_w, dst_w, (uint32_t)wy, done);
    return out;
}

/* `count` pixels of the horizontal ramp from `left` to `right`. Returns NULL
 * when count is outside 1..ENGINE2D_ROW_MAX_DIM. */
SplArray* rt_engine2d_gradient_ramp_span_u32(int64_t left, int64_t right, int64_t count) {
    if (count <= 0 || count > ENGINE2D_ROW_MAX_DIM) return NULL;
    int64_t* o = NULL;
    SplArray* out = engine2d_row_out(count, &o);
    if (!out) return NULL;
    const int64_t done = engine2d_gradient_ramp_vector(o, (uint32_t)left, (uint32_t)right, count);
    if (done > 0) engine2d_record_simd_row_hit();
    engine2d_gradient_ramp_tail(o, (uint32_t)left, (uint32_t)right, count, done);
    return out;
}

/* Scalar fallback stubs — no-op placeholders until pure Simple or
   hardware-accelerated implementations are wired in. */

static void scalar_aes_encrypt_block(const uint8_t* in, uint8_t* out,
                                     const uint8_t* round_keys, int rounds) {
    (void)in; (void)out; (void)round_keys; (void)rounds;
}

static void scalar_aes_decrypt_block(const uint8_t* in, uint8_t* out,
                                     const uint8_t* round_keys, int rounds) {
    (void)in; (void)out; (void)round_keys; (void)rounds;
}

static void scalar_sha256_compress(uint32_t state[8], const uint8_t* block) {
    (void)state; (void)block;
}

static void scalar_chacha20_block(uint32_t out[16], const uint32_t in[16]) {
    (void)out; (void)in;
}

static uint32_t scalar_crc32_update(uint32_t crc, const uint8_t* data, uint64_t len) {
    (void)data; (void)len;
    return crc;
}

static void scalar_ghash_multiply(uint8_t* result, const uint8_t* h, const uint8_t* x) {
    (void)result; (void)h; (void)x;
}

SimdCryptoDispatch g_simd_crypto = {
    .aes_encrypt_block = scalar_aes_encrypt_block,
    .aes_decrypt_block = scalar_aes_decrypt_block,
    .sha256_compress   = scalar_sha256_compress,
    .chacha20_block    = scalar_chacha20_block,
    .crc32_update      = scalar_crc32_update,
    .ghash_multiply    = scalar_ghash_multiply,
};

void simd_crypto_init(void) {
    /* Detect hardware crypto extensions and upgrade function pointers.
       AES-NI, SHA-NI, and PCLMULQDQ implementations will be added as
       separate TUs (runtime_simd_aesni.c, runtime_simd_shani.c, etc.)
       and wired in here when available. */
}
#endif /* !SIMPLE_SIMD_ENGINE2D_FREESTANDING */

#endif

#if !defined(SIMPLE_SIMD_ENGINE2D_FREESTANDING)
/* ============================================================================
 * Generic rt_simd_<op>_<lanes> family -- scalar C backing for the stdlib
 * vector externs in src/lib/nogc_sync_mut/simd.spl and simd_crypto.spl.
 *
 * These 32 symbols existed only as interpreter shims
 * (src/compiler_rust/compiler/src/interpreter_extern/simd.rs), so every
 * native link left them unresolved (stage2 Windows link, LNK2019 -- see
 * doc/08_tracking/bug/stage2_windows_unresolved_inventory_2026-08-31.md,
 * group C). Scalar implementations are deliberate: correctness unblocks the
 * link; SIMD codegen for this surface can come later.
 *
 * ABI (reverse-engineered from the generated objects, mod_814.o/mod_815.o,
 * and the seed codegen's i64-everything extern lowering in
 * codegen/llvm/functions.rs):
 *   - Every parameter and return is int64_t.
 *   - A vector value is a TAG_HEAP handle: (v & 7) == 1, payload
 *     (v & ~7) points at N contiguous 8-byte lane slots (one slot per
 *     declared struct field; Vec16u8 = 16 slots = 128 bytes).
 *   - Float lanes (Vec4f/Vec8f/Vec4d -- including the f32 types) hold a raw
 *     f64 bit pattern whose low 3 bits are tag noise: the generated
 *     from_array/constructor stores (tagged_float & ~7). Read by masking the
 *     low 3 bits and bitcasting to double; write back with the low 3 bits
 *     cleared (the canonical form the generated code itself stores).
 *   - Integer lanes (Vec4i64/Vec4u32/Vec4u64/Vec16u8) hold raw integers
 *     (the generated from_array calls rt_value_unbox_int before storing).
 *   - Scalar parameters (shift counts, lane indices) arrive raw.
 *   - A scalar f32 RESULT (hadd/hmax/hmin) crosses the boundary as an
 *     inline tagged float: (f64_bits & ~7) | 2 -- the exact encoding the
 *     codegen's inline box/unbox (>>3 <<3 | TAG_FLOAT) round-trips.
 *   - Struct results are freshly allocated with rt_alloc (same allocator the
 *     generated wrappers use) and returned as (ptr | 1).
 *   - An argument that is not a valid heap handle is treated as an all-zero
 *     vector -- mirroring the generated wrappers' own cmove-zero defensive
 *     copy, not an invented fallback. rt_alloc failure returns 0 (OOM only).
 *
 * Semantics mirror the interpreter shims exactly: f32 families compute in
 * float precision, integer families wrap, shifts mask to 0..63, FMA is
 * fused (fmaf/fma), shuffle_u8x16 is PSHUFB (bit7 => 0, idx 0-15 from a,
 * 16-31 from b).
 * ========================================================================== */

#include <math.h>
#include <string.h>

static const int64_t* rt_simd_vec_payload(int64_t v) {
    if ((((uint64_t)v) & 0x7ULL) != 0x1ULL) return NULL;
    return (const int64_t*)(uintptr_t)(((uint64_t)v) & ~0x7ULL);
}

static double rt_simd_lane_f64(const int64_t* p, int i) {
    uint64_t bits;
    double d;
    if (!p) return 0.0;
    bits = ((uint64_t)p[i]) & ~0x7ULL;
    memcpy(&d, &bits, sizeof d);
    return d;
}

static int64_t rt_simd_f64_slot(double d) {
    uint64_t bits;
    memcpy(&bits, &d, sizeof bits);
    return (int64_t)(bits & ~0x7ULL);
}

static int64_t rt_simd_box_f64(double d) {
    uint64_t bits;
    memcpy(&bits, &d, sizeof bits);
    return (int64_t)((bits & ~0x7ULL) | 0x2ULL); /* inline TAG_FLOAT */
}

static int64_t rt_simd_result_vec(const int64_t* slots, int n) {
    int64_t* out = (int64_t*)rt_alloc((int64_t)n * 8);
    if (!out) return 0; /* OOM only */
    memcpy(out, slots, (size_t)n * 8);
    return (int64_t)((uint64_t)(uintptr_t)out | 0x1ULL);
}

static uint64_t rt_simd_lane_u64(const int64_t* p, int i) {
    return p ? (uint64_t)p[i] : 0ULL;
}

/* ---- f32x4 (Vec4f) ---- */

#define RT_SIMD_F32X4_BINOP(NAME, EXPR)                                     \
    int64_t NAME(int64_t a, int64_t b) {                                    \
        const int64_t* pa = rt_simd_vec_payload(a);                         \
        const int64_t* pb = rt_simd_vec_payload(b);                         \
        int64_t out[4];                                                     \
        int i;                                                              \
        for (i = 0; i < 4; i++) {                                           \
            float x = (float)rt_simd_lane_f64(pa, i);                       \
            float y = (float)rt_simd_lane_f64(pb, i);                       \
            out[i] = rt_simd_f64_slot((double)(EXPR));                      \
        }                                                                   \
        return rt_simd_result_vec(out, 4);                                  \
    }

RT_SIMD_F32X4_BINOP(rt_simd_add_f32x4, x + y)
RT_SIMD_F32X4_BINOP(rt_simd_sub_f32x4, x - y)
RT_SIMD_F32X4_BINOP(rt_simd_mul_f32x4, x * y)
RT_SIMD_F32X4_BINOP(rt_simd_div_f32x4, x / y)

int64_t rt_simd_fma_f32x4(int64_t a, int64_t b, int64_t c) {
    const int64_t* pa = rt_simd_vec_payload(a);
    const int64_t* pb = rt_simd_vec_payload(b);
    const int64_t* pc = rt_simd_vec_payload(c);
    int64_t out[4];
    int i;
    for (i = 0; i < 4; i++) {
        float x = (float)rt_simd_lane_f64(pa, i);
        float y = (float)rt_simd_lane_f64(pb, i);
        float z = (float)rt_simd_lane_f64(pc, i);
        out[i] = rt_simd_f64_slot((double)fmaf(x, y, z));
    }
    return rt_simd_result_vec(out, 4);
}

int64_t rt_simd_hadd_f32x4(int64_t a) {
    const int64_t* p = rt_simd_vec_payload(a);
    float s = (float)rt_simd_lane_f64(p, 0) + (float)rt_simd_lane_f64(p, 1)
            + (float)rt_simd_lane_f64(p, 2) + (float)rt_simd_lane_f64(p, 3);
    return rt_simd_box_f64((double)s);
}

int64_t rt_simd_hmax_f32x4(int64_t a) {
    const int64_t* p = rt_simd_vec_payload(a);
    float m = (float)rt_simd_lane_f64(p, 0);
    int i;
    for (i = 1; i < 4; i++) {
        float v = (float)rt_simd_lane_f64(p, i);
        if (v > m) m = v;
    }
    return rt_simd_box_f64((double)m);
}

int64_t rt_simd_hmin_f32x4(int64_t a) {
    const int64_t* p = rt_simd_vec_payload(a);
    float m = (float)rt_simd_lane_f64(p, 0);
    int i;
    for (i = 1; i < 4; i++) {
        float v = (float)rt_simd_lane_f64(p, i);
        if (v < m) m = v;
    }
    return rt_simd_box_f64((double)m);
}

/* ---- f32x8 (Vec8f) ---- */

#define RT_SIMD_F32X8_BINOP(NAME, EXPR)                                     \
    int64_t NAME(int64_t a, int64_t b) {                                    \
        const int64_t* pa = rt_simd_vec_payload(a);                         \
        const int64_t* pb = rt_simd_vec_payload(b);                         \
        int64_t out[8];                                                     \
        int i;                                                              \
        for (i = 0; i < 8; i++) {                                           \
            float x = (float)rt_simd_lane_f64(pa, i);                       \
            float y = (float)rt_simd_lane_f64(pb, i);                       \
            out[i] = rt_simd_f64_slot((double)(EXPR));                      \
        }                                                                   \
        return rt_simd_result_vec(out, 8);                                  \
    }

RT_SIMD_F32X8_BINOP(rt_simd_add_f32x8, x + y)
RT_SIMD_F32X8_BINOP(rt_simd_sub_f32x8, x - y)
RT_SIMD_F32X8_BINOP(rt_simd_mul_f32x8, x * y)
RT_SIMD_F32X8_BINOP(rt_simd_div_f32x8, x / y)

int64_t rt_simd_fma_f32x8(int64_t a, int64_t b, int64_t c) {
    const int64_t* pa = rt_simd_vec_payload(a);
    const int64_t* pb = rt_simd_vec_payload(b);
    const int64_t* pc = rt_simd_vec_payload(c);
    int64_t out[8];
    int i;
    for (i = 0; i < 8; i++) {
        float x = (float)rt_simd_lane_f64(pa, i);
        float y = (float)rt_simd_lane_f64(pb, i);
        float z = (float)rt_simd_lane_f64(pc, i);
        out[i] = rt_simd_f64_slot((double)fmaf(x, y, z));
    }
    return rt_simd_result_vec(out, 8);
}

/* ---- f64x4 (Vec4d) ---- */

#define RT_SIMD_F64X4_BINOP(NAME, EXPR)                                     \
    int64_t NAME(int64_t a, int64_t b) {                                    \
        const int64_t* pa = rt_simd_vec_payload(a);                         \
        const int64_t* pb = rt_simd_vec_payload(b);                         \
        int64_t out[4];                                                     \
        int i;                                                              \
        for (i = 0; i < 4; i++) {                                           \
            double x = rt_simd_lane_f64(pa, i);                             \
            double y = rt_simd_lane_f64(pb, i);                             \
            out[i] = rt_simd_f64_slot(EXPR);                                \
        }                                                                   \
        return rt_simd_result_vec(out, 4);                                  \
    }

RT_SIMD_F64X4_BINOP(rt_simd_add_f64x4, x + y)
RT_SIMD_F64X4_BINOP(rt_simd_sub_f64x4, x - y)
RT_SIMD_F64X4_BINOP(rt_simd_mul_f64x4, x * y)
RT_SIMD_F64X4_BINOP(rt_simd_div_f64x4, x / y)

int64_t rt_simd_fma_f64x4(int64_t a, int64_t b, int64_t c) {
    const int64_t* pa = rt_simd_vec_payload(a);
    const int64_t* pb = rt_simd_vec_payload(b);
    const int64_t* pc = rt_simd_vec_payload(c);
    int64_t out[4];
    int i;
    for (i = 0; i < 4; i++) {
        out[i] = rt_simd_f64_slot(fma(rt_simd_lane_f64(pa, i),
                                      rt_simd_lane_f64(pb, i),
                                      rt_simd_lane_f64(pc, i)));
    }
    return rt_simd_result_vec(out, 4);
}

/* ---- i64x4 (Vec4i64): raw i64 lanes, wrapping arithmetic ---- */

#define RT_SIMD_I64X4_BINOP(NAME, OP)                                       \
    int64_t NAME(int64_t a, int64_t b) {                                    \
        const int64_t* pa = rt_simd_vec_payload(a);                         \
        const int64_t* pb = rt_simd_vec_payload(b);                         \
        int64_t out[4];                                                     \
        int i;                                                              \
        for (i = 0; i < 4; i++)                                             \
            out[i] = (int64_t)(rt_simd_lane_u64(pa, i) OP rt_simd_lane_u64(pb, i)); \
        return rt_simd_result_vec(out, 4);                                  \
    }

RT_SIMD_I64X4_BINOP(rt_simd_add_i64x4, +)
RT_SIMD_I64X4_BINOP(rt_simd_sub_i64x4, -)

/* ---- u32x4 (Vec4u32): raw lanes, wrapping u32, stored zero-extended ---- */

#define RT_SIMD_U32X4_BINOP(NAME, EXPR)                                     \
    int64_t NAME(int64_t a, int64_t b) {                                    \
        const int64_t* pa = rt_simd_vec_payload(a);                         \
        const int64_t* pb = rt_simd_vec_payload(b);                         \
        int64_t out[4];                                                     \
        int i;                                                              \
        for (i = 0; i < 4; i++) {                                           \
            uint32_t x = (uint32_t)rt_simd_lane_u64(pa, i);                 \
            uint32_t y = (uint32_t)rt_simd_lane_u64(pb, i);                 \
            out[i] = (int64_t)(uint64_t)(uint32_t)(EXPR);                   \
        }                                                                   \
        return rt_simd_result_vec(out, 4);                                  \
    }

RT_SIMD_U32X4_BINOP(rt_simd_add_u32x4, x + y)
RT_SIMD_U32X4_BINOP(rt_simd_sub_u32x4, x - y)
RT_SIMD_U32X4_BINOP(rt_simd_and_u32x4, x & y)
RT_SIMD_U32X4_BINOP(rt_simd_or_u32x4,  x | y)
RT_SIMD_U32X4_BINOP(rt_simd_xor_u32x4, x ^ y)

/* ---- u64x4 (Vec4u64): raw lanes; shifts mask to 0..63 (interpreter parity) */

#define RT_SIMD_U64X4_BINOP(NAME, EXPR)                                     \
    int64_t NAME(int64_t a, int64_t b) {                                    \
        const int64_t* pa = rt_simd_vec_payload(a);                         \
        const int64_t* pb = rt_simd_vec_payload(b);                         \
        int64_t out[4];                                                     \
        int i;                                                              \
        for (i = 0; i < 4; i++) {                                           \
            uint64_t x = rt_simd_lane_u64(pa, i);                           \
            uint64_t y = rt_simd_lane_u64(pb, i);                           \
            out[i] = (int64_t)(EXPR);                                       \
        }                                                                   \
        return rt_simd_result_vec(out, 4);                                  \
    }

RT_SIMD_U64X4_BINOP(rt_simd_and_u64x4, x & y)
RT_SIMD_U64X4_BINOP(rt_simd_or_u64x4,  x | y)
RT_SIMD_U64X4_BINOP(rt_simd_xor_u64x4, x ^ y)

int64_t rt_simd_shl_u64x4(int64_t a, int64_t shift) {
    const int64_t* pa = rt_simd_vec_payload(a);
    unsigned s = (unsigned)(((uint64_t)shift) & 63ULL);
    int64_t out[4];
    int i;
    for (i = 0; i < 4; i++)
        out[i] = (int64_t)(rt_simd_lane_u64(pa, i) << s);
    return rt_simd_result_vec(out, 4);
}

int64_t rt_simd_shr_u64x4(int64_t a, int64_t shift) {
    const int64_t* pa = rt_simd_vec_payload(a);
    unsigned s = (unsigned)(((uint64_t)shift) & 63ULL);
    int64_t out[4];
    int i;
    for (i = 0; i < 4; i++)
        out[i] = (int64_t)(rt_simd_lane_u64(pa, i) >> s);
    return rt_simd_result_vec(out, 4);
}

int64_t rt_simd_vec4u64_get(int64_t v, int64_t index) {
    const int64_t* p = rt_simd_vec_payload(v);
    /* The interpreter shim raises a runtime error for index >= 4; a C
     * runtime function cannot. 0 is the least-wrong answer and is what an
     * absent/invalid vector already yields on every other path here. */
    if (!p || index < 0 || index > 3) return 0;
    return p[index];
}

/* ---- u8x16 (Vec16u8): 16 raw byte lanes, one 8-byte slot each ---- */

int64_t rt_simd_shuffle_u8x16(int64_t a, int64_t b, int64_t mask) {
    const int64_t* pa = rt_simd_vec_payload(a);
    const int64_t* pb = rt_simd_vec_payload(b);
    const int64_t* pm = rt_simd_vec_payload(mask);
    int64_t out[16];
    int i;
    for (i = 0; i < 16; i++) {
        uint8_t m = (uint8_t)rt_simd_lane_u64(pm, i);
        uint8_t r;
        if (m & 0x80u) {
            r = 0;
        } else {
            unsigned idx = m & 0x1fu;
            r = (idx < 16u) ? (uint8_t)rt_simd_lane_u64(pa, (int)idx)
                            : (uint8_t)rt_simd_lane_u64(pb, (int)(idx - 16u));
        }
        out[i] = (int64_t)(uint64_t)r;
    }
    return rt_simd_result_vec(out, 16);
}

/* ==========================================================================
 * Stage2 link census (doc/08_tracking/bug/
 * stage2_link_full_undefined_symbol_census_2026-09-07.md), bucket
 * "2-deferred: Rust-only, C-lane gap" -- the rt_simd_* i32x4/i32x8/u8x16/
 * u64x2 family (22 symbols). Undefined in the core-C-bootstrap link because
 * they exist only in src/compiler_rust/runtime/src/value/{simd_int_ops,
 * simd_byte_ops,simd_aes_ops,simd_clmul_ops}.rs, which are never linked into
 * this archive.
 *
 * ABI: same convention as the f32x4/f32x8/f64x4/i64x4/u32x4/u64x4 family
 * above (rt_simd_vec_payload / rt_simd_lane_u64 / rt_simd_result_vec) --
 * confirmed empirically against the REAL kept failed-link object set
 * (native-objects-8HIZif/mod_842.o for i32x4/i32x8, mod_843.o for
 * u8x16/u64x2), not from the Rust `pub extern "C"` signatures in
 * simd_int_ops.rs / simd_byte_ops.rs, which are stale scalar-lane-array ABIs
 * their own comments admit are provisional ("once a Vec4i marshalling layer
 * lands they will receive the actual lane data") and are not what this
 * archive's generated wrapper code (lib__nogc_sync_mut__simd__simd_add_i32x4
 * etc.) actually calls: every real call site tail-calls with exactly two
 * tagged-pointer i64 args (three for the two-vector-plus-scalar-shift and
 * aes_round forms), matching this file's established Vec-struct convention.
 * `rt_simd_aes_round_u8x16`/`rt_simd_aes_round_last_u8x16` additionally match
 * the `&[I64, I64] -> &[I64]` RUNTIME_FUNCS spec already registered for them
 * in codegen/runtime_sffi.rs:594-595.
 *
 * Semantics mirror the Rust lane kernels exactly:
 *   - i32x{4,8} add/sub/mul: 32-bit wrapping (two's-complement wraparound),
 *     matching Rust's `wrapping_{add,sub,mul}`.
 *   - i32x{4,8} xor/and/or: bitwise.
 *   - i32x{4,8} shl/shr: LOGICAL (zero-fill) shift, count masked to 0..31
 *     (simd_int_ops.rs::mask_shift, `n & 31`). `shr` is logical, not
 *     arithmetic -- matches `((x as u32).wrapping_shr(count)) as i32`.
 *   - u8x16 add: per-lane wrapping byte add, no cross-lane carry.
 *   - u8x16 xor: per-lane bitwise XOR.
 *   - aes_round_u8x16(state,key)      = MixColumns(SubBytes(ShiftRows(state))) XOR key
 *   - aes_round_last_u8x16(state,key) =            SubBytes(ShiftRows(state))  XOR key
 *     (matches Intel `_mm_aesenc_si128` / `_mm_aesenclast_si128`; FIPS 197
 *     column-major byte ordering and shared SBOX, mirroring
 *     simd_aes_ops.rs's scalar fallback byte for byte).
 *   - clmul_lo_u64(a,b) = carryless 64x64 mul of a.lo, b.lo -> [lo,hi]
 *     (matches `_mm_clmulepi64_si128(a,b,0x00)`); Vec2u64's field order is
 *     (lo, hi) per src/lib/nogc_sync_mut/simd_crypto.spl, i.e. lane 0 = lo,
 *     lane 1 = hi.
 *   - clmul_hi_u64(a,b) = carryless 64x64 mul of a.hi, b.hi -> [lo,hi]
 *     (matches `_mm_clmulepi64_si128(a,b,0x11)`).
 *   - xor_u64x2: lane-wise XOR.
 * ========================================================================== */

/* ---- i32x4 (Vec4i): 32-bit wrapping/bitwise ---- */

#define RT_SIMD_I32X4_BINOP(NAME, EXPR)                                    \
    int64_t NAME(int64_t a, int64_t b) {                                   \
        const int64_t* pa = rt_simd_vec_payload(a);                        \
        const int64_t* pb = rt_simd_vec_payload(b);                        \
        int64_t out[4];                                                    \
        int i;                                                             \
        for (i = 0; i < 4; i++) {                                          \
            uint32_t x = (uint32_t)rt_simd_lane_u64(pa, i);                \
            uint32_t y = (uint32_t)rt_simd_lane_u64(pb, i);                \
            out[i] = (int64_t)(int32_t)(uint32_t)(EXPR);                   \
        }                                                                  \
        return rt_simd_result_vec(out, 4);                                 \
    }

RT_SIMD_I32X4_BINOP(rt_simd_add_i32x4, x + y)
RT_SIMD_I32X4_BINOP(rt_simd_sub_i32x4, x - y)
RT_SIMD_I32X4_BINOP(rt_simd_mul_i32x4, x * y)
RT_SIMD_I32X4_BINOP(rt_simd_xor_i32x4, x ^ y)
RT_SIMD_I32X4_BINOP(rt_simd_and_i32x4, x & y)
RT_SIMD_I32X4_BINOP(rt_simd_or_i32x4,  x | y)

int64_t rt_simd_shl_i32x4(int64_t a, int64_t n) {
    const int64_t* pa = rt_simd_vec_payload(a);
    unsigned count = (unsigned)(((uint64_t)n) & 31ULL);
    int64_t out[4];
    int i;
    for (i = 0; i < 4; i++) {
        uint32_t x = (uint32_t)rt_simd_lane_u64(pa, i);
        out[i] = (int64_t)(int32_t)(uint32_t)(x << count);
    }
    return rt_simd_result_vec(out, 4);
}

int64_t rt_simd_shr_i32x4(int64_t a, int64_t n) {
    const int64_t* pa = rt_simd_vec_payload(a);
    unsigned count = (unsigned)(((uint64_t)n) & 31ULL);
    int64_t out[4];
    int i;
    for (i = 0; i < 4; i++) {
        uint32_t x = (uint32_t)rt_simd_lane_u64(pa, i);
        out[i] = (int64_t)(int32_t)(uint32_t)(x >> count);
    }
    return rt_simd_result_vec(out, 4);
}

/* ---- i32x8 (Vec8i): same semantics, 8 lanes ---- */

#define RT_SIMD_I32X8_BINOP(NAME, EXPR)                                    \
    int64_t NAME(int64_t a, int64_t b) {                                   \
        const int64_t* pa = rt_simd_vec_payload(a);                        \
        const int64_t* pb = rt_simd_vec_payload(b);                        \
        int64_t out[8];                                                    \
        int i;                                                             \
        for (i = 0; i < 8; i++) {                                          \
            uint32_t x = (uint32_t)rt_simd_lane_u64(pa, i);                \
            uint32_t y = (uint32_t)rt_simd_lane_u64(pb, i);                \
            out[i] = (int64_t)(int32_t)(uint32_t)(EXPR);                   \
        }                                                                  \
        return rt_simd_result_vec(out, 8);                                 \
    }

RT_SIMD_I32X8_BINOP(rt_simd_add_i32x8, x + y)
RT_SIMD_I32X8_BINOP(rt_simd_sub_i32x8, x - y)
RT_SIMD_I32X8_BINOP(rt_simd_mul_i32x8, x * y)
RT_SIMD_I32X8_BINOP(rt_simd_xor_i32x8, x ^ y)
RT_SIMD_I32X8_BINOP(rt_simd_and_i32x8, x & y)
RT_SIMD_I32X8_BINOP(rt_simd_or_i32x8,  x | y)

int64_t rt_simd_shl_i32x8(int64_t a, int64_t n) {
    const int64_t* pa = rt_simd_vec_payload(a);
    unsigned count = (unsigned)(((uint64_t)n) & 31ULL);
    int64_t out[8];
    int i;
    for (i = 0; i < 8; i++) {
        uint32_t x = (uint32_t)rt_simd_lane_u64(pa, i);
        out[i] = (int64_t)(int32_t)(uint32_t)(x << count);
    }
    return rt_simd_result_vec(out, 8);
}

int64_t rt_simd_shr_i32x8(int64_t a, int64_t n) {
    const int64_t* pa = rt_simd_vec_payload(a);
    unsigned count = (unsigned)(((uint64_t)n) & 31ULL);
    int64_t out[8];
    int i;
    for (i = 0; i < 8; i++) {
        uint32_t x = (uint32_t)rt_simd_lane_u64(pa, i);
        out[i] = (int64_t)(int32_t)(uint32_t)(x >> count);
    }
    return rt_simd_result_vec(out, 8);
}

/* ---- u8x16 (Vec16u8): add/xor ---- */

int64_t rt_simd_add_u8x16(int64_t a, int64_t b) {
    const int64_t* pa = rt_simd_vec_payload(a);
    const int64_t* pb = rt_simd_vec_payload(b);
    int64_t out[16];
    int i;
    for (i = 0; i < 16; i++) {
        uint8_t x = (uint8_t)rt_simd_lane_u64(pa, i);
        uint8_t y = (uint8_t)rt_simd_lane_u64(pb, i);
        out[i] = (int64_t)(uint64_t)(uint8_t)(x + y);
    }
    return rt_simd_result_vec(out, 16);
}

int64_t rt_simd_xor_u8x16(int64_t a, int64_t b) {
    const int64_t* pa = rt_simd_vec_payload(a);
    const int64_t* pb = rt_simd_vec_payload(b);
    int64_t out[16];
    int i;
    for (i = 0; i < 16; i++) {
        uint8_t x = (uint8_t)rt_simd_lane_u64(pa, i);
        uint8_t y = (uint8_t)rt_simd_lane_u64(pb, i);
        out[i] = (int64_t)(uint64_t)(uint8_t)(x ^ y);
    }
    return rt_simd_result_vec(out, 16);
}

/* ---- u8x16 AES round primitives ----
 * FIPS 197 SBOX, ShiftRows, MixColumns -- mirrors simd_aes_ops.rs's scalar
 * fallback (shift_rows/sub_bytes/mix_columns/xtime) byte for byte, including
 * its column-major state layout. */

static const uint8_t rt_simd_aes_sbox[256] = {
    0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
    0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
    0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
    0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
    0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
    0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
    0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
    0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
    0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
    0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
    0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
    0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
    0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
    0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
    0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
    0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16
};

static void rt_simd_aes_shift_rows(const uint8_t s[16], uint8_t r[16]) {
    r[0] = s[0];  r[4] = s[4];  r[8]  = s[8];  r[12] = s[12];
    r[1] = s[5];  r[5] = s[9];  r[9]  = s[13]; r[13] = s[1];
    r[2] = s[10]; r[6] = s[14]; r[10] = s[2];  r[14] = s[6];
    r[3] = s[15]; r[7] = s[3];  r[11] = s[7];  r[15] = s[11];
}

static void rt_simd_aes_sub_bytes(uint8_t s[16]) {
    int i;
    for (i = 0; i < 16; i++) s[i] = rt_simd_aes_sbox[s[i]];
}

static uint8_t rt_simd_aes_xtime(uint8_t b) {
    uint8_t shifted = (uint8_t)(b << 1);
    return (b & 0x80) ? (uint8_t)(shifted ^ 0x1B) : shifted;
}

static void rt_simd_aes_mix_columns(uint8_t s[16]) {
    int col;
    for (col = 0; col < 4; col++) {
        int base = col * 4;
        uint8_t s0 = s[base], s1 = s[base + 1], s2 = s[base + 2], s3 = s[base + 3];
        uint8_t t = (uint8_t)(s0 ^ s1 ^ s2 ^ s3);
        s[base]     = (uint8_t)(s0 ^ t ^ rt_simd_aes_xtime((uint8_t)(s0 ^ s1)));
        s[base + 1] = (uint8_t)(s1 ^ t ^ rt_simd_aes_xtime((uint8_t)(s1 ^ s2)));
        s[base + 2] = (uint8_t)(s2 ^ t ^ rt_simd_aes_xtime((uint8_t)(s2 ^ s3)));
        s[base + 3] = (uint8_t)(s3 ^ t ^ rt_simd_aes_xtime((uint8_t)(s3 ^ s0)));
    }
}

static void rt_simd_aes_unpack(const int64_t* p, uint8_t out[16]) {
    int i;
    for (i = 0; i < 16; i++) out[i] = (uint8_t)rt_simd_lane_u64(p, i);
}

#if !defined(SIMPLE_RUNTIME_RUST_PROVIDES_AES_ROUND_U8X16)
static int64_t rt_simd_aes_round_impl(int64_t state, int64_t key, int last) {
    const int64_t* ps = rt_simd_vec_payload(state);
    const int64_t* pk = rt_simd_vec_payload(key);
    uint8_t s[16], k[16], shifted[16];
    int64_t out[16];
    int i;
    rt_simd_aes_unpack(ps, s);
    rt_simd_aes_unpack(pk, k);
    rt_simd_aes_shift_rows(s, shifted);
    rt_simd_aes_sub_bytes(shifted);
    if (!last) rt_simd_aes_mix_columns(shifted);
    for (i = 0; i < 16; i++) out[i] = (int64_t)(uint64_t)(uint8_t)(shifted[i] ^ k[i]);
    return rt_simd_result_vec(out, 16);
}
#endif

/* rt_simd_aes_round_u8x16 / rt_simd_aes_round_last_u8x16 are ALSO defined,
 * with the exact same (I64,I64)->I64 tagged-pointer ABI and RUNTIME_FUNCS
 * registration (codegen/runtime_sffi.rs:594-595), in
 * src/compiler_rust/runtime/src/value/simd_aes_ops.rs as
 * `#[no_mangle] pub extern "C" fn`s that unpack/pack the same flat Vec16u8
 * layout used here. Unlike the other 21 symbols in this Stage2 census block
 * (which are Rust-side dead/wrong-ABI provisional stubs -- see
 * doc/08_tracking/bug/simple_runtime_cdylib_rt_simd_duplicate_symbol_2026-09-07.md),
 * the Rust versions of THESE TWO are the tested, actively-registered,
 * currently-reachable compiled-mode entry points, so deleting them would
 * silently swap a verified implementation for a newly-added one on any
 * Rust-linked target. Resolve the link collision the same way
 * runtime_memtrack.c already resolves rt_heap_live_bytes/rt_heap_peak_bytes
 * against value::heap: weak here so a link that also carries the Rust
 * runtime keeps the Rust definition, while the standalone core-C-bootstrap
 * Stage2 link (which never links the Rust runtime) keeps these as the sole
 * provider. See build.rs's SIMPLE_RUNTIME_RUST_PROVIDES_AES_ROUND_U8X16
 * definition for the MSVC/Windows-GNU exception, mirroring the heap-counters
 * precedent exactly (no weak attribute on MSVC; a GNU-style weak symbol
 * becomes a dead COFF alias under MinGW --gc-sections). */
#if defined(SIMPLE_RUNTIME_RUST_PROVIDES_AES_ROUND_U8X16)
/* Rust's value/simd_aes_ops.rs owns these; defining them here too would be a
 * duplicate on any link that also carries the Rust runtime. */
#elif (defined(__GNUC__) || defined(__clang__)) && !defined(_WIN32)
__attribute__((weak)) int64_t rt_simd_aes_round_u8x16(int64_t state, int64_t key) {
    return rt_simd_aes_round_impl(state, key, 0);
}

__attribute__((weak)) int64_t rt_simd_aes_round_last_u8x16(int64_t state, int64_t key) {
    return rt_simd_aes_round_impl(state, key, 1);
}
#else
/* MSVC (no weak attribute) and Windows-GNUC both land here; the
 * Rust-provider case is already excluded by
 * SIMPLE_RUNTIME_RUST_PROVIDES_AES_ROUND_U8X16 above, so this branch is only
 * reached by a standalone (non-Rust-linked) Windows C build. */
int64_t rt_simd_aes_round_u8x16(int64_t state, int64_t key) {
    return rt_simd_aes_round_impl(state, key, 0);
}

int64_t rt_simd_aes_round_last_u8x16(int64_t state, int64_t key) {
    return rt_simd_aes_round_impl(state, key, 1);
}
#endif

/* ---- u64x2 (Vec2u64): carryless multiply + XOR ---- */

/* Scalar 64x64 -> 128 carryless (GF(2)[x]) multiply. Mirrors
 * simd_clmul_ops.rs::clmul64_scalar's shift-and-XOR loop exactly. */
static void rt_simd_clmul64(uint64_t a, uint64_t b, uint64_t* lo_out, uint64_t* hi_out) {
    uint64_t lo = 0, hi = 0, bb = b;
    unsigned i = 0;
    while (bb != 0) {
        if (bb & 1) {
            if (i == 0) {
                lo ^= a;
            } else if (i < 64) {
                lo ^= a << i;
                hi ^= a >> (64 - i);
            } else {
                hi ^= a << (i - 64);
            }
        }
        bb >>= 1;
        i++;
    }
    *lo_out = lo;
    *hi_out = hi;
}

int64_t rt_simd_clmul_lo_u64(int64_t a, int64_t b) {
    const int64_t* pa = rt_simd_vec_payload(a);
    const int64_t* pb = rt_simd_vec_payload(b);
    uint64_t lo, hi;
    int64_t out[2];
    rt_simd_clmul64(rt_simd_lane_u64(pa, 0), rt_simd_lane_u64(pb, 0), &lo, &hi);
    out[0] = (int64_t)lo;
    out[1] = (int64_t)hi;
    return rt_simd_result_vec(out, 2);
}

int64_t rt_simd_clmul_hi_u64(int64_t a, int64_t b) {
    const int64_t* pa = rt_simd_vec_payload(a);
    const int64_t* pb = rt_simd_vec_payload(b);
    uint64_t lo, hi;
    int64_t out[2];
    rt_simd_clmul64(rt_simd_lane_u64(pa, 1), rt_simd_lane_u64(pb, 1), &lo, &hi);
    out[0] = (int64_t)lo;
    out[1] = (int64_t)hi;
    return rt_simd_result_vec(out, 2);
}

int64_t rt_simd_xor_u64x2(int64_t a, int64_t b) {
    const int64_t* pa = rt_simd_vec_payload(a);
    const int64_t* pb = rt_simd_vec_payload(b);
    int64_t out[2];
    out[0] = (int64_t)(rt_simd_lane_u64(pa, 0) ^ rt_simd_lane_u64(pb, 0));
    out[1] = (int64_t)(rt_simd_lane_u64(pa, 1) ^ rt_simd_lane_u64(pb, 1));
    return rt_simd_result_vec(out, 2);
}
#else /* SIMPLE_SIMD_ENGINE2D_FREESTANDING */
void simd_freestanding_engine2d_fill(int64_t* out, int64_t n, int64_t color) {
    engine2d_fill_into(out, n, color);
}
void simd_freestanding_engine2d_blend(int64_t* out, const int64_t* dst,
                                      const int64_t* src, int64_t n,
                                      uint32_t const_src, int use_const,
                                      int solid, int shift, uint32_t dst_or) {
    engine2d_blend_lanes(out, dst, src, n, const_src, use_const, solid, shift, dst_or);
}
uint32_t simd_freestanding_engine2d_blend_u32(uint32_t s, uint32_t d, int solid) {
    return engine2d_blend_u32(s, d, solid);
}
#endif /* !SIMPLE_SIMD_ENGINE2D_FREESTANDING */
