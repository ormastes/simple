#ifndef _WIN32
#define _POSIX_C_SOURCE 200809L
#endif
#include "../cuda/lexical_gpu_provider_v1.h"
#include "lexical_vulkan_kernel_spv.h"

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#define LEX_VK_EXPORT
#define VKAPI_ATTR __stdcall
#else
#include <dlfcn.h>
#include <pthread.h>
#include <time.h>
#define LEX_VK_EXPORT __attribute__((visibility("default")))
#define VKAPI_ATTR
#endif

#include <limits.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Zero-SDK Vulkan 1.1+ compute lexical provider (Wave 9: W9-VULKAN-AMD).
 *
 * - Zero Vulkan SDK headers, zero __attribute__((constructor)), zero TLS leakage.
 * - Lazy dynamic load of vulkan-1.dll / libvulkan.so.1 / libvulkan.1.dylib.
 * - Prefers DEVICE_LOCAL | HOST_VISIBLE | HOST_COHERENT (AMD APU / ReBAR) with
 *   automatic fallback to HOST_VISIBLE | HOST_COHERENT, persistently mapped.
 * - High-water-mark persistent mapped buffers + cached shader/pipeline/descriptors/
 *   command-pool/fence for warm_reuse = 1 across repeated dispatches.
 */

#define LEX_OK SIMPLE_GPU_LEXICAL_STATUS_OK
#define LEX_UNAVAILABLE SIMPLE_GPU_LEXICAL_STATUS_UNAVAILABLE
#define LEX_BYPASSED SIMPLE_GPU_LEXICAL_STATUS_BYPASSED
#define LEX_INVALID SIMPLE_GPU_LEXICAL_STATUS_INVALID
#define LEX_FAILED SIMPLE_GPU_LEXICAL_STATUS_FAILED

#define VK_LEX_LOCAL_SIZE 64u
#define VK_SUCCESS 0
#define VK_WHOLE_SIZE UINT64_MAX
#define VK_API_VERSION_1_1 ((1u << 22u) | (1u << 12u))

#define VK_STRUCTURE_TYPE_APPLICATION_INFO 0u
#define VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO 1u
#define VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO 2u
#define VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO 3u
#define VK_STRUCTURE_TYPE_SUBMIT_INFO 4u
#define VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO 5u
#define VK_STRUCTURE_TYPE_FENCE_CREATE_INFO 8u
#define VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO 12u
#define VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO 16u
#define VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO 18u
#define VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO 29u
#define VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO 30u
#define VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO 32u
#define VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO 33u
#define VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO 34u
#define VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET 35u
#define VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO 39u
#define VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO 40u
#define VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO 42u

#define VK_QUEUE_COMPUTE_BIT 0x00000002u
#define VK_BUFFER_USAGE_STORAGE_BUFFER_BIT 0x00000020u
#define VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT 0x00000001u
#define VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT 0x00000002u
#define VK_MEMORY_PROPERTY_HOST_COHERENT_BIT 0x00000004u
#define VK_MEMORY_PROPERTY_HOST_CACHED_BIT 0x00000008u
#define VK_DESCRIPTOR_TYPE_STORAGE_BUFFER 7u
#define VK_SHADER_STAGE_COMPUTE_BIT 0x00000020u
#define VK_PIPELINE_BIND_POINT_COMPUTE 1u
#define VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT 0x00000002u
#define VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT 0x00000001u
#define VK_INSTANCE_CREATE_ENUMERATE_PORTABILITY_BIT_KHR 0x00000001u

typedef void *VkInstanceH;
typedef void *VkPhysicalDeviceH;
typedef void *VkDeviceH;
typedef void *VkQueueH;
typedef void *VkCommandBufferH;
typedef uint64_t VkHandle64;
typedef void (VKAPI_ATTR *PFN_vkVoidFunction)(void);

typedef struct {
    uint32_t sType;
    const void *pNext;
    const char *pApplicationName;
    uint32_t applicationVersion;
    const char *pEngineName;
    uint32_t engineVersion;
    uint32_t apiVersion;
} VkApplicationInfoRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint32_t flags;
    const VkApplicationInfoRaw *pApplicationInfo;
    uint32_t enabledLayerCount;
    const char *const *ppEnabledLayerNames;
    uint32_t enabledExtensionCount;
    const char *const *ppEnabledExtensionNames;
} VkInstanceCreateInfoRaw;

typedef struct {
    uint32_t queueFlags;
    uint32_t queueCount;
    uint32_t timestampValidBits;
    uint32_t minImageTransferGranularity[3];
} VkQueueFamilyPropertiesRaw;

typedef struct {
    uint32_t apiVersion;
    uint32_t driverVersion;
    uint32_t vendorID;
    uint32_t deviceID;
    uint32_t deviceType;
    char deviceName[256];
    uint8_t pipelineCacheUUID[16];
    uint32_t _pad_align;
    uint32_t limits_words[128];
    uint8_t _tail[512];
} VkPhysicalDevicePropertiesRaw;

typedef struct {
    uint32_t propertyFlags;
    uint32_t heapIndex;
} VkMemoryTypeRaw;

typedef struct {
    uint64_t size;
    uint32_t flags;
    uint32_t _pad;
} VkMemoryHeapRaw;

typedef struct {
    uint32_t memoryTypeCount;
    VkMemoryTypeRaw memoryTypes[32];
    uint32_t memoryHeapCount;
    VkMemoryHeapRaw memoryHeaps[16];
} VkPhysicalDeviceMemoryPropertiesRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint32_t flags;
    uint32_t queueFamilyIndex;
    uint32_t queueCount;
    const float *pQueuePriorities;
} VkDeviceQueueCreateInfoRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint32_t flags;
    uint32_t queueCreateInfoCount;
    const VkDeviceQueueCreateInfoRaw *pQueueCreateInfos;
    uint32_t enabledLayerCount;
    const char *const *ppEnabledLayerNames;
    uint32_t enabledExtensionCount;
    const char *const *ppEnabledExtensionNames;
    const void *pEnabledFeatures;
} VkDeviceCreateInfoRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint32_t flags;
    uint64_t size;
    uint32_t usage;
    uint32_t sharingMode;
    uint32_t queueFamilyIndexCount;
    const uint32_t *pQueueFamilyIndices;
} VkBufferCreateInfoRaw;

typedef struct {
    uint64_t size;
    uint64_t alignment;
    uint32_t memoryTypeBits;
    uint32_t _pad;
} VkMemoryRequirementsRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint64_t allocationSize;
    uint32_t memoryTypeIndex;
    uint32_t _pad;
} VkMemoryAllocateInfoRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint32_t flags;
    size_t codeSize;
    const uint32_t *pCode;
} VkShaderModuleCreateInfoRaw;

typedef struct {
    uint32_t binding;
    uint32_t descriptorType;
    uint32_t descriptorCount;
    uint32_t stageFlags;
    const VkHandle64 *pImmutableSamplers;
} VkDescriptorSetLayoutBindingRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint32_t flags;
    uint32_t bindingCount;
    const VkDescriptorSetLayoutBindingRaw *pBindings;
} VkDescriptorSetLayoutCreateInfoRaw;

typedef struct {
    uint32_t stageFlags;
    uint32_t offset;
    uint32_t size;
} VkPushConstantRangeRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint32_t flags;
    uint32_t setLayoutCount;
    const VkHandle64 *pSetLayouts;
    uint32_t pushConstantRangeCount;
    const VkPushConstantRangeRaw *pPushConstantRanges;
} VkPipelineLayoutCreateInfoRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint32_t flags;
    uint32_t stage;
    VkHandle64 module;
    const char *pName;
    const void *pSpecializationInfo;
} VkPipelineShaderStageCreateInfoRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint32_t flags;
    VkPipelineShaderStageCreateInfoRaw stage;
    VkHandle64 layout;
    VkHandle64 basePipelineHandle;
    int32_t basePipelineIndex;
    uint32_t _pad;
} VkComputePipelineCreateInfoRaw;

typedef struct {
    uint32_t type;
    uint32_t descriptorCount;
} VkDescriptorPoolSizeRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint32_t flags;
    uint32_t maxSets;
    uint32_t poolSizeCount;
    const VkDescriptorPoolSizeRaw *pPoolSizes;
} VkDescriptorPoolCreateInfoRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    VkHandle64 descriptorPool;
    uint32_t descriptorSetCount;
    const VkHandle64 *pSetLayouts;
} VkDescriptorSetAllocateInfoRaw;

typedef struct {
    uint64_t buffer;
    uint64_t offset;
    uint64_t range;
} VkDescriptorBufferInfoRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    VkHandle64 dstSet;
    uint32_t dstBinding;
    uint32_t dstArrayElement;
    uint32_t descriptorCount;
    uint32_t descriptorType;
    const void *pImageInfo;
    const VkDescriptorBufferInfoRaw *pBufferInfo;
    const VkHandle64 *pTexelBufferView;
} VkWriteDescriptorSetRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint32_t flags;
    uint32_t queueFamilyIndex;
} VkCommandPoolCreateInfoRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    VkHandle64 commandPool;
    uint32_t level;
    uint32_t commandBufferCount;
} VkCommandBufferAllocateInfoRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint32_t flags;
    const void *pInheritanceInfo;
} VkCommandBufferBeginInfoRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint32_t flags;
} VkFenceCreateInfoRaw;

typedef struct {
    uint32_t sType;
    const void *pNext;
    uint32_t waitSemaphoreCount;
    const VkHandle64 *pWaitSemaphores;
    const uint32_t *pWaitDstStageMask;
    uint32_t commandBufferCount;
    const VkCommandBufferH *pCommandBuffers;
    uint32_t signalSemaphoreCount;
    const VkHandle64 *pSignalSemaphores;
} VkSubmitInfoRaw;

struct vk_loader_table {
    void *lib;
    PFN_vkVoidFunction (VKAPI_ATTR *GetInstanceProcAddr)(VkInstanceH, const char *);
    int32_t (VKAPI_ATTR *CreateInstance)(const VkInstanceCreateInfoRaw *, const void *, VkInstanceH *);
};

typedef struct {
    VkHandle64 buf;
    VkHandle64 mem;
    void *mapped;
    size_t byte_cap;
} VkLexBuf;

#ifdef _WIN32
static const char *const vk_loader_candidates[] = {"vulkan-1.dll"};
static void *lib_open(const char *path) { return (void *)LoadLibraryExA(path, NULL, LOAD_LIBRARY_SEARCH_SYSTEM32); }
static void *lib_symbol(void *lib, const char *name) { return (void *)(uintptr_t)GetProcAddress((HMODULE)lib, name); }
static int lib_close(void *lib) { return FreeLibrary((HMODULE)lib) ? 0 : 1; }
#elif defined(__APPLE__)
static const char *const vk_loader_candidates[] = {
    "libvulkan.1.dylib", "libvulkan.dylib",
    "/opt/homebrew/lib/libvulkan.1.dylib", "/opt/homebrew/lib/libvulkan.dylib",
    "/usr/local/lib/libvulkan.1.dylib", "/usr/local/lib/libvulkan.dylib"
};
static void *lib_open(const char *path) { return dlopen(path, RTLD_NOW | RTLD_LOCAL); }
static void *lib_symbol(void *lib, const char *name) { return dlsym(lib, name); }
static int lib_close(void *lib) { return dlclose(lib); }
#else
static const char *const vk_loader_candidates[] = {"libvulkan.so.1", "libvulkan.so"};
static void *lib_open(const char *path) { return dlopen(path, RTLD_NOW | RTLD_LOCAL); }
static void *lib_symbol(void *lib, const char *name) { return dlsym(lib, name); }
static int lib_close(void *lib) { return dlclose(lib); }
#endif

static _Atomic(struct vk_loader_table *) g_loader_published;
static _Atomic(int32_t) force_unavailable_flag;
static _Thread_local char last_error_buf[512];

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
    VkInstanceH instance;
    VkPhysicalDeviceH phys;
    VkDeviceH device;
    VkQueueH queue;
    uint32_t queue_family;
    uint32_t max_storage_range;
    uint32_t max_groups_x;
    char device_name[256];
    VkPhysicalDeviceMemoryPropertiesRaw mem_props;

    /* Instance entrypoints */
    void (VKAPI_ATTR *DestroyInstance)(VkInstanceH, const void *);
    int32_t (VKAPI_ATTR *EnumeratePhysicalDevices)(VkInstanceH, uint32_t *, VkPhysicalDeviceH *);
    void (VKAPI_ATTR *GetPhysicalDeviceProperties)(VkPhysicalDeviceH, VkPhysicalDevicePropertiesRaw *);
    void (VKAPI_ATTR *GetPhysicalDeviceQueueFamilyProperties)(VkPhysicalDeviceH, uint32_t *, VkQueueFamilyPropertiesRaw *);
    void (VKAPI_ATTR *GetPhysicalDeviceMemoryProperties)(VkPhysicalDeviceH, VkPhysicalDeviceMemoryPropertiesRaw *);
    int32_t (VKAPI_ATTR *CreateDevice)(VkPhysicalDeviceH, const VkDeviceCreateInfoRaw *, const void *, VkDeviceH *);
    PFN_vkVoidFunction (VKAPI_ATTR *GetDeviceProcAddr)(VkDeviceH, const char *);

    /* Device entrypoints */
    void (VKAPI_ATTR *DestroyDevice)(VkDeviceH, const void *);
    void (VKAPI_ATTR *GetDeviceQueue)(VkDeviceH, uint32_t, uint32_t, VkQueueH *);
    int32_t (VKAPI_ATTR *DeviceWaitIdle)(VkDeviceH);
    int32_t (VKAPI_ATTR *CreateBuffer)(VkDeviceH, const VkBufferCreateInfoRaw *, const void *, VkHandle64 *);
    void (VKAPI_ATTR *DestroyBuffer)(VkDeviceH, VkHandle64, const void *);
    void (VKAPI_ATTR *GetBufferMemoryRequirements)(VkDeviceH, VkHandle64, VkMemoryRequirementsRaw *);
    int32_t (VKAPI_ATTR *AllocateMemory)(VkDeviceH, const VkMemoryAllocateInfoRaw *, const void *, VkHandle64 *);
    void (VKAPI_ATTR *FreeMemory)(VkDeviceH, VkHandle64, const void *);
    int32_t (VKAPI_ATTR *BindBufferMemory)(VkDeviceH, VkHandle64, VkHandle64, uint64_t);
    int32_t (VKAPI_ATTR *MapMemory)(VkDeviceH, VkHandle64, uint64_t, uint64_t, uint32_t, void **);
    void (VKAPI_ATTR *UnmapMemory)(VkDeviceH, VkHandle64);
    int32_t (VKAPI_ATTR *CreateShaderModule)(VkDeviceH, const VkShaderModuleCreateInfoRaw *, const void *, VkHandle64 *);
    void (VKAPI_ATTR *DestroyShaderModule)(VkDeviceH, VkHandle64, const void *);
    int32_t (VKAPI_ATTR *CreateDescriptorSetLayout)(VkDeviceH, const VkDescriptorSetLayoutCreateInfoRaw *, const void *, VkHandle64 *);
    void (VKAPI_ATTR *DestroyDescriptorSetLayout)(VkDeviceH, VkHandle64, const void *);
    int32_t (VKAPI_ATTR *CreatePipelineLayout)(VkDeviceH, const VkPipelineLayoutCreateInfoRaw *, const void *, VkHandle64 *);
    void (VKAPI_ATTR *DestroyPipelineLayout)(VkDeviceH, VkHandle64, const void *);
    int32_t (VKAPI_ATTR *CreateComputePipelines)(VkDeviceH, VkHandle64, uint32_t, const VkComputePipelineCreateInfoRaw *, const void *, VkHandle64 *);
    void (VKAPI_ATTR *DestroyPipeline)(VkDeviceH, VkHandle64, const void *);
    int32_t (VKAPI_ATTR *CreateDescriptorPool)(VkDeviceH, const VkDescriptorPoolCreateInfoRaw *, const void *, VkHandle64 *);
    void (VKAPI_ATTR *DestroyDescriptorPool)(VkDeviceH, VkHandle64, const void *);
    int32_t (VKAPI_ATTR *AllocateDescriptorSets)(VkDeviceH, const VkDescriptorSetAllocateInfoRaw *, VkHandle64 *);
    void (VKAPI_ATTR *UpdateDescriptorSets)(VkDeviceH, uint32_t, const VkWriteDescriptorSetRaw *, uint32_t, const void *);
    int32_t (VKAPI_ATTR *CreateCommandPool)(VkDeviceH, const VkCommandPoolCreateInfoRaw *, const void *, VkHandle64 *);
    void (VKAPI_ATTR *DestroyCommandPool)(VkDeviceH, VkHandle64, const void *);
    int32_t (VKAPI_ATTR *AllocateCommandBuffers)(VkDeviceH, const VkCommandBufferAllocateInfoRaw *, VkCommandBufferH *);
    int32_t (VKAPI_ATTR *ResetCommandBuffer)(VkCommandBufferH, uint32_t);
    int32_t (VKAPI_ATTR *BeginCommandBuffer)(VkCommandBufferH, const VkCommandBufferBeginInfoRaw *);
    int32_t (VKAPI_ATTR *EndCommandBuffer)(VkCommandBufferH);
    void (VKAPI_ATTR *CmdBindPipeline)(VkCommandBufferH, uint32_t, VkHandle64);
    void (VKAPI_ATTR *CmdBindDescriptorSets)(VkCommandBufferH, uint32_t, VkHandle64, uint32_t, uint32_t, const VkHandle64 *, uint32_t, const uint32_t *);
    void (VKAPI_ATTR *CmdPushConstants)(VkCommandBufferH, VkHandle64, uint32_t, uint32_t, uint32_t, const void *);
    void (VKAPI_ATTR *CmdDispatch)(VkCommandBufferH, uint32_t, uint32_t, uint32_t);
    int32_t (VKAPI_ATTR *CreateFence)(VkDeviceH, const VkFenceCreateInfoRaw *, const void *, VkHandle64 *);
    void (VKAPI_ATTR *DestroyFence)(VkDeviceH, VkHandle64, const void *);
    int32_t (VKAPI_ATTR *ResetFences)(VkDeviceH, uint32_t, const VkHandle64 *);
    int32_t (VKAPI_ATTR *WaitForFences)(VkDeviceH, uint32_t, const VkHandle64 *, uint32_t, uint64_t);
    int32_t (VKAPI_ATTR *QueueSubmit)(VkQueueH, uint32_t, const VkSubmitInfoRaw *, VkHandle64);

    /* Cached pipeline & execution objects */
    VkHandle64 set_layout;
    VkHandle64 pipe_layout;
    VkHandle64 pipeline;
    VkHandle64 desc_pool;
    VkHandle64 desc_set;
    VkHandle64 cmd_pool;
    VkCommandBufferH cmd_buf;
    VkHandle64 fence;

    /* Persistent mapped high-water-mark buffers */
    VkLexBuf buf_src;
    VkLexBuf buf_desc;
    VkLexBuf buf_out;
    int descriptors_bound;
} g_vk;

static void set_error(const char *msg) {
    if (!msg) {
        last_error_buf[0] = '\0';
        return;
    }
    snprintf(last_error_buf, sizeof(last_error_buf), "%s", msg);
}

static struct vk_loader_table *ensure_loader_loaded(void) {
    struct vk_loader_table *pub = atomic_load_explicit(&g_loader_published, memory_order_acquire);
    if (pub) {
        set_error(NULL);
        return pub;
    }
    size_t n = sizeof(vk_loader_candidates) / sizeof(vk_loader_candidates[0]);
    for (size_t i = 0; i < n; i++) {
        void *lib = lib_open(vk_loader_candidates[i]);
        if (!lib) {
            snprintf(last_error_buf, sizeof(last_error_buf),
                     "VULKAN-E001: could not load %s", vk_loader_candidates[i]);
            continue;
        }
        PFN_vkVoidFunction (VKAPI_ATTR *gipa)(VkInstanceH, const char *) = NULL;
        void *p_gipa = lib_symbol(lib, "vkGetInstanceProcAddr");
        memcpy(&gipa, &p_gipa, sizeof(p_gipa));
        if (!gipa) {
            snprintf(last_error_buf, sizeof(last_error_buf),
                     "VULKAN-E002: %s missing vkGetInstanceProcAddr", vk_loader_candidates[i]);
            lib_close(lib);
            continue;
        }
        int32_t (VKAPI_ATTR *ci)(const VkInstanceCreateInfoRaw *, const void *, VkInstanceH *) = NULL;
        PFN_vkVoidFunction f_ci = gipa(NULL, "vkCreateInstance");
        if (!f_ci) {
            void *p_ci = lib_symbol(lib, "vkCreateInstance");
            memcpy(&ci, &p_ci, sizeof(p_ci));
        } else {
            memcpy(&ci, &f_ci, sizeof(f_ci));
        }
        if (!ci) {
            snprintf(last_error_buf, sizeof(last_error_buf),
                     "VULKAN-E002: %s missing vkCreateInstance", vk_loader_candidates[i]);
            lib_close(lib);
            continue;
        }
        struct vk_loader_table *t = (struct vk_loader_table *)calloc(1u, sizeof(*t));
        if (!t) {
            lib_close(lib);
            set_error("VULKAN-E001: out of memory");
            return NULL;
        }
        t->lib = lib;
        t->GetInstanceProcAddr = gipa;
        t->CreateInstance = ci;
        struct vk_loader_table *expected = NULL;
        if (!atomic_compare_exchange_strong_explicit(&g_loader_published, &expected, t,
                                                     memory_order_acq_rel, memory_order_acquire)) {
            lib_close(t->lib);
            free(t);
            t = expected;
        }
        set_error(NULL);
        return t;
    }
    return NULL;
}

static int find_mem_type(uint32_t type_bits, uint32_t want) {
    for (uint32_t i = 0; i < g_vk.mem_props.memoryTypeCount && i < 32u; i++) {
        if (((type_bits >> i) & 1u) != 0u &&
            (g_vk.mem_props.memoryTypes[i].propertyFlags & want) == want) {
            return (int)i;
        }
    }
    return -1;
}

static void free_vk_buf(VkLexBuf *b) {
    if (!g_vk.device) {
        memset(b, 0, sizeof(*b));
        return;
    }
    if (b->mapped && b->mem && g_vk.UnmapMemory) {
        g_vk.UnmapMemory(g_vk.device, b->mem);
    }
    if (b->buf && g_vk.DestroyBuffer) {
        g_vk.DestroyBuffer(g_vk.device, b->buf, NULL);
    }
    if (b->mem && g_vk.FreeMemory) {
        g_vk.FreeMemory(g_vk.device, b->mem, NULL);
    }
    memset(b, 0, sizeof(*b));
}

static int alloc_vk_buf(VkLexBuf *b, size_t bytes, int prefer_cached) {
    if (bytes < 64u) bytes = 64u;
    if ((uint64_t)bytes > (uint64_t)g_vk.max_storage_range) {
        snprintf(last_error_buf, sizeof(last_error_buf),
                 "VULKAN-E006: buffer size %zu exceeds maxStorageBufferRange %u",
                 bytes, g_vk.max_storage_range);
        return LEX_FAILED;
    }

    VkBufferCreateInfoRaw bci;
    memset(&bci, 0, sizeof(bci));
    bci.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO;
    bci.size = (uint64_t)bytes;
    bci.usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
    bci.sharingMode = 0u;

    VkHandle64 buf = 0;
    int32_t rc = g_vk.CreateBuffer(g_vk.device, &bci, NULL, &buf);
    if (rc != VK_SUCCESS || !buf) {
        snprintf(last_error_buf, sizeof(last_error_buf), "VULKAN-E006: vkCreateBuffer failed (%d)", rc);
        return LEX_FAILED;
    }

    VkMemoryRequirementsRaw req;
    memset(&req, 0, sizeof(req));
    g_vk.GetBufferMemoryRequirements(g_vk.device, buf, &req);

    uint32_t candidates[4];
    size_t ncand = 0;
    if (prefer_cached) {
        candidates[ncand++] = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT | VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                              VK_MEMORY_PROPERTY_HOST_COHERENT_BIT | VK_MEMORY_PROPERTY_HOST_CACHED_BIT;
        candidates[ncand++] = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT |
                              VK_MEMORY_PROPERTY_HOST_CACHED_BIT;
        candidates[ncand++] = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT | VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                              VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
        candidates[ncand++] = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    } else {
        candidates[ncand++] = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT | VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                              VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
        candidates[ncand++] = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    }

    VkHandle64 mem = 0;
    int32_t alloc_rc = -1;
    for (size_t ci = 0; ci < ncand; ci++) {
        int mt = find_mem_type(req.memoryTypeBits, candidates[ci]);
        if (mt < 0) continue;
        VkMemoryAllocateInfoRaw mai;
        memset(&mai, 0, sizeof(mai));
        mai.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO;
        mai.allocationSize = req.size;
        mai.memoryTypeIndex = (uint32_t)mt;
        alloc_rc = g_vk.AllocateMemory(g_vk.device, &mai, NULL, &mem);
        if (alloc_rc == VK_SUCCESS && mem) break;
        mem = 0;
    }
    if (alloc_rc != VK_SUCCESS || !mem) {
        g_vk.DestroyBuffer(g_vk.device, buf, NULL);
        set_error("VULKAN-E006: no HOST_VISIBLE|HOST_COHERENT memory type available");
        return LEX_FAILED;
    }

    void *mapped = NULL;
    if (g_vk.BindBufferMemory(g_vk.device, buf, mem, 0u) != VK_SUCCESS ||
        g_vk.MapMemory(g_vk.device, mem, 0u, VK_WHOLE_SIZE, 0u, &mapped) != VK_SUCCESS ||
        !mapped) {
        g_vk.DestroyBuffer(g_vk.device, buf, NULL);
        g_vk.FreeMemory(g_vk.device, mem, NULL);
        set_error("VULKAN-E006: vkBindBufferMemory/vkMapMemory failed");
        return LEX_FAILED;
    }

    b->buf = buf;
    b->mem = mem;
    b->mapped = mapped;
    b->byte_cap = bytes;
    return LEX_OK;
}

static void shutdown_locked(void) {
    if (g_vk.device) {
        if (g_vk.DeviceWaitIdle) {
            (void)g_vk.DeviceWaitIdle(g_vk.device);
        }
        free_vk_buf(&g_vk.buf_src);
        free_vk_buf(&g_vk.buf_desc);
        free_vk_buf(&g_vk.buf_out);
        if (g_vk.fence && g_vk.DestroyFence) g_vk.DestroyFence(g_vk.device, g_vk.fence, NULL);
        if (g_vk.cmd_pool && g_vk.DestroyCommandPool) g_vk.DestroyCommandPool(g_vk.device, g_vk.cmd_pool, NULL);
        if (g_vk.desc_pool && g_vk.DestroyDescriptorPool) g_vk.DestroyDescriptorPool(g_vk.device, g_vk.desc_pool, NULL);
        if (g_vk.pipeline && g_vk.DestroyPipeline) g_vk.DestroyPipeline(g_vk.device, g_vk.pipeline, NULL);
        if (g_vk.pipe_layout && g_vk.DestroyPipelineLayout) g_vk.DestroyPipelineLayout(g_vk.device, g_vk.pipe_layout, NULL);
        if (g_vk.set_layout && g_vk.DestroyDescriptorSetLayout) g_vk.DestroyDescriptorSetLayout(g_vk.device, g_vk.set_layout, NULL);
        if (g_vk.DestroyDevice) g_vk.DestroyDevice(g_vk.device, NULL);
    }
    if (g_vk.instance && g_vk.DestroyInstance) {
        g_vk.DestroyInstance(g_vk.instance, NULL);
    }
    memset(&g_vk, 0, sizeof(g_vk));
}

static int select_physical_device(
    VkInstanceH instance,
    void (VKAPI_ATTR *enum_devs)(VkInstanceH, uint32_t *, VkPhysicalDeviceH *),
    void (VKAPI_ATTR *get_props)(VkPhysicalDeviceH, VkPhysicalDevicePropertiesRaw *),
    void (VKAPI_ATTR *get_qfam)(VkPhysicalDeviceH, uint32_t *, VkQueueFamilyPropertiesRaw *),
    VkPhysicalDeviceH *out_pd,
    uint32_t *out_qfam,
    VkPhysicalDevicePropertiesRaw *out_props
) {
    (void)enum_devs;
    uint32_t count = 0u;
    int32_t (*fn_enum)(VkInstanceH, uint32_t *, VkPhysicalDeviceH *) = NULL;
    memcpy(&fn_enum, &enum_devs, sizeof(enum_devs));
    if (fn_enum(instance, &count, NULL) != VK_SUCCESS || count == 0u) {
        return 0;
    }
    if (count > 16u) count = 16u;
    VkPhysicalDeviceH devs[16];
    if (fn_enum(instance, &count, devs) != VK_SUCCESS || count == 0u) {
        return 0;
    }

    const char *want = getenv("SIMPLE_VULKAN_DEVICE");
    int best_rank = -1;
    uint32_t best_qfam = 0u;
    VkPhysicalDeviceH best_pd = NULL;
    VkPhysicalDevicePropertiesRaw best_props;
    memset(&best_props, 0, sizeof(best_props));

    for (uint32_t i = 0; i < count; i++) {
        VkPhysicalDevicePropertiesRaw props;
        memset(&props, 0, sizeof(props));
        get_props(devs[i], &props);
        uint32_t max_inv = props.limits_words[58];
        if (props.apiVersion < VK_API_VERSION_1_1 || max_inv < VK_LEX_LOCAL_SIZE) {
            continue;
        }
        uint32_t nfam = 0u;
        get_qfam(devs[i], &nfam, NULL);
        if (nfam == 0u) continue;
        if (nfam > 32u) nfam = 32u;
        VkQueueFamilyPropertiesRaw fams[32];
        memset(fams, 0, sizeof(fams));
        get_qfam(devs[i], &nfam, fams);
        int comp_q = -1;
        for (uint32_t fi = 0; fi < nfam; fi++) {
            if ((fams[fi].queueFlags & VK_QUEUE_COMPUTE_BIT) != 0u && fams[fi].queueCount > 0u) {
                comp_q = (int)fi;
                break;
            }
        }
        if (comp_q < 0) continue;

        int rank = 1;
        if (props.deviceType == 2u) rank = 3;      /* Discrete GPU */
        else if (props.deviceType == 1u) rank = 2; /* Integrated GPU */
        if (want && want[0] != '\0' && strstr(props.deviceName, want) != NULL) {
            rank = 10;
        }
        if (rank > best_rank) {
            best_rank = rank;
            best_pd = devs[i];
            best_qfam = (uint32_t)comp_q;
            best_props = props;
        }
    }
    if (!best_pd) return 0;
    if (out_pd) *out_pd = best_pd;
    if (out_qfam) *out_qfam = best_qfam;
    if (out_props) *out_props = best_props;
    return 1;
}

static int32_t create_vk_instance(struct vk_loader_table *ldr,
                                  const VkApplicationInfoRaw *app,
                                  VkInstanceH *out_inst) {
    VkInstanceCreateInfoRaw ici;
    memset(&ici, 0, sizeof(ici));
    ici.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO;
    ici.pApplicationInfo = app;

    *out_inst = NULL;
#if defined(__APPLE__)
    const char *portability_ext = "VK_KHR_portability_enumeration";
    ici.flags = VK_INSTANCE_CREATE_ENUMERATE_PORTABILITY_BIT_KHR;
    ici.enabledExtensionCount = 1u;
    ici.ppEnabledExtensionNames = &portability_ext;
    int32_t rc = ldr->CreateInstance(&ici, NULL, out_inst);
    if (rc != VK_SUCCESS || !*out_inst) {
        ici.flags = 0u;
        ici.enabledExtensionCount = 0u;
        ici.ppEnabledExtensionNames = NULL;
        *out_inst = NULL;
        rc = ldr->CreateInstance(&ici, NULL, out_inst);
    }
    return rc;
#else
    return ldr->CreateInstance(&ici, NULL, out_inst);
#endif
}

static int init_locked(int *was_cold) {
    if (atomic_load_explicit(&force_unavailable_flag, memory_order_acquire) != 0) {
        set_error("Vulkan lexical provider forced unavailable via test seam");
        return LEX_UNAVAILABLE;
    }
    if (g_vk.initialized) {
        if (was_cold) *was_cold = 0;
        return LEX_OK;
    }
    if (was_cold) *was_cold = 1;

    struct vk_loader_table *ldr = ensure_loader_loaded();
    if (!ldr) {
        return LEX_UNAVAILABLE;
    }

    VkApplicationInfoRaw app;
    memset(&app, 0, sizeof(app));
    app.sType = VK_STRUCTURE_TYPE_APPLICATION_INFO;
    app.pApplicationName = "simple-lexical-vulkan";
    app.applicationVersion = 1u;
    app.pEngineName = "simple";
    app.engineVersion = 1u;
    app.apiVersion = VK_API_VERSION_1_1;

    int32_t ci_rc = create_vk_instance(ldr, &app, &g_vk.instance);
    if (ci_rc != VK_SUCCESS || !g_vk.instance) {
        memset(&g_vk, 0, sizeof(g_vk));
        set_error("VULKAN-E003: vkCreateInstance failed");
        return LEX_UNAVAILABLE;
    }

    const char *missing = NULL;
#define LOAD_INST(field, sym)                                                         \
    do {                                                                              \
        if (!missing) {                                                               \
            PFN_vkVoidFunction fn = ldr->GetInstanceProcAddr(g_vk.instance, sym);    \
            memcpy(&g_vk.field, &fn, sizeof(fn));                                     \
            if (!g_vk.field) missing = sym;                                           \
        }                                                                             \
    } while (0)
    LOAD_INST(DestroyInstance, "vkDestroyInstance");
    LOAD_INST(EnumeratePhysicalDevices, "vkEnumeratePhysicalDevices");
    LOAD_INST(GetPhysicalDeviceProperties, "vkGetPhysicalDeviceProperties");
    LOAD_INST(GetPhysicalDeviceQueueFamilyProperties, "vkGetPhysicalDeviceQueueFamilyProperties");
    LOAD_INST(GetPhysicalDeviceMemoryProperties, "vkGetPhysicalDeviceMemoryProperties");
    LOAD_INST(CreateDevice, "vkCreateDevice");
    LOAD_INST(GetDeviceProcAddr, "vkGetDeviceProcAddr");
#undef LOAD_INST
    if (missing) {
        snprintf(last_error_buf, sizeof(last_error_buf), "VULKAN-E003: missing instance proc %s", missing);
        shutdown_locked();
        return LEX_FAILED;
    }

    void (VKAPI_ATTR *enum_void)(VkInstanceH, uint32_t *, VkPhysicalDeviceH *) = NULL;
    memcpy(&enum_void, &g_vk.EnumeratePhysicalDevices, sizeof(enum_void));
    VkPhysicalDevicePropertiesRaw props;
    if (!select_physical_device(g_vk.instance, enum_void, g_vk.GetPhysicalDeviceProperties,
                                g_vk.GetPhysicalDeviceQueueFamilyProperties,
                                &g_vk.phys, &g_vk.queue_family, &props)) {
        set_error("VULKAN-E003: no Vulkan 1.1+ compute device available");
        shutdown_locked();
        return LEX_UNAVAILABLE;
    }

    g_vk.max_storage_range = props.limits_words[7];
    g_vk.max_groups_x = props.limits_words[55];
    if (g_vk.max_storage_range == 0u) g_vk.max_storage_range = 134217728u;
    if (g_vk.max_groups_x == 0u) g_vk.max_groups_x = 65535u;
    snprintf(g_vk.device_name, sizeof(g_vk.device_name), "%s", props.deviceName);
    g_vk.GetPhysicalDeviceMemoryProperties(g_vk.phys, &g_vk.mem_props);

    float prio = 1.0f;
    VkDeviceQueueCreateInfoRaw qci;
    memset(&qci, 0, sizeof(qci));
    qci.sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO;
    qci.queueFamilyIndex = g_vk.queue_family;
    qci.queueCount = 1u;
    qci.pQueuePriorities = &prio;

    VkDeviceCreateInfoRaw dci;
    memset(&dci, 0, sizeof(dci));
    dci.sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO;
    dci.queueCreateInfoCount = 1u;
    dci.pQueueCreateInfos = &qci;

#if defined(__APPLE__)
    const char *portability_subset_ext = "VK_KHR_portability_subset";
    dci.enabledExtensionCount = 1u;
    dci.ppEnabledExtensionNames = &portability_subset_ext;
    int32_t cd_rc = g_vk.CreateDevice(g_vk.phys, &dci, NULL, &g_vk.device);
    if (cd_rc != VK_SUCCESS || !g_vk.device) {
        dci.enabledExtensionCount = 0u;
        dci.ppEnabledExtensionNames = NULL;
        g_vk.device = NULL;
        cd_rc = g_vk.CreateDevice(g_vk.phys, &dci, NULL, &g_vk.device);
    }
#else
    int32_t cd_rc = g_vk.CreateDevice(g_vk.phys, &dci, NULL, &g_vk.device);
#endif
    if (cd_rc != VK_SUCCESS || !g_vk.device) {
        set_error("VULKAN-E004: vkCreateDevice failed");
        shutdown_locked();
        return LEX_FAILED;
    }

#define LOAD_DEV(field, sym)                                                         \
    do {                                                                             \
        if (!missing) {                                                              \
            PFN_vkVoidFunction fn = g_vk.GetDeviceProcAddr(g_vk.device, sym);        \
            memcpy(&g_vk.field, &fn, sizeof(fn));                                    \
            if (!g_vk.field) missing = sym;                                          \
        }                                                                            \
    } while (0)
    LOAD_DEV(DestroyDevice, "vkDestroyDevice");
    LOAD_DEV(GetDeviceQueue, "vkGetDeviceQueue");
    LOAD_DEV(DeviceWaitIdle, "vkDeviceWaitIdle");
    LOAD_DEV(CreateBuffer, "vkCreateBuffer");
    LOAD_DEV(DestroyBuffer, "vkDestroyBuffer");
    LOAD_DEV(GetBufferMemoryRequirements, "vkGetBufferMemoryRequirements");
    LOAD_DEV(AllocateMemory, "vkAllocateMemory");
    LOAD_DEV(FreeMemory, "vkFreeMemory");
    LOAD_DEV(BindBufferMemory, "vkBindBufferMemory");
    LOAD_DEV(MapMemory, "vkMapMemory");
    LOAD_DEV(UnmapMemory, "vkUnmapMemory");
    LOAD_DEV(CreateShaderModule, "vkCreateShaderModule");
    LOAD_DEV(DestroyShaderModule, "vkDestroyShaderModule");
    LOAD_DEV(CreateDescriptorSetLayout, "vkCreateDescriptorSetLayout");
    LOAD_DEV(DestroyDescriptorSetLayout, "vkDestroyDescriptorSetLayout");
    LOAD_DEV(CreatePipelineLayout, "vkCreatePipelineLayout");
    LOAD_DEV(DestroyPipelineLayout, "vkDestroyPipelineLayout");
    LOAD_DEV(CreateComputePipelines, "vkCreateComputePipelines");
    LOAD_DEV(DestroyPipeline, "vkDestroyPipeline");
    LOAD_DEV(CreateDescriptorPool, "vkCreateDescriptorPool");
    LOAD_DEV(DestroyDescriptorPool, "vkDestroyDescriptorPool");
    LOAD_DEV(AllocateDescriptorSets, "vkAllocateDescriptorSets");
    LOAD_DEV(UpdateDescriptorSets, "vkUpdateDescriptorSets");
    LOAD_DEV(CreateCommandPool, "vkCreateCommandPool");
    LOAD_DEV(DestroyCommandPool, "vkDestroyCommandPool");
    LOAD_DEV(AllocateCommandBuffers, "vkAllocateCommandBuffers");
    LOAD_DEV(ResetCommandBuffer, "vkResetCommandBuffer");
    LOAD_DEV(BeginCommandBuffer, "vkBeginCommandBuffer");
    LOAD_DEV(EndCommandBuffer, "vkEndCommandBuffer");
    LOAD_DEV(CmdBindPipeline, "vkCmdBindPipeline");
    LOAD_DEV(CmdBindDescriptorSets, "vkCmdBindDescriptorSets");
    LOAD_DEV(CmdPushConstants, "vkCmdPushConstants");
    LOAD_DEV(CmdDispatch, "vkCmdDispatch");
    LOAD_DEV(CreateFence, "vkCreateFence");
    LOAD_DEV(DestroyFence, "vkDestroyFence");
    LOAD_DEV(ResetFences, "vkResetFences");
    LOAD_DEV(WaitForFences, "vkWaitForFences");
    LOAD_DEV(QueueSubmit, "vkQueueSubmit");
#undef LOAD_DEV
    if (missing) {
        snprintf(last_error_buf, sizeof(last_error_buf), "VULKAN-E004: missing device proc %s", missing);
        shutdown_locked();
        return LEX_FAILED;
    }

    g_vk.GetDeviceQueue(g_vk.device, g_vk.queue_family, 0u, &g_vk.queue);

    /* Shader module */
    VkShaderModuleCreateInfoRaw smci;
    memset(&smci, 0, sizeof(smci));
    smci.sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO;
    smci.codeSize = simple_gpu_lexical_spv_word_count * sizeof(uint32_t);
    smci.pCode = simple_gpu_lexical_spv_words;
    VkHandle64 shader = 0;
    int32_t rc = g_vk.CreateShaderModule(g_vk.device, &smci, NULL, &shader);
    if (rc != VK_SUCCESS || !shader) {
        snprintf(last_error_buf, sizeof(last_error_buf),
                 "VULKAN-E005: vkCreateShaderModule failed (%d)", rc);
        shutdown_locked();
        return LEX_FAILED;
    }

    /* Descriptor set layout: 3 storage buffers in set 0 */
    VkDescriptorSetLayoutBindingRaw bindings[3];
    memset(bindings, 0, sizeof(bindings));
    for (uint32_t b = 0; b < 3u; b++) {
        bindings[b].binding = b;
        bindings[b].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
        bindings[b].descriptorCount = 1u;
        bindings[b].stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
    }
    VkDescriptorSetLayoutCreateInfoRaw dslci;
    memset(&dslci, 0, sizeof(dslci));
    dslci.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO;
    dslci.bindingCount = 3u;
    dslci.pBindings = bindings;
    rc = g_vk.CreateDescriptorSetLayout(g_vk.device, &dslci, NULL, &g_vk.set_layout);
    if (rc != VK_SUCCESS || !g_vk.set_layout) {
        g_vk.DestroyShaderModule(g_vk.device, shader, NULL);
        snprintf(last_error_buf, sizeof(last_error_buf),
                 "VULKAN-E005: vkCreateDescriptorSetLayout failed (%d)", rc);
        shutdown_locked();
        return LEX_FAILED;
    }

    /* Pipeline layout: 4-byte push constant */
    VkPushConstantRangeRaw pcr;
    pcr.stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
    pcr.offset = 0u;
    pcr.size = 4u;
    VkPipelineLayoutCreateInfoRaw plci;
    memset(&plci, 0, sizeof(plci));
    plci.sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO;
    plci.setLayoutCount = 1u;
    plci.pSetLayouts = &g_vk.set_layout;
    plci.pushConstantRangeCount = 1u;
    plci.pPushConstantRanges = &pcr;
    rc = g_vk.CreatePipelineLayout(g_vk.device, &plci, NULL, &g_vk.pipe_layout);
    if (rc != VK_SUCCESS || !g_vk.pipe_layout) {
        g_vk.DestroyShaderModule(g_vk.device, shader, NULL);
        snprintf(last_error_buf, sizeof(last_error_buf),
                 "VULKAN-E005: vkCreatePipelineLayout failed (%d)", rc);
        shutdown_locked();
        return LEX_FAILED;
    }

    /* Compute pipeline */
    VkComputePipelineCreateInfoRaw cpci;
    memset(&cpci, 0, sizeof(cpci));
    cpci.sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO;
    cpci.stage.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO;
    cpci.stage.stage = VK_SHADER_STAGE_COMPUTE_BIT;
    cpci.stage.module = shader;
    cpci.stage.pName = "main";
    cpci.layout = g_vk.pipe_layout;
    cpci.basePipelineIndex = -1;
    rc = g_vk.CreateComputePipelines(g_vk.device, 0u, 1u, &cpci, NULL, &g_vk.pipeline);
    g_vk.DestroyShaderModule(g_vk.device, shader, NULL);
    if (rc != VK_SUCCESS || !g_vk.pipeline) {
        snprintf(last_error_buf, sizeof(last_error_buf),
                 "VULKAN-E005: vkCreateComputePipelines failed (%d)", rc);
        shutdown_locked();
        return LEX_FAILED;
    }

    /* Descriptor pool + set */
    VkDescriptorPoolSizeRaw dps;
    dps.type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    dps.descriptorCount = 3u;
    VkDescriptorPoolCreateInfoRaw dpci;
    memset(&dpci, 0, sizeof(dpci));
    dpci.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO;
    dpci.maxSets = 1u;
    dpci.poolSizeCount = 1u;
    dpci.pPoolSizes = &dps;
    if (g_vk.CreateDescriptorPool(g_vk.device, &dpci, NULL, &g_vk.desc_pool) != VK_SUCCESS) {
        set_error("VULKAN-E005: vkCreateDescriptorPool failed");
        shutdown_locked();
        return LEX_FAILED;
    }
    VkDescriptorSetAllocateInfoRaw dsai;
    memset(&dsai, 0, sizeof(dsai));
    dsai.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO;
    dsai.descriptorPool = g_vk.desc_pool;
    dsai.descriptorSetCount = 1u;
    dsai.pSetLayouts = &g_vk.set_layout;
    if (g_vk.AllocateDescriptorSets(g_vk.device, &dsai, &g_vk.desc_set) != VK_SUCCESS) {
        set_error("VULKAN-E005: vkAllocateDescriptorSets failed");
        shutdown_locked();
        return LEX_FAILED;
    }

    /* Command pool + buffer + fence */
    VkCommandPoolCreateInfoRaw cmdpci;
    memset(&cmdpci, 0, sizeof(cmdpci));
    cmdpci.sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO;
    cmdpci.flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT;
    cmdpci.queueFamilyIndex = g_vk.queue_family;
    if (g_vk.CreateCommandPool(g_vk.device, &cmdpci, NULL, &g_vk.cmd_pool) != VK_SUCCESS) {
        set_error("VULKAN-E005: vkCreateCommandPool failed");
        shutdown_locked();
        return LEX_FAILED;
    }
    VkCommandBufferAllocateInfoRaw cbai;
    memset(&cbai, 0, sizeof(cbai));
    cbai.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO;
    cbai.commandPool = g_vk.cmd_pool;
    cbai.commandBufferCount = 1u;
    if (g_vk.AllocateCommandBuffers(g_vk.device, &cbai, &g_vk.cmd_buf) != VK_SUCCESS || !g_vk.cmd_buf) {
        set_error("VULKAN-E005: vkAllocateCommandBuffers failed");
        shutdown_locked();
        return LEX_FAILED;
    }
    VkFenceCreateInfoRaw fci;
    memset(&fci, 0, sizeof(fci));
    fci.sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO;
    if (g_vk.CreateFence(g_vk.device, &fci, NULL, &g_vk.fence) != VK_SUCCESS || !g_vk.fence) {
        set_error("VULKAN-E005: vkCreateFence failed");
        shutdown_locked();
        return LEX_FAILED;
    }

    g_vk.initialized = 1;
    set_error(NULL);
    return LEX_OK;
}

static int ensure_buffers_locked(size_t src_bytes, size_t total_blocks, int *grew) {
    size_t need_src = ((src_bytes > 0u ? src_bytes : 64u) + 3u) & ~(size_t)3u;
    size_t need_desc = (total_blocks > 0u ? total_blocks : 1u) * 4u * sizeof(uint32_t);
    size_t need_out = (total_blocks > 0u ? total_blocks : 1u) * LEXICAL_GPU_BLOCK_WORDS_V1 * sizeof(uint32_t);
    if (grew) *grew = 0;

    if (need_src > g_vk.buf_src.byte_cap) {
        size_t cap = 4096u;
        while (cap < need_src) cap *= 2u;
        free_vk_buf(&g_vk.buf_src);
        if (alloc_vk_buf(&g_vk.buf_src, cap, 0) != LEX_OK) return LEX_FAILED;
        g_vk.descriptors_bound = 0;
        if (grew) *grew = 1;
    }
    if (need_desc > g_vk.buf_desc.byte_cap) {
        size_t cap = 4096u * 4u * sizeof(uint32_t);
        while (cap < need_desc) cap *= 2u;
        free_vk_buf(&g_vk.buf_desc);
        if (alloc_vk_buf(&g_vk.buf_desc, cap, 0) != LEX_OK) return LEX_FAILED;
        g_vk.descriptors_bound = 0;
        if (grew) *grew = 1;
    }
    if (need_out > g_vk.buf_out.byte_cap) {
        size_t cap = 4096u * LEXICAL_GPU_BLOCK_WORDS_V1 * sizeof(uint32_t);
        while (cap < need_out) cap *= 2u;
        free_vk_buf(&g_vk.buf_out);
        if (alloc_vk_buf(&g_vk.buf_out, cap, 1) != LEX_OK) return LEX_FAILED;
        g_vk.descriptors_bound = 0;
        if (grew) *grew = 1;
    }

    if (!g_vk.descriptors_bound) {
        VkDescriptorBufferInfoRaw infos[3];
        VkWriteDescriptorSetRaw writes[3];
        VkHandle64 bufs[3] = {g_vk.buf_src.buf, g_vk.buf_desc.buf, g_vk.buf_out.buf};
        memset(infos, 0, sizeof(infos));
        memset(writes, 0, sizeof(writes));
        for (uint32_t i = 0; i < 3u; i++) {
            infos[i].buffer = bufs[i];
            infos[i].offset = 0u;
            infos[i].range = VK_WHOLE_SIZE;
            writes[i].sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET;
            writes[i].dstSet = g_vk.desc_set;
            writes[i].dstBinding = i;
            writes[i].descriptorCount = 1u;
            writes[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
            writes[i].pBufferInfo = &infos[i];
        }
        g_vk.UpdateDescriptorSets(g_vk.device, 3u, writes, 0u, NULL);
        g_vk.descriptors_bound = 1;
    }
    return LEX_OK;
}

LEX_VK_EXPORT
const char *simple_gpu_lexical_last_error(void) {
    return last_error_buf;
}

LEX_VK_EXPORT
int64_t simple_gpu_lexical_set_force_unavailable(int64_t force) {
    atomic_store_explicit(&force_unavailable_flag, force ? 1 : 0, memory_order_release);
    return force ? 1 : 0;
}

LEX_VK_EXPORT
int64_t simple_gpu_lexical_is_available(void) {
    if (atomic_load_explicit(&force_unavailable_flag, memory_order_acquire) != 0) {
        return 0;
    }
    lock_state();
    if (g_vk.initialized) {
        unlock_state();
        return 1;
    }
    struct vk_loader_table *ldr = ensure_loader_loaded();
    if (!ldr) {
        unlock_state();
        return 0;
    }
    VkApplicationInfoRaw app;
    memset(&app, 0, sizeof(app));
    app.sType = VK_STRUCTURE_TYPE_APPLICATION_INFO;
    app.apiVersion = VK_API_VERSION_1_1;
    VkInstanceH inst = NULL;
    if (create_vk_instance(ldr, &app, &inst) != VK_SUCCESS || !inst) {
        unlock_state();
        return 0;
    }
    void (VKAPI_ATTR *destroy_inst)(VkInstanceH, const void *) = NULL;
    void (VKAPI_ATTR *enum_devs)(VkInstanceH, uint32_t *, VkPhysicalDeviceH *) = NULL;
    void (VKAPI_ATTR *get_props)(VkPhysicalDeviceH, VkPhysicalDevicePropertiesRaw *) = NULL;
    void (VKAPI_ATTR *get_qfam)(VkPhysicalDeviceH, uint32_t *, VkQueueFamilyPropertiesRaw *) = NULL;
    PFN_vkVoidFunction f;
    f = ldr->GetInstanceProcAddr(inst, "vkDestroyInstance"); memcpy(&destroy_inst, &f, sizeof(f));
    f = ldr->GetInstanceProcAddr(inst, "vkEnumeratePhysicalDevices"); memcpy(&enum_devs, &f, sizeof(f));
    f = ldr->GetInstanceProcAddr(inst, "vkGetPhysicalDeviceProperties"); memcpy(&get_props, &f, sizeof(f));
    f = ldr->GetInstanceProcAddr(inst, "vkGetPhysicalDeviceQueueFamilyProperties"); memcpy(&get_qfam, &f, sizeof(f));
    int ok = 0;
    if (enum_devs && get_props && get_qfam) {
        ok = select_physical_device(inst, enum_devs, get_props, get_qfam, NULL, NULL, NULL);
    }
    if (destroy_inst) destroy_inst(inst, NULL);
    unlock_state();
    return ok ? 1 : 0;
}

LEX_VK_EXPORT
int64_t simple_gpu_lexical_init(void) {
    lock_state();
    int cold = 0;
    int rc = init_locked(&cold);
    unlock_state();
    return (int64_t)rc;
}

LEX_VK_EXPORT
int64_t simple_gpu_lexical_shutdown(void) {
    lock_state();
    shutdown_locked();
    unlock_state();
    return LEX_OK;
}

LEX_VK_EXPORT
int64_t simple_gpu_lexical_device_name(char *out_buf, int64_t cap, int64_t *out_len) {
    if (out_len) *out_len = 0;
    if (!out_buf || cap <= 0) return LEX_INVALID;
    out_buf[0] = '\0';
    lock_state();
    int cold = 0;
    int rc = init_locked(&cold);
    if (rc != LEX_OK) {
        unlock_state();
        return (int64_t)rc;
    }
    size_t n = strlen(g_vk.device_name);
    if (n >= (size_t)cap) n = (size_t)cap - 1u;
    memcpy(out_buf, g_vk.device_name, n);
    out_buf[n] = '\0';
    if (out_len) *out_len = (int64_t)n;
    unlock_state();
    return LEX_OK;
}

LEX_VK_EXPORT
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
        out_receipt->status = LEX_INVALID;
    }
    if (!out_receipt) return LEX_INVALID;
    if (atomic_load_explicit(&force_unavailable_flag, memory_order_acquire) != 0) {
        out_receipt->status = LEX_UNAVAILABLE;
        return LEX_UNAVAILABLE;
    }
    if (total_bytes > (uint64_t)UINT32_MAX || file_count == 0u || !file_starts || !file_lengths) {
        return LEX_INVALID;
    }
    if (total_bytes > 0u && !source_bytes) {
        return LEX_INVALID;
    }

    uint64_t total_blocks_u64 = 0u;
    for (uint32_t f = 0; f < file_count; f++) {
        uint64_t s = file_starts[f];
        uint64_t l = file_lengths[f];
        if (s > total_bytes || l > total_bytes - s) {
            return LEX_INVALID;
        }
        total_blocks_u64 += (l + 31ULL) >> 5ULL;
    }
    if (total_blocks_u64 > (uint64_t)UINT32_MAX) {
        return LEX_INVALID;
    }
    uint32_t total_blocks = (uint32_t)total_blocks_u64;
    if (out_blocks_cap_words < (uint64_t)total_blocks * LEXICAL_GPU_BLOCK_WORDS_V1) {
        return LEX_INVALID;
    }
    if (total_blocks > 0u && !out_blocks) {
        return LEX_INVALID;
    }

    uint64_t t_start = now_ns();
    lock_state();
    int was_cold = 0;
    int rc = init_locked(&was_cold);
    if (rc != LEX_OK) {
        unlock_state();
        out_receipt->status = rc;
        return rc;
    }

    if (total_blocks == 0u) {
        uint64_t t_end = now_ns();
        unlock_state();
        out_receipt->status = LEX_OK;
        out_receipt->total_bytes = (int64_t)total_bytes;
        out_receipt->file_count = (int64_t)file_count;
        out_receipt->total_blocks = 0;
        out_receipt->total_structural = 0;
        out_receipt->total_us = (int64_t)((t_end - t_start) / 1000ULL);
        out_receipt->warm_reuse = was_cold ? 0 : 1;
        return LEX_OK;
    }

    int grew = 0;
    if (ensure_buffers_locked((size_t)total_bytes, (size_t)total_blocks, &grew) != LEX_OK) {
        unlock_state();
        out_receipt->status = LEX_FAILED;
        return LEX_FAILED;
    }

    uint64_t t_h2d0 = now_ns();
    if (total_bytes > 0u) {
        memcpy(g_vk.buf_src.mapped, source_bytes, (size_t)total_bytes);
        size_t rem4 = (size_t)(total_bytes & 3u);
        if (rem4 != 0u) {
            memset((uint8_t *)g_vk.buf_src.mapped + (size_t)total_bytes, 0, 4u - rem4);
        }
    }
    uint32_t *desc = (uint32_t *)g_vk.buf_desc.mapped;
    uint32_t block_idx = 0u;
    for (uint32_t f = 0; f < file_count; f++) {
        uint32_t start = file_starts[f];
        uint32_t len = file_lengths[f];
        uint32_t fblocks = (len + 31u) >> 5u;
        for (uint32_t lb = 0; lb < fblocks; lb++) {
            uint32_t rel = lb << 5u;
            uint32_t rem = len - rel;
            uint32_t valid = rem >= 32u ? 32u : rem;
            size_t di = (size_t)block_idx * 4u;
            desc[di + 0u] = start + rel;
            desc[di + 1u] = valid;
            desc[di + 2u] = f;
            desc[di + 3u] = 0u;
            block_idx++;
        }
    }
    uint64_t t_h2d1 = now_ns();

    uint32_t groups_x = (total_blocks + VK_LEX_LOCAL_SIZE - 1u) / VK_LEX_LOCAL_SIZE;
    if (groups_x > g_vk.max_groups_x) {
        unlock_state();
        set_error("VULKAN-E007: dispatch workgroups exceed maxComputeWorkGroupCount[0]");
        out_receipt->status = LEX_INVALID;
        return LEX_INVALID;
    }

    uint64_t t_k0 = now_ns();
    VkCommandBufferBeginInfoRaw cbbi;
    memset(&cbbi, 0, sizeof(cbbi));
    cbbi.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO;
    cbbi.flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;

    int32_t vk_err = VK_SUCCESS;
    vk_err |= g_vk.ResetCommandBuffer(g_vk.cmd_buf, 0u);
    vk_err |= g_vk.BeginCommandBuffer(g_vk.cmd_buf, &cbbi);
    if (vk_err == VK_SUCCESS) {
        g_vk.CmdBindPipeline(g_vk.cmd_buf, VK_PIPELINE_BIND_POINT_COMPUTE, g_vk.pipeline);
        g_vk.CmdBindDescriptorSets(g_vk.cmd_buf, VK_PIPELINE_BIND_POINT_COMPUTE,
                                   g_vk.pipe_layout, 0u, 1u, &g_vk.desc_set, 0u, NULL);
        g_vk.CmdPushConstants(g_vk.cmd_buf, g_vk.pipe_layout,
                              VK_SHADER_STAGE_COMPUTE_BIT, 0u, 4u, &total_blocks);
        g_vk.CmdDispatch(g_vk.cmd_buf, groups_x, 1u, 1u);
        vk_err |= g_vk.EndCommandBuffer(g_vk.cmd_buf);
    }

    VkSubmitInfoRaw si;
    memset(&si, 0, sizeof(si));
    si.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO;
    si.commandBufferCount = 1u;
    si.pCommandBuffers = &g_vk.cmd_buf;

    uint64_t t_sync0 = 0, t_sync1 = 0;
    if (vk_err == VK_SUCCESS) {
        vk_err = g_vk.QueueSubmit(g_vk.queue, 1u, &si, g_vk.fence);
    }
    t_sync0 = now_ns();
    if (vk_err == VK_SUCCESS) {
        vk_err = g_vk.WaitForFences(g_vk.device, 1u, &g_vk.fence, 1u, UINT64_MAX);
    }
    t_sync1 = now_ns();
    if (vk_err == VK_SUCCESS) {
        vk_err = g_vk.ResetFences(g_vk.device, 1u, &g_vk.fence);
    }
    uint64_t t_k1 = now_ns();

    if (vk_err != VK_SUCCESS) {
        snprintf(last_error_buf, sizeof(last_error_buf),
                 "VULKAN-E007: command submission/fence wait failed (%d)", vk_err);
        unlock_state();
        out_receipt->status = LEX_FAILED;
        return LEX_FAILED;
    }

    uint64_t t_d2h0 = now_ns();
    size_t out_bytes = (size_t)total_blocks * LEXICAL_GPU_BLOCK_WORDS_V1 * sizeof(uint32_t);
    memcpy(out_blocks, g_vk.buf_out.mapped, out_bytes);
    int64_t total_structural = 0;
    for (uint32_t b = 0; b < total_blocks; b++) {
        total_structural += (int64_t)out_blocks[(size_t)b * LEXICAL_GPU_BLOCK_WORDS_V1 + LEX_GPU_WORD_STRUCTURAL_COUNT];
    }
    uint64_t t_d2h1 = now_ns();

    unlock_state();
    uint64_t t_end = now_ns();

    out_receipt->status = LEX_OK;
    out_receipt->total_bytes = (int64_t)total_bytes;
    out_receipt->file_count = (int64_t)file_count;
    out_receipt->total_blocks = (int64_t)total_blocks;
    out_receipt->total_structural = total_structural;
    out_receipt->h2d_us = (int64_t)((t_h2d1 - t_h2d0) / 1000ULL);
    out_receipt->kernel_us = (int64_t)((t_sync1 - t_sync0) / 1000ULL);
    out_receipt->d2h_us = (int64_t)((t_d2h1 - t_d2h0) / 1000ULL);
    uint64_t cmd_prep_ns = (t_sync0 > t_k0) ? (t_sync0 - t_k0) : 0ULL;
    uint64_t reset_ns = (t_k1 > t_sync1) ? (t_k1 - t_sync1) : 0ULL;
    out_receipt->sync_us = (int64_t)((cmd_prep_ns + reset_ns) / 1000ULL);
    out_receipt->total_us = (int64_t)((t_end - t_start) / 1000ULL);
    out_receipt->warm_reuse = (was_cold || grew) ? 0 : 1;
    return LEX_OK;
}

LEX_VK_EXPORT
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
    if (!out_receipt) return LEX_INVALID;
    memset(out_receipt, 0, sizeof(*out_receipt));
    out_receipt->status = LEX_INVALID;
    if (total_bytes > (uint64_t)UINT32_MAX || file_count == 0u || !file_starts || !file_lengths) {
        return LEX_INVALID;
    }
    if (total_bytes > 0u && !source_bytes) return LEX_INVALID;
    uint64_t total_blocks_u64 = 0u;
    for (uint32_t f = 0; f < file_count; f++) {
        uint64_t s = file_starts[f];
        uint64_t l = file_lengths[f];
        if (s > total_bytes || l > total_bytes - s) return LEX_INVALID;
        total_blocks_u64 += (l + 31ULL) >> 5ULL;
    }
    if (out_blocks_cap_words < total_blocks_u64 * LEXICAL_GPU_BLOCK_WORDS_V1) return LEX_INVALID;
    if (total_blocks_u64 > 0u && !out_blocks) return LEX_INVALID;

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
    out_receipt->status = LEX_OK;
    out_receipt->total_bytes = (int64_t)total_bytes;
    out_receipt->file_count = (int64_t)file_count;
    out_receipt->total_blocks = (int64_t)block_idx;
    out_receipt->total_structural = total_structural;
    out_receipt->total_us = (int64_t)((t1 - t0) / 1000ULL);
    return LEX_OK;
}
