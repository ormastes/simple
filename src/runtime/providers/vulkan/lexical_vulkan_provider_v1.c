#ifndef _WIN32
#define _POSIX_C_SOURCE 200809L
#endif
#include "lexical_vulkan_provider_v1.h"
#include "lexical_vulkan_spirv_embedded.h"

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#define VKAPI_CALL __stdcall
#else
#include <dlfcn.h>
#include <pthread.h>
#include <time.h>
#define VKAPI_CALL
#endif

#include <limits.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Zero-SDK Vulkan 1.3 C11 ABI provider boundary:
 * - Zero <vulkan/vulkan.h> dependency
 * - Zero __attribute__((constructor)) / .init_array / .ctors
 * - Zero _Thread_local / .tdata / .tbss TLS
 */

#define OK SIMPLE_VULKAN_LEXICAL_STATUS_OK
#define UNAVAILABLE SIMPLE_VULKAN_LEXICAL_STATUS_UNAVAILABLE
#define BYPASSED SIMPLE_VULKAN_LEXICAL_STATUS_BYPASSED
#define INVALID SIMPLE_VULKAN_LEXICAL_STATUS_INVALID
#define FAILED SIMPLE_VULKAN_LEXICAL_STATUS_FAILED

/* ---- Minimal Standard C11 Vulkan 1.3 ABI Definitions ---- */

typedef uint32_t VkFlags;
typedef uint32_t VkBool32;
typedef uint64_t VkDeviceSize;
typedef int32_t VkResult;
typedef int32_t VkStructureType;

typedef void *VkInstance;
typedef void *VkPhysicalDevice;
typedef void *VkDevice;
typedef void *VkQueue;
typedef void *VkCommandBuffer;

typedef uint64_t VkBuffer;
typedef uint64_t VkDeviceMemory;
typedef uint64_t VkShaderModule;
typedef uint64_t VkPipelineCache;
typedef uint64_t VkPipelineLayout;
typedef uint64_t VkPipeline;
typedef uint64_t VkDescriptorSetLayout;
typedef uint64_t VkDescriptorPool;
typedef uint64_t VkDescriptorSet;
typedef uint64_t VkCommandPool;
typedef uint64_t VkFence;
typedef uint64_t VkQueryPool;
typedef uint64_t VkSemaphore;
typedef uint64_t VkBufferView;
typedef uint64_t VkSampler;
typedef uint64_t VkImageView;

#define VK_NULL_U64 0ULL
#define VK_SUCCESS 0
#define VK_TRUE 1u
#define VK_FALSE 0u
#define VK_WHOLE_SIZE (~0ULL)
#define VK_QUEUE_FAMILY_IGNORED (~0U)

#define VK_MAKE_API_VERSION(v, maj, min, pat) \
    ((((uint32_t)(v)) << 29) | (((uint32_t)(maj)) << 22) | (((uint32_t)(min)) << 12) | ((uint32_t)(pat)))
#define VK_API_VERSION_1_1 VK_MAKE_API_VERSION(0u, 1u, 1u, 0u)
#define VK_API_VERSION_1_3 VK_MAKE_API_VERSION(0u, 1u, 3u, 0u)

#define VK_MAX_PHYSICAL_DEVICE_NAME_SIZE 256u
#define VK_UUID_SIZE 16u
#define VK_MAX_EXTENSION_NAME_SIZE 256u
#define VK_MAX_MEMORY_TYPES 32u
#define VK_MAX_MEMORY_HEAPS 16u
#define VK_MAX_DRIVER_NAME_SIZE 256u
#define VK_MAX_DRIVER_INFO_SIZE 256u

enum {
    VK_STRUCTURE_TYPE_APPLICATION_INFO = 0,
    VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO = 1,
    VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO = 2,
    VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO = 3,
    VK_STRUCTURE_TYPE_SUBMIT_INFO = 4,
    VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO = 5,
    VK_STRUCTURE_TYPE_FENCE_CREATE_INFO = 8,
    VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO = 11,
    VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO = 12,
    VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO = 16,
    VK_STRUCTURE_TYPE_PIPELINE_CACHE_CREATE_INFO = 17,
    VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO = 18,
    VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO = 29,
    VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO = 30,
    VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO = 32,
    VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO = 33,
    VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO = 34,
    VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET = 35,
    VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO = 39,
    VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO = 40,
    VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO = 42,
    VK_STRUCTURE_TYPE_BUFFER_MEMORY_BARRIER = 44,
    VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2 = 1000059000,
    VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2 = 1000059001,
    VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_PROPERTIES = 1000094000,
    VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES = 1000196000,
    VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_SIZE_CONTROL_PROPERTIES = 1000225000,
    VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_REQUIRED_SUBGROUP_SIZE_CREATE_INFO = 1000225001,
    VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_SIZE_CONTROL_FEATURES = 1000225002
};

enum {
    VK_PHYSICAL_DEVICE_TYPE_OTHER = 0,
    VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU = 1,
    VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU = 2,
    VK_PHYSICAL_DEVICE_TYPE_VIRTUAL_GPU = 3,
    VK_PHYSICAL_DEVICE_TYPE_CPU = 4
};

#define VK_QUEUE_GRAPHICS_BIT 0x00000001u
#define VK_QUEUE_COMPUTE_BIT 0x00000002u

#define VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT 0x00000001u
#define VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT 0x00000002u
#define VK_MEMORY_PROPERTY_HOST_COHERENT_BIT 0x00000004u
#define VK_MEMORY_PROPERTY_HOST_CACHED_BIT 0x00000008u

#define VK_BUFFER_USAGE_TRANSFER_SRC_BIT 0x00000001u
#define VK_BUFFER_USAGE_TRANSFER_DST_BIT 0x00000002u
#define VK_BUFFER_USAGE_STORAGE_BUFFER_BIT 0x00000020u

#define VK_SHARING_MODE_EXCLUSIVE 0
#define VK_DESCRIPTOR_TYPE_STORAGE_BUFFER 7
#define VK_SHADER_STAGE_COMPUTE_BIT 0x00000020u
#define VK_PIPELINE_BIND_POINT_COMPUTE 1
#define VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT 0x00000002u
#define VK_COMMAND_BUFFER_LEVEL_PRIMARY 0
#define VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT 0x00000001u

#define VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT 0x00000001u
#define VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT 0x00000800u
#define VK_PIPELINE_STAGE_TRANSFER_BIT 0x00001000u
#define VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT 0x00002000u
#define VK_PIPELINE_STAGE_HOST_BIT 0x00004000u

#define VK_ACCESS_SHADER_READ_BIT 0x00000020u
#define VK_ACCESS_SHADER_WRITE_BIT 0x00000040u
#define VK_ACCESS_TRANSFER_READ_BIT 0x00000800u
#define VK_ACCESS_TRANSFER_WRITE_BIT 0x00001000u
#define VK_ACCESS_HOST_READ_BIT 0x00002000u

#define VK_QUERY_TYPE_TIMESTAMP 2
#define VK_QUERY_RESULT_64_BIT 0x00000001u
#define VK_QUERY_RESULT_WAIT_BIT 0x00000002u

#define VK_EXT_SUBGROUP_SIZE_CONTROL_EXTENSION_NAME "VK_EXT_subgroup_size_control"

typedef struct VkExtent3D {
    uint32_t width;
    uint32_t height;
    uint32_t depth;
} VkExtent3D;

typedef struct VkConformanceVersion {
    uint8_t major;
    uint8_t minor;
    uint8_t subminor;
    uint8_t patch;
} VkConformanceVersion;

typedef struct VkApplicationInfo {
    VkStructureType sType;
    const void *pNext;
    const char *pApplicationName;
    uint32_t applicationVersion;
    const char *pEngineName;
    uint32_t engineVersion;
    uint32_t apiVersion;
} VkApplicationInfo;

typedef struct VkInstanceCreateInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
    const VkApplicationInfo *pApplicationInfo;
    uint32_t enabledLayerCount;
    const char *const *ppEnabledLayerNames;
    uint32_t enabledExtensionCount;
    const char *const *ppEnabledExtensionNames;
} VkInstanceCreateInfo;

typedef struct VkPhysicalDeviceLimits {
    uint32_t maxImageDimension1D;
    uint32_t maxImageDimension2D;
    uint32_t maxImageDimension3D;
    uint32_t maxImageDimensionCube;
    uint32_t maxImageArrayLayers;
    uint32_t maxTexelBufferElements;
    uint32_t maxUniformBufferRange;
    uint32_t maxStorageBufferRange;
    uint32_t maxPushConstantsSize;
    uint32_t maxMemoryAllocationCount;
    uint32_t maxSamplerAllocationCount;
    VkDeviceSize bufferImageGranularity;
    VkDeviceSize sparseAddressSpaceSize;
    uint32_t maxBoundDescriptorSets;
    uint32_t maxPerStageDescriptorSamplers;
    uint32_t maxPerStageDescriptorUniformBuffers;
    uint32_t maxPerStageDescriptorStorageBuffers;
    uint32_t maxPerStageDescriptorSampledImages;
    uint32_t maxPerStageDescriptorStorageImages;
    uint32_t maxPerStageDescriptorInputAttachments;
    uint32_t maxPerStageResources;
    uint32_t maxDescriptorSetSamplers;
    uint32_t maxDescriptorSetUniformBuffers;
    uint32_t maxDescriptorSetUniformBuffersDynamic;
    uint32_t maxDescriptorSetStorageBuffers;
    uint32_t maxDescriptorSetStorageBuffersDynamic;
    uint32_t maxDescriptorSetSampledImages;
    uint32_t maxDescriptorSetStorageImages;
    uint32_t maxDescriptorSetInputAttachments;
    uint32_t maxVertexInputAttributes;
    uint32_t maxVertexInputBindings;
    uint32_t maxVertexInputAttributeOffset;
    uint32_t maxVertexInputBindingStride;
    uint32_t maxVertexOutputComponents;
    uint32_t maxTessellationGenerationLevel;
    uint32_t maxTessellationPatchSize;
    uint32_t maxTessellationControlPerVertexInputComponents;
    uint32_t maxTessellationControlPerVertexOutputComponents;
    uint32_t maxTessellationControlPerPatchOutputComponents;
    uint32_t maxTessellationControlTotalOutputComponents;
    uint32_t maxTessellationEvaluationInputComponents;
    uint32_t maxTessellationEvaluationOutputComponents;
    uint32_t maxGeometryShaderInvocations;
    uint32_t maxGeometryInputComponents;
    uint32_t maxGeometryOutputComponents;
    uint32_t maxGeometryOutputVertices;
    uint32_t maxGeometryTotalOutputComponents;
    uint32_t maxFragmentInputComponents;
    uint32_t maxFragmentOutputAttachments;
    uint32_t maxFragmentDualSrcAttachments;
    uint32_t maxFragmentCombinedOutputResources;
    uint32_t maxComputeSharedMemorySize;
    uint32_t maxComputeWorkGroupCount[3];
    uint32_t maxComputeWorkGroupInvocations;
    uint32_t maxComputeWorkGroupSize[3];
    uint32_t subPixelPrecisionBits;
    uint32_t subTexelPrecisionBits;
    uint32_t mipmapPrecisionBits;
    uint32_t maxDrawIndexedIndexValue;
    uint32_t maxDrawIndirectCount;
    float maxSamplerLodBias;
    float maxSamplerAnisotropy;
    uint32_t maxViewports;
    uint32_t maxViewportDimensions[2];
    float viewportBoundsRange[2];
    uint32_t viewportSubPixelBits;
    size_t minMemoryMapAlignment;
    VkDeviceSize minTexelBufferOffsetAlignment;
    VkDeviceSize minUniformBufferOffsetAlignment;
    VkDeviceSize minStorageBufferOffsetAlignment;
    int32_t minTexelOffset;
    uint32_t maxTexelOffset;
    int32_t minTexelGatherOffset;
    uint32_t maxTexelGatherOffset;
    float minInterpolationOffset;
    float maxInterpolationOffset;
    uint32_t subPixelInterpolationOffsetBits;
    uint32_t maxFramebufferWidth;
    uint32_t maxFramebufferHeight;
    uint32_t maxFramebufferLayers;
    VkFlags framebufferColorSampleCounts;
    VkFlags framebufferDepthSampleCounts;
    VkFlags framebufferStencilSampleCounts;
    VkFlags framebufferNoAttachmentsSampleCounts;
    uint32_t maxColorAttachments;
    VkFlags sampledImageColorSampleCounts;
    VkFlags sampledImageIntegerSampleCounts;
    VkFlags sampledImageDepthSampleCounts;
    VkFlags sampledImageStencilSampleCounts;
    VkFlags storageImageSampleCounts;
    uint32_t maxSampleMaskWords;
    VkBool32 timestampComputeAndGraphics;
    float timestampPeriod;
    uint32_t maxClipDistances;
    uint32_t maxCullDistances;
    uint32_t maxCombinedClipAndCullDistances;
    uint32_t discreteQueuePriorities;
    float pointSizeRange[2];
    float lineWidthRange[2];
    float pointSizeGranularity;
    float lineWidthGranularity;
    VkBool32 strictLines;
    VkBool32 standardSampleLocations;
    VkDeviceSize optimalBufferCopyOffsetAlignment;
    VkDeviceSize optimalBufferCopyRowPitchAlignment;
    VkDeviceSize nonCoherentAtomSize;
} VkPhysicalDeviceLimits;

typedef struct VkPhysicalDeviceSparseProperties {
    VkBool32 residencyStandard2DBlockShape;
    VkBool32 residencyStandard2DMultisampleBlockShape;
    VkBool32 residencyStandard3DBlockShape;
    VkBool32 residencyAlignedMipSize;
    VkBool32 residencyNonResidentStrict;
} VkPhysicalDeviceSparseProperties;

typedef struct VkPhysicalDeviceProperties {
    uint32_t apiVersion;
    uint32_t driverVersion;
    uint32_t vendorID;
    uint32_t deviceID;
    uint32_t deviceType;
    char deviceName[VK_MAX_PHYSICAL_DEVICE_NAME_SIZE];
    uint8_t pipelineCacheUUID[VK_UUID_SIZE];
    VkPhysicalDeviceLimits limits;
    VkPhysicalDeviceSparseProperties sparseProperties;
} VkPhysicalDeviceProperties;

typedef struct VkPhysicalDeviceProperties2 {
    VkStructureType sType;
    void *pNext;
    VkPhysicalDeviceProperties properties;
} VkPhysicalDeviceProperties2;

typedef struct VkPhysicalDeviceSubgroupProperties {
    VkStructureType sType;
    void *pNext;
    uint32_t subgroupSize;
    VkFlags supportedStages;
    VkFlags supportedOperations;
    VkBool32 quadOperationsInAllStages;
} VkPhysicalDeviceSubgroupProperties;

typedef struct VkPhysicalDeviceDriverProperties {
    VkStructureType sType;
    void *pNext;
    int32_t driverID;
    char driverName[VK_MAX_DRIVER_NAME_SIZE];
    char driverInfo[VK_MAX_DRIVER_INFO_SIZE];
    VkConformanceVersion conformanceVersion;
} VkPhysicalDeviceDriverProperties;

typedef struct VkPhysicalDeviceSubgroupSizeControlProperties {
    VkStructureType sType;
    void *pNext;
    uint32_t minSubgroupSize;
    uint32_t maxSubgroupSize;
    uint32_t maxComputeWorkgroupSubgroups;
    VkFlags requiredSubgroupSizeStages;
} VkPhysicalDeviceSubgroupSizeControlProperties;

typedef struct VkPhysicalDeviceSubgroupSizeControlFeatures {
    VkStructureType sType;
    void *pNext;
    VkBool32 subgroupSizeControl;
    VkBool32 computeFullSubgroups;
} VkPhysicalDeviceSubgroupSizeControlFeatures;

typedef struct VkPhysicalDeviceFeatures2 {
    VkStructureType sType;
    void *pNext;
    uint32_t features[55]; /* VkPhysicalDeviceFeatures = 55 VkBool32 fields */
} VkPhysicalDeviceFeatures2;

typedef struct VkPipelineShaderStageRequiredSubgroupSizeCreateInfo {
    VkStructureType sType;
    const void *pNext;
    uint32_t requiredSubgroupSize;
} VkPipelineShaderStageRequiredSubgroupSizeCreateInfo;

typedef struct VkMemoryType {
    VkFlags propertyFlags;
    uint32_t heapIndex;
} VkMemoryType;

typedef struct VkMemoryHeap {
    VkDeviceSize size;
    VkFlags flags;
} VkMemoryHeap;

typedef struct VkPhysicalDeviceMemoryProperties {
    uint32_t memoryTypeCount;
    VkMemoryType memoryTypes[VK_MAX_MEMORY_TYPES];
    uint32_t memoryHeapCount;
    VkMemoryHeap memoryHeaps[VK_MAX_MEMORY_HEAPS];
} VkPhysicalDeviceMemoryProperties;

typedef struct VkQueueFamilyProperties {
    VkFlags queueFlags;
    uint32_t queueCount;
    uint32_t timestampValidBits;
    VkExtent3D minImageTransferGranularity;
} VkQueueFamilyProperties;

typedef struct VkExtensionProperties {
    char extensionName[VK_MAX_EXTENSION_NAME_SIZE];
    uint32_t specVersion;
} VkExtensionProperties;

typedef struct VkDeviceQueueCreateInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
    uint32_t queueFamilyIndex;
    uint32_t queueCount;
    const float *pQueuePriorities;
} VkDeviceQueueCreateInfo;

typedef struct VkDeviceCreateInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
    uint32_t queueCreateInfoCount;
    const VkDeviceQueueCreateInfo *pQueueCreateInfos;
    uint32_t enabledLayerCount;
    const char *const *ppEnabledLayerNames;
    uint32_t enabledExtensionCount;
    const char *const *ppEnabledExtensionNames;
    const void *pEnabledFeatures;
} VkDeviceCreateInfo;

typedef struct VkBufferCreateInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
    VkDeviceSize size;
    VkFlags usage;
    int32_t sharingMode;
    uint32_t queueFamilyIndexCount;
    const uint32_t *pQueueFamilyIndices;
} VkBufferCreateInfo;

typedef struct VkMemoryRequirements {
    VkDeviceSize size;
    VkDeviceSize alignment;
    uint32_t memoryTypeBits;
} VkMemoryRequirements;

typedef struct VkMemoryAllocateInfo {
    VkStructureType sType;
    const void *pNext;
    VkDeviceSize allocationSize;
    uint32_t memoryTypeIndex;
} VkMemoryAllocateInfo;

typedef struct VkShaderModuleCreateInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
    size_t codeSize;
    const uint32_t *pCode;
} VkShaderModuleCreateInfo;

typedef struct VkPipelineCacheCreateInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
    size_t initialDataSize;
    const void *pInitialData;
} VkPipelineCacheCreateInfo;

typedef struct VkDescriptorSetLayoutBinding {
    uint32_t binding;
    int32_t descriptorType;
    uint32_t descriptorCount;
    VkFlags stageFlags;
    const VkSampler *pImmutableSamplers;
} VkDescriptorSetLayoutBinding;

typedef struct VkDescriptorSetLayoutCreateInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
    uint32_t bindingCount;
    const VkDescriptorSetLayoutBinding *pBindings;
} VkDescriptorSetLayoutCreateInfo;

typedef struct VkDescriptorPoolSize {
    int32_t type;
    uint32_t descriptorCount;
} VkDescriptorPoolSize;

typedef struct VkDescriptorPoolCreateInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
    uint32_t maxSets;
    uint32_t poolSizeCount;
    const VkDescriptorPoolSize *pPoolSizes;
} VkDescriptorPoolCreateInfo;

typedef struct VkDescriptorSetAllocateInfo {
    VkStructureType sType;
    const void *pNext;
    VkDescriptorPool descriptorPool;
    uint32_t descriptorSetCount;
    const VkDescriptorSetLayout *pSetLayouts;
} VkDescriptorSetAllocateInfo;

typedef struct VkDescriptorBufferInfo {
    VkBuffer buffer;
    VkDeviceSize offset;
    VkDeviceSize range;
} VkDescriptorBufferInfo;

typedef struct VkWriteDescriptorSet {
    VkStructureType sType;
    const void *pNext;
    VkDescriptorSet dstSet;
    uint32_t dstBinding;
    uint32_t dstArrayElement;
    uint32_t descriptorCount;
    int32_t descriptorType;
    const void *pImageInfo;
    const VkDescriptorBufferInfo *pBufferInfo;
    const VkBufferView *pTexelBufferView;
} VkWriteDescriptorSet;

typedef struct VkPushConstantRange {
    VkFlags stageFlags;
    uint32_t offset;
    uint32_t size;
} VkPushConstantRange;

typedef struct VkPipelineLayoutCreateInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
    uint32_t setLayoutCount;
    const VkDescriptorSetLayout *pSetLayouts;
    uint32_t pushConstantRangeCount;
    const VkPushConstantRange *pPushConstantRanges;
} VkPipelineLayoutCreateInfo;

typedef struct VkPipelineShaderStageCreateInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
    VkFlags stage;
    VkShaderModule module;
    const char *pName;
    const void *pSpecializationInfo;
} VkPipelineShaderStageCreateInfo;

typedef struct VkComputePipelineCreateInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
    VkPipelineShaderStageCreateInfo stage;
    VkPipelineLayout layout;
    VkPipeline basePipelineHandle;
    int32_t basePipelineIndex;
} VkComputePipelineCreateInfo;

typedef struct VkCommandPoolCreateInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
    uint32_t queueFamilyIndex;
} VkCommandPoolCreateInfo;

typedef struct VkCommandBufferAllocateInfo {
    VkStructureType sType;
    const void *pNext;
    VkCommandPool commandPool;
    int32_t level;
    uint32_t commandBufferCount;
} VkCommandBufferAllocateInfo;

typedef struct VkCommandBufferBeginInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
    const void *pInheritanceInfo;
} VkCommandBufferBeginInfo;

typedef struct VkBufferCopy {
    VkDeviceSize srcOffset;
    VkDeviceSize dstOffset;
    VkDeviceSize size;
} VkBufferCopy;

typedef struct VkBufferMemoryBarrier {
    VkStructureType sType;
    const void *pNext;
    VkFlags srcAccessMask;
    VkFlags dstAccessMask;
    uint32_t srcQueueFamilyIndex;
    uint32_t dstQueueFamilyIndex;
    VkBuffer buffer;
    VkDeviceSize offset;
    VkDeviceSize size;
} VkBufferMemoryBarrier;

typedef struct VkFenceCreateInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
} VkFenceCreateInfo;

typedef struct VkQueryPoolCreateInfo {
    VkStructureType sType;
    const void *pNext;
    VkFlags flags;
    int32_t queryType;
    uint32_t queryCount;
    VkFlags pipelineStatistics;
} VkQueryPoolCreateInfo;

typedef struct VkSubmitInfo {
    VkStructureType sType;
    const void *pNext;
    uint32_t waitSemaphoreCount;
    const VkSemaphore *pWaitSemaphores;
    const VkFlags *pWaitDstStageMask;
    uint32_t commandBufferCount;
    const VkCommandBuffer *pCommandBuffers;
    uint32_t signalSemaphoreCount;
    const VkSemaphore *pSignalSemaphores;
} VkSubmitInfo;

typedef void (VKAPI_CALL *PFN_vkVoidFunction)(void);
typedef PFN_vkVoidFunction (VKAPI_CALL *PFN_vkGetInstanceProcAddr)(VkInstance, const char *);
typedef PFN_vkVoidFunction (VKAPI_CALL *PFN_vkGetDeviceProcAddr)(VkDevice, const char *);
typedef VkResult (VKAPI_CALL *PFN_vkCreateInstance)(const VkInstanceCreateInfo *, const void *, VkInstance *);
typedef void (VKAPI_CALL *PFN_vkDestroyInstance)(VkInstance, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkEnumeratePhysicalDevices)(VkInstance, uint32_t *, VkPhysicalDevice *);
typedef void (VKAPI_CALL *PFN_vkGetPhysicalDeviceProperties)(VkPhysicalDevice, VkPhysicalDeviceProperties *);
typedef void (VKAPI_CALL *PFN_vkGetPhysicalDeviceProperties2)(VkPhysicalDevice, VkPhysicalDeviceProperties2 *);
typedef void (VKAPI_CALL *PFN_vkGetPhysicalDeviceFeatures2)(VkPhysicalDevice, VkPhysicalDeviceFeatures2 *);
typedef void (VKAPI_CALL *PFN_vkGetPhysicalDeviceMemoryProperties)(VkPhysicalDevice, VkPhysicalDeviceMemoryProperties *);
typedef void (VKAPI_CALL *PFN_vkGetPhysicalDeviceQueueFamilyProperties)(VkPhysicalDevice, uint32_t *, VkQueueFamilyProperties *);
typedef VkResult (VKAPI_CALL *PFN_vkEnumerateDeviceExtensionProperties)(VkPhysicalDevice, const char *, uint32_t *, VkExtensionProperties *);
typedef VkResult (VKAPI_CALL *PFN_vkCreateDevice)(VkPhysicalDevice, const VkDeviceCreateInfo *, const void *, VkDevice *);
typedef void (VKAPI_CALL *PFN_vkDestroyDevice)(VkDevice, const void *);
typedef void (VKAPI_CALL *PFN_vkGetDeviceQueue)(VkDevice, uint32_t, uint32_t, VkQueue *);
typedef VkResult (VKAPI_CALL *PFN_vkCreateBuffer)(VkDevice, const VkBufferCreateInfo *, const void *, VkBuffer *);
typedef void (VKAPI_CALL *PFN_vkDestroyBuffer)(VkDevice, VkBuffer, const void *);
typedef void (VKAPI_CALL *PFN_vkGetBufferMemoryRequirements)(VkDevice, VkBuffer, VkMemoryRequirements *);
typedef VkResult (VKAPI_CALL *PFN_vkAllocateMemory)(VkDevice, const VkMemoryAllocateInfo *, const void *, VkDeviceMemory *);
typedef void (VKAPI_CALL *PFN_vkFreeMemory)(VkDevice, VkDeviceMemory, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkBindBufferMemory)(VkDevice, VkBuffer, VkDeviceMemory, VkDeviceSize);
typedef VkResult (VKAPI_CALL *PFN_vkMapMemory)(VkDevice, VkDeviceMemory, VkDeviceSize, VkDeviceSize, VkFlags, void **);
typedef void (VKAPI_CALL *PFN_vkUnmapMemory)(VkDevice, VkDeviceMemory);
typedef VkResult (VKAPI_CALL *PFN_vkCreateShaderModule)(VkDevice, const VkShaderModuleCreateInfo *, const void *, VkShaderModule *);
typedef void (VKAPI_CALL *PFN_vkDestroyShaderModule)(VkDevice, VkShaderModule, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkCreatePipelineCache)(VkDevice, const VkPipelineCacheCreateInfo *, const void *, VkPipelineCache *);
typedef void (VKAPI_CALL *PFN_vkDestroyPipelineCache)(VkDevice, VkPipelineCache, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkCreateDescriptorSetLayout)(VkDevice, const VkDescriptorSetLayoutCreateInfo *, const void *, VkDescriptorSetLayout *);
typedef void (VKAPI_CALL *PFN_vkDestroyDescriptorSetLayout)(VkDevice, VkDescriptorSetLayout, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkCreateDescriptorPool)(VkDevice, const VkDescriptorPoolCreateInfo *, const void *, VkDescriptorPool *);
typedef void (VKAPI_CALL *PFN_vkDestroyDescriptorPool)(VkDevice, VkDescriptorPool, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkAllocateDescriptorSets)(VkDevice, const VkDescriptorSetAllocateInfo *, VkDescriptorSet *);
typedef void (VKAPI_CALL *PFN_vkUpdateDescriptorSets)(VkDevice, uint32_t, const VkWriteDescriptorSet *, uint32_t, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkCreatePipelineLayout)(VkDevice, const VkPipelineLayoutCreateInfo *, const void *, VkPipelineLayout *);
typedef void (VKAPI_CALL *PFN_vkDestroyPipelineLayout)(VkDevice, VkPipelineLayout, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkCreateComputePipelines)(VkDevice, VkPipelineCache, uint32_t, const VkComputePipelineCreateInfo *, const void *, VkPipeline *);
typedef void (VKAPI_CALL *PFN_vkDestroyPipeline)(VkDevice, VkPipeline, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkCreateCommandPool)(VkDevice, const VkCommandPoolCreateInfo *, const void *, VkCommandPool *);
typedef void (VKAPI_CALL *PFN_vkDestroyCommandPool)(VkDevice, VkCommandPool, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkResetCommandPool)(VkDevice, VkCommandPool, VkFlags);
typedef VkResult (VKAPI_CALL *PFN_vkAllocateCommandBuffers)(VkDevice, const VkCommandBufferAllocateInfo *, VkCommandBuffer *);
typedef VkResult (VKAPI_CALL *PFN_vkBeginCommandBuffer)(VkCommandBuffer, const VkCommandBufferBeginInfo *);
typedef VkResult (VKAPI_CALL *PFN_vkEndCommandBuffer)(VkCommandBuffer);
typedef void (VKAPI_CALL *PFN_vkCmdCopyBuffer)(VkCommandBuffer, VkBuffer, VkBuffer, uint32_t, const VkBufferCopy *);
typedef void (VKAPI_CALL *PFN_vkCmdPipelineBarrier)(VkCommandBuffer, VkFlags, VkFlags, VkFlags, uint32_t, const void *, uint32_t, const VkBufferMemoryBarrier *, uint32_t, const void *);
typedef void (VKAPI_CALL *PFN_vkCmdBindPipeline)(VkCommandBuffer, int32_t, VkPipeline);
typedef void (VKAPI_CALL *PFN_vkCmdBindDescriptorSets)(VkCommandBuffer, int32_t, VkPipelineLayout, uint32_t, uint32_t, const VkDescriptorSet *, uint32_t, const uint32_t *);
typedef void (VKAPI_CALL *PFN_vkCmdPushConstants)(VkCommandBuffer, VkPipelineLayout, VkFlags, uint32_t, uint32_t, const void *);
typedef void (VKAPI_CALL *PFN_vkCmdDispatch)(VkCommandBuffer, uint32_t, uint32_t, uint32_t);
typedef VkResult (VKAPI_CALL *PFN_vkCreateFence)(VkDevice, const VkFenceCreateInfo *, const void *, VkFence *);
typedef void (VKAPI_CALL *PFN_vkDestroyFence)(VkDevice, VkFence, const void *);
typedef VkResult (VKAPI_CALL *PFN_vkResetFences)(VkDevice, uint32_t, const VkFence *);
typedef VkResult (VKAPI_CALL *PFN_vkQueueSubmit)(VkQueue, uint32_t, const VkSubmitInfo *, VkFence);
typedef VkResult (VKAPI_CALL *PFN_vkWaitForFences)(VkDevice, uint32_t, const VkFence *, VkBool32, uint64_t);
typedef VkResult (VKAPI_CALL *PFN_vkDeviceWaitIdle)(VkDevice);
typedef VkResult (VKAPI_CALL *PFN_vkCreateQueryPool)(VkDevice, const VkQueryPoolCreateInfo *, const void *, VkQueryPool *);
typedef void (VKAPI_CALL *PFN_vkDestroyQueryPool)(VkDevice, VkQueryPool, const void *);
typedef void (VKAPI_CALL *PFN_vkCmdResetQueryPool)(VkCommandBuffer, VkQueryPool, uint32_t, uint32_t);
typedef void (VKAPI_CALL *PFN_vkCmdWriteTimestamp)(VkCommandBuffer, VkFlags, VkQueryPool, uint32_t);
typedef VkResult (VKAPI_CALL *PFN_vkGetQueryPoolResults)(VkDevice, VkQueryPool, uint32_t, uint32_t, size_t, void *, VkDeviceSize, VkFlags);

struct vk_loader_table {
    void *lib;
    PFN_vkGetInstanceProcAddr get_instance_proc_addr;
    PFN_vkCreateInstance create_instance;
};

#ifdef _WIN32
static const char *const vk_lib_candidates[] = {"vulkan-1.dll"};
static void *lib_open(const char *path) {
    return (void *)LoadLibraryExA(path, NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
}
static void *lib_symbol(void *lib, const char *name) {
    return (void *)(uintptr_t)GetProcAddress((HMODULE)lib, name);
}
static int lib_close(void *lib) { return FreeLibrary((HMODULE)lib) ? 0 : 1; }
#elif defined(__APPLE__)
static const char *const vk_lib_candidates[] = {"libvulkan.1.dylib", "libvulkan.dylib"};
static void *lib_open(const char *path) { return dlopen(path, RTLD_NOW | RTLD_LOCAL); }
static void *lib_symbol(void *lib, const char *name) { return dlsym(lib, name); }
static int lib_close(void *lib) { return dlclose(lib); }
#else
static const char *const vk_lib_candidates[] = {"libvulkan.so.1", "libvulkan.so"};
static void *lib_open(const char *path) { return dlopen(path, RTLD_NOW | RTLD_LOCAL); }
static void *lib_symbol(void *lib, const char *name) { return dlsym(lib, name); }
static int lib_close(void *lib) { return dlclose(lib); }
#endif

static _Atomic(struct vk_loader_table *) g_loader_published;
static _Atomic(int32_t) g_force_unavailable;
static char g_last_error[512];

#ifdef _WIN32
static CRITICAL_SECTION g_mutex;
static INIT_ONCE g_mutex_once = INIT_ONCE_STATIC_INIT;
static BOOL CALLBACK init_mutex_cb(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    (void)once; (void)param; (void)ctx;
    InitializeCriticalSection(&g_mutex);
    return TRUE;
}
static void lock_state(void) {
    InitOnceExecuteOnce(&g_mutex_once, init_mutex_cb, NULL, NULL);
    EnterCriticalSection(&g_mutex);
}
static void unlock_state(void) { LeaveCriticalSection(&g_mutex); }
static uint64_t now_ns(void) {
    LARGE_INTEGER freq, ctr;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&ctr);
    return (uint64_t)((double)ctr.QuadPart * 1000000000.0 / (double)freq.QuadPart);
}
#else
static pthread_mutex_t g_mutex = PTHREAD_MUTEX_INITIALIZER;
static void lock_state(void) { pthread_mutex_lock(&g_mutex); }
static void unlock_state(void) { pthread_mutex_unlock(&g_mutex); }
static uint64_t now_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) return 0;
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
#endif

typedef struct VkManagedBuffer {
    VkBuffer dev_buf;
    VkDeviceMemory dev_mem;
    void *dev_mapped;
    VkBuffer stage_buf;
    VkDeviceMemory stage_mem;
    void *stage_mapped;
    VkDeviceSize cap_bytes;
} VkManagedBuffer;

static struct {
    int initialized;
    int64_t requested_device_index;
    uint32_t device_index;
    uint32_t queue_family;
    uint32_t vendor_id;
    int32_t driver_id;
    uint32_t subgroup_size;
    uint32_t variant_id;
    uint32_t required_subgroup_size;
    uint32_t has_sg_ctrl;
    uint32_t use_rebar_direct;
    uint32_t max_wg_x;
    int timestamps_supported;
    float timestamp_period;
    char device_name[128];

    VkInstance instance;
    VkPhysicalDevice physical;
    VkDevice device;
    VkQueue queue;
    VkPhysicalDeviceMemoryProperties mem_props;

    PFN_vkGetDeviceProcAddr get_device_proc_addr;
    PFN_vkDestroyInstance destroy_instance;
    PFN_vkEnumeratePhysicalDevices enum_phys;
    PFN_vkGetPhysicalDeviceProperties get_phys_props;
    PFN_vkGetPhysicalDeviceProperties2 get_phys_props2;
    PFN_vkGetPhysicalDeviceFeatures2 get_phys_feats2;
    PFN_vkGetPhysicalDeviceMemoryProperties get_phys_mem;
    PFN_vkGetPhysicalDeviceQueueFamilyProperties get_phys_qf;
    PFN_vkEnumerateDeviceExtensionProperties enum_dev_ext;
    PFN_vkCreateDevice create_device;

    PFN_vkDestroyDevice destroy_device;
    PFN_vkGetDeviceQueue get_queue;
    PFN_vkCreateBuffer create_buffer;
    PFN_vkDestroyBuffer destroy_buffer;
    PFN_vkGetBufferMemoryRequirements get_buf_mem_req;
    PFN_vkAllocateMemory alloc_mem;
    PFN_vkFreeMemory free_mem;
    PFN_vkBindBufferMemory bind_buf_mem;
    PFN_vkMapMemory map_mem;
    PFN_vkUnmapMemory unmap_mem;
    PFN_vkCreateShaderModule create_shader;
    PFN_vkDestroyShaderModule destroy_shader;
    PFN_vkCreatePipelineCache create_pipe_cache;
    PFN_vkDestroyPipelineCache destroy_pipe_cache;
    PFN_vkCreateDescriptorSetLayout create_ds_layout;
    PFN_vkDestroyDescriptorSetLayout destroy_ds_layout;
    PFN_vkCreateDescriptorPool create_ds_pool;
    PFN_vkDestroyDescriptorPool destroy_ds_pool;
    PFN_vkAllocateDescriptorSets alloc_ds;
    PFN_vkUpdateDescriptorSets update_ds;
    PFN_vkCreatePipelineLayout create_pipe_layout;
    PFN_vkDestroyPipelineLayout destroy_pipe_layout;
    PFN_vkCreateComputePipelines create_compute_pipes;
    PFN_vkDestroyPipeline destroy_pipe;
    PFN_vkCreateCommandPool create_cmd_pool;
    PFN_vkDestroyCommandPool destroy_cmd_pool;
    PFN_vkResetCommandPool reset_cmd_pool;
    PFN_vkAllocateCommandBuffers alloc_cmds;
    PFN_vkBeginCommandBuffer begin_cmd;
    PFN_vkEndCommandBuffer end_cmd;
    PFN_vkCmdCopyBuffer cmd_copy_buf;
    PFN_vkCmdPipelineBarrier cmd_barrier;
    PFN_vkCmdBindPipeline cmd_bind_pipe;
    PFN_vkCmdBindDescriptorSets cmd_bind_ds;
    PFN_vkCmdPushConstants cmd_push;
    PFN_vkCmdDispatch cmd_dispatch;
    PFN_vkCreateFence create_fence;
    PFN_vkDestroyFence destroy_fence;
    PFN_vkResetFences reset_fences;
    PFN_vkQueueSubmit queue_submit;
    PFN_vkWaitForFences wait_fences;
    PFN_vkDeviceWaitIdle dev_wait_idle;
    PFN_vkCreateQueryPool create_query_pool;
    PFN_vkDestroyQueryPool destroy_query_pool;
    PFN_vkCmdResetQueryPool cmd_reset_query_pool;
    PFN_vkCmdWriteTimestamp cmd_write_timestamp;
    PFN_vkGetQueryPoolResults get_query_results;

    VkShaderModule shader_module;
    VkPipelineCache pipeline_cache;
    VkDescriptorSetLayout ds_layout;
    VkDescriptorPool ds_pool;
    VkDescriptorSet ds_set;
    VkPipelineLayout pipe_layout;
    VkPipeline pipeline;
    VkCommandPool cmd_pool;
    VkCommandBuffer cmd_buf;
    VkFence fence;
    VkQueryPool query_pool;

    VkManagedBuffer buf_src;
    VkManagedBuffer buf_starts;
    VkManagedBuffer buf_lens;
    VkManagedBuffer buf_prefix;
    VkManagedBuffer buf_out;
    size_t file_cap;
    size_t out_cap_words;
    uint32_t *host_prefix_scratch;
} g_state = { .requested_device_index = -1 };

static void set_error_locked(const char *msg) {
    if (!msg) {
        g_last_error[0] = '\0';
        return;
    }
    snprintf(g_last_error, sizeof(g_last_error), "%s", msg);
}

static struct vk_loader_table *ensure_loader_loaded(void) {
    struct vk_loader_table *cur = atomic_load_explicit(&g_loader_published, memory_order_acquire);
    if (cur) return cur;

    size_t n = sizeof(vk_lib_candidates) / sizeof(vk_lib_candidates[0]);
    for (size_t i = 0; i < n; i++) {
        void *lib = lib_open(vk_lib_candidates[i]);
        if (!lib) continue;

        PFN_vkGetInstanceProcAddr gipa = NULL;
        PFN_vkCreateInstance ci = NULL;
        void *p_gipa = lib_symbol(lib, "vkGetInstanceProcAddr");
        memcpy(&gipa, &p_gipa, sizeof(p_gipa));
        if (gipa) {
            PFN_vkVoidFunction fn = gipa(NULL, "vkCreateInstance");
            memcpy(&ci, &fn, sizeof(fn));
        }
        if (!ci) {
            void *p_ci = lib_symbol(lib, "vkCreateInstance");
            memcpy(&ci, &p_ci, sizeof(p_ci));
        }
        if (!gipa || !ci) {
            lib_close(lib);
            continue;
        }

        struct vk_loader_table *t = (struct vk_loader_table *)calloc(1, sizeof(*t));
        if (!t) {
            lib_close(lib);
            return NULL;
        }
        t->lib = lib;
        t->get_instance_proc_addr = gipa;
        t->create_instance = ci;

        struct vk_loader_table *expected = NULL;
        if (!atomic_compare_exchange_strong_explicit(
                &g_loader_published, &expected, t,
                memory_order_acq_rel, memory_order_acquire)) {
            lib_close(t->lib);
            free(t);
            return expected;
        }
        return t;
    }
    return NULL;
}

static int64_t resolve_env_device_index(void) {
    const char *env = getenv("SIMPLE_VULKAN_DEVICE_INDEX");
    if (!env || !*env) return -1;
    char *end = NULL;
    long v = strtol(env, &end, 10);
    if (end == env || *end != '\0' || v < 0 || v > INT32_MAX) return -1;
    return (int64_t)v;
}

static int64_t effective_requested_device_index_locked(void) {
    if (g_state.requested_device_index >= 0) return g_state.requested_device_index;
    return resolve_env_device_index();
}

static uint64_t compute_rebar_bytes(const VkPhysicalDeviceMemoryProperties *mp) {
    uint64_t max_bytes = 0u;
    const VkFlags need = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT |
                         VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                         VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    for (uint32_t i = 0; i < mp->memoryTypeCount; i++) {
        if ((mp->memoryTypes[i].propertyFlags & need) == need) {
            uint32_t hi = mp->memoryTypes[i].heapIndex;
            if (hi < mp->memoryHeapCount) {
                uint64_t sz = mp->memoryHeaps[hi].size;
                if (sz > max_bytes) max_bytes = sz;
            }
        }
    }
    return max_bytes;
}

static int32_t find_memory_type(
    const VkPhysicalDeviceMemoryProperties *mp,
    uint32_t type_bits,
    VkFlags required,
    VkFlags preferred
) {
    for (uint32_t i = 0; i < mp->memoryTypeCount; i++) {
        if ((type_bits & (1u << i)) != 0u &&
            (mp->memoryTypes[i].propertyFlags & (required | preferred)) == (required | preferred)) {
            return (int32_t)i;
        }
    }
    for (uint32_t i = 0; i < mp->memoryTypeCount; i++) {
        if ((type_bits & (1u << i)) != 0u &&
            (mp->memoryTypes[i].propertyFlags & required) == required) {
            return (int32_t)i;
        }
    }
    return -1;
}

static void destroy_managed_buffer_locked(VkManagedBuffer *mb) {
    if (!g_state.device) {
        memset(mb, 0, sizeof(*mb));
        return;
    }
    if (mb->dev_mapped && g_state.unmap_mem && mb->dev_mem) {
        g_state.unmap_mem(g_state.device, mb->dev_mem);
    }
    if (mb->stage_mapped && g_state.unmap_mem && mb->stage_mem) {
        g_state.unmap_mem(g_state.device, mb->stage_mem);
    }
    if (mb->dev_buf && g_state.destroy_buffer) g_state.destroy_buffer(g_state.device, mb->dev_buf, NULL);
    if (mb->dev_mem && g_state.free_mem) g_state.free_mem(g_state.device, mb->dev_mem, NULL);
    if (mb->stage_buf && g_state.destroy_buffer) g_state.destroy_buffer(g_state.device, mb->stage_buf, NULL);
    if (mb->stage_mem && g_state.free_mem) g_state.free_mem(g_state.device, mb->stage_mem, NULL);
    memset(mb, 0, sizeof(*mb));
}

static int alloc_managed_buffer_locked(
    VkManagedBuffer *mb,
    VkDeviceSize size,
    int is_output,
    int use_rebar_direct
) {
    destroy_managed_buffer_locked(mb);
    if (size < 64u) size = 64u;

    VkBufferCreateInfo bci;
    memset(&bci, 0, sizeof(bci));
    bci.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO;
    bci.size = size;
    bci.sharingMode = VK_SHARING_MODE_EXCLUSIVE;

    if (use_rebar_direct) {
        bci.usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
        if (g_state.create_buffer(g_state.device, &bci, NULL, &mb->dev_buf) != VK_SUCCESS) {
            return FAILED;
        }
        VkMemoryRequirements req;
        memset(&req, 0, sizeof(req));
        g_state.get_buf_mem_req(g_state.device, mb->dev_buf, &req);
        VkFlags required = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT |
                           VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                           VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
        VkFlags preferred = is_output ? VK_MEMORY_PROPERTY_HOST_CACHED_BIT : 0u;
        int32_t mti = find_memory_type(&g_state.mem_props, req.memoryTypeBits, required, preferred);
        if (mti < 0) {
            destroy_managed_buffer_locked(mb);
            return FAILED;
        }
        VkMemoryAllocateInfo mai;
        memset(&mai, 0, sizeof(mai));
        mai.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO;
        mai.allocationSize = req.size;
        mai.memoryTypeIndex = (uint32_t)mti;
        if (g_state.alloc_mem(g_state.device, &mai, NULL, &mb->dev_mem) != VK_SUCCESS ||
            g_state.bind_buf_mem(g_state.device, mb->dev_buf, mb->dev_mem, 0) != VK_SUCCESS ||
            g_state.map_mem(g_state.device, mb->dev_mem, 0, size, 0, &mb->dev_mapped) != VK_SUCCESS) {
            destroy_managed_buffer_locked(mb);
            return FAILED;
        }
        mb->cap_bytes = size;
        return OK;
    }

    /* Staged-copy mode: DEVICE_LOCAL SSBO + HOST_VISIBLE | HOST_COHERENT staging. */
    bci.usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
                (is_output ? VK_BUFFER_USAGE_TRANSFER_SRC_BIT : VK_BUFFER_USAGE_TRANSFER_DST_BIT);
    if (g_state.create_buffer(g_state.device, &bci, NULL, &mb->dev_buf) != VK_SUCCESS) {
        return FAILED;
    }
    VkMemoryRequirements dreq;
    memset(&dreq, 0, sizeof(dreq));
    g_state.get_buf_mem_req(g_state.device, mb->dev_buf, &dreq);
    int32_t dmt = find_memory_type(&g_state.mem_props, dreq.memoryTypeBits,
                                   VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, 0u);
    if (dmt < 0) {
        destroy_managed_buffer_locked(mb);
        return FAILED;
    }
    VkMemoryAllocateInfo dmai;
    memset(&dmai, 0, sizeof(dmai));
    dmai.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO;
    dmai.allocationSize = dreq.size;
    dmai.memoryTypeIndex = (uint32_t)dmt;
    if (g_state.alloc_mem(g_state.device, &dmai, NULL, &mb->dev_mem) != VK_SUCCESS ||
        g_state.bind_buf_mem(g_state.device, mb->dev_buf, mb->dev_mem, 0) != VK_SUCCESS) {
        destroy_managed_buffer_locked(mb);
        return FAILED;
    }

    VkBufferCreateInfo sci;
    memset(&sci, 0, sizeof(sci));
    sci.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO;
    sci.size = size;
    sci.sharingMode = VK_SHARING_MODE_EXCLUSIVE;
    sci.usage = is_output ? VK_BUFFER_USAGE_TRANSFER_DST_BIT : VK_BUFFER_USAGE_TRANSFER_SRC_BIT;
    if (g_state.create_buffer(g_state.device, &sci, NULL, &mb->stage_buf) != VK_SUCCESS) {
        destroy_managed_buffer_locked(mb);
        return FAILED;
    }
    VkMemoryRequirements sreq;
    memset(&sreq, 0, sizeof(sreq));
    g_state.get_buf_mem_req(g_state.device, mb->stage_buf, &sreq);
    VkFlags sreq_flags = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    VkFlags spref = is_output ? VK_MEMORY_PROPERTY_HOST_CACHED_BIT : 0u;
    int32_t smt = find_memory_type(&g_state.mem_props, sreq.memoryTypeBits, sreq_flags, spref);
    if (smt < 0) {
        destroy_managed_buffer_locked(mb);
        return FAILED;
    }
    VkMemoryAllocateInfo smai;
    memset(&smai, 0, sizeof(smai));
    smai.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO;
    smai.allocationSize = sreq.size;
    smai.memoryTypeIndex = (uint32_t)smt;
    if (g_state.alloc_mem(g_state.device, &smai, NULL, &mb->stage_mem) != VK_SUCCESS ||
        g_state.bind_buf_mem(g_state.device, mb->stage_buf, mb->stage_mem, 0) != VK_SUCCESS ||
        g_state.map_mem(g_state.device, mb->stage_mem, 0, size, 0, &mb->stage_mapped) != VK_SUCCESS) {
        destroy_managed_buffer_locked(mb);
        return FAILED;
    }
    mb->cap_bytes = size;
    return OK;
}

static void shutdown_locked(void) {
    int64_t saved_req_idx = g_state.requested_device_index;
    if (g_state.device) {
        if (g_state.dev_wait_idle) (void)g_state.dev_wait_idle(g_state.device);
        destroy_managed_buffer_locked(&g_state.buf_src);
        destroy_managed_buffer_locked(&g_state.buf_starts);
        destroy_managed_buffer_locked(&g_state.buf_lens);
        destroy_managed_buffer_locked(&g_state.buf_prefix);
        destroy_managed_buffer_locked(&g_state.buf_out);
        if (g_state.query_pool && g_state.destroy_query_pool) g_state.destroy_query_pool(g_state.device, g_state.query_pool, NULL);
        if (g_state.fence && g_state.destroy_fence) g_state.destroy_fence(g_state.device, g_state.fence, NULL);
        if (g_state.cmd_pool && g_state.destroy_cmd_pool) g_state.destroy_cmd_pool(g_state.device, g_state.cmd_pool, NULL);
        if (g_state.pipeline && g_state.destroy_pipe) g_state.destroy_pipe(g_state.device, g_state.pipeline, NULL);
        if (g_state.pipe_layout && g_state.destroy_pipe_layout) g_state.destroy_pipe_layout(g_state.device, g_state.pipe_layout, NULL);
        if (g_state.ds_pool && g_state.destroy_ds_pool) g_state.destroy_ds_pool(g_state.device, g_state.ds_pool, NULL);
        if (g_state.ds_layout && g_state.destroy_ds_layout) g_state.destroy_ds_layout(g_state.device, g_state.ds_layout, NULL);
        if (g_state.pipeline_cache && g_state.destroy_pipe_cache) g_state.destroy_pipe_cache(g_state.device, g_state.pipeline_cache, NULL);
        if (g_state.shader_module && g_state.destroy_shader) g_state.destroy_shader(g_state.device, g_state.shader_module, NULL);
        if (g_state.destroy_device) g_state.destroy_device(g_state.device, NULL);
    }
    if (g_state.instance && g_state.destroy_instance) {
        g_state.destroy_instance(g_state.instance, NULL);
    }
    free(g_state.host_prefix_scratch);
    memset(&g_state, 0, sizeof(g_state));
    g_state.requested_device_index = saved_req_idx;
}

static int load_instance_fns(struct vk_loader_table *loader) {
    VkInstance inst = g_state.instance;
#define ILOAD(field, name)                                                   \
    do {                                                                     \
        PFN_vkVoidFunction fn = loader->get_instance_proc_addr(inst, name);  \
        memcpy(&g_state.field, &fn, sizeof(fn));                             \
    } while (0)
    ILOAD(get_device_proc_addr, "vkGetDeviceProcAddr");
    ILOAD(destroy_instance, "vkDestroyInstance");
    ILOAD(enum_phys, "vkEnumeratePhysicalDevices");
    ILOAD(get_phys_props, "vkGetPhysicalDeviceProperties");
    ILOAD(get_phys_props2, "vkGetPhysicalDeviceProperties2");
    ILOAD(get_phys_feats2, "vkGetPhysicalDeviceFeatures2");
    ILOAD(get_phys_mem, "vkGetPhysicalDeviceMemoryProperties");
    ILOAD(get_phys_qf, "vkGetPhysicalDeviceQueueFamilyProperties");
    ILOAD(enum_dev_ext, "vkEnumerateDeviceExtensionProperties");
    ILOAD(create_device, "vkCreateDevice");
#undef ILOAD
    return g_state.get_device_proc_addr && g_state.destroy_instance &&
           g_state.enum_phys && g_state.get_phys_props &&
           g_state.get_phys_mem && g_state.get_phys_qf &&
           g_state.enum_dev_ext && g_state.create_device;
}

static int load_device_fns(void) {
    VkDevice dev = g_state.device;
#define DLOAD(field, name)                                                   \
    do {                                                                     \
        PFN_vkVoidFunction fn = g_state.get_device_proc_addr(dev, name);     \
        memcpy(&g_state.field, &fn, sizeof(fn));                             \
    } while (0)
    DLOAD(destroy_device, "vkDestroyDevice");
    DLOAD(get_queue, "vkGetDeviceQueue");
    DLOAD(create_buffer, "vkCreateBuffer");
    DLOAD(destroy_buffer, "vkDestroyBuffer");
    DLOAD(get_buf_mem_req, "vkGetBufferMemoryRequirements");
    DLOAD(alloc_mem, "vkAllocateMemory");
    DLOAD(free_mem, "vkFreeMemory");
    DLOAD(bind_buf_mem, "vkBindBufferMemory");
    DLOAD(map_mem, "vkMapMemory");
    DLOAD(unmap_mem, "vkUnmapMemory");
    DLOAD(create_shader, "vkCreateShaderModule");
    DLOAD(destroy_shader, "vkDestroyShaderModule");
    DLOAD(create_pipe_cache, "vkCreatePipelineCache");
    DLOAD(destroy_pipe_cache, "vkDestroyPipelineCache");
    DLOAD(create_ds_layout, "vkCreateDescriptorSetLayout");
    DLOAD(destroy_ds_layout, "vkDestroyDescriptorSetLayout");
    DLOAD(create_ds_pool, "vkCreateDescriptorPool");
    DLOAD(destroy_ds_pool, "vkDestroyDescriptorPool");
    DLOAD(alloc_ds, "vkAllocateDescriptorSets");
    DLOAD(update_ds, "vkUpdateDescriptorSets");
    DLOAD(create_pipe_layout, "vkCreatePipelineLayout");
    DLOAD(destroy_pipe_layout, "vkDestroyPipelineLayout");
    DLOAD(create_compute_pipes, "vkCreateComputePipelines");
    DLOAD(destroy_pipe, "vkDestroyPipeline");
    DLOAD(create_cmd_pool, "vkCreateCommandPool");
    DLOAD(destroy_cmd_pool, "vkDestroyCommandPool");
    DLOAD(reset_cmd_pool, "vkResetCommandPool");
    DLOAD(alloc_cmds, "vkAllocateCommandBuffers");
    DLOAD(begin_cmd, "vkBeginCommandBuffer");
    DLOAD(end_cmd, "vkEndCommandBuffer");
    DLOAD(cmd_copy_buf, "vkCmdCopyBuffer");
    DLOAD(cmd_barrier, "vkCmdPipelineBarrier");
    DLOAD(cmd_bind_pipe, "vkCmdBindPipeline");
    DLOAD(cmd_bind_ds, "vkCmdBindDescriptorSets");
    DLOAD(cmd_push, "vkCmdPushConstants");
    DLOAD(cmd_dispatch, "vkCmdDispatch");
    DLOAD(create_fence, "vkCreateFence");
    DLOAD(destroy_fence, "vkDestroyFence");
    DLOAD(reset_fences, "vkResetFences");
    DLOAD(queue_submit, "vkQueueSubmit");
    DLOAD(wait_fences, "vkWaitForFences");
    DLOAD(dev_wait_idle, "vkDeviceWaitIdle");
    DLOAD(create_query_pool, "vkCreateQueryPool");
    DLOAD(destroy_query_pool, "vkDestroyQueryPool");
    DLOAD(cmd_reset_query_pool, "vkCmdResetQueryPool");
    DLOAD(cmd_write_timestamp, "vkCmdWriteTimestamp");
    DLOAD(get_query_results, "vkGetQueryPoolResults");
#undef DLOAD
    return g_state.destroy_device && g_state.get_queue &&
           g_state.create_buffer && g_state.destroy_buffer &&
           g_state.get_buf_mem_req && g_state.alloc_mem &&
           g_state.free_mem && g_state.bind_buf_mem &&
           g_state.map_mem && g_state.unmap_mem &&
           g_state.create_shader && g_state.destroy_shader &&
           g_state.create_pipe_cache && g_state.destroy_pipe_cache &&
           g_state.create_ds_layout && g_state.destroy_ds_layout &&
           g_state.create_ds_pool && g_state.destroy_ds_pool &&
           g_state.alloc_ds && g_state.update_ds &&
           g_state.create_pipe_layout && g_state.destroy_pipe_layout &&
           g_state.create_compute_pipes && g_state.destroy_pipe &&
           g_state.create_cmd_pool && g_state.destroy_cmd_pool &&
           g_state.reset_cmd_pool && g_state.alloc_cmds &&
           g_state.begin_cmd && g_state.end_cmd &&
           g_state.cmd_copy_buf && g_state.cmd_barrier &&
           g_state.cmd_bind_pipe && g_state.cmd_bind_ds &&
           g_state.cmd_push && g_state.cmd_dispatch &&
           g_state.create_fence && g_state.destroy_fence &&
           g_state.reset_fences && g_state.queue_submit &&
           g_state.wait_fences && g_state.dev_wait_idle;
}

static int init_locked(int *was_cold) {
    if (atomic_load_explicit(&g_force_unavailable, memory_order_acquire) != 0) {
        set_error_locked("Vulkan lexical provider forced unavailable via test seam");
        return UNAVAILABLE;
    }

    int64_t want_idx = effective_requested_device_index_locked();
    if (g_state.initialized) {
        if (want_idx >= 0 && (uint32_t)want_idx != g_state.device_index) {
            shutdown_locked();
        } else {
            if (was_cold) *was_cold = 0;
            return OK;
        }
    }
    if (was_cold) *was_cold = 1;

    struct vk_loader_table *loader = ensure_loader_loaded();
    if (!loader) {
        set_error_locked("VULKAN-E001: could not load libvulkan");
        return UNAVAILABLE;
    }

    VkApplicationInfo app;
    memset(&app, 0, sizeof(app));
    app.sType = VK_STRUCTURE_TYPE_APPLICATION_INFO;
    app.pApplicationName = "simple-vulkan-lexical";
    app.applicationVersion = 1u;
    app.pEngineName = "simple";
    app.engineVersion = 1u;
    app.apiVersion = VK_API_VERSION_1_3;

    VkInstanceCreateInfo ici;
    memset(&ici, 0, sizeof(ici));
    ici.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO;
    ici.pApplicationInfo = &app;

    if (loader->create_instance(&ici, NULL, &g_state.instance) != VK_SUCCESS || !g_state.instance) {
        app.apiVersion = VK_API_VERSION_1_1;
        if (loader->create_instance(&ici, NULL, &g_state.instance) != VK_SUCCESS || !g_state.instance) {
            set_error_locked("VULKAN-E002: vkCreateInstance failed");
            return UNAVAILABLE;
        }
    }

    if (!load_instance_fns(loader)) {
        shutdown_locked();
        set_error_locked("VULKAN-E003: missing Vulkan instance functions");
        return FAILED;
    }

    uint32_t dev_count = 0u;
    if (g_state.enum_phys(g_state.instance, &dev_count, NULL) != VK_SUCCESS || dev_count == 0u) {
        shutdown_locked();
        set_error_locked("VULKAN-E004: no Vulkan physical device available");
        return UNAVAILABLE;
    }
    if (dev_count > 32u) dev_count = 32u;
    VkPhysicalDevice phys_list[32];
    if (g_state.enum_phys(g_state.instance, &dev_count, phys_list) != VK_SUCCESS || dev_count == 0u) {
        shutdown_locked();
        set_error_locked("VULKAN-E004: vkEnumeratePhysicalDevices failed");
        return UNAVAILABLE;
    }

    uint32_t chosen_idx = 0u;
    if (want_idx >= 0) {
        if ((uint32_t)want_idx >= dev_count) {
            shutdown_locked();
            set_error_locked("VULKAN-E005: requested Vulkan device index out of range");
            return UNAVAILABLE;
        }
        chosen_idx = (uint32_t)want_idx;
    } else {
        /* Prefer first non-CPU GPU (discrete or integrated) when auto-selecting. */
        for (uint32_t i = 0; i < dev_count; i++) {
            VkPhysicalDeviceProperties p;
            memset(&p, 0, sizeof(p));
            g_state.get_phys_props(phys_list[i], &p);
            if (p.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU ||
                p.deviceType == VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU) {
                chosen_idx = i;
                break;
            }
        }
    }

    g_state.device_index = chosen_idx;
    g_state.physical = phys_list[chosen_idx];

    /* Check device extensions for VK_EXT_subgroup_size_control. */
    uint32_t ext_count = 0u;
    int ext_sg_ctrl = 0;
    if (g_state.enum_dev_ext(g_state.physical, NULL, &ext_count, NULL) == VK_SUCCESS && ext_count > 0u) {
        VkExtensionProperties *exts = (VkExtensionProperties *)calloc(ext_count, sizeof(VkExtensionProperties));
        if (exts) {
            if (g_state.enum_dev_ext(g_state.physical, NULL, &ext_count, exts) == VK_SUCCESS) {
                for (uint32_t i = 0; i < ext_count; i++) {
                    if (strcmp(exts[i].extensionName, VK_EXT_SUBGROUP_SIZE_CONTROL_EXTENSION_NAME) == 0) {
                        ext_sg_ctrl = 1;
                        break;
                    }
                }
            }
            free(exts);
        }
    }

    VkPhysicalDeviceProperties2 props2;
    VkPhysicalDeviceSubgroupProperties sg_props;
    VkPhysicalDeviceDriverProperties drv_props;
    VkPhysicalDeviceSubgroupSizeControlProperties sg_ctrl_props;
    memset(&props2, 0, sizeof(props2));
    memset(&sg_props, 0, sizeof(sg_props));
    memset(&drv_props, 0, sizeof(drv_props));
    memset(&sg_ctrl_props, 0, sizeof(sg_ctrl_props));

    props2.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2;
    sg_props.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_PROPERTIES;
    drv_props.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES;
    sg_ctrl_props.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_SIZE_CONTROL_PROPERTIES;

    if (g_state.get_phys_props2) {
        props2.pNext = &sg_props;
        sg_props.pNext = &drv_props;
        drv_props.pNext = ext_sg_ctrl ? &sg_ctrl_props : NULL;
        g_state.get_phys_props2(g_state.physical, &props2);
    } else {
        g_state.get_phys_props(g_state.physical, &props2.properties);
    }

    uint32_t feat_sg_ctrl = 0u;
    if (ext_sg_ctrl && g_state.get_phys_feats2) {
        VkPhysicalDeviceFeatures2 feats2;
        VkPhysicalDeviceSubgroupSizeControlFeatures sg_ctrl_feats;
        memset(&feats2, 0, sizeof(feats2));
        memset(&sg_ctrl_feats, 0, sizeof(sg_ctrl_feats));
        feats2.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2;
        sg_ctrl_feats.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_SIZE_CONTROL_FEATURES;
        feats2.pNext = &sg_ctrl_feats;
        g_state.get_phys_feats2(g_state.physical, &feats2);
        if (sg_ctrl_feats.subgroupSizeControl == VK_TRUE &&
            (sg_ctrl_props.requiredSubgroupSizeStages & VK_SHADER_STAGE_COMPUTE_BIT) != 0u) {
            feat_sg_ctrl = 1u;
        }
    }

    g_state.vendor_id = props2.properties.vendorID;
    g_state.driver_id = drv_props.driverID;
    g_state.subgroup_size = sg_props.subgroupSize;
    g_state.has_sg_ctrl = feat_sg_ctrl;
    g_state.max_wg_x = props2.properties.limits.maxComputeWorkGroupCount[0];
    g_state.timestamp_period = props2.properties.limits.timestampPeriod;
    snprintf(g_state.device_name, sizeof(g_state.device_name), "%.127s", props2.properties.deviceName);

    g_state.get_phys_mem(g_state.physical, &g_state.mem_props);
    uint64_t rebar_bytes = compute_rebar_bytes(&g_state.mem_props);

    uint32_t min_sg = feat_sg_ctrl ? sg_ctrl_props.minSubgroupSize : sg_props.subgroupSize;
    uint32_t max_sg = feat_sg_ctrl ? sg_ctrl_props.maxSubgroupSize : sg_props.subgroupSize;
    SimpleVulkanLexicalPlanV1 plan = simple_vulkan_lexical_select_plan(
        g_state.vendor_id, min_sg, max_sg, g_state.subgroup_size, feat_sg_ctrl, rebar_bytes
    );
    g_state.variant_id = plan.variant_id;
    g_state.required_subgroup_size = plan.required_subgroup_size;
    g_state.use_rebar_direct = plan.use_rebar_direct;

    /* Select dedicated non-graphics VK_QUEUE_COMPUTE_BIT queue if available. */
    uint32_t qf_count = 0u;
    g_state.get_phys_qf(g_state.physical, &qf_count, NULL);
    if (qf_count == 0u) {
        shutdown_locked();
        set_error_locked("VULKAN-E006: no queue families");
        return FAILED;
    }
    if (qf_count > 32u) qf_count = 32u;
    VkQueueFamilyProperties qf_props[32];
    g_state.get_phys_qf(g_state.physical, &qf_count, qf_props);

    uint32_t chosen_qf = UINT32_MAX;
    for (uint32_t i = 0; i < qf_count; i++) {
        if ((qf_props[i].queueFlags & VK_QUEUE_COMPUTE_BIT) != 0u &&
            (qf_props[i].queueFlags & VK_QUEUE_GRAPHICS_BIT) == 0u) {
            chosen_qf = i;
            break;
        }
    }
    if (chosen_qf == UINT32_MAX) {
        for (uint32_t i = 0; i < qf_count; i++) {
            if ((qf_props[i].queueFlags & VK_QUEUE_COMPUTE_BIT) != 0u) {
                chosen_qf = i;
                break;
            }
        }
    }
    if (chosen_qf == UINT32_MAX) {
        shutdown_locked();
        set_error_locked("VULKAN-E007: no VK_QUEUE_COMPUTE_BIT queue family");
        return UNAVAILABLE;
    }
    g_state.queue_family = chosen_qf;
    g_state.timestamps_supported =
        (props2.properties.limits.timestampComputeAndGraphics == VK_TRUE &&
         qf_props[chosen_qf].timestampValidBits > 0u &&
         g_state.timestamp_period > 0.0f) ? 1 : 0;

    float q_prio = 1.0f;
    VkDeviceQueueCreateInfo qci;
    memset(&qci, 0, sizeof(qci));
    qci.sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO;
    qci.queueFamilyIndex = chosen_qf;
    qci.queueCount = 1u;
    qci.pQueuePriorities = &q_prio;

    const char *dev_exts[1] = { VK_EXT_SUBGROUP_SIZE_CONTROL_EXTENSION_NAME };
    VkPhysicalDeviceSubgroupSizeControlFeatures sg_enable;
    memset(&sg_enable, 0, sizeof(sg_enable));
    sg_enable.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_SIZE_CONTROL_FEATURES;
    sg_enable.subgroupSizeControl = VK_TRUE;

    VkDeviceCreateInfo dci;
    memset(&dci, 0, sizeof(dci));
    dci.sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO;
    dci.queueCreateInfoCount = 1u;
    dci.pQueueCreateInfos = &qci;
    if (feat_sg_ctrl) {
        dci.enabledExtensionCount = 1u;
        dci.ppEnabledExtensionNames = dev_exts;
        dci.pNext = &sg_enable;
    }

    VkResult cd_rc = g_state.create_device(g_state.physical, &dci, NULL, &g_state.device);
    if (cd_rc != VK_SUCCESS || !g_state.device) {
        char ebuf[128];
        snprintf(ebuf, sizeof(ebuf), "VULKAN-E008: vkCreateDevice failed (rc=%d, dev=%u, feat_sg=%u)",
                 (int)cd_rc, chosen_idx, feat_sg_ctrl);
        shutdown_locked();
        set_error_locked(ebuf);
        return FAILED;
    }
    if (!load_device_fns()) {
        shutdown_locked();
        set_error_locked("VULKAN-E009: missing Vulkan device functions");
        return FAILED;
    }
    g_state.get_queue(g_state.device, chosen_qf, 0u, &g_state.queue);

    /* Create shader module for selected SPIR-V variant. */
    const uint32_t *spv_code = simple_vulkan_lexical_portable_spv;
    size_t spv_bytes = sizeof(simple_vulkan_lexical_portable_spv);
    if (g_state.variant_id == SIMPLE_VULKAN_VARIANT_WAVE32) {
        spv_code = simple_vulkan_lexical_wave32_spv;
        spv_bytes = sizeof(simple_vulkan_lexical_wave32_spv);
    } else if (g_state.variant_id == SIMPLE_VULKAN_VARIANT_WAVE64) {
        spv_code = simple_vulkan_lexical_wave64_spv;
        spv_bytes = sizeof(simple_vulkan_lexical_wave64_spv);
    }

    VkShaderModuleCreateInfo smci;
    memset(&smci, 0, sizeof(smci));
    smci.sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO;
    smci.codeSize = spv_bytes;
    smci.pCode = spv_code;
    if (g_state.create_shader(g_state.device, &smci, NULL, &g_state.shader_module) != VK_SUCCESS) {
        shutdown_locked();
        set_error_locked("VULKAN-E010: vkCreateShaderModule failed");
        return FAILED;
    }

    VkPipelineCacheCreateInfo pcci;
    memset(&pcci, 0, sizeof(pcci));
    pcci.sType = VK_STRUCTURE_TYPE_PIPELINE_CACHE_CREATE_INFO;
    if (g_state.create_pipe_cache(g_state.device, &pcci, NULL, &g_state.pipeline_cache) != VK_SUCCESS) {
        shutdown_locked();
        set_error_locked("VULKAN-E011: vkCreatePipelineCache failed");
        return FAILED;
    }

    VkDescriptorSetLayoutBinding bindings[5];
    memset(bindings, 0, sizeof(bindings));
    for (uint32_t i = 0; i < 5u; i++) {
        bindings[i].binding = i;
        bindings[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
        bindings[i].descriptorCount = 1u;
        bindings[i].stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
    }
    VkDescriptorSetLayoutCreateInfo dslci;
    memset(&dslci, 0, sizeof(dslci));
    dslci.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO;
    dslci.bindingCount = 5u;
    dslci.pBindings = bindings;
    if (g_state.create_ds_layout(g_state.device, &dslci, NULL, &g_state.ds_layout) != VK_SUCCESS) {
        shutdown_locked();
        set_error_locked("VULKAN-E012: vkCreateDescriptorSetLayout failed");
        return FAILED;
    }

    VkDescriptorPoolSize dps;
    memset(&dps, 0, sizeof(dps));
    dps.type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    dps.descriptorCount = 5u;
    VkDescriptorPoolCreateInfo dpci;
    memset(&dpci, 0, sizeof(dpci));
    dpci.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO;
    dpci.maxSets = 1u;
    dpci.poolSizeCount = 1u;
    dpci.pPoolSizes = &dps;
    if (g_state.create_ds_pool(g_state.device, &dpci, NULL, &g_state.ds_pool) != VK_SUCCESS) {
        shutdown_locked();
        set_error_locked("VULKAN-E013: vkCreateDescriptorPool failed");
        return FAILED;
    }

    VkDescriptorSetAllocateInfo dsai;
    memset(&dsai, 0, sizeof(dsai));
    dsai.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO;
    dsai.descriptorPool = g_state.ds_pool;
    dsai.descriptorSetCount = 1u;
    dsai.pSetLayouts = &g_state.ds_layout;
    if (g_state.alloc_ds(g_state.device, &dsai, &g_state.ds_set) != VK_SUCCESS) {
        shutdown_locked();
        set_error_locked("VULKAN-E014: vkAllocateDescriptorSets failed");
        return FAILED;
    }

    VkPushConstantRange pcr;
    memset(&pcr, 0, sizeof(pcr));
    pcr.stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
    pcr.offset = 0u;
    pcr.size = 8u; /* uint file_count, uint total_blocks */

    VkPipelineLayoutCreateInfo plci;
    memset(&plci, 0, sizeof(plci));
    plci.sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO;
    plci.setLayoutCount = 1u;
    plci.pSetLayouts = &g_state.ds_layout;
    plci.pushConstantRangeCount = 1u;
    plci.pPushConstantRanges = &pcr;
    if (g_state.create_pipe_layout(g_state.device, &plci, NULL, &g_state.pipe_layout) != VK_SUCCESS) {
        shutdown_locked();
        set_error_locked("VULKAN-E015: vkCreatePipelineLayout failed");
        return FAILED;
    }

    VkPipelineShaderStageRequiredSubgroupSizeCreateInfo req_sg_ci;
    memset(&req_sg_ci, 0, sizeof(req_sg_ci));
    req_sg_ci.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_REQUIRED_SUBGROUP_SIZE_CREATE_INFO;
    req_sg_ci.requiredSubgroupSize = g_state.required_subgroup_size;

    VkComputePipelineCreateInfo cpci;
    memset(&cpci, 0, sizeof(cpci));
    cpci.sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO;
    cpci.stage.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO;
    cpci.stage.stage = VK_SHADER_STAGE_COMPUTE_BIT;
    cpci.stage.module = g_state.shader_module;
    cpci.stage.pName = "main";
    if (feat_sg_ctrl && g_state.required_subgroup_size != 0u &&
        g_state.required_subgroup_size >= sg_ctrl_props.minSubgroupSize &&
        g_state.required_subgroup_size <= sg_ctrl_props.maxSubgroupSize) {
        cpci.stage.pNext = &req_sg_ci;
        g_state.subgroup_size = g_state.required_subgroup_size;
    }
    cpci.layout = g_state.pipe_layout;
    if (g_state.create_compute_pipes(g_state.device, g_state.pipeline_cache, 1u, &cpci, NULL, &g_state.pipeline) != VK_SUCCESS) {
        shutdown_locked();
        set_error_locked("VULKAN-E016: vkCreateComputePipelines failed");
        return FAILED;
    }

    VkCommandPoolCreateInfo cmd_pci;
    memset(&cmd_pci, 0, sizeof(cmd_pci));
    cmd_pci.sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO;
    cmd_pci.flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT;
    cmd_pci.queueFamilyIndex = chosen_qf;
    if (g_state.create_cmd_pool(g_state.device, &cmd_pci, NULL, &g_state.cmd_pool) != VK_SUCCESS) {
        shutdown_locked();
        set_error_locked("VULKAN-E017: vkCreateCommandPool failed");
        return FAILED;
    }

    VkCommandBufferAllocateInfo cbai;
    memset(&cbai, 0, sizeof(cbai));
    cbai.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO;
    cbai.commandPool = g_state.cmd_pool;
    cbai.level = VK_COMMAND_BUFFER_LEVEL_PRIMARY;
    cbai.commandBufferCount = 1u;
    if (g_state.alloc_cmds(g_state.device, &cbai, &g_state.cmd_buf) != VK_SUCCESS) {
        shutdown_locked();
        set_error_locked("VULKAN-E018: vkAllocateCommandBuffers failed");
        return FAILED;
    }

    VkFenceCreateInfo fci;
    memset(&fci, 0, sizeof(fci));
    fci.sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO;
    if (g_state.create_fence(g_state.device, &fci, NULL, &g_state.fence) != VK_SUCCESS) {
        shutdown_locked();
        set_error_locked("VULKAN-E019: vkCreateFence failed");
        return FAILED;
    }

    if (g_state.timestamps_supported && g_state.create_query_pool &&
        g_state.cmd_reset_query_pool && g_state.cmd_write_timestamp && g_state.get_query_results) {
        VkQueryPoolCreateInfo qpci;
        memset(&qpci, 0, sizeof(qpci));
        qpci.sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO;
        qpci.queryType = VK_QUERY_TYPE_TIMESTAMP;
        qpci.queryCount = 4u;
        if (g_state.create_query_pool(g_state.device, &qpci, NULL, &g_state.query_pool) != VK_SUCCESS) {
            g_state.query_pool = VK_NULL_U64;
            g_state.timestamps_supported = 0;
        }
    } else {
        g_state.timestamps_supported = 0;
    }

    set_error_locked(NULL);
    g_state.initialized = 1;
    return OK;
}

static void refresh_descriptors_locked(void) {
    VkManagedBuffer *bufs[5] = {
        &g_state.buf_src, &g_state.buf_starts, &g_state.buf_lens,
        &g_state.buf_prefix, &g_state.buf_out
    };
    VkDescriptorBufferInfo dbis[5];
    VkWriteDescriptorSet writes[5];
    memset(dbis, 0, sizeof(dbis));
    memset(writes, 0, sizeof(writes));
    for (uint32_t i = 0; i < 5u; i++) {
        dbis[i].buffer = bufs[i]->dev_buf;
        dbis[i].offset = 0u;
        dbis[i].range = VK_WHOLE_SIZE;
        writes[i].sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET;
        writes[i].dstSet = g_state.ds_set;
        writes[i].dstBinding = i;
        writes[i].descriptorCount = 1u;
        writes[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
        writes[i].pBufferInfo = &dbis[i];
    }
    g_state.update_ds(g_state.device, 5u, writes, 0u, NULL);
}

static int ensure_capacity_locked(size_t src_bytes, size_t file_count, size_t out_words, int *grew) {
    size_t need_src = (src_bytes > 0u) ? ((src_bytes + 3u) & ~(size_t)3u) : 64u;
    size_t need_files = (file_count > 0u) ? file_count : 1u;
    size_t need_out = (out_words > 0u) ? out_words : LEXICAL_VULKAN_BLOCK_WORDS_V1;
    int reb = (int)g_state.use_rebar_direct;
    int any_grew = 0;

    if (need_src > g_state.buf_src.cap_bytes) {
        size_t cap = 4096u;
        while (cap < need_src) cap *= 2u;
        if (alloc_managed_buffer_locked(&g_state.buf_src, (VkDeviceSize)cap, 0, reb) != OK) return FAILED;
        any_grew = 1;
    }

    if (need_files > g_state.file_cap) {
        size_t cap = 64u;
        while (cap < need_files) cap *= 2u;
        VkDeviceSize fsz = (VkDeviceSize)(cap * sizeof(uint32_t));
        VkDeviceSize psz = (VkDeviceSize)((cap + 1u) * sizeof(uint32_t));
        if (alloc_managed_buffer_locked(&g_state.buf_starts, fsz, 0, reb) != OK ||
            alloc_managed_buffer_locked(&g_state.buf_lens, fsz, 0, reb) != OK ||
            alloc_managed_buffer_locked(&g_state.buf_prefix, psz, 0, reb) != OK) {
            return FAILED;
        }
        uint32_t *new_scratch = (uint32_t *)realloc(g_state.host_prefix_scratch, (cap + 1u) * sizeof(uint32_t));
        if (!new_scratch) return FAILED;
        g_state.host_prefix_scratch = new_scratch;
        g_state.file_cap = cap;
        any_grew = 1;
    }

    if (need_out > g_state.out_cap_words) {
        size_t cap = 4096u * LEXICAL_VULKAN_BLOCK_WORDS_V1;
        while (cap < need_out) cap *= 2u;
        VkDeviceSize osz = (VkDeviceSize)(cap * sizeof(uint32_t));
        if (alloc_managed_buffer_locked(&g_state.buf_out, osz, 1, reb) != OK) return FAILED;
        g_state.out_cap_words = cap;
        any_grew = 1;
    }

    if (any_grew) {
        refresh_descriptors_locked();
    }
    if (grew) *grew = any_grew;
    return OK;
}

static void fill_receipt_meta_locked(SimpleVulkanLexicalReceiptV1 *r) {
    r->vendor_id = (int64_t)g_state.vendor_id;
    r->driver_id = (int64_t)g_state.driver_id;
    r->subgroup_size = (int64_t)g_state.subgroup_size;
    r->variant_id = (int64_t)g_state.variant_id;
    r->transfer_mode = g_state.use_rebar_direct ? SIMPLE_VULKAN_TRANSFER_REBAR_DIRECT : SIMPLE_VULKAN_TRANSFER_STAGED_COPY;
    r->device_index = (int64_t)g_state.device_index;
    snprintf(r->device_name, sizeof(r->device_name), "%s", g_state.device_name);
}

/* ---- Exported Public C ABI ---- */

__attribute__((visibility("default")))
SimpleVulkanLexicalPlanV1 simple_vulkan_lexical_select_plan(
    uint32_t vendor_id,
    uint32_t min_sg,
    uint32_t max_sg,
    uint32_t sg_size,
    uint32_t has_sg_ctrl,
    uint64_t rebar_bytes
) {
    SimpleVulkanLexicalPlanV1 plan;
    plan.variant_id = SIMPLE_VULKAN_VARIANT_PORTABLE;
    plan.required_subgroup_size = 0u;
    plan.use_rebar_direct = (rebar_bytes > (256ULL * 1024ULL * 1024ULL)) ? 1u : 0u;

    if ((has_sg_ctrl != 0u && min_sg <= 32u && max_sg >= 32u) ||
        (sg_size == 32u && min_sg == 32u && max_sg == 32u)) {
        plan.variant_id = SIMPLE_VULKAN_VARIANT_WAVE32;
        plan.required_subgroup_size = 32u;
        return plan;
    }

    if ((vendor_id == 0x1002u &&
         ((has_sg_ctrl != 0u && min_sg <= 64u && max_sg >= 64u) ||
          (sg_size == 64u && (min_sg == 0u || min_sg == 64u)))) ||
        (has_sg_ctrl != 0u && min_sg <= 64u && max_sg >= 64u) ||
        (sg_size == 64u && min_sg == 64u && max_sg == 64u)) {
        plan.variant_id = SIMPLE_VULKAN_VARIANT_WAVE64;
        plan.required_subgroup_size = 64u;
        return plan;
    }

    return plan;
}

__attribute__((visibility("default")))
int64_t simple_vulkan_lexical_select_plan_into(
    uint32_t vendor_id,
    uint32_t min_sg,
    uint32_t max_sg,
    uint32_t sg_size,
    uint32_t has_sg_ctrl,
    uint64_t rebar_bytes,
    SimpleVulkanLexicalPlanV1 *out_plan
) {
    if (!out_plan) return INVALID;
    *out_plan = simple_vulkan_lexical_select_plan(
        vendor_id, min_sg, max_sg, sg_size, has_sg_ctrl, rebar_bytes
    );
    return OK;
}

__attribute__((visibility("default")))
const char *simple_vulkan_lexical_last_error(void) {
    return g_last_error;
}

__attribute__((visibility("default")))
int64_t simple_vulkan_lexical_set_force_unavailable(int64_t force) {
    atomic_store_explicit(&g_force_unavailable, force ? 1 : 0, memory_order_release);
    return force ? 1 : 0;
}

__attribute__((visibility("default")))
int64_t simple_vulkan_lexical_set_device_index(int64_t device_index) {
    lock_state();
    if (device_index < -1 || device_index > INT32_MAX) {
        unlock_state();
        return INVALID;
    }
    if (g_state.requested_device_index != device_index) {
        g_state.requested_device_index = device_index;
        if (g_state.initialized) {
            if (device_index >= 0) {
                if ((uint32_t)device_index != g_state.device_index) {
                    shutdown_locked();
                }
            } else {
                int64_t env_idx = resolve_env_device_index();
                if (env_idx >= 0 && (uint32_t)env_idx != g_state.device_index) {
                    shutdown_locked();
                }
            }
        }
    }
    unlock_state();
    return OK;
}

__attribute__((visibility("default")))
int64_t simple_vulkan_lexical_is_available(void) {
    if (atomic_load_explicit(&g_force_unavailable, memory_order_acquire) != 0) {
        return 0;
    }
    lock_state();
    int cold = 0;
    int rc = init_locked(&cold);
    unlock_state();
    return (rc == OK) ? 1 : 0;
}

__attribute__((visibility("default")))
int64_t simple_vulkan_lexical_init(void) {
    lock_state();
    int cold = 0;
    int rc = init_locked(&cold);
    unlock_state();
    return (int64_t)rc;
}

__attribute__((visibility("default")))
int64_t simple_vulkan_lexical_shutdown(void) {
    lock_state();
    shutdown_locked();
    unlock_state();
    return OK;
}

__attribute__((visibility("default")))
int64_t simple_vulkan_lexical_device_name(char *out_buf, int64_t cap, int64_t *out_len) {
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
int64_t simple_vulkan_lexical_scan_batch(
    const uint8_t *source_bytes,
    uint64_t total_bytes,
    const uint32_t *file_starts,
    const uint32_t *file_lengths,
    uint32_t file_count,
    uint32_t *out_blocks,
    uint64_t out_blocks_cap_words,
    SimpleVulkanLexicalReceiptV1 *out_receipt
) {
    if (out_receipt) {
        memset(out_receipt, 0, sizeof(*out_receipt));
        out_receipt->status = INVALID;
    }
    if (!out_receipt) return INVALID;
    if (atomic_load_explicit(&g_force_unavailable, memory_order_acquire) != 0) {
        out_receipt->status = UNAVAILABLE;
        return UNAVAILABLE;
    }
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
    if (total_blocks_u64 > (uint64_t)UINT32_MAX) return INVALID;
    uint32_t total_blocks = (uint32_t)total_blocks_u64;
    if (out_blocks_cap_words < (uint64_t)total_blocks * LEXICAL_VULKAN_BLOCK_WORDS_V1) return INVALID;
    if (total_blocks > 0u && !out_blocks) return INVALID;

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
        fill_receipt_meta_locked(out_receipt);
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

    int grew = 0;
    if (ensure_capacity_locked((size_t)total_bytes, (size_t)file_count,
                               (size_t)total_blocks * LEXICAL_VULKAN_BLOCK_WORDS_V1, &grew) != OK) {
        unlock_state();
        out_receipt->status = FAILED;
        return FAILED;
    }

    uint32_t blocks_per_wg = (g_state.variant_id == SIMPLE_VULKAN_VARIANT_PORTABLE) ? 64u : 4u;
    uint32_t groups_x = (total_blocks + blocks_per_wg - 1u) / blocks_per_wg;
    if (groups_x > g_state.max_wg_x) {
        set_error_locked("VULKAN-E020: dispatch workgroups exceed device maxComputeWorkGroupCount[0]");
        unlock_state();
        out_receipt->status = INVALID;
        return INVALID;
    }

    uint32_t prefix = 0u;
    g_state.host_prefix_scratch[0] = 0u;
    for (uint32_t f = 0; f < file_count; f++) {
        prefix += (file_lengths[f] + 31u) >> 5u;
        g_state.host_prefix_scratch[f + 1u] = prefix;
    }

    size_t padded_src_bytes = ((size_t)total_bytes + 3u) & ~(size_t)3u;
    size_t starts_bytes = (size_t)file_count * sizeof(uint32_t);
    size_t prefix_bytes = (size_t)(file_count + 1u) * sizeof(uint32_t);
    size_t out_bytes = (size_t)total_blocks * LEXICAL_VULKAN_BLOCK_WORDS_V1 * sizeof(uint32_t);

    void *dst_src = g_state.use_rebar_direct ? g_state.buf_src.dev_mapped : g_state.buf_src.stage_mapped;
    void *dst_starts = g_state.use_rebar_direct ? g_state.buf_starts.dev_mapped : g_state.buf_starts.stage_mapped;
    void *dst_lens = g_state.use_rebar_direct ? g_state.buf_lens.dev_mapped : g_state.buf_lens.stage_mapped;
    void *dst_prefix = g_state.use_rebar_direct ? g_state.buf_prefix.dev_mapped : g_state.buf_prefix.stage_mapped;
    void *src_out = g_state.use_rebar_direct ? g_state.buf_out.dev_mapped : g_state.buf_out.stage_mapped;

    uint64_t t_h2d_cpu0 = now_ns();
    if (total_bytes > 0u) {
        memcpy(dst_src, source_bytes, (size_t)total_bytes);
        if (padded_src_bytes > (size_t)total_bytes) {
            memset((uint8_t *)dst_src + total_bytes, 0, padded_src_bytes - (size_t)total_bytes);
        }
    }
    memcpy(dst_starts, file_starts, starts_bytes);
    memcpy(dst_lens, file_lengths, starts_bytes);
    memcpy(dst_prefix, g_state.host_prefix_scratch, prefix_bytes);
    uint64_t t_h2d_cpu1 = now_ns();

    if (g_state.reset_cmd_pool(g_state.device, g_state.cmd_pool, 0u) != VK_SUCCESS ||
        g_state.reset_fences(g_state.device, 1u, &g_state.fence) != VK_SUCCESS) {
        unlock_state();
        out_receipt->status = FAILED;
        return FAILED;
    }

    VkCommandBufferBeginInfo cbbi;
    memset(&cbbi, 0, sizeof(cbbi));
    cbbi.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO;
    cbbi.flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;
    if (g_state.begin_cmd(g_state.cmd_buf, &cbbi) != VK_SUCCESS) {
        unlock_state();
        out_receipt->status = FAILED;
        return FAILED;
    }

    if (g_state.timestamps_supported) {
        g_state.cmd_reset_query_pool(g_state.cmd_buf, g_state.query_pool, 0u, 4u);
        g_state.cmd_write_timestamp(g_state.cmd_buf, VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT, g_state.query_pool, 0u);
    }

    if (!g_state.use_rebar_direct) {
        if (padded_src_bytes > 0u) {
            VkBufferCopy c_src = { 0u, 0u, (VkDeviceSize)padded_src_bytes };
            g_state.cmd_copy_buf(g_state.cmd_buf, g_state.buf_src.stage_buf, g_state.buf_src.dev_buf, 1u, &c_src);
        }
        VkBufferCopy c_st = { 0u, 0u, (VkDeviceSize)starts_bytes };
        VkBufferCopy c_ln = { 0u, 0u, (VkDeviceSize)starts_bytes };
        VkBufferCopy c_px = { 0u, 0u, (VkDeviceSize)prefix_bytes };
        g_state.cmd_copy_buf(g_state.cmd_buf, g_state.buf_starts.stage_buf, g_state.buf_starts.dev_buf, 1u, &c_st);
        g_state.cmd_copy_buf(g_state.cmd_buf, g_state.buf_lens.stage_buf, g_state.buf_lens.dev_buf, 1u, &c_ln);
        g_state.cmd_copy_buf(g_state.cmd_buf, g_state.buf_prefix.stage_buf, g_state.buf_prefix.dev_buf, 1u, &c_px);

        VkBufferMemoryBarrier b_in[4];
        memset(b_in, 0, sizeof(b_in));
        VkBuffer in_bufs[4] = {
            g_state.buf_src.dev_buf, g_state.buf_starts.dev_buf,
            g_state.buf_lens.dev_buf, g_state.buf_prefix.dev_buf
        };
        for (uint32_t i = 0; i < 4u; i++) {
            b_in[i].sType = VK_STRUCTURE_TYPE_BUFFER_MEMORY_BARRIER;
            b_in[i].srcAccessMask = VK_ACCESS_TRANSFER_WRITE_BIT;
            b_in[i].dstAccessMask = VK_ACCESS_SHADER_READ_BIT;
            b_in[i].srcQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED;
            b_in[i].dstQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED;
            b_in[i].buffer = in_bufs[i];
            b_in[i].offset = 0u;
            b_in[i].size = VK_WHOLE_SIZE;
        }
        g_state.cmd_barrier(
            g_state.cmd_buf,
            VK_PIPELINE_STAGE_TRANSFER_BIT, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
            0u, 0u, NULL, 4u, b_in, 0u, NULL
        );
    }

    if (g_state.timestamps_supported) {
        g_state.cmd_write_timestamp(g_state.cmd_buf, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, g_state.query_pool, 1u);
    }

    uint32_t push_consts[2] = { file_count, total_blocks };
    g_state.cmd_bind_pipe(g_state.cmd_buf, VK_PIPELINE_BIND_POINT_COMPUTE, g_state.pipeline);
    g_state.cmd_bind_ds(g_state.cmd_buf, VK_PIPELINE_BIND_POINT_COMPUTE, g_state.pipe_layout,
                        0u, 1u, &g_state.ds_set, 0u, NULL);
    g_state.cmd_push(g_state.cmd_buf, g_state.pipe_layout, VK_SHADER_STAGE_COMPUTE_BIT, 0u, 8u, push_consts);
    g_state.cmd_dispatch(g_state.cmd_buf, groups_x, 1u, 1u);

    if (g_state.timestamps_supported) {
        g_state.cmd_write_timestamp(g_state.cmd_buf, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, g_state.query_pool, 2u);
    }

    if (!g_state.use_rebar_direct) {
        VkBufferMemoryBarrier b_out_xfer;
        memset(&b_out_xfer, 0, sizeof(b_out_xfer));
        b_out_xfer.sType = VK_STRUCTURE_TYPE_BUFFER_MEMORY_BARRIER;
        b_out_xfer.srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT;
        b_out_xfer.dstAccessMask = VK_ACCESS_TRANSFER_READ_BIT;
        b_out_xfer.srcQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED;
        b_out_xfer.dstQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED;
        b_out_xfer.buffer = g_state.buf_out.dev_buf;
        b_out_xfer.offset = 0u;
        b_out_xfer.size = (VkDeviceSize)out_bytes;
        g_state.cmd_barrier(
            g_state.cmd_buf,
            VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_TRANSFER_BIT,
            0u, 0u, NULL, 1u, &b_out_xfer, 0u, NULL
        );

        VkBufferCopy c_out = { 0u, 0u, (VkDeviceSize)out_bytes };
        g_state.cmd_copy_buf(g_state.cmd_buf, g_state.buf_out.dev_buf, g_state.buf_out.stage_buf, 1u, &c_out);

        VkBufferMemoryBarrier b_host;
        memset(&b_host, 0, sizeof(b_host));
        b_host.sType = VK_STRUCTURE_TYPE_BUFFER_MEMORY_BARRIER;
        b_host.srcAccessMask = VK_ACCESS_TRANSFER_WRITE_BIT;
        b_host.dstAccessMask = VK_ACCESS_HOST_READ_BIT;
        b_host.srcQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED;
        b_host.dstQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED;
        b_host.buffer = g_state.buf_out.stage_buf;
        b_host.offset = 0u;
        b_host.size = (VkDeviceSize)out_bytes;
        g_state.cmd_barrier(
            g_state.cmd_buf,
            VK_PIPELINE_STAGE_TRANSFER_BIT, VK_PIPELINE_STAGE_HOST_BIT,
            0u, 0u, NULL, 1u, &b_host, 0u, NULL
        );
    } else {
        VkBufferMemoryBarrier b_host;
        memset(&b_host, 0, sizeof(b_host));
        b_host.sType = VK_STRUCTURE_TYPE_BUFFER_MEMORY_BARRIER;
        b_host.srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT;
        b_host.dstAccessMask = VK_ACCESS_HOST_READ_BIT;
        b_host.srcQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED;
        b_host.dstQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED;
        b_host.buffer = g_state.buf_out.dev_buf;
        b_host.offset = 0u;
        b_host.size = (VkDeviceSize)out_bytes;
        g_state.cmd_barrier(
            g_state.cmd_buf,
            VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_HOST_BIT,
            0u, 0u, NULL, 1u, &b_host, 0u, NULL
        );
    }

    if (g_state.timestamps_supported) {
        g_state.cmd_write_timestamp(g_state.cmd_buf, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, g_state.query_pool, 3u);
    }

    if (g_state.end_cmd(g_state.cmd_buf) != VK_SUCCESS) {
        unlock_state();
        out_receipt->status = FAILED;
        return FAILED;
    }

    VkSubmitInfo si;
    memset(&si, 0, sizeof(si));
    si.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO;
    si.commandBufferCount = 1u;
    si.pCommandBuffers = &g_state.cmd_buf;

    uint64_t t_sub0 = now_ns();
    if (g_state.queue_submit(g_state.queue, 1u, &si, g_state.fence) != VK_SUCCESS ||
        g_state.wait_fences(g_state.device, 1u, &g_state.fence, VK_TRUE, UINT64_MAX) != VK_SUCCESS) {
        unlock_state();
        out_receipt->status = FAILED;
        return FAILED;
    }
    uint64_t t_sub1 = now_ns();

    uint64_t ts[4] = {0, 0, 0, 0};
    int ts_ok = 0;
    if (g_state.timestamps_supported &&
        g_state.get_query_results(g_state.device, g_state.query_pool, 0u, 4u,
                                  sizeof(ts), ts, sizeof(uint64_t),
                                  VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT) == VK_SUCCESS) {
        ts_ok = 1;
    }

    uint64_t t_d2h_cpu0 = now_ns();
    memcpy(out_blocks, src_out, out_bytes);
    int64_t total_structural = 0;
    for (uint32_t b = 0; b < total_blocks; b++) {
        total_structural += (int64_t)out_blocks[(size_t)b * LEXICAL_VULKAN_BLOCK_WORDS_V1 + LEX_VK_WORD_STRUCTURAL_COUNT];
    }
    uint64_t t_d2h_cpu1 = now_ns();

    fill_receipt_meta_locked(out_receipt);
    unlock_state();

    uint64_t t_end = now_ns();
    int64_t h2d_cpu_us = (int64_t)((t_h2d_cpu1 - t_h2d_cpu0) / 1000ULL);
    int64_t d2h_cpu_us = (int64_t)((t_d2h_cpu1 - t_d2h_cpu0) / 1000ULL);
    int64_t wait_us = (int64_t)((t_sub1 - t_sub0) / 1000ULL);

    int64_t h2d_gpu_us = 0;
    int64_t kernel_us = wait_us;
    int64_t d2h_gpu_us = 0;
    if (ts_ok && ts[2] >= ts[1]) {
        double ns_per_tick = (double)g_state.timestamp_period;
        if (ts[1] >= ts[0]) h2d_gpu_us = (int64_t)(((double)(ts[1] - ts[0]) * ns_per_tick) / 1000.0 + 0.5);
        kernel_us = (int64_t)(((double)(ts[2] - ts[1]) * ns_per_tick) / 1000.0 + 0.5);
        if (ts[3] >= ts[2]) d2h_gpu_us = (int64_t)(((double)(ts[3] - ts[2]) * ns_per_tick) / 1000.0 + 0.5);
    }

    int64_t h2d_us = h2d_cpu_us + h2d_gpu_us;
    int64_t d2h_us = d2h_cpu_us + d2h_gpu_us;
    int64_t gpu_sum = h2d_gpu_us + kernel_us + d2h_gpu_us;
    int64_t sync_us = (wait_us > gpu_sum) ? (wait_us - gpu_sum) : 0;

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
int64_t simple_vulkan_cpu_lexical_scan_batch_c(
    const uint8_t *source_bytes,
    uint64_t total_bytes,
    const uint32_t *file_starts,
    const uint32_t *file_lengths,
    uint32_t file_count,
    uint32_t *out_blocks,
    uint64_t out_blocks_cap_words,
    SimpleVulkanLexicalReceiptV1 *out_receipt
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
    if (out_blocks_cap_words < total_blocks_u64 * LEXICAL_VULKAN_BLOCK_WORDS_V1) return INVALID;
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
            uint32_t *dst = out_blocks + (size_t)block_idx * LEXICAL_VULKAN_BLOCK_WORDS_V1;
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
